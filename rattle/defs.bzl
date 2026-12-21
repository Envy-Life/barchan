"""Exports proved functions' MIR for rattle-evm: schema 2 (RFC 0001), or 3 to 5 as the functions need (see rattle/export).

`rattle_evm_export` exports the MIR that Rattle checked. It declares a harness crate, NAME's crate with
`_evm_checked` appended, whose only item is an empty `main` (export/harness.rt), and runs `rattle verdict --mir`
over the harness's theorems. A verdict reads only theorem files, and antt compares the MIR in them with what
they prove, so the verdict's file holds the crate as its theorem has it. The exporter prints that crate, and
first requires the crate's own `.rtm` to hold exactly the same items with the same MIR. An `.rtm` substituted
after the check therefore fails the build instead of being exported.

`ProofInfo.checks` (the theorems of the crate's dependencies and tests) are among the target's default
outputs, as upstream's `rattle_library` does it. So one `bazel build` gives an export only if the crate, its
dependencies and its tests proved, and `--norun_validations` can't skip any of them.

Output groups: `export` (the export text), `theorem` (the crate's proof file), `mir` (the crate's `.rtm`),
`verified` (the verdict's file of MIR), `harness_theorem` (the harness's proof file) and `harness_label` (a file
holding the harness's label).
"""

load("@rattle//bazel:limits.bzl", "LIMIT_ATTRIBUTES", "limit_words")
load("@rattle//bazel:logic.bzl", "LogicInfo")
load("@rattle//bazel:malloc.bzl", "MALLOC_TUNING")
load("@rattle//bazel:proofs.bzl", "ProofInfo")
load("@rattle//bazel:rules.bzl", "CrateInfo", "rattle_library")

def _max_type_depth(words):
    for i in range(len(words) - 1):
        if words[i] == "--max-type-depth":
            return words[i + 1]
    return None

def _require_checked(ctx):
    if ctx.var.get("checked", "off") != "off":
        fail("rattle-evm needs every proof checked here; drop --define checked=%s" % ctx.var["checked"])

def _export_impl(ctx):
    _require_checked(ctx)
    crate = ctx.attr.crate
    label = crate.label
    if label.repo_name != "":
        fail("rattle-evm exports crates of this module only, not %s" % label)
    if len(ctx.attr.functions) != len({f: None for f in ctx.attr.functions}):
        fail("functions lists a name twice: %s" % ctx.attr.functions)
    own = [f for f in crate[CrateInfo].mir.to_list() if f.owner == label and f.extension == "rtm"]
    if len(own) != 1:
        fail("expected one .rtm of %s, found %s" % (label, own))
    proof = crate[ProofInfo]
    harness = ctx.attr.harness[ProofInfo]
    theorems = harness.theorems.to_list()
    if proof.theorem not in theorems:
        fail("the harness %s doesn't cover the theorem of %s" % (ctx.attr.harness.label, label))
    verified = _verdict_mir(ctx, ctx.attr.harness.label.name, theorems)

    # The harness's label, for build.json; with the `harness` override it isn't the macro's name.
    harness_label = ctx.actions.declare_file(ctx.label.name + ".harness")
    ctx.actions.write(harness_label, "//%s:%s\n" % (ctx.attr.harness.label.package, ctx.attr.harness.label.name))

    out = ctx.actions.declare_file(ctx.label.name + ".txt")
    args = ctx.actions.args()
    args.add("--crate", label.name)
    args.add("--target", "//%s:%s" % (label.package, label.name))
    args.add_all(ctx.attr.functions, before_each = "--function")
    args.add("--output", out)
    depth = _max_type_depth(limit_words(ctx))
    if depth:
        args.add("--max-type-depth", depth)
    args.add("--verified", verified)
    args.add(own[0])
    ctx.actions.run(
        executable = ctx.executable._exporter,
        arguments = [args],
        # The theorem is an input, so the export waits for this crate's proof even if proves_on_build is False.
        inputs = [own[0], verified, proof.theorem],
        outputs = [out],
        mnemonic = "RattleEvmExport",
        progress_message = "Exporting %s for the EVM" % label,
    )
    return [
        DefaultInfo(files = depset([out, proof.theorem, harness_label], transitive = [proof.checks])),
        OutputGroupInfo(
            export = depset([out]),
            mir = depset(own),
            theorem = depset([proof.theorem]),
            verified = depset([verified]),
            harness_theorem = depset([harness.theorem]),
            harness_label = depset([harness_label]),
        ),
    ]

def _verdict_mir(ctx, program, theorems):
    """Runs `rattle verdict --mir` over `program`'s theorems, as upstream's verdict step does but for --mir."""
    logic = ctx.attr._logic[LogicInfo]
    verified = ctx.actions.declare_file(ctx.label.name + ".verified.mir")

    # antt trusts the cache beside a step's output. Declaring it has Bazel empty it first.
    cache = ctx.actions.declare_directory(verified.basename + ".cache")
    args = ctx.actions.args()
    args.add("verdict")
    args.add("--crate-name", program)
    args.add("--output", verified)
    args.add("--mir")
    # As upstream's prover steps do (_PROOF_THREADS and _MOST_PROCESSORS in proofs.bzl), the verdict runs at least
    # 12 threads but reserves only 2 processors: few stay busy, and Bazel can run other steps beside it.
    args.add("--threads", "12")
    args.add("--logic-hashes", logic.hashes)
    for name, root in logic.roots.items():
        args.add("--logic", "%s=%s" % (name, root.dirname))
    args.add("--checked-logic", logic.checked.path)
    args.add_all(limit_words(ctx))
    args.add_all(theorems)
    ctx.actions.run(
        executable = ctx.executable._rattle,
        arguments = [args],
        inputs = depset([logic.hashes, logic.checked] + theorems, transitive = [logic.sources]),
        outputs = [verified, cache],
        env = MALLOC_TUNING,
        execution_requirements = {"cpu:2": "", "resources:memory:4000": ""},
        mnemonic = "RattleEvmVerdict",
        progress_message = "Checking the verdict over %s" % ctx.attr.crate.label,
    )
    return verified

def _no_unproved_modules_impl(target, ctx):
    if getattr(ctx.rule.attr, "unproved", []):
        fail("//%s:%s lists unproved modules; rattle-evm needs a fully proved crate" % (
            target.label.package,
            target.label.name,
        ))
    return []

_no_unproved_modules = aspect(implementation = _no_unproved_modules_impl)

_rattle_evm_export = rule(
    doc = "Functions of a proved crate, in rattle-evm's MIR export format, as a verdict checked them.",
    implementation = _export_impl,
    attrs = LIMIT_ATTRIBUTES | {
        # Requiring ProofInfo refuses `proved = False` crates, which don't provide it.
        "crate": attr.label(mandatory = True, providers = [CrateInfo, ProofInfo], aspects = [_no_unproved_modules]),
        "functions": attr.string_list(mandatory = True, allow_empty = False),
        "harness": attr.label(mandatory = True, providers = [ProofInfo]),
        "_exporter": attr.label(default = "//export:rattle_evm_export", executable = True, cfg = "exec"),
        # A verdict takes our Linux logic; upstream's verdict step does the same for a crate with the default logic.
        "_logic": attr.label(default = "@rattle//bazel:checked_linux_logic", providers = [LogicInfo]),
        "_rattle": attr.label(default = "@rattle//bazel:rattle", executable = True, cfg = "exec"),
    },
)

def rattle_evm_export(name, crate, functions, harness = None, **kwargs):
    """Functions of a proved crate, in rattle-evm's MIR export format, as a verdict checked them.

    Also declares the harness crate `<crate>_evm_checked` in this package, which the verdict needs. So a package
    can export a crate only once: a second export of the same crate declares that target again and fails when
    the package loads. Pass `harness` to one of them to share the first one's harness.

    Args:
      name: the target's name; rattle-evm reads the one named `evm`.
      crate: the proved rattle_library to export.
      functions: the names of the functions to export.
      harness: another harness crate, for scripts/failure-cases.sh. It must still cover the crate's theorem.
      **kwargs: other attributes of the export rule.
    """
    if harness:
        _rattle_evm_export(name = name, crate = crate, functions = functions, harness = harness, **kwargs)
        return
    harness = native.package_relative_label(crate).name + "_evm_checked"
    rattle_library(
        name = harness,
        root = Label("//export:harness.rt"),
        srcs = [Label("//export:harness.rt")],
        proofs = [],
        specs = [],
        deps = [crate],
        visibility = ["//visibility:private"],
    )
    _rattle_evm_export(name = name, crate = crate, functions = functions, harness = ":" + harness, **kwargs)

def _proved_impl(ctx):
    _require_checked(ctx)
    proof = ctx.attr.crate[ProofInfo]
    return [
        DefaultInfo(files = depset([proof.theorem], transitive = [proof.checks])),
        OutputGroupInfo(theorem = depset([proof.theorem])),
    ]

rattle_evm_proved = rule(
    doc = "The theorem of a proved crate, built only if it and everything below it proved.",
    implementation = _proved_impl,
    attrs = {"crate": attr.label(mandatory = True, providers = [ProofInfo])},
)

def _table_impl(ctx):
    rattle, program = ctx.executable._rattle, ctx.attr.program
    mir = program[CrateInfo].mir.to_list()
    table = ctx.actions.declare_file(ctx.label.name + ".txt")
    outcome = ctx.actions.declare_file(ctx.label.name + ".outcome")
    ctx.actions.run_shell(
        command = """
"$1" interpret --crate-name "$2" --output "$3" ${@:5} > "$4" || exit
head -n 1 "$3" | grep -qx 'returned 0' || { echo "the host harness ended with: $(cat "$3")" >&2; exit 1; }
""",
        arguments = [rattle.path, program.label.name, outcome.path, table.path] + limit_words(ctx) + [f.path for f in mir],
        inputs = mir,
        tools = [rattle],
        outputs = [table, outcome],
        mnemonic = "RattleEvmTable",
        progress_message = "Running %s in Rattle's interpreter" % program.label,
    )
    return [DefaultInfo(files = depset([table])), OutputGroupInfo(table = depset([table]))]

rattle_evm_table = rule(
    doc = "Runs a program's MIR in Rattle's interpreter, and keeps what it prints.",
    implementation = _table_impl,
    attrs = LIMIT_ATTRIBUTES | {
        "program": attr.label(mandatory = True, providers = [CrateInfo]),
        "_rattle": attr.label(default = "@rattle//bazel:rattle", executable = True, cfg = "exec"),
    },
)
