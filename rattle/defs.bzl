"""Exports one proved function's MIR for rattle-evm (RFC 0001).

`rattle_evm_export` builds the crate's own `.rtm`, runs the exporter on it, and returns the export beside
the crate's theorem. The theorem is an input of the export action and `ProofInfo.checks` is a validation,
so one `bazel build` gives an export only if the crate, its dependencies and its tests proved.
"""

load("@rattle//bazel:limits.bzl", "LIMIT_ATTRIBUTES", "limit_words")
load("@rattle//bazel:proofs.bzl", "ProofInfo")
load("@rattle//bazel:rules.bzl", "CrateInfo")

def _max_type_depth(words):
    for i in range(len(words) - 1):
        if words[i] == "--max-type-depth":
            return words[i + 1]
    return None

def _export_impl(ctx):
    if ctx.var.get("checked", "off") != "off":
        fail("rattle-evm exports need every proof checked here; drop --define checked=%s" % ctx.var["checked"])
    crate = ctx.attr.crate
    name = crate.label.name
    own = [f for f in crate[CrateInfo].mir.to_list() if f.owner == crate.label and f.extension == "rtm"]
    if len(own) != 1:
        fail("expected one .rtm of %s, found %s" % (crate.label, own))
    proof = crate[ProofInfo]

    out = ctx.actions.declare_file(ctx.label.name + ".txt")
    args = ctx.actions.args()
    args.add("--crate", name).add("--function", ctx.attr.function).add("--output", out)
    depth = _max_type_depth(limit_words(ctx))
    if depth:
        args.add("--max-type-depth", depth)
    args.add(own[0])
    ctx.actions.run(
        executable = ctx.executable._exporter,
        arguments = [args],
        # The theorem is an input, so the export waits for this crate's proof even if proves_on_build is False.
        inputs = [own[0], proof.theorem],
        outputs = [out],
        mnemonic = "RattleEvmExport",
        progress_message = "Exporting %s::%s for the EVM" % (name, ctx.attr.function),
    )
    return [
        DefaultInfo(files = depset([out, proof.theorem])),
        OutputGroupInfo(
            mir = depset(own),
            theorem = depset([proof.theorem]),
            _validation = proof.checks,
        ),
    ]

rattle_evm_export = rule(
    doc = "One function of a proved crate, in rattle-evm's MIR export format.",
    implementation = _export_impl,
    attrs = LIMIT_ATTRIBUTES | {
        # Requiring ProofInfo refuses `proved = False` crates, which don't provide it.
        "crate": attr.label(mandatory = True, providers = [CrateInfo, ProofInfo]),
        "function": attr.string(mandatory = True),
        "_exporter": attr.label(default = "//export:rattle_evm_export", executable = True, cfg = "exec"),
    },
)

def _proved_impl(ctx):
    if ctx.var.get("checked", "off") != "off":
        fail("rattle-evm needs every proof checked here; drop --define checked=%s" % ctx.var["checked"])
    proof = ctx.attr.crate[ProofInfo]
    return [
        DefaultInfo(files = depset([proof.theorem])),
        OutputGroupInfo(_validation = proof.checks),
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
    return [DefaultInfo(files = depset([table]))]

rattle_evm_table = rule(
    doc = "Runs a program's MIR in Rattle's interpreter, and keeps what it prints.",
    implementation = _table_impl,
    attrs = LIMIT_ATTRIBUTES | {
        "program": attr.label(mandatory = True, providers = [CrateInfo]),
        "_rattle": attr.label(default = "@rattle//bazel:rattle", executable = True, cfg = "exec"),
    },
)
