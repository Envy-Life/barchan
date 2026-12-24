#!/usr/bin/env python3
"""Check documentation links, agent entry points, schema lists, pins and RFC statuses (RFC 0019, RFC 0027).

    python3 -I scripts/check-docs.py

Checks every tracked Markdown file outside the Rattle submodule:

- Each relative link names a file or directory that exists, and each `#anchor` into a Markdown file names a
  heading there, using GitHub's heading slugs. Links inside code blocks and inline code are not links.
- No `@@NAME@@` placeholder for a figure is left unfilled.
- `CLAUDE.md` is a symbolic link to `AGENTS.md`, and `.claude/skills` to `../.agents/skills`, so Claude Code and
  Codex read the same instructions and skills.
- Each `.agents/skills/<name>/SKILL.md` starts with front matter whose `name` is `<name>` and which has a
  `description`.
- Every versioned `barchan.<name>/<N>` schema that the code in `src/`, `verification/`, `scripts/` and `compat/`
  names is listed in `docs/maintenance.md`, and every one that a module in `CLI_MODULES` declares as a `SCHEMA`
  constant in `docs/diagnostics.md`.
- The versions in `docs/maintenance.md` are the ones the tree pins, in every place that pins them.
- A count of matching mandatory cases, `N of M mandatory cases match`, is the one in `compat/cases/`. Findings
  (`docs/rfc-*-findings.md`) describe a past run, so their own counts are not checked.
- No RFC that `docs/rfcs/README.md` lists as merged, implemented or closed still calls itself proposed or not merged.

`tests/doc_contracts.rs` compares `docs/diagnostics.md` with the CLI's own definitions.

Prints `check-docs: ok` and exits 0 when everything resolves. Otherwise it prints one `path:line: problem` line
per failure and exits 1; for example

    docs/rfcs/0006-stateful-contracts.md:55: no such file: ../../src/oracle.rs
    docs/maintenance.md:26: the Lean pin in scripts/setup-toolchain.sh is 4.33.2, not `4.33.1`
    docs/diagnostics.md:1: CLI schema `barchan.foundry-artifact/2`, declared by src/foundry.rs, is not listed
    docs/solidity-parity.md:29: `84 of 97 mandatory cases match`, but compat/cases/ has 85 of 97

Fix the link, heading, pin, count or stale contract documentation and run it again. Uses only the Python standard library and `git`.
"""

import functools
import json
import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FENCE = re.compile(r"^(```|~~~)")
LINK = re.compile(r"!?\[(?:[^\]\\]|\\.)*\]\(([^)\s]+)(?:\s+\"[^\"]*\")?\)")
PLACEHOLDER = re.compile(r"@@[A-Z][A-Z0-9_]*@@")
CODE_SPAN = re.compile(r"`[^`]*`")
HEADING = re.compile(r"^#{1,6}\s+(.*?)\s*#*\s*$")
SCHEME = re.compile(r"^[a-zA-Z][a-zA-Z0-9+.-]*:")

problems = []


def tracked(*pathspecs):
    command = ["git", "-C", ROOT, "ls-files", "-z", "--", *pathspecs]
    out = subprocess.run(command, check=True, capture_output=True, text=True).stdout
    return sorted(f for f in out.split("\0") if f)


def problem(path, line, text):
    problems.append(f"{os.path.relpath(path, ROOT)}:{line}: {text}")


def lines_outside_code(path):
    """Yields (line number, text) for each line outside fenced code blocks."""
    fence = None
    with open(path, encoding="utf-8") as f:
        for n, line in enumerate(f, 1):
            m = FENCE.match(line.lstrip())
            if m:
                fence = None if fence == m.group(1) else (fence or m.group(1))
                continue
            if fence is None:
                yield n, line


def slug(heading):
    """GitHub's anchor for a heading: lowercase, punctuation dropped, spaces to hyphens."""
    text = re.sub(r"\[([^\]]*)\]\([^)]*\)", r"\1", heading)  # a link's text only
    text = re.sub(r"<[^>]+>", "", text).strip().lower()
    text = re.sub(r"[^\w\- ]", "", text)
    return text.replace(" ", "-")


@functools.cache
def anchors(path):
    seen = {}
    found = set()
    for _, line in lines_outside_code(path):
        m = HEADING.match(line)
        if not m:
            continue
        base = slug(m.group(1))
        count = seen.get(base, 0)
        seen[base] = count + 1
        found.add(base if count == 0 else f"{base}-{count}")
    return found


def check_links(path):
    for n, line in lines_outside_code(path):
        for m in LINK.finditer(CODE_SPAN.sub("", line)):
            target = m.group(1)
            if SCHEME.match(target) or target.startswith("<"):
                continue
            file_part, _, anchor = target.partition("#")
            resolved = os.path.normpath(os.path.join(os.path.dirname(path), file_part)) if file_part else path
            if not os.path.exists(resolved):
                problem(path, n, f"no such file: {file_part}")
            elif anchor and resolved.endswith(".md") and anchor.lower() not in anchors(resolved):
                problem(path, n, f"no heading for #{anchor} in {os.path.relpath(resolved, ROOT)}")


def check_placeholders(path):
    with open(path, encoding="utf-8") as f:
        for n, line in enumerate(f, 1):
            for m in PLACEHOLDER.finditer(line):
                problem(path, n, f"unfilled placeholder {m.group(0)}")


def check_link_to(link, target):
    path = os.path.join(ROOT, link)
    if not os.path.islink(path):
        problem(path, 1, f"must be a symbolic link to {target}")
    elif os.readlink(path) != target or not os.path.exists(path):
        problem(path, 1, f"links to {os.readlink(path)}, not {target}")


def check_skills():
    skills = os.path.join(ROOT, ".agents", "skills")
    for name in sorted(os.listdir(skills)):
        path = os.path.join(skills, name, "SKILL.md")
        if not os.path.isfile(path):
            problem(os.path.join(skills, name), 1, "a skill directory needs a SKILL.md")
            continue
        with open(path, encoding="utf-8") as f:
            text = f.read()
        m = re.match(r"---\n(.*?)\n---\n", text, re.S)
        fields = dict(re.findall(r"^(\w+):\s*(.+)$", m.group(1), re.M)) if m else {}
        if fields.get("name") != name:
            problem(path, 1, f"front matter must start the file and give `name: {name}`")
        if not fields.get("description"):
            problem(path, 1, "front matter must give a `description`")


SCHEMA_LITERAL = re.compile(r'''["'](barchan\.[a-z0-9_-]+/\d+)["']''')
SCHEMA_CONSTANT = re.compile(r'const \w*SCHEMA: &str = "(barchan\.[a-z0-9_-]+/\d+)";')
# The modules whose schemas docs/diagnostics.md describes. docs/maintenance.md lists the others.
CLI_MODULES = ("src/diagnostics.rs", "src/project.rs", "src/foundry.rs", "src/debug/", "src/verify/")


def read(rel):
    with open(os.path.join(ROOT, rel), encoding="utf-8") as f:
        return f.read()


def check_schema_inventory():
    emitted = {}
    cli = {}
    for rel in tracked("src/", "verification/", "scripts/", "compat/"):
        path = os.path.join(ROOT, rel)
        if not rel.endswith((".rs", ".sh", ".lean", ".py", ".mjs")) or os.path.islink(path) or not os.path.isfile(path):
            continue
        # These hold schemas on purpose that nothing writes, or evidence from past runs.
        if rel.endswith(("mutants.sh", "test-evidence-report.sh")) or rel.startswith("verification/evidence/"):
            continue
        code = read(rel).split("\n#[cfg(test)]")[0]
        for schema in SCHEMA_LITERAL.findall(code):
            emitted.setdefault(schema, rel)
        if rel.startswith(CLI_MODULES):
            for schema in SCHEMA_CONSTANT.findall(code):
                cli.setdefault(schema, rel)

    maintenance = read("docs/maintenance.md")
    for schema, rel in sorted(emitted.items()):
        if f"`{schema}`" not in maintenance:
            problem(os.path.join(ROOT, "docs/maintenance.md"), 1, f"schema `{schema}`, written by {rel}, is not listed")
    diagnostics = read("docs/diagnostics.md")
    for module in CLI_MODULES:
        if not any(rel.startswith(module) for rel in cli.values()):
            problem(os.path.join(ROOT, module), 1, "declares no `SCHEMA` constant; correct CLI_MODULES")
    for schema, rel in sorted(cli.items()):
        if f"`{schema}`" not in diagnostics:
            path = os.path.join(ROOT, "docs/diagnostics.md")
            problem(path, 1, f"CLI schema `{schema}`, declared by {rel}, is not listed")


def check_pins():
    """The versions in docs/maintenance.md are the ones the tree pins."""
    def grab(rel, pattern):
        m = re.search(pattern, read(rel), re.M)
        if not m:
            problem(os.path.join(ROOT, rel), 1, f"found no pin matching {pattern}")
        return m.group(1) if m else None

    setup = "scripts/setup-toolchain.sh"
    pins = [
        ("Rust", "Cargo.toml", r'^rust-version = "([0-9.]+)"$'),
        ("Rattle", "src/lib.rs", r'RATTLE_REVISION: &str = "([0-9a-f]{40})"'),
        ("Rattle", setup, r'^RATTLE_REVISION="?([0-9a-f]{40})'),
        ("Rattle compiler source hash", "rattle/COMPILER_HASH", r"^([0-9a-f]{16})$"),
        ("solc", setup, r'^SOLC_VERSION="?([0-9.]+)'),
        ("Bazel", "rattle/.bazelversion", r"^([0-9.]+)$"),
        ("Anvil (Foundry)", setup, r'^FOUNDRY_VERSION="?v?([0-9.]+)'),
        ("Lean", "verification/lean-toolchain", r":v([0-9.]+)$"),
        ("Lean", setup, r'^LEAN_VERSION="?([0-9.]+)'),
    ]
    maint_md = os.path.join(ROOT, "docs", "maintenance.md")
    lines = enumerate(read("docs/maintenance.md").splitlines(), 1)
    rows = {line.split("|")[1].strip(): (n, line.split("|")[2]) for n, line in lines if line.count("|") > 3}
    for name, rel, pattern in pins:
        want = grab(rel, pattern)
        n, cell = rows.get(name, (1, ""))
        if want and not re.search(rf"(?<![\w.]){re.escape(want)}(?![\w.])", cell):
            problem(maint_md, n, f"the {name} pin in {rel} is {want}, not `{cell.strip()}`")


CASE_COUNT = re.compile(r"\b(\d+) of (?:the )?(\d+) mandatory cases match")


def check_case_counts(markdown):
    cases = [json.loads(read(rel)) for rel in tracked("compat/cases/*.json")]
    mandatory = [case for case in cases if case.get("mandatory")]
    matched = sum(not any("gap" in c for c in case["components"].values()) for case in mandatory)
    for rel in markdown:
        if re.fullmatch(r"docs/rfc-.*-findings\.md", rel):
            continue
        for n, line in enumerate(read(rel).splitlines(), 1):
            for m in CASE_COUNT.finditer(line):
                if (int(m.group(1)), int(m.group(2))) != (matched, len(mandatory)):
                    actual = f"{matched} of {len(mandatory)}"
                    problem(os.path.join(ROOT, rel), n, f"`{m.group(0)}`, but compat/cases/ has {actual}")


def check_rfc_statuses():
    row = re.compile(r"^\|\s*\[[^\]]+\]\(([^)#]+\.md)\)\s*\|[^|]+\|\s*([^|]+?)\s*\|")
    for n, line in enumerate(read("docs/rfcs/README.md").splitlines(), 1):
        m = row.match(line)
        path = os.path.join(ROOT, "docs/rfcs", m.group(1)) if m else ""
        if not os.path.isfile(path):  # check_links reports a missing file
            continue
        head = "\n".join(read(path).splitlines()[:12])
        status = re.search(r"\*\*Status\*\*\s+([^\n·]+)", head)
        if not status:
            problem(path, 1, "missing a `**Status**` line")
        elif re.search("implemented|merged|closed", m.group(2), re.I) and re.match(
            r"proposed|.*not merged", status.group(1), re.I
        ):
            problem(path, 3, f"says `{status.group(1).strip()}`, but docs/rfcs/README.md:{n} says `{m.group(2)}`")


def main():
    markdown = [f for f in tracked("*.md") if not f.startswith("vendor/") and not os.path.islink(os.path.join(ROOT, f))]
    for rel in markdown:
        check_links(os.path.join(ROOT, rel))
        check_placeholders(os.path.join(ROOT, rel))
    check_link_to("CLAUDE.md", "AGENTS.md")
    check_link_to(".claude/skills", "../.agents/skills")
    check_skills()
    check_schema_inventory()
    check_rfc_statuses()
    check_pins()
    check_case_counts(markdown)
    for p in problems:
        print(p)
    if problems:
        print(f"check-docs: {len(problems)} problems", file=sys.stderr)
        return 1
    print(f"check-docs: ok, {len(markdown)} Markdown files")
    return 0


if __name__ == "__main__":
    sys.exit(main())
