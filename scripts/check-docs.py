#!/usr/bin/env python3
"""Check the documentation and the agent entry points (RFC 0019).

    python3 -I scripts/check-docs.py

Checks every tracked Markdown file outside the Rattle submodule:

- Each relative link names a file or directory that exists, and each `#anchor` into a Markdown file names a
  heading there, using GitHub's heading slugs. Links inside code blocks and inline code are not links.
- `CLAUDE.md` is a symbolic link to `AGENTS.md`, and `.claude/skills` to `../.agents/skills`, so Claude Code and
  Codex read the same instructions and skills.
- Each `.agents/skills/<name>/SKILL.md` starts with front matter whose `name` is `<name>` and which has a
  `description`.

Prints `check-docs: ok` and exits 0 when everything resolves. Otherwise it prints one `path:line: problem` line
per failure and exits 1; for example
`docs/rfcs/0006-stateful-contracts.md:55: no such file: ../../src/oracle.rs`. Fix the link, or the heading it
points to, and run it again. Uses only the Python standard library and `git`.
"""

import os
import re
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
FENCE = re.compile(r"^(```|~~~)")
LINK = re.compile(r"!?\[(?:[^\]\\]|\\.)*\]\(([^)\s]+)(?:\s+\"[^\"]*\")?\)")
CODE_SPAN = re.compile(r"`[^`]*`")
HEADING = re.compile(r"^#{1,6}\s+(.*?)\s*#*\s*$")
SCHEME = re.compile(r"^[a-zA-Z][a-zA-Z0-9+.-]*:")

problems = []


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


anchors_cache = {}


def anchors(path):
    if path not in anchors_cache:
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
        anchors_cache[path] = found
    return anchors_cache[path]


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


def main():
    tracked = subprocess.run(
        ["git", "-C", ROOT, "ls-files", "-z", "--", "*.md"], check=True, capture_output=True, text=True
    ).stdout.split("\0")
    checked = 0
    for rel in sorted(f for f in tracked if f and not f.startswith("vendor/")):
        path = os.path.join(ROOT, rel)
        if not os.path.islink(path):
            check_links(path)
            checked += 1
    check_link_to("CLAUDE.md", "AGENTS.md")
    check_link_to(".claude/skills", "../.agents/skills")
    check_skills()
    for p in problems:
        print(p)
    if problems:
        print(f"check-docs: {len(problems)} problems", file=sys.stderr)
        return 1
    print(f"check-docs: ok, {checked} Markdown files")
    return 0


if __name__ == "__main__":
    sys.exit(main())
