#!/usr/bin/env python3
"""Times one small contract change in Barchan and in Solidity with Foundry (RFC 0031).

Both sides do the frozen task in examples/first-edit/TASK.md with the same client assertions, on the same cores, in
alternation. Every command and edit is one record in steps.jsonl; summary.json and summary.md are computed from it.

  scripts/first-edit-comparison.py --prefix DIR --out REPORT_DIR   # warm: an installed prefix and its caches
  scripts/first-edit-comparison.py --cold --out REPORT_DIR         # from a clone: downloads, installs, proves `core`

A warm run takes about a minute. A cold one takes tens of minutes and network access. It never bootstraps the Rattle
compiler: it copies the one that setup-toolchain.sh cached, and says so in the summary. Run it under `taskset` to
choose the cores.
"""

import argparse
import hashlib
import json
import os
import platform
import re
import secrets
import shutil
import signal
import socket
import statistics
import subprocess
import sys
import tempfile
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TASK = ROOT / "examples" / "first-edit"
# The first of Anvil's public development accounts.
ACCOUNT = "0xf39Fd6e51aad88F6F4ce6aB8827279cffFb92266"
BARCHAN, SOLIDITY = "barchan", "solidity"
TESTS = ["test_every_input()", "test_first_rejected_input()", "test_largest_accepted_input()"]


class Failed(Exception):
    pass


def check(condition, message):
    if not condition:
        raise Failed(message)


def verify_digests():
    """The task and assertions are fixed before anything is measured."""
    listed = {}
    for line in (TASK / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split("  ", 1)
        listed[name.removeprefix("./")] = digest
    present = {str(p.relative_to(TASK)) for p in TASK.rglob("*") if p.is_file()} - {"SHA256SUMS", "README.md"}
    check(present == set(listed), f"examples/first-edit differs from its SHA256SUMS: {present ^ set(listed)}")
    for name, digest in listed.items():
        check(hashlib.sha256((TASK / name).read_bytes()).hexdigest() == digest, f"{name} changed since it was frozen")
    return listed


class Run:
    def __init__(self, work, out):
        self.work, self.out = work, out
        self.steps = []
        self.log = open(out / "steps.jsonl", "w", encoding="utf-8")

    def redact(self, text):
        return text.replace(str(self.work), "$WORK").replace(str(ROOT), "$CHECKOUT").replace(str(Path.home()), "$HOME")

    def record(self, **step):
        self.steps.append(step)
        self.log.write(json.dumps(step, ensure_ascii=False) + "\n")
        self.log.flush()

    def command(self, side, phase, name, argv, env, cwd, expect=0, attempts=1, manual=True, stamps=False):
        """Runs one command and records it. Returns its standard output and error together."""
        for attempt in range(1, attempts + 1):
            lines, start = [], time.monotonic()
            process = subprocess.Popen([str(a) for a in argv], env=env, cwd=cwd, stdin=subprocess.DEVNULL,
                                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, errors="replace")
            for line in process.stdout:
                lines.append((time.monotonic() - start, line))
            rc = process.wait()
            seconds = time.monotonic() - start
            text = "".join(line for _, line in lines)
            step = {"side": side, "phase": phase, "step": name, "kind": "command", "manual": manual,
                    "command": self.redact(" ".join(str(a) for a in argv))[:300], "expected_exit": expect, "exit": rc,
                    "attempt": attempt, "seconds": round(seconds, 3)}
            document = parse_json(text)
            timings = document and ((document.get("result") or {}).get("timings") or
                                    ((document.get("diagnostic") or {}).get("details") or {}).get("timings"))
            if timings:
                step["timings"] = timings
            if stamps:
                step["progress"] = [[round(t, 1), self.redact(line.strip())] for t, line in lines
                                    if line.startswith(("setup-toolchain:", "Reusing", "Fetching", "Downloading"))]
            if rc != expect:
                step["output"] = self.redact(text)[-4000:]
            elif expect != 0:
                step["report"] = self.redact((document or {}).get("diagnostic", {}).get("message") or failures(text))
            self.record(**step)
            if rc == expect:
                return text
            print(f"  {side} {name}: exit {rc}, expected {expect} (attempt {attempt})", file=sys.stderr)
        raise Failed(f"{side} {name} exited {rc}, expected {expect}:\n{text[-3000:]}")

    def edit(self, side, phase, path, old, new):
        """One manual edit: replaces the only occurrence of `old`."""
        text = path.read_text(encoding="utf-8")
        check(text.count(old) == 1, f"{path} holds {old!r} {text.count(old)} times")
        path.write_text(text.replace(old, new), encoding="utf-8")
        self.record(side=side, phase=phase, step=f"edit {path.name}", kind="edit", manual=True, old=old, new=new,
                    seconds=0.0)


def parse_json(text):
    """The document that a command printed among other output, if any."""
    start = text.find("{")
    try:
        value = json.JSONDecoder().raw_decode(text[start:])[0] if start >= 0 else None
    except json.JSONDecodeError:
        return None
    return value if isinstance(value, dict) else None


def failures(text):
    return "\n".join(dict.fromkeys(line.strip() for line in text.splitlines() if line.strip().startswith("[FAIL")))


def tool_env(prefix, home, cache):
    """The environment of someone who sourced env.sh in a new terminal, without the machine's own settings."""
    base = {"HOME": str(home), "TMPDIR": str(home.parent / "tmp"), "PATH": "/usr/bin:/bin", "LANG": "C.UTF-8"}
    if cache:
        base["BARCHAN_CACHE_DIR"] = str(cache)
    out = subprocess.run(["bash", "-c", 'source "$1/env.sh" && env -0', "_", str(prefix)], env=base,
                         check=True, capture_output=True, text=True).stdout
    return dict(entry.split("=", 1) for entry in out.split("\0") if entry)


class Barchan:
    side = BARCHAN

    def __init__(self, run, env, name):
        self.run, self.env, self.dir, self.name = run, env, run.work / "barchan-side" / name, name
        self.source = self.dir / "src" / "lib.rt"

    def barchan(self, phase, name, *args, cwd=None, **options):
        return self.run.command(self.side, phase, name, ["barchan", *args], self.env, cwd or self.dir, **options)

    def create(self, nonce):
        self.dir.parent.mkdir()
        self.barchan("first-test", "init", "init", self.dir, "--name", self.name, cwd=self.dir.parent)
        # Part of the comparison, not of the task: the shared assertions, and a text that no earlier run cached.
        shutil.copy(TASK / "barchan" / "Increment.t.sol", self.dir / "test" / "Increment.t.sol")
        shutil.copy(TASK / "Assertions.sol", self.dir / "test" / "Assertions.sol")
        with open(self.source, "a", encoding="utf-8") as source:
            source.write(f"// {nonce}\n")

    def passes(self, phase):
        document = json.loads(self.barchan(phase, "build", "build", "--format", "json"))
        check(document["artifacts"]["proof_status"] == "proved", "the build is not proved")
        report = json.loads(self.barchan(phase, "client-test", "client-test", "--format", "json"))
        ran = sorted(t.split("::")[1] for t in report["result"]["tests"])
        check(ran == TESTS, f"other tests ran: {ran}")

    def change(self, phase, old, new):
        self.run.edit(self.side, phase, self.source, f"requires {{ x < {256 - old} }}", f"requires {{ x < {256 - new} }}")
        self.run.edit(self.side, phase, self.source, f"{{\n    x + {old}\n}}", f"{{\n    x + {new}\n}}")

    def fails(self, phase, old, new):
        text = self.barchan(phase, "build (fails)", "build", "--format", "json", expect=5)
        diagnostic = json.loads(text)["diagnostic"]
        for part in (f"`x + {new}`", f"`result ≡ x + {old}`"):
            check(part in diagnostic["message"], f"the report does not name {part}: {diagnostic['message']}")
        check(diagnostic["location"] and diagnostic["related"], "the report does not point at both places")
        # Controls: the build of the old source must not pass for the new one.
        self.barchan("control", "client-test (stale)", "client-test", expect=11, manual=False)
        self.barchan("control", "status --check (stale)", "status", "--check", expect=11, manual=False)

    def repair(self, phase, old, new):
        self.run.edit(self.side, phase, self.source, f"ensures {{ result ≡ x + {old} }}",
                      f"ensures {{ result ≡ x + {new} }}")
        self.run.edit(self.side, phase, self.dir / "ORACLE", f"increment add {old}", f"increment add {new}")
        self.run.edit(self.side, phase, self.dir / "test" / "Assertions.sol", f"ADDED = {old};", f"ADDED = {new};")

    def deploy(self, rpc):
        self.barchan("deploy", "status --check", "status", "--check")
        code = (self.dir / "out" / self.name / "creation.hex").read_text().strip()
        out = self.run.command(self.side, "deploy", "cast send --create", ["cast", "send", "--json", "--rpc-url", rpc,
                               "--unlocked", "--from", ACCOUNT, "--create", code], self.env, self.dir)
        return json.loads(out)["contractAddress"]


class Solidity:
    side = SOLIDITY

    def __init__(self, run, env):
        self.run, self.env, self.dir = run, env, run.work / "solidity-side"
        self.source = self.dir / "src" / "Increment.sol"
        self.solc = env["BARCHAN_SOLC"]

    def create(self, nonce):
        self.run.command(self.side, "first-test", "copy the project", ["cp", "-r", TASK / "solidity", self.dir],
                         self.env, self.run.work)
        shutil.copy(TASK / "Assertions.sol", self.dir / "test" / "Assertions.sol")
        with open(self.source, "a", encoding="utf-8") as source:
            source.write(f"// {nonce}\n")

    def forge_test(self, phase, name, **options):
        return self.run.command(self.side, phase, name, ["forge", "test", "--offline", "--use", self.solc], self.env,
                                self.dir, **options)

    def passes(self, phase):
        ran = sorted(re.findall(r"^\[PASS\] (\S+)", self.forge_test(phase, "forge test"), re.MULTILINE))
        check(ran == TESTS, f"other tests ran: {ran}")

    def change(self, phase, old, new):
        self.run.edit(self.side, phase, self.source, f"require(x < {256 - old});", f"require(x < {256 - new});")
        self.run.edit(self.side, phase, self.source, f"return x + {old};", f"return x + {new};")

    def fails(self, phase, old, new):
        text = self.forge_test(phase, "forge test (fails)", expect=1)
        check("wrong result for x = 0" in text, f"forge failed for another reason:\n{text}")

    def repair(self, phase, old, new):
        self.run.edit(self.side, phase, self.source, f"@return x + {old}\n", f"@return x + {new}\n")
        self.run.edit(self.side, phase, self.dir / "test" / "Assertions.sol", f"ADDED = {old};", f"ADDED = {new};")

    def deploy(self, rpc):
        out = self.run.command(self.side, "deploy", "forge create", ["forge", "create", "--json", "--offline", "--use",
                               self.solc, "--rpc-url", rpc, "--unlocked", "--from", ACCOUNT, "--broadcast",
                               "src/Increment.sol:Increment"], self.env, self.dir)
        return parse_json(out)["deployedTo"]


def check_deployment(side, rpc, address, added):
    """The same two calls on both sides, outside the timings."""
    call = ["cast", "call", "--rpc-url", rpc, address, "increment(uint8)(uint8)"]
    accepted = subprocess.run([*call, str(255 - added)], env=side.env, capture_output=True, text=True)
    check(accepted.stdout.strip() == "255", f"{side.side}: increment({255 - added}) gave {accepted}")
    rejected = subprocess.run([*call, str(256 - added)], env=side.env, capture_output=True, text=True)
    check(rejected.returncode != 0 and "revert" in rejected.stderr, f"{side.side}: {256 - added} did not revert")
    side.run.record(side=side.side, phase="control", step="deployed calls", kind="check", manual=False, seconds=0.0,
                    report=f"increment({255 - added}) = 255; increment({256 - added}): {rejected.stderr.strip()}")


class Anvil:
    def __init__(self, env):
        with socket.socket() as probe:
            probe.bind(("127.0.0.1", 0))
            port = probe.getsockname()[1]
        self.rpc = f"http://127.0.0.1:{port}"
        self.process = subprocess.Popen(["anvil", "--host", "127.0.0.1", "--port", str(port), "--hardfork", "cancun",
                                         "--silent"], env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        for _ in range(500):
            check(self.process.poll() is None, "anvil exited")
            with socket.socket() as probe:
                if probe.connect_ex(("127.0.0.1", port)) == 0:
                    return
            time.sleep(0.02)
        raise Failed("anvil did not start")

    def stop(self):
        self.process.terminate()
        self.process.wait()


def cold_install(run, home):
    """Clones this revision twice and installs each side's tools with nothing cached but the Rattle compiler."""
    dirty = subprocess.run(["git", "-C", ROOT, "status", "--porcelain"], check=True, capture_output=True, text=True)
    check(not dirty.stdout, "a cold run clones the committed revision; commit or remove local changes first")
    revision = re.search(r"^RATTLE_REVISION=(\w+)", (ROOT / "scripts/setup-toolchain.sh").read_text(), re.MULTILINE)[1]
    cached = Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "barchan" / f"rattle-{revision}"
    check((cached / "rattle.sha256").is_file(), f"no cached Rattle compiler in {cached}")
    shutil.copytree(cached, home / ".cache" / "barchan" / cached.name)
    rustup = os.environ.get("RUSTUP_HOME") or str(Path.home() / ".rustup")
    cargo_bin = str(Path(shutil.which("cargo") or "/usr/bin/cargo").parent)
    env = {"HOME": str(home), "TMPDIR": str(run.work / "tmp"), "LANG": "C.UTF-8", "RUSTUP_HOME": rustup,
           "PATH": f"{cargo_bin}:/usr/bin:/bin", "CARGO_BUILD_JOBS": str(len(os.sched_getaffinity(0)))}

    solidity = run.work / "solidity-tools"
    subprocess.run(["git", "clone", "--quiet", ROOT, solidity], check=True)
    run.command(SOLIDITY, "install", "install solc and Foundry", [solidity / "scripts/setup-toolchain.sh", "--only",
                "solc,anvil,forge,cast"], env, solidity, attempts=3, stamps=True)
    clone = run.work / "clone"
    subprocess.run(["git", "clone", "--quiet", ROOT, clone], check=True)
    # From the local copy, so that the time of a GitHub clone is not measured.
    subprocess.run(["git", "clone", "--quiet", "--no-checkout", ROOT / "vendor/rattle", clone / "vendor/rattle"],
                   check=True)
    subprocess.run(["git", "-C", clone / "vendor/rattle", "checkout", "--quiet", revision], check=True)
    prefix = run.work / "prefix"
    run.command(BARCHAN, "install", "setup-toolchain.sh --install", [clone / "scripts/setup-toolchain.sh", "--install",
                prefix], env, clone, attempts=3, stamps=True)
    return prefix, solidity / ".toolchain" / "bin"


def environment(run, prefix, env, args, digests):
    def first(*argv):
        out = subprocess.run(argv, env=env, capture_output=True, text=True)
        return next((line for line in (out.stdout + out.stderr).splitlines() if line.strip()), "")
    cpu = re.search(r"^model name\s*: (.*)$", Path("/proc/cpuinfo").read_text(), re.MULTILINE)
    solc = subprocess.run([env["BARCHAN_SOLC"], "--version"], capture_output=True, text=True).stdout.split("Version: ")
    return {
        "mode": "cold" if args.cold else "warm",
        "date": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "parameters": {"offset": args.offset, "name": args.name, "repetitions": args.repetitions},
        "barchan_revision": (prefix / "REVISION").read_text().strip(),
        "versions": {"forge": first("forge", "--version"), "anvil": first("anvil", "--version"),
                     "solc": solc[-1].strip(), "bazel": (prefix / "rattle/.bazelversion").read_text().strip(),
                     "rattle": (prefix / "vendor/rattle/rattle/build/barchan-revision").read_text().strip()},
        "machine": {"cpu": cpu[1] if cpu else "unknown", "kernel": platform.release(),
                    "cores_allowed": sorted(os.sched_getaffinity(0)), "cores_total": os.cpu_count(),
                    "load_average_at_start": os.getloadavg()},
        "cache": cache_state(args.cold),
        "frozen_task": digests,
    }


def cache_state(cold):
    if cold:
        return {
            "rattle_compiler": "copied from this machine's cache, NOT built. The bootstrap is documented as about "
                               "84 min on 28 cores and 4 to 6 h on 12. It was not measured here and is in no total.",
            "repository": "local clone; the GitHub download of the repository and of vendor/rattle is not measured",
            "downloads": "none cached: solc, Bazel, Foundry, Lean, Rust crates and Bazel's external repositories",
            "rust": "the installed rustup toolchain; no sccache",
            "bazel": "empty disk and repository cache, so Rattle's `core` is proved",
        }
    return {
        "installation": "an existing prefix; not measured",
        "bazel": "the shared disk and repository cache, which holds Rattle's `core`; a new project and server",
        "contract": "a random project name, and a random comment in both sources, so that no cache holds the proofs of "
                    "this run's contract or of the guard crate made from it",
        "forge": "a new project without a compiler cache",
    }


def seconds(steps, side, phases, name=None):
    return sum(s["seconds"] for s in steps if s["side"] == side and s["phase"] in phases and s["kind"] == "command"
               and (name is None or s["step"] == name))


def proof_seconds(steps, side, phases):
    return sum(s["timings"].get("source_proof", 0) + s["timings"].get("guard_proof", 0)
               for s in steps if s["side"] == side and s["phase"] in phases and "timings" in s)


def summarize(run, info):
    steps, repetitions = run.steps, info["parameters"]["repetitions"]
    result = {**info, "sides": {}}
    for side in (BARCHAN, SOLIDITY):
        of = lambda phases, kind: sum(1 for s in steps if s["side"] == side and s["phase"] in phases
                                      and s["kind"] == kind and s["manual"])
        spread = lambda values: {"median": round(statistics.median(values), 3), "min": round(min(values), 3),
                                 "max": round(max(values), 3), "each": [round(v, 3) for v in values]}
        failed = [seconds(steps, side, [f"edit-{i}"]) for i in range(1, repetitions + 1)]
        repaired = [seconds(steps, side, [f"repair-{i}"]) for i in range(1, repetitions + 1)]
        proofs = [proof_seconds(steps, side, [f"edit-{i}", f"repair-{i}"]) for i in range(1, repetitions + 1)]
        task = ["first-test", "edit-1", "repair-1", "deploy"]
        result["sides"][side] = {
            "install_s": round(seconds(steps, side, ["install"]), 3) if info["mode"] == "cold" else None,
            "first_passing_client_test_s": {
                "without_install": round(seconds(steps, side, ["first-test"]), 3),
                "with_install": round(seconds(steps, side, ["install", "first-test"]), 3)
                if info["mode"] == "cold" else None,
                "of_which_proof": round(proof_seconds(steps, side, ["first-test"]), 3)},
            "edit_to_failure_report_s": spread(failed),
            "repair_to_passing_client_test_s": spread(repaired),
            "whole_edit_s": spread([a + b for a, b in zip(failed, repaired)]),
            "of_which_proof_s": spread(proofs),
            "deploy_s": round(seconds(steps, side, ["deploy"]), 3),
            "manual_commands": of(task, "command"), "manual_edits": of(task, "edit"),
            "retries": sum(1 for s in steps if s["side"] == side and s.get("attempt", 1) > 1),
            "failure_report": next(s["report"] for s in steps if s["side"] == side and s["phase"] == "edit-1"
                                   and s["kind"] == "command"),
        }
    extra = [s for s in steps if s["phase"] == "extra"]
    result["barchan_test_s"] = extra[0]["seconds"]
    return result


def markdown(result):
    b, s = result["sides"][BARCHAN], result["sides"][SOLIDITY]
    rows = []

    def row(label, get):
        x, y = get(b), get(s)
        rows.append(f"| {label} | {x} | {y} |")

    def spread(key):
        return lambda side: "{median:.2f} ({min:.2f} to {max:.2f})".format(**side[key])

    first = "first_passing_client_test_s"
    if result["mode"] == "cold":
        row("Installation, without the Rattle bootstrap (s)", lambda x: f"{x['install_s']:.1f}")
        row("First passing client test, with installation (s)", lambda x: f"{x[first]['with_install']:.1f}")
    row("New project to first passing client test (s)", lambda x: f"{x[first]['without_install']:.2f}")
    row("— of which proof (s)", lambda x: f"{x[first]['of_which_proof']:.2f}")
    row("Edit to failure report (s)", spread("edit_to_failure_report_s"))
    row("Repair to passing client test (s)", spread("repair_to_passing_client_test_s"))
    row("Both together (s)", spread("whole_edit_s"))
    row("— of which proof (s)", spread("of_which_proof_s"))
    row("Deployment to Anvil (s)", lambda x: f"{x['deploy_s']:.2f}")
    row("Commands for the task", lambda x: x["manual_commands"])
    row("Edits for the task", lambda x: x["manual_edits"])
    row("Retries", lambda x: x["retries"])
    p, m = result["parameters"], result["machine"]
    cache = "\n".join(f"- {key.replace('_', ' ')}: {value}" for key, value in result["cache"].items())
    return f"""# First edit, {result['mode']}

Offset {p['offset']}, project `{p['name']}`, {p['repetitions']} repetitions, {result['date']}. Revision \
`{result['barchan_revision']}`. {m['cpu']}, {len(m['cores_allowed'])} of {m['cores_total']} cores, load average \
{m['load_average_at_start'][0]:.1f} at the start and {m['load_average_at_end'][0]:.1f} at the end. Ranges are median (min to max).

| | Barchan | Solidity and Foundry |
| --- | --- | --- |
{chr(10).join(rows)}

`barchan test`, which also compares every input with `ORACLE`, took another {result['barchan_test_s']:.2f} s and is in no \
total. Edits are scripted, so their own time is zero on both sides. Commands exclude installation and `cd`.

What was cached:

{cache}

The first failure, as each side reported it:

```text
{b['failure_report']}
```

```text
{s['failure_report']}
```
"""


def stop_bazel(work):
    """Stops the servers this run started. Their command lines name its own directory."""
    pattern = f"^bazel.*{re.escape(str(work))}/"
    for _ in range(50):
        found = subprocess.run(["pgrep", "-f", "--", pattern], capture_output=True, text=True).stdout.split()
        if not found:
            return
        for pid in found:
            try:
                os.kill(int(pid), signal.SIGTERM)
            except ProcessLookupError:
                pass
        time.sleep(0.2)


def measure(args, run, digests):
    home = run.work / "home"
    home.mkdir()
    (run.work / "tmp").mkdir()
    if args.cold:
        prefix, solidity_bin = cold_install(run, home)
        cache = None
    else:
        prefix = args.prefix.resolve()
        solidity_bin = prefix / ".toolchain" / "bin"
        cache = Path(os.environ.get("BARCHAN_CACHE_DIR") or
                     Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache") / "barchan" / "bazel-cache")
        check(cache.is_dir(), f"no Bazel cache in {cache}: build any project first, or use --cold")
    env = tool_env(prefix, home, cache)
    solidity_env = {**env, "PATH": f"{solidity_bin}:/usr/bin:/bin", "BARCHAN_SOLC": str(solidity_bin / "solc-0.8.30")}
    info = environment(run, prefix, env, args, digests)

    nonce = f"measurement {secrets.token_hex(8)}"
    barchan, solidity = Barchan(run, env, args.name), Solidity(run, solidity_env)
    for side in (barchan, solidity):
        side.create(nonce)
        side.passes("first-test")
    # Each repetition moves to an offset that this project has not had, so no result comes from a cache.
    added = 1
    for i in range(1, args.repetitions + 1):
        target = args.offset + i - 1
        for side in (barchan, solidity):
            side.change(f"edit-{i}", added, target)
            side.fails(f"edit-{i}", added, target)
            side.repair(f"repair-{i}", added, target)
            side.passes(f"repair-{i}")
        added = target
        if i == 1:
            shared = [(s.dir / "test" / "Assertions.sol").read_bytes() for s in (barchan, solidity)]
            check(shared[0] == shared[1], "the two sides ran different assertions")
            barchan.barchan("extra", "test", "test", "--format", "json", manual=False)
            node = Anvil(env)
            try:
                for side in (barchan, solidity):
                    check_deployment(side, node.rpc, side.deploy(node.rpc), added)
            finally:
                node.stop()
    info["machine"]["load_average_at_end"] = os.getloadavg()
    return summarize(run, info)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--prefix", type=Path, help="a prefix that setup-toolchain.sh --install made")
    mode.add_argument("--cold", action="store_true", help="install both sides from nothing first")
    parser.add_argument("--out", type=Path, required=True, help="a new directory for the raw records and the summary")
    parser.add_argument("--offset", type=int, default=2, help="K, what the changed contract adds (default 2)")
    parser.add_argument("--name", default="first_edit", help="the start of the Barchan project's name, which "
                        "ends in random digits (default first_edit)")
    parser.add_argument("--repetitions", type=int, default=5, help="edits to time (default 5)")
    args = parser.parse_args()
    if not (args.repetitions >= 1 and args.offset >= 2 and args.offset + args.repetitions - 1 <= 200):
        parser.error("offsets must lie between 2 and 200 for every repetition")
    if not re.fullmatch(r"[a-z][a-z0-9_]*", args.name):
        parser.error("--name must be a lowercase identifier")
    # The guard crate holds no comment of the source, so only another name keeps its proof out of the shared cache.
    args.name += f"_{secrets.token_hex(4)}"
    if args.prefix and not (args.prefix / "env.sh").is_file():
        parser.error(f"{args.prefix} is not an installed prefix")
    args.out.mkdir(parents=True)

    work = Path(tempfile.mkdtemp(prefix="barchan-first-edit-", dir=os.environ.get("TMPDIR", "/var/tmp"))).resolve()
    run = Run(work, args.out)
    try:
        result = measure(args, run, verify_digests())
        (args.out / "summary.json").write_text(json.dumps(result, indent=2, ensure_ascii=False) + "\n")
        (args.out / "summary.md").write_text(markdown(result))
        print(markdown(result))
        return 0
    except (Failed, subprocess.CalledProcessError) as error:
        print(f"first-edit-comparison: {error}", file=sys.stderr)
        return 1
    finally:
        run.log.close()
        stop_bazel(work)
        # Bazel leaves its output directories read-only.
        subprocess.run(["chmod", "-R", "u+w", work], stderr=subprocess.DEVNULL)
        shutil.rmtree(work, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())
