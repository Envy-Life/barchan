#!/usr/bin/env python3
"""Run the RFC 0029 drop-in suite: one Foundry suite and one ethers client over every mix of peers.

    python3 -I compat/run-dropin.py [--artifacts PROFILE=DIR]... [--out DIR] [--jobs N]

It builds the Barchan pool and token in both solc profiles from their saved MIR exports, which gives unchecked builds.
`--artifacts default=DIR` or `optimized=DIR` takes that profile's published directories DIR/pool and DIR/token
instead, which must record a Rattle proof. `barchan foundry-artifact` writes the JSON that the tools read, and this
script never edits it.

It builds tests/fixtures/{pool,token} with solc in both profiles, then runs compat/foundry and compat/client on all
eight ways to fill X, Y and P with a Solidity (S) or Barchan (B) contract. It compares the raw observations of
every run with those of the all-Solidity run and checks that no test source or test bytecode changed. Finally it
corrupts one artifact field at a time, in copies, and requires the matching check to fail. Two wrong pools must fail
too.

Writes DIR/summary.json (`barchan.compat-dropin/2`) and every run's raw observations below --out, a temporary
directory by default. Exits 0 only if every run and every control did what it should; a missing artifact, a run
that did not happen or a control that nothing noticed is a failure. Set BARCHAN_SOLC, BARCHAN_FORGE and
BARCHAN_ANVIL to use tools outside .toolchain/bin. compat/DROPIN.md describes the scope and the limits.
"""

import argparse
import hashlib
import itertools
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FOUNDRY = ROOT / "compat/foundry"
CLIENT = ROOT / "compat/client"
PROFILES = ("default", "optimized")
ROLES = ("X", "Y", "P")
KIND = {"X": "token", "Y": "token", "P": "pool"}
BINDINGS = tuple("".join(b) for b in itertools.product("SB", repeat=3))
SOLIDITY = {"pool": "ReferencePool", "token": "ReferenceToken"}
SOLIDITY_SOURCE = {k: ROOT / f"tests/fixtures/{k}/{name}.sol" for k, name in SOLIDITY.items()}
BARCHAN_SOURCE = {k: ROOT / f"rattle/examples/{k}/CONTRACT" for k in SOLIDITY}
CARELESS = ROOT / "compat/controls/cases/controls/CarelessPool.sol"
# One compat case that builds the pool and the token.
BUILD_CASE = "exchange/swap-906"
TIMEOUT = 120
BUILD_TIMEOUT = 1200

# Written out, so that deleting a test or a check fails the run instead of shortening it.
FORGE_TESTS = {
    "test_approvalOf99Reverts",
    "test_constructors",
    "test_deployedCodeMatchesArtifact",
    "test_failedPayoutInsideASuccessfulTransaction",
    "test_failedPayoutUndoesTheFirstPayout",
    "test_failedPayoutUndoesThePull_xForY",
    "test_failedPayoutUndoesThePull_yForX",
    "test_failureAfterASuccessfulPull",
    "test_liquidity",
    "test_minimum907Reverts_whenYIsAboveX",
    "test_minimum907Reverts_whenYIsBelowX",
    "test_oppositeDirection",
    "test_otherCallersAndReserves",
    "test_outerRevertUndoesASuccessfulSwap",
    "test_outerRevertUndoesASuccessfulTransfer",
    "test_recoveredInnerFrameLeavesNothing",
    "test_routerBubblesAndWrapsTheRevert",
    "test_routerLowLevelCall",
    "test_routerTypedCall",
    "test_storageSlots",
    "test_swapPays906_whenYIsAboveX",
    "test_swapPays906_whenYIsBelowX",
}
CLIENT_CHECKS = {
    "scenario", "runtime-code", "method-identifiers", "function-abi", "outcomes", "inner-calls", "raw-logs",
    "decoded-events", "decoded-error", "storage-layout", "source-map",
}


class Failure(Exception):
    pass


def tool(name, variable, file):
    path = Path(os.environ.get(variable) or ROOT / ".toolchain/bin" / file).absolute()
    if not os.access(path, os.X_OK):
        raise Failure(f"no {name} at {path}; run scripts/setup-toolchain.sh or set {variable}")
    return str(path)


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def tree_digest(*roots):
    """Digests the suite's sources, without what a build or an install adds."""
    digest = hashlib.sha256()
    for root in roots:
        for path in sorted(root.rglob("*")):
            relative = path.relative_to(root)
            if path.is_file() and not {"out", "cache", "node_modules"} & set(relative.parts):
                digest.update(f"{relative}\0{sha256(path.read_bytes())}\n".encode())
    return digest.hexdigest()


def clean_env(**extra):
    """An environment in which no inherited Foundry or COMPAT variable can change a run."""
    kept = {k: v for k, v in os.environ.items() if not k.startswith(("FOUNDRY_", "DAPP_", "COMPAT_", "NODE_"))}
    return kept | extra


class Processes:
    """Every child process, so that a stopped run leaves none behind."""

    def __init__(self):
        # Reentrant, because a signal can arrive while the main thread holds it.
        self.lock = threading.RLock()
        self.live = set()
        self.stopped = False

    def start(self, command, **options):
        with self.lock:
            if self.stopped:
                raise Failure("the run was stopped")
            child = subprocess.Popen(command, start_new_session=True, **options)
            self.live.add(child)
            return child

    def finish(self, child):
        """Kills what is left of the child's process group. The child is not reaped yet, so its ID is still its own."""
        with self.lock:
            if child in self.live:
                os.killpg(child.pid, signal.SIGKILL)
                self.live.remove(child)
        child.wait()

    def stop(self):
        with self.lock:
            self.stopped = True
            for child in self.live:
                os.killpg(child.pid, signal.SIGKILL)

    def complete(self, command, timeout=TIMEOUT, **options):
        """Runs a command to its end and returns its exit code, stdout and stderr."""
        with tempfile.TemporaryFile("w+") as out, tempfile.TemporaryFile("w+") as err:
            child = self.start(command, stdin=subprocess.DEVNULL, stdout=out, stderr=err, **options)
            try:
                # WNOWAIT leaves the child for `finish`, which also ends anything it started.
                deadline = time.monotonic() + timeout
                while not os.waitid(os.P_PID, child.pid, os.WEXITED | os.WNOWAIT | os.WNOHANG):
                    if time.monotonic() > deadline:
                        raise Failure(f"{command[0]} took more than {timeout} s")
                    time.sleep(0.01)
            finally:
                self.finish(child)
            out.seek(0)
            err.seek(0)
            return child.returncode, out.read(), err.read()


PROCESSES = Processes()


def run(command, **options):
    code, out, err = PROCESSES.complete(command, **options)
    if code:
        raise Failure(f"{' '.join(map(str, command))}: exit {code}\n{out[-2000:]}{err[-2000:]}")
    return out


class Harness:
    def __init__(self, out):
        self.out = out
        self.solc = tool("solc 0.8.30", "BARCHAN_SOLC", "solc-0.8.30")
        self.forge = tool("forge", "BARCHAN_FORGE", "forge")
        self.anvil = tool("anvil", "BARCHAN_ANVIL", "anvil")
        self.node, self.npm, self.cargo = (shutil.which(n) or self.missing(n) for n in ("node", "npm", "cargo"))
        for name, path, wanted in (("forge", self.forge, "1.5.1"), ("anvil", self.anvil, "1.5.1"), ("solc", self.solc, "0.8.30")):
            if wanted not in run([path, "--version"]):
                raise Failure(f"{name} is not the pinned {wanted}: {path}")
        major = int(run([self.node, "--version"]).lstrip("v").split(".")[0])
        if major < 22:
            raise Failure(f"node is version {major}, older than 22")
        self.suite = out / "suite"
        self.client = out / "client"

    @staticmethod
    def missing(name):
        raise Failure(f"{name} is not on PATH")

    def barchan(self, *arguments):
        return run([self.cargo, "run", "--locked", "--quiet", "--", *arguments], cwd=ROOT, timeout=BUILD_TIMEOUT)

    def build_barchan(self, proved):
        """The Foundry-shaped artifacts by profile and contract, and whether each build records a Rattle proof."""
        out = self.out / "barchan"
        taken = [f"--artifacts={profile}={root}" for profile, root in proved.items()]
        self.barchan("compat", "--out", out / "suite", "--gate", "selection", "--case", BUILD_CASE,
                     "--solc", self.solc, "--anvil", self.anvil, *taken)
        examples = json.loads((out / "suite/report.json").read_text())["examples"]
        paths, proofs = {}, {}
        for profile, kind in itertools.product(PROFILES, SOLIDITY):
            built = [proved[profile] / kind] if profile in proved else [*(out / "suite/artifacts" / profile).glob(f"*/{kind}")]
            if len(built) != 1:
                raise Failure(f"{len(built)} {profile} builds of {kind}, not one")
            status = json.loads((built[0] / "build.json").read_text())["proof"]["status"]
            wanted = "proved" if profile in proved else "unchecked"
            if not status == examples[profile][kind]["proof"] == wanted:
                raise Failure(f"{built[0]} is {status} and was reported {examples[profile][kind]['proof']}, not {wanted}")
            path = out / profile / f"{kind}.json"
            path.parent.mkdir(exist_ok=True)
            self.barchan("foundry-artifact", built[0], "--source", BARCHAN_SOURCE[kind], "--out", path, "--solc", self.solc)
            check_barchan(path, profile, kind)
            paths[profile, kind], proofs[profile, kind] = path, status
        return paths, proofs

    def install_client(self):
        """A fresh copy of the client, with exactly the packages of its lock file and none of their scripts."""
        shutil.copytree(CLIENT, self.client, ignore=shutil.ignore_patterns("node_modules"))
        run([self.npm, "ci", "--ignore-scripts", "--no-audit", "--no-fund", "--no-update-notifier", "--prefer-offline"],
            cwd=self.client, env=clean_env())

    def forge_build(self, project, profile):
        run([self.forge, "build", "--root", project, "--use", self.solc], env=clean_env(FOUNDRY_PROFILE=profile))

    def build_reference(self, profile):
        project = self.out / "reference" / profile
        (project / "src").mkdir(parents=True)
        shutil.copy(FOUNDRY / "foundry.toml", project)
        for source in (*SOLIDITY_SOURCE.values(), CARELESS):
            shutil.copy(source, project / "src")
        self.forge_build(project, profile)
        paths = {k: project / f"out/{name}.sol/{name}.json" for k, name in (SOLIDITY | {"careless": CARELESS.stem}).items()}
        for path in paths.values():
            settings = json.loads(path.read_text())["metadata"]["settings"]
            if settings["optimizer"]["enabled"] != (profile == "optimized") or settings["evmVersion"] != "cancun":
                raise Failure(f"{path} was not built with the {profile} profile: {settings}")
        return paths

    def build_suite(self):
        shutil.copytree(FOUNDRY, self.suite, ignore=shutil.ignore_patterns("out", "cache"))
        self.forge_build(self.suite, "default")

    def suite_bytecode(self, project):
        """The compiled tests and Router, which must be the same bytes after every run."""
        paths = ("DropIn.t.sol/DropInTest.json", "Router.sol/Router.json")
        return sha256(b"".join(json.loads((project / "out" / p).read_text())["bytecode"]["object"].encode() for p in paths))

    def run_forge(self, artifacts, directory):
        """Runs the suite from its own copy, so concurrent runs share no cache. Returns the failing tests."""
        project = directory / "suite"
        shutil.copytree(self.suite, project)
        bindings = {f"COMPAT_{role}": str(artifacts[role]) for role in ROLES}
        code, output, errors = PROCESSES.complete(
            [self.forge, "test", "--root", project, "--use", self.solc, "--json"],
            env=clean_env(FOUNDRY_PROFILE="default", **bindings),
        )
        (directory / "forge.json").write_text(output)
        try:
            suites = json.loads(output)
        except json.JSONDecodeError as error:
            raise Failure(f"forge printed no result: {output[-500:]}{errors[-1000:]}") from error
        results = {name.removesuffix("()"): r for s in suites.values() for name, r in s["test_results"].items()}
        if results.keys() != FORGE_TESTS:
            odd = sorted(results.keys() ^ FORGE_TESTS)
            raise Failure(f"forge ran {len(results)} tests, not the suite's {len(FORGE_TESTS)}; they differ in {', '.join(odd)}")
        if (code == 0) != all(r["status"] == "Success" for r in results.values()):
            raise Failure(f"forge's exit code {code} contradicts its results")
        digests = tree_digest(project), self.suite_bytecode(project)
        shutil.rmtree(project)
        failed = {n: r.get("reason") or r["status"] for n, r in sorted(results.items()) if r["status"] != "Success"}
        return failed, digests

    def run_client(self, artifacts, directory):
        """Runs the client on a fresh node. Returns its whole result."""
        result = directory / "client.json"
        log = directory / "anvil.log"
        command = [self.anvil, "--host", "127.0.0.1", "--port", "0", "--hardfork", "cancun", "--steps-tracing"]
        with log.open("w") as sink:
            node = PROCESSES.start(command, stdin=subprocess.DEVNULL, stdout=sink, stderr=subprocess.STDOUT)
        try:
            deadline = time.monotonic() + 30
            while not (port := re.search(r"Listening on 127\.0\.0\.1:(\d+)", log.read_text())):
                if node.poll() is not None or time.monotonic() > deadline:
                    raise Failure(f"anvil did not start: {log.read_text()[-500:]}")
                time.sleep(0.02)
            bindings = {f"COMPAT_{role}": str(path) for role, path in artifacts.items()}
            code, _, errors = PROCESSES.complete(
                [self.node, self.client / "client.mjs"],
                env=clean_env(COMPAT_RPC=f"http://127.0.0.1:{port[1]}", COMPAT_OUT=str(result), **bindings),
            )
        finally:
            PROCESSES.finish(node)
            log.unlink()
        if not result.is_file():
            raise Failure(f"the client wrote no result and exited with {code}: {errors[-1000:]}")
        report = json.loads(result.read_text())
        if report["checks"].keys() != CLIENT_CHECKS:
            raise Failure(f"the client ran the checks {', '.join(report['checks'])}, not {', '.join(sorted(CLIENT_CHECKS))}")
        if (code == 0) != all(c["ok"] for c in report["checks"].values()):
            raise Failure(f"the client's exit code {code} contradicts its checks")
        return report


def check_barchan(path, profile, kind):
    """The artifact must be Barchan's build of the committed CONTRACT with this profile."""
    artifact = json.loads(path.read_text())
    if artifact["compiler"]["name"] != "barchan":
        raise Failure(f"{path} was not written by barchan")
    settings, optimizer = artifact["settings"], artifact["settings"]["optimizer"]
    wanted = (True, 200) if profile == "optimized" else (False, None)
    if settings["profile"] != profile or (optimizer["enabled"], optimizer.get("runs")) != wanted:
        raise Failure(f"{path} has settings {settings}, not the {profile} profile")
    if artifact["sources"]["CONTRACT"]["content"] != BARCHAN_SOURCE[kind].read_text():
        raise Failure(f"{path} was not built from {BARCHAN_SOURCE[kind].relative_to(ROOT)}")


def first_difference(left, right, path="$"):
    """The first place where two JSON values differ, in document order."""
    if type(left) is type(right) and isinstance(left, dict):
        for key in [*left, *(k for k in right if k not in left)]:
            if key not in left or key not in right:
                return f"{path}.{key} is on one side only"
            if found := first_difference(left[key], right[key], f"{path}.{key}"):
                return found
        return None
    if type(left) is type(right) and isinstance(left, list):
        for i, (a, b) in enumerate(zip(left, right)):
            label = a["name"] if isinstance(a, dict) and "name" in a else i
            if found := first_difference(a, b, f"{path}[{label}]"):
                return found
        return None if len(left) == len(right) else f"{path} has {len(left)} and {len(right)} entries"
    return None if left == right else f"{path}: {json.dumps(left)} and {json.dumps(right)}"


# --- corruption controls -------------------------------------------------------------------------------------------


def entry(artifact, kind, name):
    return next(e for e in artifact["abi"] if e["type"] == kind and e["name"] == name)


def rename_event(artifact, _):
    entry(artifact, "event", "Swap")["name"] = "Swop"


def retype_event(artifact, _):
    field = next(i for i in entry(artifact, "event", "Swap")["inputs"] if i["name"] == "amountIn")
    field["type"] = field["internalType"] = "uint128"


def unindex_event(artifact, _):
    next(i for i in entry(artifact, "event", "Transfer")["inputs"] if i["name"] == "to")["indexed"] = False


def rename_error(artifact, _):
    entry(artifact, "error", "SwapFailed")["name"] = "SwapRefused"


def change_selector(artifact, _):
    selectors = artifact["methodIdentifiers"]
    name = "swapXForY(uint256,uint256)"
    selectors[name] = f"{int(selectors[name], 16) ^ 1:08x}"


def retype_output(artifact, _):
    entry(artifact, "function", "swapXForY")["outputs"][0]["type"] = "uint128"


def retype_constructor(artifact, _):
    next(e for e in artifact["abi"] if e["type"] == "constructor")["inputs"][0]["type"] = "uint160"


def flip_byte(artifact, field):
    """Flips one bit in the dispatcher's `PUSH4 removeLiquidity`. Burning then reverts and the rest still runs."""
    push = "63" + artifact["methodIdentifiers"]["removeLiquidity(uint256,uint256,uint256)"]
    code = artifact[field]["object"]
    if code.count(push) != 1:
        raise Failure(f"{push} occurs {code.count(push)} times in {field}")
    artifact[field]["object"] = code.replace(push, f"{int(push, 16) ^ 1:x}")


def drop_fee(artifact, _):
    """Turns the pool's factor 997 into 1000, in both bytecodes: an artifact of a pool that pays 909. A push that is not
    multiplied right away is a factor too, unless the runtime has a jump destination at 997 that it could name."""
    runtime = bytes.fromhex(artifact["deployedBytecode"]["object"].removeprefix("0x"))
    is_destination = runtime[997:998] == b"\x5b"
    push, changed = ("6103e502", "6103e802") if is_destination else ("6103e5", "6103e8")
    for field in ("bytecode", "deployedBytecode"):
        code = artifact[field]["object"]
        if push not in code:
            raise Failure(f"no PUSH2 997 in {field}")
        artifact[field]["object"] = code.replace(push, changed)


def move_source(artifact, instruction):
    """Points the failing instruction's entry, and no other, at the start of the file."""
    if instruction is None:
        raise Failure("no failing instruction is known, because the uncorrupted run did not locate one")
    entries, last = [], ["0", "0", "0", "-", "0"]
    for packed in artifact["deployedBytecode"]["sourceMap"].split(";"):
        fields = packed.split(":")
        last = [fields[i] if i < len(fields) and fields[i] else last[i] for i in range(5)]
        entries.append(list(last))
    entries[instruction][0] = "0"
    artifact["deployedBytecode"]["sourceMap"] = ";".join(":".join(e) for e in entries)


def move_slot(artifact, label_or_type):
    field = next(s for s in artifact["storageLayout"]["storage"] if label_or_type in (s["label"], s["type"]))
    field["slot"] = str(int(field["slot"]) + 1)


BURN_TEST = "test_failedPayoutUndoesTheFirstPayout"
CODE_TEST = "test_deployedCodeMatchesArtifact"
# name: (role, corruption, client checks that must fail, forge tests that must fail or None if forge reads no such field)
CONTROLS = {
    "event-name": ("P", rename_event, {"decoded-events"}, None),
    "event-type": ("P", retype_event, {"decoded-events"}, None),
    "event-indexed": ("X", unindex_event, {"decoded-events"}, None),
    "error-abi": ("ROUTER", rename_error, {"decoded-error"}, None),
    "function-output": ("P", retype_output, {"function-abi"}, None),
    "constructor-input": ("X", retype_constructor, {"function-abi"}, None),
    "method-identifier": ("P", change_selector, {"method-identifiers"}, None),
    "creation-byte": ("P", lambda a, _: flip_byte(a, "bytecode"),
                      {"runtime-code", "outcomes", "inner-calls", "raw-logs", "decoded-events", "storage-layout"},
                      {CODE_TEST, BURN_TEST, "test_liquidity"}),
    "runtime-byte": ("P", lambda a, _: flip_byte(a, "deployedBytecode"), {"runtime-code"}, {CODE_TEST}),
    "source-map": ("P", move_source, {"source-map"}, None),
    "field-slot": ("P", lambda a, _: move_slot(a, "reserveX"), {"storage-layout"}, None),
    "mapping-slot": ("Y", lambda a, _: move_slot(a, "t_mapping(t_address,t_uint256)"), {"storage-layout"}, None),
}
# Not corrupted fields but wrong pools. Many assertions notice each; these must.
WRONG_POOLS = {
    "fee-free": ("P", drop_fee, {"outcomes", "raw-logs"}, {"test_swapPays906_whenYIsAboveX", "test_swapPays906_whenYIsBelowX"}),
    # CarelessPool.sol ignores a failed token call, so what came before it survives.
    "careless": ("P", None, {"outcomes", "inner-calls"},
                 {t for t in FORGE_TESTS if t.startswith("test_failedPayout")} | {"test_failureAfterASuccessfulPull"}),
}


def run_control(harness, name, spec, artifacts, careless, instruction, directory, baseline):
    role, corrupt, client_checks, forge_tests = spec
    directory.mkdir(parents=True)
    if corrupt:
        broken = json.loads(artifacts[role].read_text())
        corrupt(broken, instruction)
        path = directory / f"{role}.json"
        path.write_text(json.dumps(broken))
    else:
        path = careless
    bound = artifacts | {role: path}
    report = harness.run_client(bound, directory)
    failed = {n: c["error"] for n, c in report["checks"].items() if not c["ok"]}
    exact = name in CONTROLS
    # A check that never saw a finished scenario has noticed nothing in particular.
    ok = "scenario" not in failed and (failed.keys() == client_checks if exact else failed.keys() >= client_checks)
    result = {"client_failed": failed, "first_difference": first_difference(baseline, report["observations"])}
    if forge_tests is not None:
        result["forge_failed"], _ = harness.run_forge(bound, directory)
        ok &= result["forge_failed"].keys() == forge_tests if exact else result["forge_failed"].keys() >= forge_tests
    return {"ok": ok, "expected": {"client": sorted(client_checks), "forge": sorted(forge_tests or [])}} | result


# --- the run -------------------------------------------------------------------------------------------------------


def attempt(task, *args):
    """A tool failure is a failed result, never a missing one."""
    try:
        return task(*args)
    except (Failure, OSError, LookupError, TypeError, ValueError, StopIteration) as error:
        return {"ok": False, "error": f"{type(error).__name__}: {error}"}


def run_binding(harness, profile, binding, artifacts, digests):
    directory = harness.out / "runs" / profile / binding
    directory.mkdir(parents=True)
    failed, seen = harness.run_forge(artifacts, directory)
    report = harness.run_client(artifacts, directory)
    checks = {n: c.get("error", "ok") for n, c in report["checks"].items()}
    ok = not failed and seen == digests and all(c["ok"] for c in report["checks"].values())
    return {
        "ok": ok,
        "forge": {"passed": len(FORGE_TESTS) - len(failed), "failed": failed},
        "suite_unchanged": seen == digests,
        "client": checks,
        "observations_sha256": sha256(json.dumps(report["observations"]).encode()),
        "failure_907": report["local"]["failure"],
        "failure_second_seed": report["local"]["seeded"],
        "storage_labels": {r: f["label"] for r, f in report["local"]["fields"].items()},
        "code_hashes": report["local"]["codeHashes"],
        "observations": report["observations"],
    }


def published_root(text):
    profile, _, root = text.partition("=")
    if profile not in PROFILES or not root:
        raise argparse.ArgumentTypeError(f"expected default=DIR or optimized=DIR, not {text!r}")
    return profile, Path(root).resolve()


def stop(number, _):
    PROCESSES.stop()
    sys.exit(128 + number)


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--artifacts", type=published_root, action="append", default=[], metavar="PROFILE=DIR",
                        help="take DIR/pool and DIR/token, which must record a proof, for this solc profile")
    parser.add_argument("--out", type=Path, metavar="DIR", help="a new or empty directory for results")
    parser.add_argument("--jobs", type=int, default=min(12, os.cpu_count() or 1))
    options = parser.parse_args()
    if not 1 <= options.jobs <= 64:
        parser.error("--jobs must be between 1 and 64")
    proved = dict(options.artifacts)
    if len(proved) != len(options.artifacts):
        parser.error("--artifacts names a profile twice")
    started = time.monotonic()

    for root, kind in itertools.product(proved.values(), SOLIDITY):
        if not (root / kind / "build.json").is_file():
            raise Failure(f"no published build in {root / kind}")
    out = (options.out or Path(tempfile.mkdtemp(prefix="barchan-dropin-"))).resolve()
    out.mkdir(parents=True, exist_ok=True)
    if any(out.iterdir()):
        raise Failure(f"{out} is not empty")
    harness = Harness(out)
    sources_before = tree_digest(FOUNDRY, CLIENT)
    harness.install_client()
    harness.build_suite()
    barchan, proofs = harness.build_barchan(proved)
    for (profile, kind), status in proofs.items():
        print(f"barchan {profile:9} {kind:5} {'records a Rattle proof' if status == 'proved' else 'unchecked, from a saved MIR export'}")
    artifacts = {("B", *key): path for key, path in barchan.items()}
    for profile in PROFILES:
        artifacts |= {("S", profile, kind): path for kind, path in harness.build_reference(profile).items()}
    input_digests = {path: sha256(path.read_bytes()) for path in artifacts.values()}
    client_digest = tree_digest(harness.client)
    digests = tree_digest(harness.suite), harness.suite_bytecode(harness.suite)
    router = harness.suite / "out/Router.sol/Router.json"

    def bind(profile, binding):
        return {r: artifacts[b, profile, KIND[r]] for r, b in zip(ROLES, binding)} | {"ROUTER": router}

    with ThreadPoolExecutor(options.jobs) as pool:
        runs = {
            key: pool.submit(attempt, run_binding, harness, *key, bind(*key), digests)
            for key in itertools.product(PROFILES, BINDINGS)
        }
        runs = {key: future.result() for key, future in runs.items()}

        baseline = runs["default", "SSS"].get("observations")
        for (profile, binding), result in runs.items():
            seen = result.pop("observations", None)
            result["first_difference"] = first_difference(baseline, seen) if baseline and seen else "nothing to compare"
            result["ok"] = result["ok"] and result["first_difference"] is None
            print(f"{'ok  ' if result['ok'] else 'FAIL'} {profile:9} X={binding[0]} Y={binding[1]} P={binding[2]}  {describe(result)}")

        controls = {}
        for profile, language in itertools.product(PROFILES, "SB"):
            whole = runs[profile, language * 3]
            instruction = (whole.get("failure_907") or {}).get("instruction")
            for name, spec in (CONTROLS | WRONG_POOLS).items():
                directory = out / "controls" / profile / language / name
                controls[profile, language, name] = pool.submit(
                    attempt, run_control, harness, name, spec, bind(profile, language * 3),
                    artifacts["S", profile, "careless"], instruction, directory, baseline
                )
        controls = {key: future.result() for key, future in controls.items()}

    for (profile, language, name), result in controls.items():
        noticed = ", ".join([*result.get("client_failed", {}), *result.get("forge_failed", {})]) or result.get("error", "nothing")
        print(f"{'ok  ' if result['ok'] else 'FAIL'} control {profile:9} {language} {name:17} noticed by {noticed}")

    problems = []
    if tree_digest(FOUNDRY, CLIENT) != sources_before or tree_digest(harness.client) != client_digest:
        problems.append("a suite source changed during the run")
    if any(sha256(path.read_bytes()) != digest for path, digest in input_digests.items()):
        problems.append("an artifact changed during the run")
    wanted_runs, wanted_controls = len(PROFILES) * len(BINDINGS), len(PROFILES) * 2 * len(CONTROLS | WRONG_POOLS)
    if (len(runs), len(controls)) != (wanted_runs, wanted_controls):
        problems.append(f"{len(runs)} of {wanted_runs} runs and {len(controls)} of {wanted_controls} controls happened")
    passed = sum(r["ok"] for r in runs.values()), sum(c["ok"] for c in controls.values())
    ok = not problems and passed == (wanted_runs, wanted_controls)
    summary = {
        "schema": "barchan.compat-dropin/2",
        "ok": ok,
        "problems": problems,
        "totals": {"runs": wanted_runs, "runs_ok": passed[0], "controls": wanted_controls, "controls_ok": passed[1]},
        "suite": {"sources_sha256": sources_before, "forge_bytecode_sha256": digests[1]},
        "artifacts": {"/".join(key): {"path": str(p), "sha256": input_digests[p]} for key, p in artifacts.items()},
        "barchan_proofs": {"/".join(key): status for key, status in proofs.items()},
        "runs": {"/".join(key): result for key, result in runs.items()},
        "controls": {"/".join(key): result for key, result in controls.items()},
    }
    (out / "summary.json").write_text(json.dumps(summary, indent=1) + "\n")
    for problem in problems:
        print(f"FAIL {problem}")
    print(f"{passed[0]}/{wanted_runs} runs and {passed[1]}/{wanted_controls} controls ok in {time.monotonic() - started:.0f} s; {out}/summary.json")
    return 0 if ok else 1


def describe(result):
    if "error" in result:
        return result["error"]
    failed = [*result["forge"]["failed"], *(n for n, e in result["client"].items() if e != "ok")]
    if failed:
        return "failed: " + ", ".join(failed)
    if not result["suite_unchanged"]:
        return "the suite's own sources or bytecode changed"
    if result["first_difference"]:
        return f"differs at {result['first_difference']}"
    where = result["failure_907"]
    return f"forge {result['forge']['passed']} passed, client {len(result['client'])} checks, 907 fails at {where['file']}:{where['line']}"


if __name__ == "__main__":
    for signal_number in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
        signal.signal(signal_number, stop)
    try:
        sys.exit(main())
    except Failure as error:
        sys.exit(f"run-dropin: {error}")
