#!/usr/bin/env python3
"""Run the drop-in suites of RFC 0029 and RFC 0036: the same Foundry tests and ethers clients over every mix of peers.

    python3 -I compat/run-dropin.py [--artifacts PROFILE=DIR]... [--out DIR] [--jobs N]

There are five groups of runs, each in both solc profiles and with Solidity (S) and Barchan (B) contracts:

  exchange      two tokens and the pool, in all eight mixes
  route         the same three with an ERC-4626 vault and the router that swaps and deposits
  cash, points  one suite over two configured library tokens, cash_token and points_token
  collectible   an ERC-721 token with Solidity recipients
  assets        an ERC-1155 contract with Solidity recipients

The pool and the token of `exchange` and `route` come from their saved MIR exports, which gives unchecked builds.
`--artifacts default=DIR` or `optimized=DIR` takes that profile's published directories DIR/pool and DIR/token
instead, which must record a Rattle proof. The others are programs, which `barchan build` compiles from their source
with nothing but solc. `barchan foundry-artifact` writes the JSON that the tools read, and this script never edits it.

It compares the raw observations of every run with those of the group's all-Solidity run and checks that no test source
or test bytecode changed. Finally it corrupts one artifact field at a time, in copies, and requires the matching check
to fail. Wrong contracts, most of them made by one edit of a source, must fail too.

Writes DIR/summary.json (`barchan.compat-dropin/3`) and every run's raw observations below --out, a temporary
directory by default. Exits 0 only if every run and every control did what it should; a missing artifact, a run
that did not happen or a control that nothing noticed is a failure. Set BARCHAN_SOLC, BARCHAN_FORGE and
BARCHAN_ANVIL to use tools outside .toolchain/bin. compat/DROPIN.md describes the scope and the limits.
"""

import argparse
import contextlib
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
from dataclasses import dataclass, field
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FOUNDRY = ROOT / "compat/foundry"
CLIENT = ROOT / "compat/client"
PROFILES = ("default", "optimized")
# The crates whose builds need a MIR export, and so may record a proof.
CRATES = ("pool", "token")
# Programs without Rattle items. Each directory holds one contract.barchan, which imports from lib/.
PROGRAMS = {"vault": "share_vault", "router": "vault_router", "cash": "cash_token", "points": "points_token",
            "collectible": "collectible", "assets": "multi_asset"}
APPLICATIONS = ROOT / "compat/cases/applications"
# Each kind of contract in Solidity: the file and the name of the contract in it.
SOLIDITY = {
    "pool": (ROOT / "tests/fixtures/pool/ReferencePool.sol", "ReferencePool"),
    "token": (ROOT / "tests/fixtures/token/ReferenceToken.sol", "ReferenceToken"),
    "vault": (APPLICATIONS / "vault.sol", "Vault"),
    "router": (APPLICATIONS / "router.sol", "Router"),
    "cash": (APPLICATIONS / "lib-tokens.sol", "CashToken"),
    "points": (APPLICATIONS / "lib-tokens.sol", "PointsToken"),
    "collectible": (APPLICATIONS / "collectible.sol", "Collectible"),
    "assets": (APPLICATIONS / "multi-asset.sol", "MultiAsset"),
}
BARCHAN_SOURCE = {k: ROOT / f"rattle/examples/{k}/CONTRACT" for k in CRATES}
CARELESS = ROOT / "compat/controls/cases/controls/CarelessPool.sol"
# One compat case that builds the pool and the token.
BUILD_CASE = "exchange/swap-906"
TIMEOUT = 120
BUILD_TIMEOUT = 1200

# Written out, so that deleting a test or a check fails the run instead of shortening it.
EXCHANGE_TESTS = frozenset({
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
})
ROUTE_TESTS = frozenset({
    "test_capOf905UndoesTheRoute",
    "test_eachFalseAnswerUndoesTheTrip",
    "test_eachRefusedCallUndoesTheTrip",
    "test_failedPayoutUndoesTheRoute",
    "test_minimum907UndoesTheRoute",
    "test_redeemWithYieldAndSwapBack",
    "test_refusedPullUndoesTheRoute",
    "test_roundTripInOneTransaction",
    "test_swapAndDepositInOneCall",
    "test_vaultRefusesAFalseAnswer",
})
TOKEN_TESTS = frozenset({
    "test_allowanceIsSpentExactly",
    "test_creationMintsTheConfiguredSupply",
    "test_largestAllowance",
    "test_nameSymbolAndDecimals",
    "test_storageSlots",
    "test_supplyChangesOnlyByItsRule",
    "test_transferMovesExactlyItsAmount",
    "test_transferRefusals",
    "test_transferToTheTokenItself",
})
COLLECTIBLE_TESTS = frozenset({
    "test_interfaces",
    "test_mint",
    "test_operatorIsGrantedUsedAndRevoked",
    "test_ordinaryAccountIsNotAsked",
    "test_receiverIsToldTheTransfer",
    "test_rejectionKeepsOwnerAndApproval",
    "test_storageSlots",
    "test_transferClearsTheApproval",
    "test_transferRefusals",
    "test_unknownTokensAreRefused",
})
ASSETS_TESTS = frozenset({
    "test_balanceOfBatch",
    "test_batchFailsAtItsMiddleItem",
    "test_batchRefusesTheSingleAnswer",
    "test_batchWithARepeatedId",
    "test_emptyBatch",
    "test_interfaces",
    "test_mint",
    "test_operatorIsGrantedUsedAndRevoked",
    "test_ordinaryAccountIsNotAsked",
    "test_receiverIsToldABatch",
    "test_receiverIsToldASingleTransfer",
    "test_rejectionKeepsTheBalances",
    "test_storageSlots",
    "test_transferRefusals",
})
SHARED_CHECKS = frozenset({
    "scenario", "runtime-code", "method-identifiers", "function-abi", "outcomes", "inner-calls", "raw-logs",
    "decoded-events", "storage-layout",
})


@dataclass(frozen=True)
class Group:
    """Runs that share a suite and differ only in which artifact fills each role."""

    name: str
    contract: str  # the test contract
    tests: frozenset
    kinds: dict  # role: kind of contract
    bindings: tuple  # one letter for each role
    settings: dict = field(default_factory=dict)  # what the suite is told about the contracts, beside their paths
    client: str = None
    checks: frozenset = frozenset()
    peers: dict = field(default_factory=dict)  # role: Solidity contract of the suite, the same in every run


EXCHANGE = Group(
    "exchange", "DropInTest", EXCHANGE_TESTS, {"X": "token", "Y": "token", "P": "pool"},
    tuple("".join(b) for b in itertools.product("SB", repeat=3)),
    client="client.mjs", checks=SHARED_CHECKS | {"decoded-error", "source-map"},
    peers={"ROUTER": "Router.sol/Router.json"},
)
# The tokens and the pool change language together here. EXCHANGE has their mixes.
ROUTE = Group(
    "route", "RouteTest", ROUTE_TESTS, {"X": "token", "Y": "token", "P": "pool", "V": "vault", "R": "router"},
    tuple(assets * 3 + vault + router for assets, vault, router in itertools.product("SB", repeat=3)),
    client="route.mjs", checks=SHARED_CHECKS,
)


def token_group(kind, name, symbol, decimals, holder, supply, *, managed=False, unlimited=False, refuses_itself=False):
    rules = {"MANAGED": managed, "UNLIMITED": unlimited, "REFUSES_ITSELF": refuses_itself}
    settings = {"NAME": name, "SYMBOL": symbol, "DECIMALS": str(decimals), "HOLDER": holder, "SUPPLY": str(supply)}
    return Group(kind, "TokenTest", TOKEN_TESTS, {"T": kind}, ("S", "B"), settings | {k: str(v).lower() for k, v in rules.items()})


# The accounts A and B of the suite.
A, B = "0x" + "1" * 40, "0x22222222" + "1" * 32
CASH = token_group("cash", "Cash Token", "CASH", 6, A, 2_500_000 * 10**6, managed=True)
POINTS = token_group("points", "Loyalty Points", "PTS", 18, B, 40_000 * 10**18, unlimited=True, refuses_itself=True)
COLLECTIBLE = Group(
    "collectible", "CollectibleTest", COLLECTIBLE_TESTS, {"T": "collectible"}, ("S", "B"),
    client="collectible.mjs", checks=SHARED_CHECKS, peers={"RECEIVER": "Receivers.sol/CollectibleReceiver.json"},
)
ASSETS = Group(
    "assets", "AssetsTest", ASSETS_TESTS, {"T": "assets"}, ("S", "B"),
    client="assets.mjs", checks=SHARED_CHECKS | {"decoded-error"}, peers={"RECEIVER": "Receivers.sol/AssetReceiver.json"},
)
GROUPS = (EXCHANGE, ROUTE, CASH, POINTS, COLLECTIBLE, ASSETS)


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

    @staticmethod
    def kill(child):
        # The whole group may be gone already.
        with contextlib.suppress(ProcessLookupError):
            os.killpg(child.pid, signal.SIGKILL)

    def finish(self, child):
        """Kills what is left of the child's process group. The child is not reaped yet, so its ID is still its own."""
        with self.lock:
            if child in self.live:
                self.kill(child)
                self.live.remove(child)
        child.wait()

    def stop(self):
        with self.lock:
            self.stopped = True
            for child in self.live:
                self.kill(child)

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

    def build_crates(self, proved):
        """The pool's and the token's artifacts by profile, and whether each build records a Rattle proof."""
        out = self.out / "barchan"
        taken = [f"--artifacts={profile}={root}" for profile, root in proved.items()]
        self.barchan("compat", "--out", out / "suite", "--gate", "selection", "--case", BUILD_CASE,
                     "--solc", self.solc, "--anvil", self.anvil, *taken)
        examples = json.loads((out / "suite/report.json").read_text())["examples"]
        paths, proofs = {}, {}
        for profile, kind in itertools.product(PROFILES, CRATES):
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
            check_barchan(path, profile)
            if json.loads(path.read_text())["sources"]["CONTRACT"]["content"] != BARCHAN_SOURCE[kind].read_text():
                raise Failure(f"{path} was not built from {BARCHAN_SOURCE[kind].relative_to(ROOT)}")
            paths[profile, kind], proofs[profile, kind] = path, status
        return paths, proofs

    def build_program(self, profile, kind, name, tree=ROOT):
        """One program's artifact, from the sources below `tree`. A program has no proof in its build."""
        out = self.out / "barchan" / profile / "programs" / name
        self.barchan("build", tree / "rattle/examples" / PROGRAMS[kind], "--out", out, "--profile", profile, "--solc", self.solc)
        status = json.loads((out / PROGRAMS[kind] / "build.json").read_text())["proof"]["status"]
        path = out.with_suffix(".json")
        self.barchan("foundry-artifact", out / PROGRAMS[kind], "--out", path, "--solc", self.solc)
        check_barchan(path, profile)
        return path, status

    def build_wrong_program(self, profile, name, wrong):
        """The program of a wrong contract, from a copy of the library and the example with one edit."""
        tree = self.out / "wrong" / profile / name
        example = Path("rattle/examples") / PROGRAMS[wrong.kind]
        for part in (Path("lib"), example):
            shutil.copytree(ROOT / part, tree / part)
        source = tree / wrong.barchan[0]
        source.write_text(edited(source, *wrong.barchan[1:]))
        return self.build_program(profile, wrong.kind, f"wrong-{name}", tree)[0]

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
        # A copy of every file, so a wrong contract gets a file of its own and keeps its name.
        paths = {}
        for kind, (source, contract) in (SOLIDITY | {"careless": (CARELESS, CARELESS.stem)}).items():
            shutil.copy(source, project / "src")
            paths[kind] = project / f"out/{source.name}/{contract}.json"
        for name, wrong in WRONG_CONTRACTS.items():
            source, contract = SOLIDITY[wrong.kind]
            (project / f"src/wrong-{name}.sol").write_text(edited(source, *wrong.solidity))
            paths[name] = project / f"out/wrong-{name}.sol/{contract}.json"
        self.forge_build(project, profile)
        for path in paths.values():
            settings = json.loads(path.read_text())["metadata"]["settings"]
            if settings["optimizer"]["enabled"] != (profile == "optimized") or settings["evmVersion"] != "cancun":
                raise Failure(f"{path} was not built with the {profile} profile: {settings}")
        return paths

    def build_suite(self):
        shutil.copytree(FOUNDRY, self.suite, ignore=shutil.ignore_patterns("out", "cache"))
        self.forge_build(self.suite, "default")

    def suite_bytecode(self, project):
        """The compiled tests and their Solidity callers, which must be the same bytes after every run."""
        paths = ("DropIn.t.sol/DropInTest.json", "Router.sol/Router.json", "Route.t.sol/RouteTest.json",
                 "RoundTrip.sol/RoundTrip.json", "Token.t.sol/TokenTest.json", "Collectible.t.sol/CollectibleTest.json",
                 "Assets.t.sol/AssetsTest.json", "Receivers.sol/CollectibleReceiver.json", "Receivers.sol/AssetReceiver.json")
        return sha256(b"".join(json.loads((project / "out" / p).read_text())["bytecode"]["object"].encode() for p in paths))

    def run_forge(self, group, artifacts, directory):
        """Runs the group's tests from its own copy, so concurrent runs share no cache. Returns the failing tests."""
        project = directory / "suite"
        shutil.copytree(self.suite, project)
        bindings = {f"COMPAT_{name}": str(value) for name, value in (artifacts | group.settings).items()}
        code, output, errors = PROCESSES.complete(
            [self.forge, "test", "--root", project, "--use", self.solc, "--json", "--match-contract", f"^{group.contract}$"],
            env=clean_env(FOUNDRY_PROFILE="default", **bindings),
        )
        (directory / "forge.json").write_text(output)
        try:
            suites = json.loads(output)
        except json.JSONDecodeError as error:
            raise Failure(f"forge printed no result: {output[-500:]}{errors[-1000:]}") from error
        results = {name.removesuffix("()"): r for s in suites.values() for name, r in s["test_results"].items()}
        if results.keys() != group.tests:
            odd = sorted(results.keys() ^ group.tests)
            raise Failure(f"forge ran {len(results)} tests, not the suite's {len(group.tests)}; they differ in {', '.join(odd)}")
        if (code == 0) != all(r["status"] == "Success" for r in results.values()):
            raise Failure(f"forge's exit code {code} contradicts its results")
        digests = tree_digest(project), self.suite_bytecode(project)
        shutil.rmtree(project)
        failed = {n: r.get("reason") or r["status"] for n, r in sorted(results.items()) if r["status"] != "Success"}
        return failed, digests

    def run_client(self, group, artifacts, directory):
        """Runs the group's client on a fresh node. Returns its whole result."""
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
                [self.node, self.client / group.client],
                env=clean_env(COMPAT_RPC=f"http://127.0.0.1:{port[1]}", COMPAT_OUT=str(result), **bindings),
            )
        finally:
            PROCESSES.finish(node)
            log.unlink()
        if not result.is_file():
            raise Failure(f"the client wrote no result and exited with {code}: {errors[-1000:]}")
        report = json.loads(result.read_text())
        if report["checks"].keys() != group.checks:
            raise Failure(f"the client ran the checks {', '.join(report['checks'])}, not {', '.join(sorted(group.checks))}")
        if (code == 0) != all(c["ok"] for c in report["checks"].values()):
            raise Failure(f"the client's exit code {code} contradicts its checks")
        return report


def check_barchan(path, profile):
    """The artifact must be a Barchan build with this profile."""
    artifact = json.loads(path.read_text())
    if artifact["compiler"]["name"] != "barchan":
        raise Failure(f"{path} was not written by barchan")
    settings, optimizer = artifact["settings"], artifact["settings"]["optimizer"]
    wanted = (True, 200) if profile == "optimized" else (False, None)
    if settings["profile"] != profile or (optimizer["enabled"], optimizer.get("runs")) != wanted:
        raise Failure(f"{path} has settings {settings}, not the {profile} profile")


def edited(source, old, new):
    text = source.read_text()
    if text.count(old) != 1:
        raise Failure(f"{source} has {text.count(old)} places to edit, not one: {old}")
    return text.replace(old, new)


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


def retype_event(artifact, event, name, wrong):
    field = next(i for i in entry(artifact, "event", event)["inputs"] if i["name"] == name)
    field["type"] = field["internalType"] = wrong


def unindex_event(artifact, _):
    next(i for i in entry(artifact, "event", "Transfer")["inputs"] if i["name"] == "to")["indexed"] = False


def rename_error(artifact, name):
    entry(artifact, "error", name)["name"] = "Refused"


def change_selector(artifact, name):
    selectors = artifact["methodIdentifiers"]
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


@dataclass(frozen=True)
class Control:
    """A corrupted field or a wrong contract in one role, and what must notice it."""

    role: str
    corrupt: object  # edits the artifact, or None if the role takes the wrong contract of the control's name
    client: frozenset  # client checks that must fail
    forge: frozenset = None  # tests that must fail, or None if forge reads no such field
    exact: bool = True  # nothing else may fail


CONTROLS = {
    "event-name": Control("P", rename_event, {"decoded-events"}),
    "event-type": Control("P", lambda a, _: retype_event(a, "Swap", "amountIn", "uint128"), {"decoded-events"}),
    "event-indexed": Control("X", unindex_event, {"decoded-events"}),
    "error-abi": Control("ROUTER", lambda a, _: rename_error(a, "SwapFailed"), {"decoded-error"}),
    "function-output": Control("P", retype_output, {"function-abi"}),
    "constructor-input": Control("X", retype_constructor, {"function-abi"}),
    "method-identifier": Control("P", lambda a, _: change_selector(a, "swapXForY(uint256,uint256)"), {"method-identifiers"}),
    "creation-byte": Control("P", lambda a, _: flip_byte(a, "bytecode"),
                             {"runtime-code", "outcomes", "inner-calls", "raw-logs", "decoded-events", "storage-layout"},
                             {CODE_TEST, BURN_TEST, "test_liquidity"}),
    "runtime-byte": Control("P", lambda a, _: flip_byte(a, "deployedBytecode"), {"runtime-code"}, {CODE_TEST}),
    "source-map": Control("P", move_source, {"source-map"}),
    "field-slot": Control("P", lambda a, _: move_slot(a, "reserveX"), {"storage-layout"}),
    "mapping-slot": Control("Y", lambda a, _: move_slot(a, "t_mapping(t_address,t_uint256)"), {"storage-layout"}),
}
# Not corrupted fields but wrong pools. Many assertions notice each; these must.
WRONG_POOLS = {
    "fee-free": Control("P", drop_fee, {"outcomes", "raw-logs"},
                        {"test_swapPays906_whenYIsAboveX", "test_swapPays906_whenYIsBelowX"}, exact=False),
    # CarelessPool.sol ignores a failed token call, so what came before it survives.
    "careless": Control("P", None, {"outcomes", "inner-calls"},
                        {t for t in EXCHANGE_TESTS if t.startswith("test_failedPayout")} | {"test_failureAfterASuccessfulPull"}, exact=False),
}
# The fields that `foundry-artifact` writes in another way for a program than for a crate.
ROUTE_CONTROLS = {
    "vault-event-indexed": Control("V", unindex_event, {"decoded-events"}),
    "vault-mapping-slot": Control("V", lambda a, _: move_slot(a, "t_mapping(t_address,t_uint256)"), {"storage-layout"}),
}
# Three indexed fields and an overload, which no other group has.
COLLECTIBLE_CONTROLS = {
    "token-indexed": Control("T", unindex_event, {"decoded-events"}),
    "token-overload": Control("T", lambda a, _: change_selector(a, "safeTransferFrom(address,address,uint256)"), {"method-identifiers"}),
}
# Arrays in an event, an error of the contract itself and a mapping of mappings by number.
ASSETS_CONTROLS = {
    "batch-event-type": Control("T", lambda a, _: retype_event(a, "TransferBatch", "ids", "uint128[]"), {"decoded-events"}),
    "balance-error-abi": Control("T", lambda a, _: rename_error(a, "InsufficientBalance"), {"decoded-error"}),
    "asset-mapping-slot": Control("T", lambda a, _: move_slot(a, "t_mapping(t_uint256,t_mapping(t_address,t_uint256))"), {"storage-layout"}),
}


@dataclass(frozen=True)
class Wrong:
    """A contract with one mistake, made by one edit of its source in either language."""

    group: Group
    kind: str
    barchan: tuple  # file, old text, new text
    solidity: tuple  # old text, new text
    control: Control


METADATA, ERC721, ERC1155 = (f"lib/{name}.barchan" for name in ("erc20_metadata", "erc721", "erc1155"))
CASH_SOURCE, POINTS_SOURCE, ROUTER_SOURCE = (f"rattle/examples/{PROGRAMS[k]}/contract.barchan" for k in ("cash", "points", "router"))
WRONG_CONTRACTS = {
    # Tokens that ignore one part of their configuration.
    "fixed-decimals": Wrong(
        CASH, "cash", (METADATA, "places = decimals_;", "places = 18;"),
        ("immutable decimals = 6;", "immutable decimals = 18;"), Control("T", None, None, {"test_nameSymbolAndDecimals"})),
    "fixed-symbol": Wrong(
        CASH, "cash", (METADATA, "ticker = symbol_;", 'ticker = "TKN";'),
        ('symbol = "CASH"', 'symbol = "TKN"'), Control("T", None, None, {"test_nameSymbolAndDecimals"})),
    "fixed-name": Wrong(
        POINTS, "points", (METADATA, "title = name_;", 'title = "Token";'),
        ('name = "Loyalty Points"', 'name = "Token"'), Control("T", None, None, {"test_nameSymbolAndDecimals"})),
    "fixed-supply": Wrong(
        POINTS, "points", (POINTS_SOURCE, "mint_to(holder, total);", "mint_to(holder, 1_000_000);"),
        ("_mint(holder, total);", "_mint(holder, 1_000_000);"),
        Control("T", None, None, {"test_creationMintsTheConfiguredSupply", "test_storageSlots"}, exact=False)),
    # The right holder for the cash token.
    "fixed-holder": Wrong(
        POINTS, "points", (POINTS_SOURCE, "mint_to(holder, total);", f"mint_to(address({A}), total);"),
        ("_mint(holder, total);", f"_mint({A}, total);"),
        Control("T", None, None, {"test_creationMintsTheConfiguredSupply", "test_storageSlots"}, exact=False)),
    "anyone-mints": Wrong(
        CASH, "cash", (CASH_SOURCE, "only_minter();\n        mint_to(", "mint_to("),
        ("mint(address to, uint256 value) external onlyMinter", "mint(address to, uint256 value) external"),
        Control("T", None, None, {"test_supplyChangesOnlyByItsRule"})),
    "no-unlimited": Wrong(
        POINTS, "points", (POINTS_SOURCE, "if allowance(owner_, spender) != uint256.max {", "if true {"),
        ("if (allowance[from][spender] != type(uint256).max) {", "if (true) {"),
        Control("T", None, None, {"test_largestAllowance"})),
    "accepts-itself": Wrong(
        POINTS, "points", (POINTS_SOURCE, "require(to != this);", ""), ("require(to != address(this));", ""),
        Control("T", None, None, {"test_transferToTheTokenItself"})),
    # Routers and vaults that let a failure pass, and a vault that rounds for the caller.
    "ignores-vault": Wrong(
        ROUTE, "router",
        (ROUTER_SOURCE, "let shares = vault.deposit(bought, receiver);",
         "let mut shares: uint256 = 0;\n        try vault.deposit(bought, receiver) -> (got) { shares = got; } catch { shares = 0; }"),
        ("shares = IRoutedVault(vault).deposit(bought, receiver);",
         "try IRoutedVault(vault).deposit(bought, receiver) returns (uint256 got) { shares = got; } catch {}"),
        Control("R", None, {"outcomes", "inner-calls", "raw-logs"},
                {"test_capOf905UndoesTheRoute", "test_eachRefusedCallUndoesTheTrip"}, exact=False)),
    "ignores-false": Wrong(
        ROUTE, "router",
        (ROUTER_SOURCE, "require(input.transferFrom(caller, this, amountIn));", "input.transferFrom(caller, this, amountIn);"),
        ("require(input.transferFrom(msg.sender, address(this), amountIn));", "input.transferFrom(msg.sender, address(this), amountIn);"),
        Control("R", None, None, {"test_eachFalseAnswerUndoesTheTrip"})),
    "unpaid-shares": Wrong(
        ROUTE, "vault",
        ("lib/erc4626.barchan", "require(IErc20(asset).transferFrom(caller, this, assets));", "IErc20(asset).transferFrom(caller, this, assets);"),
        ("require(IAsset(asset).transferFrom(msg.sender, address(this), assets));", "IAsset(asset).transferFrom(msg.sender, address(this), assets);"),
        Control("V", None, None, {"test_vaultRefusesAFalseAnswer"})),
    "uncapped": Wrong(
        ROUTE, "vault", ("lib/erc4626.barchan", "require(supply <= shareCap);", ""), ("require(totalSupply <= shareCap);", ""),
        Control("V", None, {"outcomes", "inner-calls", "raw-logs"}, {"test_capOf905UndoesTheRoute"}, exact=False)),
    "rounds-up": Wrong(
        ROUTE, "vault",
        ("lib/erc4626.barchan", "supply == 0 ? shares : shares * total / supply", "supply == 0 ? shares : up(shares * total, supply)"),
        ("shares : shares * totalAssets() / totalSupply", "shares : _divideUp(shares * totalAssets(), totalSupply)"),
        Control("V", None, {"outcomes"}, {"test_redeemWithYieldAndSwapBack"}, exact=False)),
    # A collectible that forgets to take a right away, or takes any answer for acceptance.
    "keeps-approval": Wrong(
        COLLECTIBLE, "collectible",
        (ERC721, "approvals[id] = address(0);\n        owners[id] = to;", "owners[id] = to;"), ("delete approvals[id];", ""),
        Control("T", None, {"outcomes", "raw-logs"}, {"test_transferClearsTheApproval"}, exact=False)),
    "keeps-operator": Wrong(
        COLLECTIBLE, "collectible",
        (ERC721, "operators[caller][operator] = approved;", "operators[caller][operator] = true;"),
        ("isApprovedForAll[msg.sender][operator] = approved;", "isApprovedForAll[msg.sender][operator] = true;"),
        Control("T", None, {"outcomes"}, {"test_operatorIsGrantedUsedAndRevoked"}, exact=False)),
    "any-answer": Wrong(
        COLLECTIBLE, "collectible",
        (ERC721, "require(answer == IErc721Receiver.onERC721Received.selector);", ""),
        ("require(answer == ICollectibleReceiver.onERC721Received.selector);", ""),
        Control("T", None, {"outcomes", "raw-logs"}, {"test_rejectionKeepsOwnerAndApproval"}, exact=False)),
    # Batches that check against the opening balances, take the answer for a single transfer or answer out of order.
    "opening-balances": Wrong(
        ASSETS, "assets",
        (ERC1155, "        for i in 0..ids.length {\n            move(from, to, ids[i], values[i]);\n        }\n", """\
        let mut opening = [uint256(0); ids.length];
        for i in 0..ids.length {
            opening[i] = held[ids[i]][from];
        }
        for i in 0..ids.length {
            require(values[i] <= opening[i], InsufficientBalance(ids[i], opening[i], values[i]));
            held[ids[i]][from] = opening[i] - values[i];
            held[ids[i]][to] += values[i];
        }
"""),
        ("        for (uint256 i = 0; i < ids.length; i++) {\n            _move(from, to, ids[i], values[i]);\n        }\n", """\
        uint256[] memory opening = new uint256[](ids.length);
        for (uint256 i = 0; i < ids.length; i++) {
            opening[i] = balances[ids[i]][from];
        }
        for (uint256 i = 0; i < ids.length; i++) {
            if (opening[i] < values[i]) revert InsufficientBalance(ids[i], opening[i], values[i]);
            balances[ids[i]][from] = opening[i] - values[i];
            balances[ids[i]][to] += values[i];
        }
"""),
        Control("T", None, {"outcomes", "raw-logs"}, {"test_batchWithARepeatedId"}, exact=False)),
    "single-answer": Wrong(
        ASSETS, "assets",
        (ERC1155, "answer == IErc1155Receiver.onERC1155BatchReceived.selector",
         "answer == IErc1155Receiver.onERC1155BatchReceived.selector || answer == IErc1155Receiver.onERC1155Received.selector"),
        ("answer == IMultiAssetReceiver.onERC1155BatchReceived.selector",
         "answer == IMultiAssetReceiver.onERC1155BatchReceived.selector || answer == IMultiAssetReceiver.onERC1155Received.selector"),
        Control("T", None, {"outcomes", "raw-logs"}, {"test_batchRefusesTheSingleAnswer"}, exact=False)),
    "reversed-balances": Wrong(
        ASSETS, "assets", (ERC1155, "found[i] = held", "found[ids.length - 1 - i] = held"),
        ("found[i] = balances", "found[ids.length - 1 - i] = balances"),
        Control("T", None, {"outcomes", "raw-logs"}, {"test_balanceOfBatch"}, exact=False)),
}


def all_controls():
    """Each control's group and specification, by name."""
    named = {name: (EXCHANGE, control) for name, control in (CONTROLS | WRONG_POOLS).items()}
    for group, controls in ((ROUTE, ROUTE_CONTROLS), (COLLECTIBLE, COLLECTIBLE_CONTROLS), (ASSETS, ASSETS_CONTROLS)):
        named |= {name: (group, control) for name, control in controls.items()}
    return named | {name: (wrong.group, wrong.control) for name, wrong in WRONG_CONTRACTS.items()}


def run_control(harness, group, control, artifacts, wrong, instruction, directory, baseline):
    """`wrong` is the artifact of the wrong contract, for a control that corrupts none."""
    directory.mkdir(parents=True)
    path = wrong
    if control.corrupt:
        broken = json.loads(artifacts[control.role].read_text())
        control.corrupt(broken, instruction)
        path = directory / f"{control.role}.json"
        path.write_text(json.dumps(broken))
    bound = artifacts | {control.role: path}
    ok, result = True, {}

    def noticed(failed, wanted):
        return failed.keys() == wanted if control.exact else failed.keys() >= wanted

    if control.client is not None:
        report = harness.run_client(group, bound, directory)
        failed = {n: c["error"] for n, c in report["checks"].items() if not c["ok"]}
        result = {"client_failed": failed, "first_difference": first_difference(baseline, report["observations"])}
        # A check that never saw a finished scenario has noticed nothing in particular.
        ok = "scenario" not in failed and noticed(failed, control.client)
    if control.forge is not None:
        result["forge_failed"], _ = harness.run_forge(group, bound, directory)
        ok &= noticed(result["forge_failed"], control.forge)
    return {"ok": ok, "expected": {"client": sorted(control.client or []), "forge": sorted(control.forge or [])}} | result


# --- the run -------------------------------------------------------------------------------------------------------


def attempt(task, *args):
    """A tool failure is a failed result, never a missing one."""
    try:
        return task(*args)
    except (Failure, OSError, LookupError, TypeError, ValueError, StopIteration) as error:
        return {"ok": False, "error": f"{type(error).__name__}: {error}"}


def run_binding(harness, group, profile, binding, artifacts, digests):
    directory = harness.out / "runs" / group.name / profile / binding
    directory.mkdir(parents=True)
    failed, seen = harness.run_forge(group, artifacts, directory)
    result = {
        "ok": not failed and seen == digests,
        "forge": {"passed": len(group.tests) - len(failed), "failed": failed},
        "suite_unchanged": seen == digests,
    }
    if group.client:
        report = harness.run_client(group, artifacts, directory)
        result["ok"] &= all(c["ok"] for c in report["checks"].values())
        result |= {
            "client": {n: c.get("error", "ok") for n, c in report["checks"].items()},
            "observations_sha256": sha256(json.dumps(report["observations"]).encode()),
            "local": report["local"],
            "observations": report["observations"],
        }
    return result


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

    for root, kind in itertools.product(proved.values(), CRATES):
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
    barchan, proofs = harness.build_crates(proved)
    for profile, kind in itertools.product(PROFILES, PROGRAMS):
        barchan[profile, kind], proofs[profile, kind] = harness.build_program(profile, kind, kind)
    for profile, (name, wrong) in itertools.product(PROFILES, WRONG_CONTRACTS.items()):
        barchan[profile, name] = harness.build_wrong_program(profile, name, wrong)
    for (profile, kind), status in proofs.items():
        note = "records a Rattle proof" if status == "proved" else "unchecked, from a saved MIR export" if kind in CRATES else "a program, without a proof"
        print(f"barchan {profile:9} {kind:11} {note}")
    artifacts = {("B", *key): path for key, path in barchan.items()}
    for profile in PROFILES:
        artifacts |= {("S", profile, kind): path for kind, path in harness.build_reference(profile).items()}
        # The careless pool has only a Solidity source, and stands in for the pool of either language.
        artifacts["B", profile, "careless"] = artifacts["S", profile, "careless"]
    input_digests = {path: sha256(path.read_bytes()) for path in artifacts.values()}
    client_digest = tree_digest(harness.client)
    digests = tree_digest(harness.suite), harness.suite_bytecode(harness.suite)

    def bind(group, profile, binding):
        bound = {role: artifacts[b, profile, kind] for (role, kind), b in zip(group.kinds.items(), binding)}
        return bound | {role: harness.suite / "out" / peer for role, peer in group.peers.items()}

    with ThreadPoolExecutor(options.jobs) as pool:
        runs = {
            (group.name, profile, binding): pool.submit(
                attempt, run_binding, harness, group, profile, binding, bind(group, profile, binding), digests)
            for group in GROUPS
            for profile, binding in itertools.product(PROFILES, group.bindings)
        }
        runs = {key: future.result() for key, future in runs.items()}

        baselines = {g.name: runs[g.name, "default", "S" * len(g.kinds)].get("observations") for g in GROUPS}
        for (name, profile, binding), result in runs.items():
            group = next(g for g in GROUPS if g.name == name)
            seen = result.pop("observations", None)
            if group.client:
                known = baselines[name] and seen
                result["first_difference"] = first_difference(baselines[name], seen) if known else "nothing to compare"
                result["ok"] = result["ok"] and result["first_difference"] is None
            roles = " ".join(f"{role}={b}" for role, b in zip(group.kinds, binding))
            print(f"{'ok  ' if result['ok'] else 'FAIL'} {name:11} {profile:9} {roles:19}  {describe(result)}")

        controls = {}
        named = all_controls()
        for profile, language, (name, (group, control)) in itertools.product(PROFILES, "SB", named.items()):
            whole = language * len(group.kinds)
            instruction = ((runs[group.name, profile, whole].get("local") or {}).get("failure") or {}).get("instruction")
            directory = out / "controls" / profile / language / name
            controls[profile, language, name] = pool.submit(
                attempt, run_control, harness, group, control, bind(group, profile, whole),
                artifacts.get((language, profile, name)), instruction, directory, baselines[group.name]
            )
        controls = {key: future.result() for key, future in controls.items()}

    for (profile, language, name), result in controls.items():
        noticed = ", ".join([*result.get("client_failed", {}), *result.get("forge_failed", {})]) or result.get("error", "nothing")
        print(f"{'ok  ' if result['ok'] else 'FAIL'} control {profile:9} {language} {name:19} noticed by {noticed}")

    problems = []
    if tree_digest(FOUNDRY, CLIENT) != sources_before or tree_digest(harness.client) != client_digest:
        problems.append("a suite source changed during the run")
    if any(sha256(path.read_bytes()) != digest for path, digest in input_digests.items()):
        problems.append("an artifact changed during the run")
    wanted_runs = len(PROFILES) * sum(len(group.bindings) for group in GROUPS)
    wanted_controls = len(PROFILES) * 2 * len(named)
    if (len(runs), len(controls)) != (wanted_runs, wanted_controls):
        problems.append(f"{len(runs)} of {wanted_runs} runs and {len(controls)} of {wanted_controls} controls happened")
    passed = sum(r["ok"] for r in runs.values()), sum(c["ok"] for c in controls.values())
    ok = not problems and passed == (wanted_runs, wanted_controls)
    summary = {
        "schema": "barchan.compat-dropin/3",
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
    checks = result.get("client", {})
    failed = [*result["forge"]["failed"], *(n for n, e in checks.items() if e != "ok")]
    if failed:
        return "failed: " + ", ".join(failed)
    if not result["suite_unchanged"]:
        return "the suite's own sources or bytecode changed"
    if result.get("first_difference"):
        return f"differs at {result['first_difference']}"
    text = f"forge {result['forge']['passed']} passed"
    if checks:
        text += f", client {len(checks)} checks"
    if where := result.get("local", {}).get("failure"):
        text += f", 907 fails at {where['file']}:{where['line']}"
    return text


if __name__ == "__main__":
    for signal_number in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
        signal.signal(signal_number, stop)
    try:
        sys.exit(main())
    except Failure as error:
        sys.exit(f"run-dropin: {error}")
