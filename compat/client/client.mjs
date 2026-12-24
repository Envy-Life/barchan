// The RFC 0029 drop-in client: ethers against a loopback Anvil. It takes everything it knows about X, Y, P and the
// Router from the artifacts named by COMPAT_X, COMPAT_Y, COMPAT_P and COMPAT_ROUTER. Expected values are written
// here by hand. It writes one JSON result to COMPAT_OUT and exits 1 if any check fails.
//
//   COMPAT_X=… COMPAT_Y=… COMPAT_P=… COMPAT_ROUTER=… COMPAT_RPC=http://127.0.0.1:8545 COMPAT_OUT=… node client.mjs
import assert from "node:assert/strict";
import { JsonRpcSigner, id, keccak256, toBeHex } from "ethers";
import { failingFrames } from "./sourcemap.mjs";
import { EVENTS, FUNCTIONS, World, allowanceSlot, coder, load, lower, mapSlot, onlyField, provider, readArtifact, report, sharedChecks, uints, word } from "./world.mjs";

const ROLES = ["X", "Y", "P", "ROUTER"];
const artifacts = Object.fromEntries(ROLES.map((r) => [r, readArtifact(r)]));
const SUPPLY = 1_000_000n;

/** Deploys one world and runs the fixed call sequence, recording raw observations and what each step should show. */
async function run(yAboveX) {
  const [deployer, a, b] = await Promise.all([0, 1, 2].map((i) => provider.getSigner(i)));
  const world = new World(artifacts, deployer);
  const { at, contracts } = world;
  world.order = yAboveX ? "Y above X" : "Y below X";
  world.accounts = { a: a.address.toLowerCase(), b: b.address.toLowerCase() };
  // `expected` also has the pool's reserves. The pool holds them unless `held` says otherwise.
  const act = (...step) => world.act(...step);
  const approve = (token, spender, amount) => world.approve(a, "a", token, spender, amount);

  await world.deploy("X", a.address, SUPPLY);
  do await world.deploy("Y", a.address, SUPPLY);
  while (BigInt(at.Y) > BigInt(at.X) !== yAboveX);
  await world.deploy("P", at.X, at.Y);
  await world.deploy("ROUTER");

  // The slots are the ones RFC 0007 and RFC 0018 fix; the reported layout is checked separately.
  const who = { a: a.address, b: b.address, P: at.P, ROUTER: at.ROUTER };
  for (const slot of [0, 1, 2, 3, 4]) world.words.push([`P[${slot}]`, "P", word(slot)]);
  for (const [name, address] of Object.entries(who)) world.words.push([`P.shares[${name}]`, "P", mapSlot(address, 5)]);
  for (const token of ["X", "Y"]) world.watchToken(token, who, ["b", "P", "ROUTER"]);
  world.observe = async () => {
    const { view } = world;
    const [reserves, totalShares, sharesOfA, balancesOfA, balancesOfPool] = await Promise.all([
      view("P", "reserves"),
      view("P", "totalShares"),
      view("P", "sharesOf", a.address),
      Promise.all([view("X", "balanceOf", a.address), view("Y", "balanceOf", a.address)]),
      Promise.all([view("X", "balanceOf", at.P), view("Y", "balanceOf", at.P)]),
    ]);
    return { reserves, totalShares, sharesOfA, balancesOfA, balancesOfPool };
  };
  await approve("X", "P", 1000n);
  await approve("Y", "P", 10000n);
  await act("seed", a, "P", "seed", [1000n, 10000n], {
    ok: true, output: uints(1000n), reserves: [1000n, 10000n],
    logs: [["X", "Transfer", a.address, at.P, 1000n], ["Y", "Transfer", a.address, at.P, 10000n], ["P", "Deposit", a.address, 1000n, 1000n, 10000n]],
  });
  const refused = (output) => ({ ok: false, output, logs: [], unchanged: true, reserves: [1000n, 10000n] });
  await act("seed a seeded pool", a, "P", "seed", [1n, 1n], refused("0x"));
  await approve("X", "P", 99n);
  await act("swap with an approval of 99", a, "P", "swapXForY", [100n, 906n], refused("0x"));
  await approve("X", "P", 100n);
  await act("swap for at least 907", a, "P", "swapXForY", [100n, 907n], refused("0x"));
  await approve("X", "ROUTER", 100n);
  // Selectors come from the signatures here, not from the artifact under test.
  const swapFailed = id("SwapFailed(address,bytes)").slice(0, 10) + coder.encode(["address", "bytes"], [at.P, "0x"]).slice(2);
  const abandoned = (amount) => id("Abandoned(uint256)").slice(0, 10) + uints(amount).slice(2);
  await act("router explains the 907 refusal", a, "ROUTER", "swapOrExplain", [at.P, 100n, 907n], refused(swapFailed));
  await act("router abandons a completed swap", a, "ROUTER", "swapThenAbandon", [at.P, 100n, 906n], refused(abandoned(906n)));
  await act("router abandons a completed transfer", a, "ROUTER", "transferThenAbandon", [at.X, 100n], refused(abandoned(100n)));
  await act("swap for at least 906", a, "P", "swapXForY", [100n, 906n], {
    ok: true, output: uints(906n), reserves: [1100n, 9094n],
    logs: [["X", "Transfer", a.address, at.P, 100n], ["Y", "Transfer", at.P, a.address, 906n], ["P", "Swap", a.address, 100n, 906n, true]],
  });
  await approve("X", "P", 11n);
  await approve("Y", "P", 91n);
  await act("add 10 shares", a, "P", "addLiquidity", [10n, 11n, 91n], {
    ok: true, output: uints(11n, 91n), reserves: [1111n, 9185n],
    logs: [["X", "Transfer", a.address, at.P, 11n], ["Y", "Transfer", a.address, at.P, 91n], ["P", "Deposit", a.address, 10n, 11n, 91n]],
  });
  await act("burn 10 shares", a, "P", "removeLiquidity", [10n, 11n, 90n], {
    ok: true, output: uints(11n, 90n), reserves: [1100n, 9095n],
    logs: [["X", "Transfer", at.P, a.address, 11n], ["Y", "Transfer", at.P, a.address, 90n], ["P", "Withdraw", a.address, 10n, 11n, 90n]],
  });
  // floor(997 * 1000 * 1100 / (1000 * 9095 + 997 * 1000)) = floor(1096700000 / 10092000) = 108.
  await act("fund b", a, "Y", "transfer", [b.address, 1000n], { ok: true, output: uints(1n), logs: [["Y", "Transfer", a.address, b.address, 1000n]] });
  await act("b approves", b, "Y", "approve", [at.P, 1000n], { ok: true, output: uints(1n), logs: [["Y", "Approval", b.address, at.P, 1000n]] });
  await act("b swaps Y for X", b, "P", "swapYForX", [1000n, 108n], {
    ok: true, output: uints(108n), reserves: [992n, 10095n],
    logs: [["Y", "Transfer", b.address, at.P, 1000n], ["X", "Transfer", at.P, b.address, 108n], ["P", "Swap", b.address, 1000n, 108n, false]],
  });
  // An inner frame completes a swap of 100 X for floor(1006471500 / 1091700) = 921 Y and reverts. The transaction
  // succeeds, so its receipt shows that the inner logs are gone too.
  await act("fund the router", a, "X", "transfer", [at.ROUTER, 100n], { ok: true, output: uints(1n), logs: [["X", "Transfer", a.address, at.ROUTER, 100n]] });
  await act("the router approves itself", a, "ROUTER", "approve", [at.X, at.ROUTER, 100n], { ok: true, output: "0x", logs: [["X", "Approval", at.ROUTER, at.ROUTER, 100n]] });
  const inner = contracts.ROUTER.interface.encodeFunctionData("swapThenAbandon", [at.P, 100n, 921n]);
  await act("recover from an abandoned swap", a, "ROUTER", "recover", [inner], {
    ok: true, output: "0x", unchanged: true, reserves: [992n, 10095n], logs: [["ROUTER", "Recovered", abandoned(921n)]],
  });
  // The pool pays B 9595 Y outside its own rules and keeps 500, so a larger payout fails inside token Y, after token X
  // has already moved. The fee is zero because P holds no wei.
  const [asPool, short] = [new JsonRpcSigner(provider, at.P), { reserves: [992n, 10095n], held: [992n, 500n] }];
  await provider.send("anvil_impersonateAccount", [at.P]);
  await provider.send("anvil_setNextBlockBaseFeePerGas", ["0x0"]);
  await act("the pool runs short of Y", asPool, "Y", "transfer", [b.address, 9595n],
    { ...short, ok: true, output: uints(1n), logs: [["Y", "Transfer", at.P, b.address, 9595n]] }, { gasPrice: 0n });
  await provider.send("anvil_stopImpersonatingAccount", [at.P]);
  await approve("X", "P", 100n);
  const pull = (from) => ["X", "transferFrom(address,address,uint256)", [from, at.P, 100n], uints(1n)];
  const pay = (token, amount, ok) => [token, "transfer(address,uint256)", [a.address, amount], ok ? uints(1n) : null];
  await act("a payout fails after the pull", a, "P", "swapXForY", [100n, 921n],
    { ...short, ok: false, output: "0x", logs: [], unchanged: true, calls: [pull(a.address), pay("Y", 921n, false)] });
  // Burning 100 of 1000 shares owes floor(99200 / 1000) = 99 X, which is paid, and floor(1009500 / 1000) = 1009 Y.
  await act("a payout fails after another payout", a, "P", "removeLiquidity", [100n, 99n, 1009n],
    { ...short, ok: false, output: "0x", logs: [], unchanged: true, calls: [pay("X", 99n, true), pay("Y", 1009n, false)] });
  // The same failure inside a transaction that succeeds. A's approval of 100 X for the router is still unspent. The
  // router keeps the X it took and the approval it gave, and nothing of the pool's frame remains.
  await act("a caller survives the failed payout", a, "ROUTER", "swapLowLevel", [at.P, 100n, 921n], {
    ...short, ok: true, output: coder.encode(["bool", "bytes"], [false, "0x"]),
    logs: [["X", "Transfer", a.address, at.ROUTER, 100n], ["X", "Approval", at.ROUTER, at.P, 100n]],
  });
  await act("b returns the Y", b, "Y", "transfer", [at.P, 9595n], {
    ok: true, output: uints(1n), reserves: [992n, 10095n], logs: [["Y", "Transfer", b.address, at.P, 9595n]],
  });
  // The approval of 100 X that the failed swap spent is back, so the same call now succeeds.
  await act("the failed swap succeeds", a, "P", "swapXForY", [100n, 921n], {
    ok: true, output: uints(921n), reserves: [1092n, 9174n], calls: [pull(a.address), pay("Y", 921n, true)],
    logs: [["X", "Transfer", a.address, at.P, 100n], ["Y", "Transfer", at.P, a.address, 921n], ["P", "Swap", a.address, 100n, 921n, true]],
  });
  return world;
}

const CHECKS = {
  ...sharedChecks(artifacts, {
    functions: (role) => FUNCTIONS[{ X: "token", Y: "token", P: "pool" }[role]],
    events: { ...EVENTS, Recovered: { signature: "Recovered(bytes)", names: ["reason"], indexed: 0 } },
    outcome: (_, { name, expected, seen }) => {
      if (!expected.reserves) return;
      assert.equal(seen.state.views.reserves, uints(...expected.reserves), `${name}: reserves`);
      assert.deepEqual(seen.state.views.balancesOfPool, (expected.held ?? expected.reserves).map((r) => uints(r)), `${name}: pool balances`);
    },
    final: (_, { storage, views }) => {
      assert.equal(views.balancesOfA[0], uints(SUPPLY - 1000n - 100n - 100n - 100n - 100n), "A's final X");
      assert.equal(views.balancesOfA[1], uints(SUPPLY - 10000n + 906n - 1n - 1000n + 921n), "A's final Y");
      assert.equal(storage["X.balance[b]"].word, word(108n), "B's final X");
      assert.equal(storage["Y.balance[b]"].word, word(0n), "B's final Y");
    },
  }),
  "decoded-error": (world) => {
    const decode = (name) => {
      const parsed = world.contracts.ROUTER.interface.parseError(world.step(name).seen.output);
      assert.ok(parsed, `${name}: the Router's ABI does not know the revert's selector`);
      return [parsed.name, ...parsed.args.toArray().map(lower)];
    };
    assert.deepEqual(decode("router explains the 907 refusal"), ["SwapFailed", world.at.P, "0x"]);
    assert.deepEqual(decode("router abandons a completed swap"), ["Abandoned", 906n]);
  },
  "storage-layout": async (world) => {
    // Both pools give their fields the same names.
    const fields = Object.fromEntries(artifacts.P.storageLayout.storage.map((f) => [f.label, f]));
    const plain = { tokenX: world.at.X, tokenY: world.at.Y, reserveX: 1092n, reserveY: 9174n, totalShares: 1000n };
    assert.deepEqual(Object.keys(fields).sort(), [...Object.keys(plain), "sharesOf"].sort(), "the pool's fields");
    for (const [label, value] of Object.entries(plain)) {
      assert.equal(await load(world, "P", toBeHex(fields[label].slot, 32)), BigInt(value), `${label} at its reported slot`);
    }
    const balance = async (role) => {
      const { slot, label } = onlyField(artifacts[role], role, "mapping(address => uint256)");
      (local.fields[role] ??= {}).label = label;
      return load(world, role, mapSlot(world.accounts.a, slot));
    };
    assert.equal(await balance("P"), 1000n, "sharesOf[a] at its reported slot");
    assert.equal(await balance("X"), SUPPLY - 1400n, "balanceOf[a] of X at its reported slot");
    assert.equal(await balance("Y"), SUPPLY - 9174n, "balanceOf[a] of Y at its reported slot");
    const { slot } = onlyField(artifacts.X, "X", "mapping(address => mapping(address => uint256))");
    assert.equal(await load(world, "X", allowanceSlot(world.at.ROUTER, world.at.P, slot)), 100n, "allowance[router][pool] of X at its reported slot");
  },
  "source-map": async (world) => {
    const locate = async (name) => {
      const options = { disableStorage: true, disableMemory: true, disableStack: true };
      const { structLogs } = await provider.send("debug_traceTransaction", [world.step(name).hash, options]);
      const last = structLogs.at(-1);
      assert.equal(last.op, "REVERT", "the trace ends in the pool's revert");
      assert.equal(last.depth, 1, "the pool itself reverts");
      return failingFrames(artifacts.P, structLogs);
    };
    // Solidity fails in the `require` itself. A Barchan statement calls a proved item. By default the item's code maps to
    // its declaration, so the statement is the call site one frame out. The optimized profile writes the item's
    // arithmetic in place, which maps to the statement itself.
    const frames = await locate("swap for at least 907");
    const solidity = frames[0].file.endsWith(".sol");
    const isItem = frames[0].sourceLine.startsWith("item ");
    const found = frames[isItem ? 1 : 0];
    assert.ok(found, "the failing item has a call site");
    local.failure = { ...found, frames };
    if (solidity) {
      assert.equal(found.sourceLine, "require(out > 0 && out >= minOut);", "the failing line");
    } else {
      if (isItem) assert.match(frames[0].sourceLine, /^item swap_settle\(/, "the failing item");
      assert.equal(found.sourceLine, "let (out, x_after, y_after) = swap_settle(x, y, amountIn, minOut, q, r)", "the failing line");
      assert.match(found.enclosing, /^nonpayable swapXForY\(/, "the failing function");
    }
    // Here both languages have a `require` of their own, so both point at its condition or its statement.
    const [seeded] = await locate("seed a seeded pool");
    local.seeded = seeded;
    const line = solidity ? "require(totalShares == 0 && amountX > 0 && amountY > 0);" : "require total == 0";
    assert.equal(seeded.sourceLine, line, "the line that refuses a second seed");
    assert.match(seeded.enclosing, /^(function|nonpayable) seed\(/, "the function that refuses a second seed");
  },
};

/** Facts about one implementation. They may differ between bindings and are never compared. */
const local = { codeHashes: Object.fromEntries(ROLES.map((r) => [r, keccak256(artifacts[r].deployedBytecode.object)])), fields: {}, failure: null, seeded: null };
await report([() => run(true), () => run(false)], CHECKS, local);
if (local.failure) console.log(`907 fails at ${local.failure.file}:${local.failure.line}: ${local.failure.sourceLine}`);
