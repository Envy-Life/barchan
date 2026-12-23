// The RFC 0029 drop-in client: ethers against a loopback Anvil. It takes everything it knows about X, Y, P and the
// Router from the artifacts named by COMPAT_X, COMPAT_Y, COMPAT_P and COMPAT_ROUTER. Expected values are written
// here by hand. It writes one JSON result to COMPAT_OUT and exits 1 if any check fails.
//
//   COMPAT_X=… COMPAT_Y=… COMPAT_P=… COMPAT_ROUTER=… COMPAT_RPC=http://127.0.0.1:8545 COMPAT_OUT=… node client.mjs
import assert from "node:assert/strict";
import { readFileSync, writeFileSync } from "node:fs";
import { setTimeout as sleep } from "node:timers/promises";
import { AbiCoder, Contract, ContractFactory, Interface, JsonRpcProvider, JsonRpcSigner, ZeroAddress, id, keccak256, toBeHex } from "ethers";
import { failingFrames } from "./sourcemap.mjs";

const env = (name) => process.env[name] || assert.fail(`${name} is not set`);
const rpc = env("COMPAT_RPC");
assert.equal(new URL(rpc).hostname, "127.0.0.1", "only a loopback node");
const ROLES = ["X", "Y", "P", "ROUTER"];
const artifacts = Object.fromEntries(ROLES.map((r) => [r, JSON.parse(readFileSync(env(`COMPAT_${r}`), "utf8"))]));

const provider = new JsonRpcProvider(rpc, 31337, { staticNetwork: true, cacheTimeout: -1, batchStallTime: 0, pollingInterval: 5 });
const coder = AbiCoder.defaultAbiCoder();
const SUPPLY = 1_000_000n;
const GAS = 6_000_000n;
const word = (value) => toBeHex(value, 32);
const mapSlot = (key, root) => keccak256(coder.encode(["address", "uint256"], [key, root]));
const allowanceSlot = (owner, spender, root) => keccak256(coder.encode(["address", "bytes32"], [spender, mapSlot(owner, root)]));
const uints = (...values) => coder.encode(values.map(() => "uint256"), values);

/** The functions and constructors that the callers rely on, without parameter names, which may differ. */
const FUNCTIONS = {
  token: [
    "constructor(address,uint256) nonpayable",
    "allowance(address,address) view returns (uint256)",
    "approve(address,uint256) nonpayable returns (bool)",
    "balanceOf(address) view returns (uint256)",
    "totalSupply() view returns (uint256)",
    "transfer(address,uint256) nonpayable returns (bool)",
    "transferFrom(address,address,uint256) nonpayable returns (bool)",
  ],
  pool: [
    "constructor(address,address) nonpayable",
    "addLiquidity(uint256,uint256,uint256) nonpayable returns (uint256,uint256)",
    "removeLiquidity(uint256,uint256,uint256) nonpayable returns (uint256,uint256)",
    "reserves() view returns (uint256,uint256)",
    "seed(uint256,uint256) nonpayable returns (uint256)",
    "sharesOf(address) view returns (uint256)",
    "swapXForY(uint256,uint256) nonpayable returns (uint256)",
    "swapYForX(uint256,uint256) nonpayable returns (uint256)",
    "tokenX() view returns (address)",
    "tokenY() view returns (address)",
    "totalShares() view returns (uint256)",
  ],
};

const EVENTS = {
  Transfer: { signature: "Transfer(address,address,uint256)", names: ["from", "to", "value"], indexed: 2 },
  Approval: { signature: "Approval(address,address,uint256)", names: ["owner", "spender", "value"], indexed: 2 },
  Swap: { signature: "Swap(address,uint256,uint256,bool)", names: ["trader", "amountIn", "amountOut", "xForY"], indexed: 1 },
  Deposit: { signature: "Deposit(address,uint256,uint256,uint256)", names: ["provider", "shares", "amountX", "amountY"], indexed: 1 },
  Withdraw: { signature: "Withdraw(address,uint256,uint256,uint256)", names: ["provider", "shares", "amountX", "amountY"], indexed: 1 },
  Recovered: { signature: "Recovered(bytes)", names: ["reason"], indexed: 0 },
};

/** Deploys one world and runs the fixed call sequence, recording raw observations and what each step should show. */
async function run(yAboveX) {
  const [deployer, a, b] = await Promise.all([0, 1, 2].map((i) => provider.getSigner(i)));
  const at = {};
  const contracts = {};
  const steps = [];
  // The slots that every step reads, hashed once after deployment. They are the ones RFC 0007 and RFC 0018 fix; the
  // reported layout is checked separately.
  const wanted = [];

  async function deploy(role, args) {
    const factory = new ContractFactory(artifacts[role].abi, artifacts[role].bytecode.object, deployer);
    const contract = await factory.deploy(...args, { gasLimit: GAS });
    const receipt = await receiptOf(contract.deploymentTransaction().hash);
    assert.equal(receipt.status, "0x1", `${role} deploys`);
    at[role] = receipt.contractAddress;
    contracts[role] = new Contract(await contract.getAddress(), artifacts[role].abi, provider);
    return receipt.logs.map(rawLog);
  }
  const rawLog = (log) => ({ emitter: log.address, topics: log.topics, data: log.data });

  async function state() {
    const read = async ([name, role, slot]) => [name, { slot, word: await provider.send("eth_getStorageAt", [at[role], slot, "latest"]) }];
    const wei = async (role) => [role, await provider.send("eth_getBalance", [at[role], "latest"])];
    const view = (role, method, ...args) => raw(null, role, method, args);
    // Requests made together reach the node in one batch.
    const [words, reserves, totalShares, sharesOfA, balancesOfA, balancesOfPool, held] = await Promise.all([
      Promise.all(wanted.map(read)),
      view("P", "reserves"),
      view("P", "totalShares"),
      view("P", "sharesOf", a.address),
      Promise.all([view("X", "balanceOf", a.address), view("Y", "balanceOf", a.address)]),
      Promise.all([view("X", "balanceOf", at.P), view("Y", "balanceOf", at.P)]),
      Promise.all(ROLES.map(wei)),
    ]);
    const views = { reserves, totalShares, sharesOfA, balancesOfA, balancesOfPool };
    return { storage: Object.fromEntries(words), views, wei: Object.fromEntries(held) };
  }

  /** The exact bytes that a call returns or reverts with, or the node's words for an exceptional halt. */
  async function raw(from, role, method, args) {
    const tx = { to: at[role], data: contracts[role].interface.encodeFunctionData(method, args) };
    if (from) tx.from = from.address;
    try {
      return await provider.send("eth_call", [tx, "latest"]);
    } catch (error) {
      const data = error.data ?? error.info?.error?.data;
      if (typeof data === "string") return data;
      const message = error.info?.error?.message ?? "";
      if (message.startsWith("EVM error")) return message;
      throw error;
    }
  }

  /**
   * `expected` is { ok, output, logs: [[role, event, ...args]], unchanged, reserves, held, calls }. The pool holds
   * its reserves unless `held` says otherwise.
   */
  async function act(name, from, role, method, args, expected, overrides = {}) {
    const output = await raw(from, role, method, args);
    const tx = await contracts[role].getFunction(method).populateTransaction(...args, { gasLimit: GAS, ...overrides });
    // Unlike `send`, this doesn't ask for the block number and the transaction too.
    const hash = await from.sendUncheckedTransaction(tx);
    const receipt = await receiptOf(hash);
    const seen = { ok: receipt.status === "0x1", output, logs: receipt.logs.map(rawLog), state: await state() };
    if (expected.calls) seen.calls = await innerCalls(hash);
    steps.push({ name, hash, expected, seen });
  }
  /** What the called contract itself called, in order, and how each call ended. */
  async function innerCalls(hash) {
    const { calls = [] } = await provider.send("debug_traceTransaction", [hash, { tracer: "callTracer" }]);
    return calls.map(({ type, to, input, output, error }) => ({ type, to, input, output: output ?? "0x", ok: !error }));
  }
  const approve = (token, spender, amount) =>
    act(`approve ${amount} ${token}`, a, token, "approve", [at[spender], amount], {
      ok: true, output: uints(1n), logs: [[token, "Approval", a.address, at[spender], amount]],
    });

  const creation = await deploy("X", [a.address, SUPPLY]);
  do creation.push(...(await deploy("Y", [a.address, SUPPLY])));
  while (BigInt(at.Y) > BigInt(at.X) !== yAboveX);
  creation.push(...(await deploy("P", [at.X, at.Y])));
  creation.push(...(await deploy("ROUTER", [])));

  const deployedCode = {};
  for (const role of ROLES) deployedCode[role] = await provider.send("eth_getCode", [at[role], "latest"]);

  const who = { a: a.address, b: b.address, P: at.P, ROUTER: at.ROUTER };
  for (const slot of [0, 1, 2, 3, 4]) wanted.push([`P[${slot}]`, "P", word(slot)]);
  for (const [name, address] of Object.entries(who)) wanted.push([`P.shares[${name}]`, "P", mapSlot(address, 5)]);
  for (const token of ["X", "Y"]) {
    wanted.push([`${token}.supply`, token, word(0)]);
    for (const [name, address] of Object.entries(who)) {
      wanted.push([`${token}.balance[${name}]`, token, mapSlot(address, 1)]);
      for (const spender of ["b", "P", "ROUTER"]) {
        wanted.push([`${token}.allowance[${name}][${spender}]`, token, allowanceSlot(address, who[spender], 2)]);
      }
    }
  }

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
  const pull = (from) => ["X", "transferFrom(address,address,uint256)", ["address", "address", "uint256"], [from, at.P, 100n], true];
  const pay = (token, amount, ok) => [token, "transfer(address,uint256)", ["address", "uint256"], [a.address, amount], ok];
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
  return { order: yAboveX ? "Y above X" : "Y below X", at, a: a.address, b: b.address, creation, deployedCode, steps, contracts };
}

/** Anvil answers a send before it has mined, so the receipt can be a moment late. */
async function receiptOf(hash) {
  for (let waited = 0; waited < 30_000; waited += 5) {
    const receipt = await provider.send("eth_getTransactionReceipt", [hash]);
    if (receipt) return receipt;
    await sleep(5);
  }
  throw new Error(`no receipt for ${hash}`);
}

const step = (world, name) => world.steps.find((s) => s.name === name) ?? assert.fail(`no step '${name}'`);
const roleAt = (world, address) => ROLES.find((r) => world.at[r] === address.toLowerCase()) ?? assert.fail(`no artifact for ${address}`);
const lower = (value) => (typeof value === "string" ? value.toLowerCase() : value);

function expectedRawLog(world, [role, event, ...args]) {
  const { signature, indexed } = EVENTS[event];
  const types = signature.slice(event.length + 1, -1).split(",");
  return {
    emitter: world.at[role],
    topics: [id(signature), ...args.slice(0, indexed).map((address) => coder.encode(["address"], [address]))],
    data: coder.encode(types.slice(indexed), args.slice(indexed)),
  };
}

const CHECKS = {
  "runtime-code": (world) => {
    for (const role of ROLES) {
      const same = world.deployedCode[role] === artifacts[role].deployedBytecode.object;
      assert.ok(same, `the code deployed for ${role} differs from its deployedBytecode.object`);
    }
  },
  "method-identifiers": () => {
    for (const role of ROLES) {
      const fromAbi = {};
      new Interface(artifacts[role].abi).forEachFunction((f) => (fromAbi[f.format("sighash")] = f.selector.slice(2)));
      assert.deepEqual({ ...artifacts[role].methodIdentifiers }, fromAbi, `methodIdentifiers of ${role}`);
    }
  },
  "function-abi": () => {
    for (const role of ["X", "Y", "P"]) {
      const { fragments } = new Interface(artifacts[role].abi);
      const seen = fragments.filter(({ type }) => type !== "event" && type !== "error").map((f) => {
        const [name, outputs] = [f.type === "function" ? f.name : f.type, (f.outputs ?? []).map((o) => o.type)];
        const mutability = f.type === "function" ? f.stateMutability : f.payable ? "payable" : "nonpayable";
        return `${name}(${f.inputs.map((i) => i.type)}) ${mutability}${outputs.length ? ` returns (${outputs})` : ""}`;
      });
      assert.deepEqual(seen.sort(), FUNCTIONS[role === "P" ? "pool" : "token"].toSorted(), `functions of ${role}`);
    }
  },
  outcomes: (world) => {
    let before;
    for (const { name, expected, seen } of world.steps) {
      assert.equal(seen.ok, expected.ok, `${name}: status`);
      assert.equal(seen.output, expected.output, `${name}: raw output`);
      if (expected.reserves) {
        assert.equal(seen.state.views.reserves, uints(...expected.reserves), `${name}: reserves`);
        assert.deepEqual(seen.state.views.balancesOfPool, (expected.held ?? expected.reserves).map((r) => uints(r)), `${name}: pool balances`);
      }
      if (expected.unchanged) assert.deepEqual(seen.state, before, `${name}: no surviving write`);
      before = seen.state;
    }
    const { storage, views } = before;
    assert.equal(views.balancesOfA[0], uints(SUPPLY - 1000n - 100n - 100n - 100n - 100n), "A's final X");
    assert.equal(views.balancesOfA[1], uints(SUPPLY - 10000n + 906n - 1n - 1000n + 921n), "A's final Y");
    assert.equal(storage["X.balance[b]"].word, word(108n), "B's final X");
    assert.equal(storage["Y.balance[b]"].word, word(0n), "B's final Y");
  },
  "inner-calls": (world) => {
    for (const { name, expected, seen } of world.steps.filter((s) => s.expected.calls)) {
      const wanted = expected.calls.map(([role, signature, types, args, ok]) => ({
        type: "CALL", to: world.at[role], input: id(signature).slice(0, 10) + coder.encode(types, args).slice(2),
        output: ok ? uints(1n) : "0x", ok,
      }));
      assert.deepEqual(seen.calls, wanted, `${name}: the pool's calls`);
    }
  },
  "raw-logs": (world) => {
    for (const { name, expected, seen } of world.steps) {
      assert.deepEqual(seen.logs, expected.logs.map((log) => expectedRawLog(world, log)), `${name}: logs`);
    }
  },
  "decoded-events": (world) => {
    for (const { name, expected, seen } of world.steps) {
      const decoded = seen.logs.map((log) => {
        const role = roleAt(world, log.emitter);
        const parsed = world.contracts[role].interface.parseLog(log);
        assert.ok(parsed, `${name}: the ABI of ${role} does not know topic ${log.topics[0]}`);
        const { inputs } = parsed.fragment;
        return [role, parsed.name, inputs.map((i) => i.name), inputs.map((i) => i.type), ...parsed.args.toArray().map(lower)];
      });
      const wanted = expected.logs.map(([role, event, ...args]) => {
        const { signature, names } = EVENTS[event];
        return [role, event, names, signature.slice(event.length + 1, -1).split(","), ...args.map(lower)];
      });
      assert.deepEqual(decoded, wanted, `${name}: decoded events`);
    }
  },
  "decoded-error": (world) => {
    const decode = (name) => {
      const parsed = world.contracts.ROUTER.interface.parseError(step(world, name).seen.output);
      assert.ok(parsed, `${name}: the Router's ABI does not know the revert's selector`);
      return [parsed.name, ...parsed.args.toArray().map(lower)];
    };
    assert.deepEqual(decode("router explains the 907 refusal"), ["SwapFailed", world.at.P, "0x"]);
    assert.deepEqual(decode("router abandons a completed swap"), ["Abandoned", 906n]);
  },
  "storage-layout": async (world) => {
    const load = async (role, slot) => BigInt(await provider.send("eth_getStorageAt", [world.at[role], slot, "latest"]));
    const layout = (role) => artifacts[role].storageLayout;
    // Both pools give their fields the same names.
    const fields = Object.fromEntries(layout("P").storage.map((f) => [f.label, f]));
    const plain = { tokenX: world.at.X, tokenY: world.at.Y, reserveX: 1092n, reserveY: 9174n, totalShares: 1000n };
    assert.deepEqual(Object.keys(fields).sort(), [...Object.keys(plain), "sharesOf"].sort(), "the pool's fields");
    for (const [label, value] of Object.entries(plain)) {
      assert.equal(await load("P", toBeHex(fields[label].slot, 32)), BigInt(value), `${label} at its reported slot`);
    }
    // The two languages name the token's fields differently, so a mapping is found by its reported type: each contract
    // has exactly one mapping(address => uint256).
    const root = (role, wanted) => {
      const { storage, types } = layout(role);
      const found = storage.filter(({ type }) => types[type].label === wanted);
      assert.equal(found.length, 1, `${role} reports one ${wanted}`);
      assert.equal(types[found[0].type].encoding, "mapping");
      return found[0];
    };
    const balance = async (role) => {
      const { slot, label } = root(role, "mapping(address => uint256)");
      (local.fields[role] ??= {}).label = label;
      return load(role, mapSlot(world.a, slot));
    };
    assert.equal(await balance("P"), 1000n, "sharesOf[a] at its reported slot");
    assert.equal(await balance("X"), SUPPLY - 1400n, "balanceOf[a] of X at its reported slot");
    assert.equal(await balance("Y"), SUPPLY - 9174n, "balanceOf[a] of Y at its reported slot");
    const { slot } = root("X", "mapping(address => mapping(address => uint256))");
    assert.equal(await load("X", allowanceSlot(world.at.ROUTER, world.at.P, slot)), 100n, "allowance[router][pool] of X at its reported slot");
  },
  "source-map": async (world) => {
    const locate = async (name) => {
      const options = { disableStorage: true, disableMemory: true, disableStack: true };
      const { structLogs } = await provider.send("debug_traceTransaction", [step(world, name).hash, options]);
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
const checks = {};
const observations = [];
let worlds = [];
try {
  worlds = [await run(true), await run(false)];
  checks.scenario = { ok: true };
} catch (error) {
  checks.scenario = { ok: false, error: error.shortMessage ?? error.message };
}
for (const world of worlds) {
  observations.push({
    order: world.order,
    addresses: { zero: ZeroAddress, a: world.a.toLowerCase(), b: world.b.toLowerCase(), ...world.at },
    creationLogs: world.creation,
    steps: world.steps.map(({ name, seen }) => ({ name, ...seen })),
  });
}
for (const [name, check] of Object.entries(CHECKS)) {
  try {
    assert.ok(worlds.length, "the scenario did not complete");
    for (const world of worlds) await check(world);
    checks[name] = { ok: true };
  } catch (error) {
    checks[name] = { ok: false, error: (error.shortMessage ?? error.message).split("\n")[0] };
  }
}
writeFileSync(env("COMPAT_OUT"), JSON.stringify({ schema: "barchan.compat-client/1", checks, local, observations }, null, 1) + "\n");
const failed = Object.entries(checks).filter(([, c]) => !c.ok);
for (const [name, { error }] of failed) console.error(`${name}: ${error}`);
if (local.failure) console.log(`907 fails at ${local.failure.file}:${local.failure.line}: ${local.failure.sourceLine}`);
provider.destroy();
process.exit(failed.length ? 1 : 0);
