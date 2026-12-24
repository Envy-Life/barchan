// What the drop-in clients share: a loopback node, contracts deployed from their artifacts, one recorded observation for
// each step of a scenario, and the checks that need nothing but the artifacts and those records.
import assert from "node:assert/strict";
import { readFileSync, writeFileSync } from "node:fs";
import { setTimeout as sleep } from "node:timers/promises";
import { AbiCoder, Contract, ContractFactory, Interface, JsonRpcProvider, ZeroAddress, id, keccak256, toBeHex } from "ethers";

const env = (name) => process.env[name] || assert.fail(`${name} is not set`);
const rpc = env("COMPAT_RPC");
assert.equal(new URL(rpc).hostname, "127.0.0.1", "only a loopback node");

export const provider = new JsonRpcProvider(rpc, 31337, { staticNetwork: true, cacheTimeout: -1, batchStallTime: 0, pollingInterval: 5 });
export const coder = AbiCoder.defaultAbiCoder();
const GAS = 6_000_000n;
export const word = (value) => toBeHex(value, 32);
/** Where a mapping keeps `key`, an address or a number, both of which fill a word from the right. */
export const mapSlot = (key, root) => keccak256(uints(key, root));
export const allowanceSlot = (owner, spender, root) => mapSlot(spender, mapSlot(owner, root));
export const uints = (...values) => coder.encode(values.map(() => "uint256"), values);
/** The revert data of a Solidity recipient that refuses with the reason "closed". */
export const CLOSED = id("Error(string)").slice(0, 10) + coder.encode(["string"], ["closed"]).slice(2);
export const lower = (value) => (typeof value === "string" ? value.toLowerCase() : value);
/** The artifact that COMPAT_<role> names. */
export const readArtifact = (role) => JSON.parse(readFileSync(env(`COMPAT_${role}`), "utf8"));

/**
 * The functions and constructors that the callers rely on, without parameter names, which may differ. A constructor is
 * always listed, even if the ABI has none.
 */
export const FUNCTIONS = {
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

export const EVENTS = {
  Transfer: { signature: "Transfer(address,address,uint256)", names: ["from", "to", "value"], indexed: 2 },
  Approval: { signature: "Approval(address,address,uint256)", names: ["owner", "spender", "value"], indexed: 2 },
  Swap: { signature: "Swap(address,uint256,uint256,bool)", names: ["trader", "amountIn", "amountOut", "xForY"], indexed: 1 },
  Deposit: { signature: "Deposit(address,uint256,uint256,uint256)", names: ["provider", "shares", "amountX", "amountY"], indexed: 1 },
  Withdraw: { signature: "Withdraw(address,uint256,uint256,uint256)", names: ["provider", "shares", "amountX", "amountY"], indexed: 1 },
};

/** One deployment of every role on the node, and what each step of a scenario observed. */
export class World {
  at = {};
  contracts = {};
  creation = [];
  deployedCode = {};
  steps = [];
  /** The storage words that every step reads, as [name, role, slot]. */
  words = [];
  /** The views that every step reads. Requests made together reach the node in one batch. */
  observe = async () => ({});

  constructor(artifacts, deployer) {
    this.artifacts = artifacts;
    this.deployer = deployer;
  }

  async deploy(role, ...args) {
    const { abi, bytecode } = this.artifacts[role];
    const contract = await new ContractFactory(abi, bytecode.object, this.deployer).deploy(...args, { gasLimit: GAS });
    const receipt = await receiptOf(contract.deploymentTransaction().hash);
    assert.equal(receipt.status, "0x1", `${role} deploys`);
    this.at[role] = receipt.contractAddress;
    this.contracts[role] = new Contract(await contract.getAddress(), abi, provider);
    this.creation.push(...receipt.logs.map(rawLog));
    this.deployedCode[role] = await provider.send("eth_getCode", [this.at[role], "latest"]);
  }

  /** Reads the supply, and each balance and allowance between the accounts of `who`, at the slots RFC 0007 fixes. */
  watchToken(role, who, spenders) {
    this.words.push([`${role}.supply`, role, word(0)]);
    for (const [name, address] of Object.entries(who)) {
      this.words.push([`${role}.balance[${name}]`, role, mapSlot(address, 1)]);
      for (const spender of spenders) {
        this.words.push([`${role}.allowance[${name}][${spender}]`, role, allowanceSlot(address, who[spender], 2)]);
      }
    }
  }

  async state() {
    const read = async ([name, role, slot]) => [name, { slot, word: await provider.send("eth_getStorageAt", [this.at[role], slot, "latest"]) }];
    const wei = async (role) => [role, await provider.send("eth_getBalance", [this.at[role], "latest"])];
    const [words, views, held] = await Promise.all([
      Promise.all(this.words.map(read)), this.observe(), Promise.all(Object.keys(this.at).map(wei)),
    ]);
    return { storage: Object.fromEntries(words), views, wei: Object.fromEntries(held) };
  }

  /** The root of each contract's whole storage, which covers the slots that nobody thought to read. Both languages
      lay out every contract here alike, so the roots are compared between bindings too. */
  async roots() {
    const root = async (role) => [role, (await provider.send("eth_getProof", [this.at[role], [], "latest"])).storageHash];
    return Object.fromEntries(await Promise.all(Object.keys(this.at).map(root)));
  }

  /** The exact bytes that a call returns or reverts with, or the node's words for an exceptional halt. */
  async raw(from, role, method, args) {
    const tx = { to: this.at[role], data: this.contracts[role].interface.encodeFunctionData(method, args) };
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
  view = (role, method, ...args) => this.raw(null, role, method, args);

  /** `expected` is { ok, output, logs: [[role, event, ...args]], unchanged, calls } and what the scenario adds. A call is
      [role, signature, args, result], or ends in null and the revert data if it fails. */
  async act(name, from, role, method, args, expected, overrides = {}) {
    const output = await this.raw(from, role, method, args);
    const tx = await this.contracts[role].getFunction(method).populateTransaction(...args, { gasLimit: GAS, ...overrides });
    // Unlike `send`, this doesn't ask for the block number and the transaction too.
    const hash = await from.sendUncheckedTransaction(tx);
    const receipt = await receiptOf(hash);
    const [state, roots] = await Promise.all([this.state(), this.roots()]);
    const seen = { ok: receipt.status === "0x1", output, logs: receipt.logs.map(rawLog), state, roots };
    if (expected.calls) seen.calls = await innerCalls(hash);
    this.steps.push({ name, hash, expected, seen });
  }

  approve(owner, name, token, spender, amount) {
    return this.act(`${name} approves ${amount} ${token} for ${spender}`, owner, token, "approve", [this.at[spender], amount], {
      ok: true, output: uints(1n), logs: [[token, "Approval", owner.address, this.at[spender], amount]],
    });
  }

  step(name) {
    return this.steps.find((s) => s.name === name) ?? assert.fail(`no step '${name}'`);
  }
  roleAt(address) {
    return Object.keys(this.at).find((r) => this.at[r] === address.toLowerCase()) ?? assert.fail(`no artifact for ${address}`);
  }
}

const rawLog = (log) => ({ emitter: log.address, topics: log.topics, data: log.data });

/** What the called contract itself called, in order, and how each call ended. */
async function innerCalls(hash) {
  const { calls = [] } = await provider.send("debug_traceTransaction", [hash, { tracer: "callTracer" }]);
  return calls.map(({ type, to, input, output, error }) => ({ type, to, input, output: output ?? "0x", ok: !error }));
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

/** A program cannot name a field `caller`, which means the caller there, so its field is `caller_`. */
const plainName = (name) => (name === "caller_" ? "caller" : name);
const typesOf = (signature) => signature.slice(signature.indexOf("(") + 1, -1).split(",");

/**
 * The checks of any scenario. `functions` gives the functions of a role, or nothing for a role whose interface is not
 * under test. `events` describes an event, under `<role>.<event>` where one contract's event differs from another's of
 * the same name. `outcome` checks what the scenario added to the step's expectation.
 */
export function sharedChecks(artifacts, { functions, events, outcome = () => {}, final = () => {} }) {
  const eventOf = (role, event) => events[`${role}.${event}`] ?? events[event];
  return {
    "runtime-code": (world) => {
      for (const [role, code] of Object.entries(world.deployedCode)) {
        const { object, immutableReferences = {} } = artifacts[role].deployedBytecode;
        // solc writes zeros where creation puts an immutable. Every other byte must be the artifact's.
        let seen = code;
        for (const { start, length } of Object.values(immutableReferences).flat()) {
          seen = seen.slice(0, 2 + 2 * start) + "00".repeat(length) + seen.slice(2 + 2 * (start + length));
        }
        assert.ok(seen === object, `the code deployed for ${role} differs from its deployedBytecode.object`);
      }
    },
    "method-identifiers": () => {
      for (const [role, { abi, methodIdentifiers }] of Object.entries(artifacts)) {
        const fromAbi = {};
        new Interface(abi).forEachFunction((f) => (fromAbi[f.format("sighash")] = f.selector.slice(2)));
        assert.deepEqual({ ...methodIdentifiers }, fromAbi, `methodIdentifiers of ${role}`);
      }
    },
    "function-abi": () => {
      for (const [role, { abi }] of Object.entries(artifacts)) {
        if (!functions(role)) continue;
        // solc leaves a constructor without parameters out of the ABI unless it is written, and ethers fills it in.
        const { fragments, deploy } = new Interface(abi);
        const seen = [deploy, ...fragments.filter(({ type }) => !["event", "error", "constructor"].includes(type))].map((f) => {
          const [name, outputs] = [f.type === "function" ? f.name : f.type, (f.outputs ?? []).map((o) => o.type)];
          const mutability = f.type === "function" ? f.stateMutability : f.payable ? "payable" : "nonpayable";
          return `${name}(${f.inputs.map((i) => i.type)}) ${mutability}${outputs.length ? ` returns (${outputs})` : ""}`;
        });
        assert.deepEqual(seen.sort(), functions(role).toSorted(), `functions of ${role}`);
      }
    },
    outcomes: (world) => {
      let before;
      for (const step of world.steps) {
        const { name, expected, seen } = step;
        assert.equal(seen.ok, expected.ok, `${name}: status`);
        assert.equal(seen.output, expected.output, `${name}: raw output`);
        outcome(world, step);
        if (expected.unchanged) {
          assert.deepEqual(seen.state, before.seen.state, `${name}: no surviving write`);
          assert.deepEqual(seen.roots, before.seen.roots, `${name}: no surviving write in any slot`);
        } else if (before) {
          assert.notDeepEqual(seen.roots, before.seen.roots, `${name}: the storage roots show the step's own writes`);
        }
        before = step;
      }
      final(world, before.seen.state);
    },
    "inner-calls": (world) => {
      for (const { name, expected, seen } of world.steps.filter((s) => s.expected.calls)) {
        const wanted = expected.calls.map(([role, signature, args, result, reason]) => ({
          type: signature.startsWith("view ") ? "STATICCALL" : "CALL",
          to: world.at[role],
          input: id(signature.replace("view ", "")).slice(0, 10) + (args.length ? coder.encode(typesOf(signature), args).slice(2) : ""),
          output: result ?? reason ?? "0x",
          ok: result !== null,
        }));
        assert.deepEqual(seen.calls, wanted, `${name}: the called contract's own calls`);
      }
    },
    "raw-logs": (world) => {
      const encode = ([role, event, ...args]) => {
        const { signature, indexed } = eventOf(role, event);
        const types = typesOf(signature);
        return {
          emitter: world.at[role],
          topics: [id(signature), ...args.slice(0, indexed).map((arg, i) => coder.encode([types[i]], [arg]))],
          data: coder.encode(types.slice(indexed), args.slice(indexed)),
        };
      };
      for (const { name, expected, seen } of world.steps) {
        assert.deepEqual(seen.logs, expected.logs.map(encode), `${name}: logs`);
      }
    },
    "decoded-events": (world) => {
      for (const { name, expected, seen } of world.steps) {
        const decoded = seen.logs.map((log) => {
          const role = world.roleAt(log.emitter);
          const parsed = world.contracts[role].interface.parseLog(log);
          assert.ok(parsed, `${name}: the ABI of ${role} does not know topic ${log.topics[0]}`);
          const { inputs } = parsed.fragment;
          return [role, parsed.name, inputs.map((i) => plainName(i.name)), inputs.map((i) => i.type), ...parsed.args.toArray(true).map(lower)];
        });
        const wanted = expected.logs.map(([role, event, ...args]) => {
          const { signature, names } = eventOf(role, event);
          return [role, event, names, typesOf(signature), ...args.map(lower)];
        });
        assert.deepEqual(decoded, wanted, `${name}: decoded events`);
      }
    },
  };
}

/**
 * The entry of the only field of this type in the artifact's storage layout. The two languages name some fields
 * differently, so a mapping is found by its reported type.
 */
export function onlyField(artifact, role, wanted) {
  const { storage, types } = artifact.storageLayout;
  const found = storage.filter(({ type }) => types[type].label === wanted);
  assert.equal(found.length, 1, `${role} reports one ${wanted}`);
  assert.equal(types[found[0].type].encoding, "mapping");
  return found[0];
}

export const load = async (world, role, slot) => BigInt(await provider.send("eth_getStorageAt", [world.at[role], slot, "latest"]));

/**
 * Plays every scenario, runs every check on every world and writes one JSON result to COMPAT_OUT. `local` holds facts
 * about one implementation, which may differ between bindings and are never compared. Exits 1 if any check fails.
 */
export async function report(scenarios, checks, local) {
  const results = {};
  const worlds = [];
  try {
    for (const play of scenarios) worlds.push(await play());
    results.scenario = { ok: true };
  } catch (error) {
    results.scenario = { ok: false, error: error.shortMessage ?? error.message };
  }
  const observations = worlds.map((world) => ({
    order: world.order,
    addresses: { zero: ZeroAddress, ...world.accounts, ...world.at },
    creationLogs: world.creation,
    steps: world.steps.map(({ name, seen }) => ({ name, ...seen })),
  }));
  for (const [name, check] of Object.entries(checks)) {
    try {
      assert.ok(results.scenario.ok, "the scenario did not complete");
      for (const world of worlds) await check(world);
      results[name] = { ok: true };
    } catch (error) {
      results[name] = { ok: false, error: (error.shortMessage ?? error.message).split("\n")[0] };
    }
  }
  writeFileSync(env("COMPAT_OUT"), JSON.stringify({ schema: "barchan.compat-client/1", checks: results, local, observations }, null, 1) + "\n");
  const failed = Object.entries(results).filter(([, c]) => !c.ok);
  for (const [name, { error }] of failed) console.error(`${name}: ${error}`);
  provider.destroy();
  process.exitCode = failed.length ? 1 : 0;
}
