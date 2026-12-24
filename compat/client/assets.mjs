// The RFC 0036 multi-asset client: ethers moves ERC-1155 assets, one and several at a time, between accounts and Solidity
// recipients. It takes what it knows about the two contracts from the artifacts named by COMPAT_T and COMPAT_RECEIVER.
// Expected values come from EIP-1155 and RFC 0036 and are written here by hand.
//
//   COMPAT_T=… COMPAT_RECEIVER=… COMPAT_RPC=http://127.0.0.1:8545 COMPAT_OUT=… node assets.mjs
import assert from "node:assert/strict";
import { ZeroAddress, id as hash, keccak256 } from "ethers";
import { CLOSED, World, coder, load, mapSlot, onlyField, provider, readArtifact, report, sharedChecks, uints } from "./world.mjs";

const receiver = readArtifact("RECEIVER");
// One recipient accepts, one gives a batch the answer for a single transfer and one reverts.
const artifacts = { T: readArtifact("T"), GOOD: receiver, SINGLE: receiver, CLOSED: receiver };

const FUNCTIONS = [
  "constructor() nonpayable",
  "balanceOf(address,uint256) view returns (uint256)",
  "balanceOfBatch(address[],uint256[]) view returns (uint256[])",
  "balances(uint256,address) view returns (uint256)",
  "isApprovedForAll(address,address) view returns (bool)",
  "mint(address,uint256,uint256) nonpayable",
  "safeBatchTransferFrom(address,address,uint256[],uint256[],bytes) nonpayable",
  "safeTransferFrom(address,address,uint256,uint256,bytes) nonpayable",
  "setApprovalForAll(address,bool) nonpayable",
  "supportsInterface(bytes4) pure returns (bool)",
];
const EVENTS = {
  TransferSingle: { signature: "TransferSingle(address,address,address,uint256,uint256)", names: ["operator", "from", "to", "id", "value"], indexed: 3 },
  TransferBatch: { signature: "TransferBatch(address,address,address,uint256[],uint256[])", names: ["operator", "from", "to", "ids", "values"], indexed: 3 },
  ApprovalForAll: { signature: "ApprovalForAll(address,address,bool)", names: ["account", "operator", "approved"], indexed: 2 },
  Received: { signature: "Received(address,address,uint256,uint256,bytes)", names: ["operator", "from", "id", "value", "data"], indexed: 0 },
  Saw: { signature: "Saw(address,uint256)", names: ["token", "held"], indexed: 0 },
  BatchReceived: { signature: "BatchReceived(address,address,uint256[],uint256[],bytes)", names: ["operator", "from", "ids", "values", "data"], indexed: 0 },
  SawBatch: { signature: "SawBatch(address,uint256[])", names: ["token", "held"], indexed: 0 },
};
const ACCEPTED = "0xf23a6e61";
const BATCH_ACCEPTED = "0xbc197c81";
const IDS = [1n, 2n, 3n];
const list = (values) => coder.encode(["uint256[]"], [values]);
const bytes4 = (value) => coder.encode(["bytes4"], [value]);
const short = (...args) => hash("InsufficientBalance(uint256,uint256,uint256)").slice(0, 10) + uints(...args).slice(2);

async function run() {
  const [issuer, a, b] = await Promise.all([0, 1, 2].map((i) => provider.getSigner(i)));
  const world = new World(artifacts, issuer);
  const { at } = world;
  world.accounts = { a: a.address.toLowerCase(), b: b.address.toLowerCase() };
  await world.deploy("T");
  await world.deploy("GOOD", ACCEPTED, BATCH_ACCEPTED);
  await world.deploy("SINGLE", ACCEPTED, ACCEPTED);
  await world.deploy("CLOSED", "0x00000000", "0x00000000");

  const holders = [a.address, b.address, at.GOOD].flatMap((who) => IDS.map((id) => [who, id]));
  world.observe = async () => {
    const view = (method, ...args) => world.view("T", method, ...args);
    const [batch, single, uneven, operator, interfaces] = await Promise.all([
      view("balanceOfBatch", holders.map(([who]) => who), holders.map(([, id]) => id)),
      Promise.all(holders.map(([who, id]) => view("balanceOf", who, id))),
      view("balanceOfBatch", [a.address], [1n, 2n]),
      view("isApprovedForAll", a.address, b.address),
      Promise.all(["0x01ffc9a7", "0xd9b67a26", "0xffffffff"].map((id) => view("supportsInterface", id))),
    ]);
    return { batch, single, uneven, operator, interfaces };
  };

  // `held` gives what a, b and GOOD hold of the assets 1, 2 and 3.
  const done = (logs, more) => ({ ok: true, output: "0x", logs, ...more });
  const refused = (output, calls) => ({ ok: false, output, logs: [], unchanged: true, calls });
  const act = (name, from, method, args, expected) => world.act(name, from, "T", method, args, expected);
  const move = (name, from, to, id, value, data, expected) => act(name, from, "safeTransferFrom", [a.address, to, id, value, data], expected);
  const moveBatch = (name, from, to, ids, values, data, expected) =>
    act(name, from, "safeBatchTransferFrom", [a.address, to, ids, values, data], expected);
  const asked = (role, operator, id, value, data, ...result) =>
    [[role, "onERC1155Received(address,address,uint256,uint256,bytes)", [operator.address, a.address, id, value, data], ...result]];
  const askedBatch = (role, operator, ids, values, data, ...result) =>
    [[role, "onERC1155BatchReceived(address,address,uint256[],uint256[],bytes)", [operator.address, a.address, ids, values, data], ...result]];

  for (const id of IDS) {
    await act(`mint asset ${id}`, issuer, "mint", [a.address, id, 10n * id], done([["T", "TransferSingle", issuer.address, ZeroAddress, a.address, id, 10n * id]]));
  }
  await act("mint without the right", a, "mint", [a.address, 1n, 1n], refused("0x"));

  // Everything that a batch can fail on. The recipient is asked only when every item has moved.
  await moveBatch("the middle item fails", a, at.GOOD, IDS, [4n, 21n, 5n], "0x", refused(short(2n, 20n, 21n), []));
  await moveBatch("a repeated asset runs out", a, at.GOOD, [1n, 1n], [6n, 6n], "0x", refused(short(1n, 4n, 6n), []));
  await moveBatch("fewer values than assets", a, at.GOOD, IDS, [4n, 20n], "0x", refused("0x", []));
  await moveBatch("the answer for a single transfer", a, at.SINGLE, IDS, [4n, 20n, 5n], "0xc0de",
    refused("0x", askedBatch("SINGLE", a, IDS, [4n, 20n, 5n], "0xc0de", bytes4(ACCEPTED))));
  await moveBatch("a recipient that reverts", a, at.CLOSED, IDS, [4n, 20n, 5n], "0xc0de",
    refused(CLOSED, askedBatch("CLOSED", a, IDS, [4n, 20n, 5n], "0xc0de", null, CLOSED)));

  await moveBatch("a batch", a, at.GOOD, IDS, [4n, 20n, 5n], "0xc0de01", done([
    ["T", "TransferBatch", a.address, a.address, at.GOOD, IDS, [4n, 20n, 5n]],
    ["GOOD", "BatchReceived", a.address, a.address, IDS, [4n, 20n, 5n], "0xc0de01"], ["GOOD", "SawBatch", at.T, [4n, 20n, 5n]],
  ], { held: [6n, 0n, 25n, 0n, 0n, 0n, 4n, 20n, 5n], calls: askedBatch("GOOD", a, IDS, [4n, 20n, 5n], "0xc0de01", bytes4(BATCH_ACCEPTED)) }));
  await moveBatch("an empty batch", a, at.GOOD, [], [], "0x", done([
    ["T", "TransferBatch", a.address, a.address, at.GOOD, [], []], ["GOOD", "BatchReceived", a.address, a.address, [], [], "0x"], ["GOOD", "SawBatch", at.T, []],
  ], { unchanged: true, calls: askedBatch("GOOD", a, [], [], "0x", bytes4(BATCH_ACCEPTED)) }));

  await move("one asset", a, at.GOOD, 1n, 3n, "0xc0de02", done([
    ["T", "TransferSingle", a.address, a.address, at.GOOD, 1n, 3n], ["GOOD", "Received", a.address, a.address, 1n, 3n, "0xc0de02"], ["GOOD", "Saw", at.T, 7n],
  ], { held: [3n, 0n, 25n, 0n, 0n, 0n, 7n, 20n, 5n], calls: asked("GOOD", a, 1n, 3n, "0xc0de02", bytes4(ACCEPTED)) }));
  await move("one asset, refused", a, at.CLOSED, 1n, 1n, "0x", refused(CLOSED, asked("CLOSED", a, 1n, 1n, "0x", null, CLOSED)));
  await move("a contract without the callback", a, at.T, 1n, 1n, "0x", refused("0x", asked("T", a, 1n, 1n, "0x", null)));

  // An operator moves assets to an ordinary account, which is not called. Once revoked, it can move no more.
  await move("b moves without the right", b, b.address, 1n, 1n, "0x", refused("0x", []));
  await act("a trusts b", a, "setApprovalForAll", [b.address, true], done([["T", "ApprovalForAll", a.address, b.address, true]], { operator: 1n }));
  await moveBatch("the operator moves a batch", b, b.address, [3n, 1n], [5n, 1n], "0xc0de",
    done([["T", "TransferBatch", b.address, a.address, b.address, [3n, 1n], [5n, 1n]]], { held: [2n, 0n, 20n, 1n, 0n, 5n, 7n, 20n, 5n], calls: [] }));
  await act("a revokes b", a, "setApprovalForAll", [b.address, false], done([["T", "ApprovalForAll", a.address, b.address, false]], { operator: 0n }));
  await move("the revoked operator moves one", b, b.address, 1n, 1n, "0x", refused("0x", []));
  await moveBatch("the revoked operator moves a batch", b, b.address, [3n, 1n], [1n, 1n], "0x", refused("0x", []));

  await move("one asset to an account", a, b.address, 1n, 1n, "0xc0de",
    done([["T", "TransferSingle", a.address, a.address, b.address, 1n, 1n]], { held: [1n, 0n, 20n, 2n, 0n, 5n, 7n, 20n, 5n], calls: [] }));
  await move("more than is left", a, b.address, 1n, 2n, "0x", refused(short(1n, 1n, 2n), []));
  // Left in place for the storage check.
  await act("b trusts a", b, "setApprovalForAll", [a.address, true], done([["T", "ApprovalForAll", b.address, a.address, true]], { operator: 0n }));
  return world;
}

const CHECKS = {
  ...sharedChecks(artifacts, {
    functions: (role) => role === "T" && FUNCTIONS,
    events: EVENTS,
    outcome: (_, { name, expected, seen: { state: { views } } }) => {
      if (expected.held) {
        assert.equal(views.batch, list(expected.held), `${name}: balances in one call`);
        assert.deepEqual(views.single, expected.held.map((n) => uints(n)), `${name}: balances`);
      }
      if (expected.operator !== undefined) assert.equal(views.operator, uints(expected.operator), `${name}: operator`);
    },
    final: (_, { views }) => {
      assert.equal(views.uneven, "0x", "one account and two assets are refused");
      assert.deepEqual(views.interfaces, [uints(1n), uints(1n), uints(0n)], "ERC-165, ERC-1155 and not 0xffffffff");
    },
  }),
  "decoded-error": (world) => {
    const decode = (name) => {
      const parsed = world.contracts.T.interface.parseError(world.step(name).seen.output);
      assert.ok(parsed, `${name}: the ABI does not know the revert's selector`);
      return [parsed.name, parsed.fragment.inputs.map((i) => i.name), ...parsed.args.toArray()];
    };
    const names = ["id", "available", "required"];
    assert.deepEqual(decode("the middle item fails"), ["InsufficientBalance", names, 2n, 20n, 21n]);
    assert.deepEqual(decode("a repeated asset runs out"), ["InsufficientBalance", names, 1n, 4n, 6n]);
    assert.deepEqual(decode("more than is left"), ["InsufficientBalance", names, 1n, 1n, 2n]);
  },
  "storage-layout": async (world) => {
    const { a, b } = world.accounts;
    const { slot } = onlyField(artifacts.T, "T", "mapping(uint256 => mapping(address => uint256))");
    assert.equal(await load(world, "T", mapSlot(a, mapSlot(3n, slot))), 20n, "asset 3 of a at its reported slot");
    const operators = onlyField(artifacts.T, "T", "mapping(address => mapping(address => bool))").slot;
    assert.equal(await load(world, "T", mapSlot(a, mapSlot(b, operators))), 1n, "the operator a of b at its reported slot");
  },
};

await report([run], CHECKS, { codeHashes: { T: keccak256(artifacts.T.deployedBytecode.object) } });
