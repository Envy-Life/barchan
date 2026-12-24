// The RFC 0036 collectible client: ethers moves ERC-721 tokens between accounts and Solidity recipients. It takes what it
// knows about the two contracts from the artifacts named by COMPAT_T and COMPAT_RECEIVER. Expected values come from
// EIP-721 and are written here by hand.
//
//   COMPAT_T=… COMPAT_RECEIVER=… COMPAT_RPC=http://127.0.0.1:8545 COMPAT_OUT=… node collectible.mjs
import assert from "node:assert/strict";
import { ZeroAddress, keccak256 } from "ethers";
import { CLOSED, World, coder, load, mapSlot, onlyField, provider, readArtifact, report, sharedChecks, uints } from "./world.mjs";

const receiver = readArtifact("RECEIVER");
// One recipient accepts, one gives another answer and one reverts.
const artifacts = { T: readArtifact("T"), GOOD: receiver, WRONG: receiver, CLOSED: receiver };

const FUNCTIONS = [
  "constructor() nonpayable",
  "approve(address,uint256) nonpayable",
  "balanceOf(address) view returns (uint256)",
  "getApproved(uint256) view returns (address)",
  "isApprovedForAll(address,address) view returns (bool)",
  "mint(address,uint256) nonpayable",
  "ownerOf(uint256) view returns (address)",
  "safeTransferFrom(address,address,uint256) nonpayable",
  "safeTransferFrom(address,address,uint256,bytes) nonpayable",
  "setApprovalForAll(address,bool) nonpayable",
  "supportsInterface(bytes4) pure returns (bool)",
  "transferFrom(address,address,uint256) nonpayable",
];
const EVENTS = {
  Transfer: { signature: "Transfer(address,address,uint256)", names: ["from", "to", "tokenId"], indexed: 3 },
  Approval: { signature: "Approval(address,address,uint256)", names: ["owner", "approved", "tokenId"], indexed: 3 },
  ApprovalForAll: { signature: "ApprovalForAll(address,address,bool)", names: ["owner", "operator", "approved"], indexed: 2 },
  Received: { signature: "Received(address,address,address,uint256,bytes)", names: ["token", "operator", "from", "id", "data"], indexed: 0 },
  Saw: { signature: "Saw(address,address,uint256)", names: ["owner", "approved", "held"], indexed: 0 },
};
const SAFE = "safeTransferFrom(address,address,uint256)";
const SAFE_WITH_DATA = "safeTransferFrom(address,address,uint256,bytes)";
const CALLBACK = "onERC721Received(address,address,uint256,bytes)";
const ACCEPTED = "0x150b7a02";
const IDS = [7n, 8n, 9n];
const address = (value) => coder.encode(["address"], [value]);
const bytes4 = (value) => coder.encode(["bytes4"], [value]);

async function run() {
  const [issuer, a, b, c] = await Promise.all([0, 1, 2, 3].map((i) => provider.getSigner(i)));
  const world = new World(artifacts, issuer);
  const { at } = world;
  world.accounts = { a: a.address.toLowerCase(), b: b.address.toLowerCase(), c: c.address.toLowerCase() };
  await world.deploy("T");
  await world.deploy("GOOD", ACCEPTED);
  await world.deploy("WRONG", "0xdeadbeef");
  await world.deploy("CLOSED", "0x00000000");

  world.observe = async () => {
    const all = (method, lists) => Promise.all(lists.map((args) => world.view("T", method, ...args)));
    const [owners, approved, counts, operator, interfaces] = await Promise.all([
      all("ownerOf", IDS.map((id) => [id])),
      all("getApproved", IDS.map((id) => [id])),
      all("balanceOf", [[a.address], [b.address], [at.GOOD]]),
      world.view("T", "isApprovedForAll", a.address, c.address),
      all("supportsInterface", [["0x01ffc9a7"], ["0x80ac58cd"], ["0xffffffff"]]),
    ]);
    return { owners, approved, counts, operator, interfaces };
  };

  // `tokens` gives the owner and the approved account of each token, and `counts` what a, b and GOOD hold.
  const none = ZeroAddress;
  const done = (logs, more) => ({ ok: true, output: "0x", logs, ...more });
  const refused = (output, calls) => ({ ok: false, output, logs: [], unchanged: true, calls });
  const act = (name, from, method, args, expected) => world.act(name, from, "T", method, args, expected);
  const moved = (from, to, id) => ["T", "Transfer", from, to, id];

  for (const id of IDS) await act(`mint ${id}`, issuer, "mint", [a.address, id], done([moved(none, a.address, id)]));
  await act("mint 7 again", issuer, "mint", [b.address, 7n], refused("0x"));
  await act("mint without the right", a, "mint", [a.address, 10n], refused("0x"));

  // An operator moves one token. Once revoked, it can move no other.
  await act("a trusts c", a, "setApprovalForAll", [c.address, true], done([["T", "ApprovalForAll", a.address, c.address, true]], { operator: 1n }));
  await act("the operator moves 9", c, "transferFrom", [a.address, b.address, 9n], done([moved(a.address, b.address, 9n)], {
    tokens: [[a.address, none], [a.address, none], [b.address, none]], counts: [2n, 1n, 0n],
  }));
  await act("a revokes c", a, "setApprovalForAll", [c.address, false], done([["T", "ApprovalForAll", a.address, c.address, false]], { operator: 0n }));
  await act("the revoked operator moves 8", c, "transferFrom", [a.address, c.address, 8n], refused("0x"));
  await act("the revoked operator approves 8", c, "approve", [c.address, 8n], refused("0x"));

  await act("a approves b for 7", a, "approve", [b.address, 7n], done([["T", "Approval", a.address, b.address, 7n]], {
    tokens: [[a.address, b.address], [a.address, none], [b.address, none]],
  }));
  const asked = (role, operator, id, data, ...result) => [[role, CALLBACK, [operator.address, a.address, id, data], ...result]];
  await act("a wrong answer", b, SAFE_WITH_DATA, [a.address, at.WRONG, 7n, "0xc0de"], refused("0x", asked("WRONG", b, 7n, "0xc0de", bytes4("0xdeadbeef"))));
  await act("a wrong answer, without data", b, SAFE, [a.address, at.WRONG, 7n], refused("0x", asked("WRONG", b, 7n, "0x", bytes4("0xdeadbeef"))));
  await act("a recipient that reverts", b, SAFE_WITH_DATA, [a.address, at.CLOSED, 7n, "0xc0de"], refused(CLOSED, asked("CLOSED", b, 7n, "0xc0de", null, CLOSED)));
  await act("a contract without the callback", b, SAFE, [a.address, at.T, 7n], refused("0x", asked("T", b, 7n, "0x", null)));

  // The approval outlived the four refusals, and the transfer uses it up.
  await act("b moves 7 to a contract", b, SAFE_WITH_DATA, [a.address, at.GOOD, 7n, "0xc0de01"], done([
    moved(a.address, at.GOOD, 7n), ["GOOD", "Received", at.T, b.address, a.address, 7n, "0xc0de01"], ["GOOD", "Saw", at.GOOD, none, 1n],
  ], { tokens: [[at.GOOD, none], [a.address, none], [b.address, none]], counts: [1n, 1n, 1n], calls: asked("GOOD", b, 7n, "0xc0de01", bytes4(ACCEPTED)) }));
  await act("b moves 7 again", b, "transferFrom", [at.GOOD, b.address, 7n], refused("0x"));
  await act("a moves 8 without data", a, SAFE, [a.address, at.GOOD, 8n], done([
    moved(a.address, at.GOOD, 8n), ["GOOD", "Received", at.T, a.address, a.address, 8n, "0x"], ["GOOD", "Saw", at.GOOD, none, 2n],
  ], { tokens: [[at.GOOD, none], [at.GOOD, none], [b.address, none]], counts: [0n, 1n, 2n], calls: asked("GOOD", a, 8n, "0x", bytes4(ACCEPTED)) }));

  // An ordinary account is not called.
  await act("b moves 9 to an account", b, SAFE_WITH_DATA, [b.address, a.address, 9n, "0xc0de"], done([moved(b.address, a.address, 9n)], {
    tokens: [[at.GOOD, none], [at.GOOD, none], [a.address, none]], counts: [1n, 0n, 2n], calls: [],
  }));
  // Left in place for the storage check.
  await act("a approves b for 9", a, "approve", [b.address, 9n], done([["T", "Approval", a.address, b.address, 9n]], {
    tokens: [[at.GOOD, none], [at.GOOD, none], [a.address, b.address]],
  }));
  await act("b trusts c", b, "setApprovalForAll", [c.address, true], done([["T", "ApprovalForAll", b.address, c.address, true]], { operator: 0n }));
  return world;
}

const CHECKS = {
  ...sharedChecks(artifacts, {
    functions: (role) => role === "T" && FUNCTIONS,
    events: EVENTS,
    outcome: (_, { name, expected, seen: { state: { views } } }) => {
      if (expected.tokens) {
        assert.deepEqual(views.owners, expected.tokens.map(([owner]) => address(owner)), `${name}: owners`);
        assert.deepEqual(views.approved, expected.tokens.map(([, approved]) => address(approved)), `${name}: approved accounts`);
      }
      if (expected.counts) assert.deepEqual(views.counts, expected.counts.map((n) => uints(n)), `${name}: balances`);
      if (expected.operator !== undefined) assert.equal(views.operator, uints(expected.operator), `${name}: operator`);
    },
    final: (_, { views }) => assert.deepEqual(views.interfaces, [uints(1n), uints(1n), uints(0n)], "ERC-165, ERC-721 and not 0xffffffff"),
  }),
  "storage-layout": async (world) => {
    const { a, b, c } = world.accounts;
    const field = (label) => artifacts.T.storageLayout.storage.find((f) => f.label === label)?.slot ?? assert.fail(`no field ${label}`);
    assert.equal(await load(world, "T", mapSlot(9n, field("owners"))), BigInt(a), "the owner of 9 at its reported slot");
    assert.equal(await load(world, "T", mapSlot(9n, field("approvals"))), BigInt(b), "the approved account of 9 at its reported slot");
    const { slot } = onlyField(artifacts.T, "T", "mapping(address => uint256)");
    assert.equal(await load(world, "T", mapSlot(world.at.GOOD, slot)), 2n, "the recipient's balance at its reported slot");
    const operators = onlyField(artifacts.T, "T", "mapping(address => mapping(address => bool))").slot;
    assert.equal(await load(world, "T", mapSlot(c, mapSlot(b, operators))), 1n, "the operator c of b at its reported slot");
  },
};

await report([run], CHECKS, { codeHashes: { T: keccak256(artifacts.T.deployedBytecode.object) } });
