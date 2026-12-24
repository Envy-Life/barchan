// The RFC 0036 route client: ethers swaps X for Y and deposits the Y through the router, redeems from the vault and
// swaps back on the pool. It takes everything it knows about the five contracts from the artifacts named by COMPAT_X,
// COMPAT_Y, COMPAT_P, COMPAT_V and COMPAT_R. Expected values are written here by hand.
//
//   COMPAT_X=… COMPAT_Y=… COMPAT_P=… COMPAT_V=… COMPAT_R=… COMPAT_RPC=http://127.0.0.1:8545 COMPAT_OUT=… node route.mjs
import assert from "node:assert/strict";
import { JsonRpcSigner, ZeroAddress, keccak256 } from "ethers";
import { EVENTS, FUNCTIONS, World, allowanceSlot, coder, load, mapSlot, onlyField, provider, readArtifact, report, sharedChecks, uints, word } from "./world.mjs";

const ROLES = ["X", "Y", "P", "V", "R"];
const artifacts = Object.fromEntries(ROLES.map((r) => [r, readArtifact(r)]));
// A second vault from the same artifact, with room for one share too few.
artifacts.TIGHT = artifacts.V;
const SUPPLY = 1_000_000n;

const VAULT = [
  "constructor(address,uint256) nonpayable",
  "allowance(address,address) view returns (uint256)",
  "approve(address,uint256) nonpayable returns (bool)",
  "asset() view returns (address)",
  "balanceOf(address) view returns (uint256)",
  "convertToAssets(uint256) view returns (uint256)",
  "convertToShares(uint256) view returns (uint256)",
  "deposit(uint256,address) nonpayable returns (uint256)",
  "maxDeposit(address) view returns (uint256)",
  "maxMint(address) view returns (uint256)",
  "maxRedeem(address) view returns (uint256)",
  "maxWithdraw(address) view returns (uint256)",
  "mint(uint256,address) nonpayable returns (uint256)",
  "previewDeposit(uint256) view returns (uint256)",
  "previewMint(uint256) view returns (uint256)",
  "previewRedeem(uint256) view returns (uint256)",
  "previewWithdraw(uint256) view returns (uint256)",
  "redeem(uint256,address,address) nonpayable returns (uint256)",
  "shareCap() view returns (uint256)",
  "totalAssets() view returns (uint256)",
  "totalSupply() view returns (uint256)",
  "transfer(address,uint256) nonpayable returns (bool)",
  "transferFrom(address,address,uint256) nonpayable returns (bool)",
  "withdraw(uint256,address,address) nonpayable returns (uint256)",
];
const ROUTER = ["constructor() nonpayable", "swapAndDeposit(address,address,uint256,uint256,address) nonpayable returns (uint256)"];
const INTERFACES = { X: FUNCTIONS.token, Y: FUNCTIONS.token, P: FUNCTIONS.pool, V: VAULT, TIGHT: VAULT, R: ROUTER };

const deposited = { signature: "Deposit(address,address,uint256,uint256)", names: ["sender", "owner", "assets", "shares"], indexed: 2 };
const ROUTE_EVENTS = {
  ...EVENTS,
  "V.Deposit": deposited,
  "TIGHT.Deposit": deposited,
  "V.Withdraw": { signature: "Withdraw(address,address,address,uint256,uint256)", names: ["sender", "receiver", "owner", "assets", "shares"], indexed: 3 },
  Routed: { signature: "Routed(address,address,uint256,uint256,uint256)", names: ["caller", "receiver", "paid", "bought", "shares"], indexed: 2 },
};

async function run() {
  const [deployer, a, b] = await Promise.all([0, 1, 2].map((i) => provider.getSigner(i)));
  const world = new World(artifacts, deployer);
  const { at } = world;
  world.accounts = { a: a.address.toLowerCase(), b: b.address.toLowerCase() };
  const act = (...step) => world.act(...step);

  await world.deploy("X", a.address, SUPPLY);
  await world.deploy("Y", a.address, SUPPLY);
  await world.deploy("P", at.X, at.Y);
  await world.deploy("V", at.Y, 1_000_000n);
  await world.deploy("TIGHT", at.Y, 905n);
  await world.deploy("R");

  const who = { a: a.address, b: b.address, P: at.P, V: at.V, TIGHT: at.TIGHT, R: at.R };
  for (const slot of [0, 1, 2, 3, 4]) world.words.push([`P[${slot}]`, "P", word(slot)]);
  world.words.push(["P.shares[a]", "P", mapSlot(a.address, 5)]);
  for (const token of ["X", "Y", "V", "TIGHT"]) world.watchToken(token, who, ["P", "V", "TIGHT", "R"]);
  world.observe = async () => {
    const { view } = world;
    const [reserves, assets, shares, capacity] = await Promise.all([
      view("P", "reserves"), view("V", "totalAssets"), view("V", "totalSupply"), view("V", "maxDeposit", b.address),
    ]);
    return { reserves, assets, shares, capacity };
  };

  await world.approve(a, "a", "X", "P", 1000n);
  await world.approve(a, "a", "Y", "P", 10000n);
  await act("seed", a, "P", "seed", [1000n, 10000n], {
    ok: true, output: uints(1000n), reserves: [1000n, 10000n],
    logs: [["X", "Transfer", a.address, at.P, 1000n], ["Y", "Transfer", a.address, at.P, 10000n], ["P", "Deposit", a.address, 1000n, 1000n, 10000n]],
  });

  // What the router calls, in order, up to the call that fails.
  const yes = uints(1n);
  const route = (vault, spent, minimum, bought, receiver, shares) => [
    ["P", "view tokenX()", [], coder.encode(["address"], [at.X])],
    ["P", "view tokenY()", [], coder.encode(["address"], [at.Y])],
    ["X", "transferFrom(address,address,uint256)", [a.address, at.R, spent], yes],
    ["X", "approve(address,uint256)", [at.P, spent], yes],
    ["P", "swapXForY(uint256,uint256)", [spent, minimum], uints(bought)],
    ["Y", "approve(address,uint256)", [at[vault], bought], yes],
    [vault, "deposit(uint256,address)", [bought, receiver], uints(shares)],
  ];
  const until = (calls, count) => [...calls.slice(0, count - 1), [...calls[count - 1].slice(0, 3), null]];
  const refused = (calls) => ({ ok: false, output: "0x", logs: [], unchanged: true, calls });
  const ask = (name, vault, minimum, expected) => act(name, a, "R", "swapAndDeposit", [at.P, at[vault], 100n, minimum, b.address], expected);

  await world.approve(a, "a", "X", "R", 99n);
  await ask("the pull fails", "V", 906n, refused(until(route("V", 100n, 906n, 906n, b.address, 906n), 3)));
  await world.approve(a, "a", "X", "R", 100n);
  await ask("the swap pays less than 907", "V", 907n, refused(until(route("V", 100n, 907n, 906n, b.address, 906n), 5)));

  // The pool pays B 9500 Y outside its own rules and keeps 500, so its payout fails inside token Y, after token X has
  // moved twice. The fee is zero because P holds no wei.
  await provider.send("anvil_impersonateAccount", [at.P]);
  await provider.send("anvil_setNextBlockBaseFeePerGas", ["0x0"]);
  await act("the pool runs short of Y", new JsonRpcSigner(provider, at.P), "Y", "transfer", [b.address, 9500n],
    { ok: true, output: yes, logs: [["Y", "Transfer", at.P, b.address, 9500n]] }, { gasPrice: 0n });
  await provider.send("anvil_stopImpersonatingAccount", [at.P]);
  await ask("the pool cannot pay", "V", 906n, refused(until(route("V", 100n, 906n, 906n, b.address, 906n), 5)));
  await act("b returns the Y", b, "Y", "transfer", [at.P, 9500n], { ok: true, output: yes, logs: [["Y", "Transfer", b.address, at.P, 9500n]] });

  // Two swaps of tokens and the vault's own pull have succeeded when the vault finds that it is full.
  await ask("the vault is full", "TIGHT", 906n, refused(until(route("TIGHT", 100n, 906n, 906n, b.address, 906n), 7)));

  // floor(997 * 100 * 10000 / (1000 * 1000 + 997 * 100)) = floor(997000000 / 1099700) = 906 Y, and an empty vault gives
  // one share for each. The approval of 100 X that four failures gave back is spent here.
  const routed = (spent, bought, receiver, shares) => [
    ["X", "Transfer", a.address, at.R, spent], ["X", "Approval", at.R, at.P, spent], ["X", "Transfer", at.R, at.P, spent],
    ["Y", "Transfer", at.P, at.R, bought], ["P", "Swap", at.R, spent, bought, true], ["Y", "Approval", at.R, at.V, bought],
    ["Y", "Transfer", at.R, at.V, bought], ["V", "Transfer", ZeroAddress, receiver, shares], ["V", "Deposit", at.R, receiver, bought, shares],
    ["R", "Routed", a.address, receiver, spent, bought, shares],
  ];
  await ask("swap and deposit", "V", 906n, {
    ok: true, output: uints(906n), reserves: [1100n, 9094n], vault: [906n, 906n],
    calls: route("V", 100n, 906n, 906n, b.address, 906n), logs: routed(100n, 906n, b.address, 906n),
  });

  // 94 Y of yield: 906 shares are now worth 1000 Y, and 500 of them floor(500 * 1000 / 906) = 551.
  await act("the vault earns", a, "Y", "transfer", [at.V, 94n], { ok: true, output: yes, vault: [1000n, 906n], logs: [["Y", "Transfer", a.address, at.V, 94n]] });
  await act("redeem more than is held", b, "V", "redeem", [907n, b.address, b.address], { ok: false, output: "0x", logs: [], unchanged: true });
  await act("redeem for someone who did not agree", a, "V", "redeem", [1n, a.address, b.address], { ok: false, output: "0x", logs: [], unchanged: true });
  await act("redeem", b, "V", "redeem", [500n, b.address, b.address], {
    ok: true, output: uints(551n), vault: [449n, 406n],
    logs: [["V", "Transfer", b.address, ZeroAddress, 500n], ["Y", "Transfer", at.V, b.address, 551n], ["V", "Withdraw", b.address, b.address, b.address, 551n, 500n]],
  });

  // floor(997 * 551 * 1100 / (1000 * 9094 + 997 * 551)) = floor(604281700 / 9643347) = 62 X.
  await world.approve(b, "b", "Y", "P", 551n);
  await act("swap back for at least 63", b, "P", "swapYForX", [551n, 63n], { ok: false, output: "0x", logs: [], unchanged: true });
  await act("swap back", b, "P", "swapYForX", [551n, 62n], {
    ok: true, output: uints(62n), reserves: [1038n, 9645n],
    logs: [["Y", "Transfer", b.address, at.P, 551n], ["X", "Transfer", at.P, b.address, 62n], ["P", "Swap", b.address, 551n, 62n, false]],
  });

  // floor(997 * 100 * 9645 / (1000 * 1038 + 997 * 100)) = floor(961606500 / 1137700) = 845 Y, which buy
  // floor(845 * 406 / 449) = 764 shares: what is bought and what is minted now differ.
  await world.approve(a, "a", "X", "R", 100n);
  await act("route again at another rate", a, "R", "swapAndDeposit", [at.P, at.V, 100n, 845n, a.address], {
    ok: true, output: uints(764n), reserves: [1138n, 8800n], vault: [1294n, 1170n],
    calls: route("V", 100n, 845n, 845n, a.address, 764n), logs: routed(100n, 845n, a.address, 764n),
  });
  return world;
}

const CHECKS = {
  ...sharedChecks(artifacts, {
    functions: (role) => INTERFACES[role],
    events: ROUTE_EVENTS,
    outcome: (_, { name, expected, seen: { state: { views } } }) => {
      if (expected.reserves) assert.equal(views.reserves, uints(...expected.reserves), `${name}: reserves`);
      if (expected.vault) assert.deepEqual([views.assets, views.shares], expected.vault.map((v) => uints(v)), `${name}: assets and shares`);
    },
    final: (_, { storage }) => {
      const held = { "X.balance[a]": SUPPLY - 1200n, "Y.balance[a]": SUPPLY - 10094n, "V.balance[a]": 764n, "X.balance[b]": 62n, "Y.balance[b]": 0n, "V.balance[b]": 406n };
      for (const [name, value] of Object.entries(held)) assert.equal(storage[name].word, word(value), `the final ${name}`);
      for (const [name, { word: left }] of Object.entries(storage)) {
        if (name.includes("[R]")) assert.equal(left, word(0n), `the router keeps nothing in ${name}`);
      }
    },
  }),
  "storage-layout": async (world) => {
    const balances = ({ X: SUPPLY - 1200n, Y: SUPPLY - 10094n, V: 764n });
    for (const [role, value] of Object.entries(balances)) {
      const { slot } = onlyField(artifacts[role], role, "mapping(address => uint256)");
      assert.equal(await load(world, role, mapSlot(world.accounts.a, slot)), value, `balance of a in ${role} at its reported slot`);
    }
    const { slot } = onlyField(artifacts.Y, "Y", "mapping(address => mapping(address => uint256))");
    assert.equal(await load(world, "Y", allowanceSlot(world.accounts.b, world.at.P, slot)), 0n, "allowance[b][pool] of Y at its reported slot");
  },
};

const local = { codeHashes: Object.fromEntries(ROLES.map((r) => [r, keccak256(artifacts[r].deployedBytecode.object)])) };
await report([run], CHECKS, local);
