# Contracts to build on

This directory holds tokens, access rules and a vault, written in the [Barchan language](../docs/language.md). You import a file, derive a contract from it and change the rules you need. Clients written for Solidity use the result unchanged.

**This is research code.** Nobody has audited it. Don't put anything of value in it.

| File | What it offers |
| --- | --- |
| `erc20.barchan` | `Erc20`, a fungible token without a way to mint; `IErc20` to call one |
| `erc20_metadata.barchan` | `Erc20Metadata`: name, symbol and decimals, fixed at creation |
| `access.barchan` | `Owned`, one owner for good; `Minters`, the accounts that the owner allows to mint |
| `safe_erc20.barchan` | `SafeErc20`, to call tokens that return nothing instead of `true`, or that refuse to replace an allowance |
| `erc721.barchan` | `Erc721`, tokens with one owner each; `Erc721Receiver`, a contract that accepts them |
| `erc1155.barchan` | `Erc1155`, many assets in one contract, also moved in batches; `Erc1155Receiver` |
| `erc4626.barchan` | `Erc4626`, a vault for one asset whose shares are an `Erc20`, with a limit on them. Add `Erc20Metadata` to name the shares, which EIP-4626 requires |
| `erc165.barchan` | `Erc165`, which says what interfaces a contract has. The two collectibles and `Erc1155Receiver` use it |
| `math.barchan` | `Math`: the smaller of two numbers, and division rounded up |

The abstract contracts leave minting and burning to you. They offer `mint_to` and `burn_from` (`burn_token` in `Erc721`), which don't ask who is calling. A function that calls them has to.

[`managed_supply`](../rattle/examples/managed_supply/contract.barchan), [`cash_token`](../rattle/examples/cash_token/contract.barchan), [`points_token`](../rattle/examples/points_token/contract.barchan), [`collectible`](../rattle/examples/collectible/contract.barchan), [`multi_asset`](../rattle/examples/multi_asset/contract.barchan), [`share_vault`](../rattle/examples/share_vault/contract.barchan), [`savings_vault`](../rattle/examples/savings_vault/contract.barchan) and [`vault_router`](../rattle/examples/vault_router/contract.barchan) are complete contracts made from these files.

Links to other directories work in the [repository](https://github.com/Envy-Life/barchan). An installed copy has only this one.

## Start a project

You need an [installed prefix](../docs/first-contract.md) with its `env.sh` loaded: `source "$HOME/.local/share/barchan/env.sh"`, or the prefix that you chose. It sets `BARCHAN_LIB` to the installed copy of this directory.

These commands make a [workspace](../docs/workspaces.md) with one copy of the library, and in it a club token that only its owner can transfer until the launch. **Every project in the workspace imports the same copy**, and `barchan.lock` records which version that is. Commit both.

```sh
mkdir -p tokens/club-token
cd tokens
cp -r "$BARCHAN_LIB" lib

cat > barchan-workspace.json << 'EOF'
{ "schema": "barchan.workspace/1", "libraries": { "lib": "lib" }, "members": ["club-token"] }
EOF

cd club-token

cat > barchan.json << 'EOF'
{ "schema": "barchan.project/1", "name": "club_token" }
EOF

cat > contract.barchan << 'EOF'
import { Owned } from "../lib/access.barchan";
import { Erc20 } from "../lib/erc20.barchan";
import { Erc20Metadata } from "../lib/erc20_metadata.barchan";

contract ClubToken is Erc20, Owned, Erc20Metadata {
    storage private open: bool;

    constructor(owner_: address, supply: uint256) Owned(owner_) Erc20Metadata("Club Token", "CLUB", 18) {
        mint_to(owner_, supply);
    }

    fn launch() external {
        only_owner();
        open = true;
    }

    // The added rule. `super` keeps the library's own.
    fn check_transfer(from: address, to: address, value: uint256) internal view override {
        super.check_transfer(from, to, value);
        require(open || from == owner());
    }
}
EOF

barchan workspace lock
barchan build
barchan foundry-artifact out/club_token --out out/ClubToken.json
```

The build needs only `solc`, takes less than a second and lists every function under `NOT PROVED`. The last command writes an artifact that Foundry and ethers read like one of Solidity's. **Run it again after every build.** Forge reads that file and not the build, so otherwise your tests run the old code. Test it from Solidity:

```sh
cat > foundry.toml << 'EOF'
[profile.default]
src = "test"
out = "forge-out"
libs = []
evm_version = "cancun"
fs_permissions = [{ access = "read", path = "./out" }]
EOF

mkdir test
cat > test/ClubToken.t.sol << 'EOF'
// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.30;

interface Vm {
    function getCode(string calldata artifact) external view returns (bytes memory);
    function prank(address sender) external;
    function expectRevert(bytes calldata data) external;
}

interface IClubToken {
    function name() external view returns (string memory);
    function balanceOf(address account) external view returns (uint256);
    function transfer(address to, uint256 value) external returns (bool);
    function launch() external;
}

contract ClubTokenTest {
    Vm private constant vm = Vm(address(uint160(uint256(keccak256("hevm cheat code")))));
    address private constant ALICE = address(0xA11CE);
    IClubToken private token;

    /// This contract is the owner.
    function setUp() public {
        bytes memory code = bytes.concat(vm.getCode("out/ClubToken.json"), abi.encode(address(this), 1000));
        address made;
        assembly { made := create(0, add(code, 0x20), mload(code)) }
        require(made != address(0), "not deployed");
        token = IClubToken(made);
        require(token.transfer(ALICE, 100), "the owner can transfer");
    }

    function test_configuration() public view {
        require(keccak256(bytes(token.name())) == keccak256("Club Token"), "name");
        require(token.balanceOf(address(this)) == 900 && token.balanceOf(ALICE) == 100, "balances");
    }

    function test_nobodyElseTransfersBeforeTheLaunch() public {
        vm.expectRevert("");
        vm.prank(ALICE);
        token.transfer(address(this), 1);
    }

    function test_everyoneTransfersAfterTheLaunch() public {
        token.launch();
        vm.prank(ALICE);
        require(token.transfer(address(this), 40), "transfer");
        require(token.balanceOf(ALICE) == 60, "balance");
    }

    function test_onlyTheOwnerLaunches() public {
        vm.expectRevert("");
        vm.prank(ALICE);
        token.launch();
    }
}
EOF

forge test --offline --use "$BARCHAN_SOLC"
```

## Add a second project

A second token goes beside the first one and has its own configuration. It holds no code of the library. In `club-token`:

```sh
mkdir ../bonus-points
cat > ../barchan-workspace.json << 'EOF'
{ "schema": "barchan.workspace/1", "libraries": { "lib": "lib" }, "members": ["club-token", "bonus-points"] }
EOF

cd ../bonus-points

cat > barchan.json << 'EOF'
{ "schema": "barchan.project/1", "name": "bonus_points" }
EOF

cat > contract.barchan << 'EOF'
import { Erc20 } from "../lib/erc20.barchan";
import { Erc20Metadata } from "../lib/erc20_metadata.barchan";

contract BonusPoints is Erc20, Erc20Metadata {
    constructor(holder: address, supply: uint256) Erc20Metadata("Bonus Points", "", 0) {
        mint_to(holder, supply);
    }
}
EOF

barchan workspace lock
barchan workspace build
cd ../club-token
```

A change to a file in `lib/` reaches every project that imports it, but not unnoticed: `barchan build` fails with `lock_mismatch` and names the file until you run `barchan workspace lock` again. Review the new lock with the change. `barchan workspace build` then builds every project that the change reaches.

## Change a rule

A `virtual` function is a rule that you can override. Call `super` first unless you mean to drop the library's rule.

| Contract | Function | Decides |
| --- | --- | --- |
| `Erc20` | `check_transfer` | whether a transfer may happen. Minting and burning don't ask |
| `Erc20` | `check_approval` | whether an allowance may be given |
| `Erc20` | `spend_allowance` | what a transfer takes from an allowance. `points_token` never uses up the largest one |
| `Erc4626` | `enter`, `leave` | what a deposit and a withdrawal do |
| `Erc4626` | `totalAssets`, the four `preview…` functions | what a share is worth |
| `Erc4626` | the four `max…` functions | what the vault says it accepts and pays. If you change `enter`, `leave` or a preview, change these to match |
| `Erc165` | `supportsInterface` | what interfaces the contract names |
| `Erc721Receiver`, `Erc1155Receiver` | `received`, `batch_received` | whether to refuse what arrived. You must write these |

If a rule you need isn't `virtual`, edit your copy and run `barchan workspace lock`.

## Mind the order of the bases

Fields get their slots in the order of the bases, then your own come last. A second version of a contract behind a proxy must keep the order, or it reads the wrong fields.

- `Erc20` uses 3 slots, `Owned` 1, `Minters` 1 after `Owned`, `Erc20Metadata` 2.
- `Erc721` uses 4, and `Erc1155` 2.
- `Erc4626` uses the 3 of `Erc20`.

So `is Erc20, Minters, Erc20Metadata` puts the supply, balances and allowances in slots 0 to 2, the owner in 3, the minters in 4 and the name in 5. The `storageLayout` in the artifact lists what a build did.

**Behind a proxy, the texts and the owner read empty.** The constructors of `Owned` and `Erc20Metadata` write to storage, and a proxy has its own. `decimals` and the asset and limit of `Erc4626` are immutables, which are in the code and do reach a proxy. The stored fields are `private`, so a derived contract can't set them later. To use one behind a proxy, edit your copy to add an initializer that runs once.

Small fields that follow one another, such as two of type `bool`, could share a slot. The compiler then asks you to choose: [`layout packed`](../docs/data.md#choose-a-storage-layout) shares slots as Solidity does.

## Hand it to someone else

Commit the whole workspace: `barchan-workspace.json`, `barchan.lock`, `lib/`, and each project's `barchan.json`, `contract.barchan` and tests. Leave out `out/`, `.barchan/`, `forge-out/` and Forge's `cache/`. From the workspace and an evidence bundle, someone else can check that your sources, the library's included, give your bytecode. In `club-token`:

```sh
barchan evidence . --out ../../club-token-evidence
barchan verify . --evidence ../../club-token-evidence
```

`verify` prints `PASS` and marks the proofs `unchecked`, because the project has none.

## Before you build a vault

- **The rate can move before a deposit.** A transfer straight to an `Erc4626` vault raises the price of a share. While few shares exist, someone can use that to make your deposit round down by a lot and take the difference. `previewDeposit` doesn't protect you, because it can change before your transaction runs. Deposit through a contract that checks a minimum number of shares, and seed a new vault before others use it.
- **The asset must be plain.** It must answer `true` and move the exact amount. If it takes a fee, the first holders pay for the later ones' shortfall. If it returns nothing, every deposit reverts. The constructor checks neither, nor that the asset exists.
- **A lost asset is not handled.** If all assets are gone while shares remain, `mint` costs nothing and `convertToShares` reverts.
- **The limit is for deposits.** A contract that calls `mint_to` itself can go over it.
- **Amounts that round to nothing revert**, and so do deposits and withdrawals of 0.
- **Take the decimals of the asset** for `Erc20Metadata`, since the first share costs one unit.

## What is checked, and what is proved

- **Compared with Solidity.** The [conformance suite](../compat/README.md) and the [drop-in check](../compat/DROPIN.md) run the example contracts beside Solidity references, with both `solc` settings. That shows agreement on the calls they make.
- **Proved.** Your contract has a proof only if you write a [`SPEC`](../docs/specifications.md) and `verification/spec.sh` proves it. A proof covers one contract's bytecode, never a library file, so an example's proof says nothing about yours. A `SPEC` can't describe external calls, immutables, `string`, `bytes`, arrays or a field that shares its slot. That leaves out `Erc20Metadata`, `SafeErc20`, `Erc721`, `Erc1155` and `Erc4626`.
- **Left to you.** The comments in each file say what it doesn't check. For example, `SafeErc20` trusts what a token answers.

There are no versions or packages yet. To update, replace the workspace's copy, read the difference and run `barchan workspace lock`.
