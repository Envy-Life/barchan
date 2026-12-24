// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

import {IConfiguredToken, IManaged, IToken} from "../src/Interfaces.sol";
import {Log, World} from "./World.sol";

/// @notice One suite for every token built from the library's ERC-20 (RFC 0036, LIB1). COMPAT_T names the artifact. The
///         other variables say how the token is configured, and are all that differs between tokens:
///         COMPAT_NAME, COMPAT_SYMBOL, COMPAT_DECIMALS, COMPAT_SUPPLY in the smallest unit, COMPAT_HOLDER who starts with
///         all of it, either A or B, COMPAT_MANAGED if an owner appoints minters, COMPAT_UNLIMITED if the largest
///         allowance is never used up and COMPAT_REFUSES_ITSELF if the token cannot be sent to its own address.
contract TokenTest is World {
    bytes32 private constant MINTER_SET = keccak256("MinterSet(address,bool)");
    address private constant OWNER = 0x4444444444444444444444444444444444444444;
    uint256 private constant MAX = type(uint256).max;

    IConfiguredToken private token;
    address private holder;
    address private other;
    uint256 private supply;
    bool private managed;

    /// `holder` has the whole supply, `other` has nothing, and OWNER owns a managed token.
    function setUp() public {
        holder = vm.envAddress("COMPAT_HOLDER");
        vm.assertTrue(holder == A || holder == B, "the holder is A or B");
        other = holder == A ? B : A;
        supply = vm.envUint("COMPAT_SUPPLY");
        managed = vm.envBool("COMPAT_MANAGED");
        token = IConfiguredToken(deploy("COMPAT_T", managed ? abi.encode(OWNER, holder, supply) : abi.encode(holder, supply)));
    }

    function digest() private view returns (bytes32) {
        address[5] memory who = [A, B, C, OWNER, address(token)];
        bytes memory words;
        for (uint256 slot = 0; slot < 8; slot++) {
            words = bytes.concat(words, vm.load(address(token), bytes32(slot)));
        }
        for (uint256 i = 0; i < who.length; i++) {
            words = bytes.concat(words, vm.load(address(token), mapSlot(who[i], 1)), vm.load(address(token), mapSlot(who[i], 4)));
            for (uint256 j = 0; j < who.length; j++) {
                words = bytes.concat(words, vm.load(address(token), allowanceSlot(who[i], who[j])));
            }
        }
        return keccak256(words);
    }

    function refuse(address from, bytes memory data) private {
        bytes32 before = digest();
        checkRevert(from, address(token), data, "");
        vm.assertEq(digest(), before, "no surviving write");
    }

    /// The call succeeds, returns `true` and emits one event with two addresses and a value.
    function accept(address from, bytes memory data, bytes32 topic, address first, address second, uint256 value) private {
        vm.recordLogs();
        (bool ok, bytes memory output) = send(from, address(token), data);
        Log[] memory logs = vm.getRecordedLogs();
        vm.assertTrue(ok, "the call succeeds");
        vm.assertEq(output, abi.encode(true), "raw return data");
        vm.assertEq(logs.length, 1, "log count");
        checkLog(logs[0], address(token), topic, first, second, value);
    }

    function approve(address owner, address spender, uint256 value) private {
        accept(owner, abi.encodeCall(IToken.approve, (spender, value)), APPROVAL, owner, spender, value);
        vm.assertEq(token.allowance(owner, spender), value, "allowance");
    }

    function check(uint256 ofHolder, uint256 ofOther, uint256 total) private view {
        vm.assertEq(token.balanceOf(holder), ofHolder, "balance of the holder");
        vm.assertEq(token.balanceOf(other), ofOther, "balance of the other account");
        vm.assertEq(token.totalSupply(), total, "supply");
    }

    function test_nameSymbolAndDecimals() public view {
        (bool ok, bytes memory output) = address(token).staticcall(abi.encodeCall(IConfiguredToken.name, ()));
        vm.assertTrue(ok, "name");
        vm.assertEq(output, abi.encode(vm.envString("COMPAT_NAME")), "raw name");
        (ok, output) = address(token).staticcall(abi.encodeCall(IConfiguredToken.symbol, ()));
        vm.assertTrue(ok, "symbol");
        vm.assertEq(output, abi.encode(vm.envString("COMPAT_SYMBOL")), "raw symbol");
        (ok, output) = address(token).staticcall(abi.encodeCall(IConfiguredToken.decimals, ()));
        vm.assertTrue(ok, "decimals");
        vm.assertEq(output, abi.encode(vm.envUint("COMPAT_DECIMALS")), "raw decimals");
    }

    function test_creationMintsTheConfiguredSupply() public {
        vm.recordLogs();
        setUp();
        Log[] memory logs = vm.getRecordedLogs();
        vm.assertEq(logs.length, 1, "log count");
        checkLog(logs[0], address(token), TRANSFER, address(0), holder, supply);
        check(supply, 0, supply);
    }

    function test_transferMovesExactlyItsAmount() public {
        accept(holder, abi.encodeCall(IToken.transfer, (other, 250)), TRANSFER, holder, other, 250);
        check(supply - 250, 250, supply);
        accept(other, abi.encodeCall(IToken.transfer, (other, 250)), TRANSFER, other, other, 250);
        accept(other, abi.encodeCall(IToken.transfer, (holder, 0)), TRANSFER, other, holder, 0);
        accept(other, abi.encodeCall(IToken.transfer, (holder, 250)), TRANSFER, other, holder, 250);
        check(supply, 0, supply);
    }

    function test_transferRefusals() public {
        refuse(holder, abi.encodeCall(IToken.transfer, (other, supply + 1)));
        refuse(holder, abi.encodeCall(IToken.transfer, (address(0), 1)));
        refuse(other, abi.encodeCall(IToken.transfer, (holder, 1)));
    }

    function test_allowanceIsSpentExactly() public {
        approve(holder, other, 100);
        accept(other, abi.encodeCall(IToken.transferFrom, (holder, C, 60)), TRANSFER, holder, C, 60);
        vm.assertEq(token.allowance(holder, other), 40, "allowance left");
        refuse(other, abi.encodeCall(IToken.transferFrom, (holder, C, 41)));
        refuse(C, abi.encodeCall(IToken.transferFrom, (holder, C, 1)));
        accept(other, abi.encodeCall(IToken.transferFrom, (holder, C, 40)), TRANSFER, holder, C, 40);
        vm.assertEq(token.allowance(holder, other), 0, "nothing left");
        vm.assertEq(token.balanceOf(C), 100, "balance of C");
        refuse(holder, abi.encodeCall(IToken.approve, (address(0), 1)));
        // The allowance is there, but the balance is not.
        approve(C, other, 101);
        refuse(other, abi.encodeCall(IToken.transferFrom, (C, holder, 101)));
    }

    function test_storageSlots() public {
        approve(holder, other, 77);
        vm.prank(holder);
        token.transfer(other, 5);
        vm.assertEq(uint256(vm.load(address(token), 0)), supply, "supply in slot 0");
        vm.assertEq(uint256(vm.load(address(token), mapSlot(holder, 1))), supply - 5, "balance of the holder in slot 1");
        vm.assertEq(uint256(vm.load(address(token), allowanceSlot(holder, other))), 77, "allowance in slot 2");
    }

    // --- the rules that a token chooses ---

    function test_largestAllowance() public {
        approve(holder, other, MAX);
        accept(other, abi.encodeCall(IToken.transferFrom, (holder, C, 10)), TRANSFER, holder, C, 10);
        vm.assertEq(token.allowance(holder, other), vm.envBool("COMPAT_UNLIMITED") ? MAX : MAX - 10, "allowance left");
        // One less is an ordinary allowance in every token.
        approve(holder, other, MAX - 1);
        accept(other, abi.encodeCall(IToken.transferFrom, (holder, C, 10)), TRANSFER, holder, C, 10);
        vm.assertEq(token.allowance(holder, other), MAX - 11, "allowance left");
    }

    function test_transferToTheTokenItself() public {
        approve(holder, other, 10);
        bytes memory direct = abi.encodeCall(IToken.transfer, (address(token), 10));
        bytes memory delegated = abi.encodeCall(IToken.transferFrom, (holder, address(token), 10));
        if (vm.envBool("COMPAT_REFUSES_ITSELF")) {
            refuse(holder, direct);
            refuse(other, delegated);
        } else {
            accept(holder, direct, TRANSFER, holder, address(token), 10);
            accept(other, delegated, TRANSFER, holder, address(token), 10);
            vm.assertEq(token.balanceOf(address(token)), 20, "the token's own balance");
        }
    }

    /// Only a managed token can change its supply, and only through a minter that its owner appointed.
    function test_supplyChangesOnlyByItsRule() public {
        IManaged rule = IManaged(address(token));
        bytes memory grant = abi.encodeCall(IManaged.grantMinter, (other));
        bytes memory mint = abi.encodeCall(IManaged.mint, (holder, 30));
        bytes memory burn = abi.encodeCall(IManaged.burn, (10));
        refuse(other, mint);
        refuse(OWNER, mint);
        refuse(holder, burn);
        refuse(holder, grant);
        if (!managed) {
            refuse(OWNER, grant);
            return;
        }
        vm.assertEq(rule.owner(), OWNER, "owner");
        vm.recordLogs();
        vm.prank(OWNER);
        rule.grantMinter(other);
        vm.prank(other);
        rule.mint(other, 30);
        vm.prank(other);
        rule.burn(10);
        Log[] memory logs = vm.getRecordedLogs();
        vm.assertEq(logs.length, 3, "log count");
        checkLog(logs[0], address(token), MINTER_SET, other, abi.encode(true));
        checkLog(logs[1], address(token), TRANSFER, address(0), other, 30);
        checkLog(logs[2], address(token), TRANSFER, other, address(0), 10);
        vm.assertTrue(rule.isMinter(other), "the other account is a minter");
        check(supply, 20, supply + 20);
        refuse(other, abi.encodeCall(IManaged.burn, (21)));
        refuse(other, abi.encodeCall(IManaged.mint, (holder, MAX - supply)));
        refuse(other, abi.encodeCall(IManaged.revokeMinter, (other)));
        vm.prank(OWNER);
        rule.revokeMinter(other);
        refuse(other, mint);
        refuse(other, burn);
    }
}
