// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

import {ICollectibleMint, IErc165, IErc721} from "../src/Interfaces.sol";
import {CollectibleReceiver} from "../src/Receivers.sol";
import {Log, World} from "./World.sol";

/// @notice ERC-721 as EIP-721 describes it (RFC 0036, LIB2). COMPAT_T names the collectible. This contract is its
///         issuer, A holds the tokens 7 and 8, and the recipients are Solidity contracts.
contract CollectibleTest is World {
    bytes32 private constant APPROVAL_FOR_ALL = keccak256("ApprovalForAll(address,address,bool)");
    bytes32 private constant RECEIVED = keccak256("Received(address,address,address,uint256,bytes)");
    bytes32 private constant SAW = keccak256("Saw(address,address,uint256)");
    bytes private constant CLOSED = abi.encodeWithSignature("Error(string)", "closed");

    address private token;
    address private good;
    address private wrong;
    address private closed;

    function setUp() public {
        token = deploy("COMPAT_T", "");
        good = address(new CollectibleReceiver(0x150b7a02));
        wrong = address(new CollectibleReceiver(0xdeadbeef));
        closed = address(new CollectibleReceiver(0));
        ICollectibleMint(token).mint(A, 7);
        ICollectibleMint(token).mint(A, 8);
    }

    function accounts() internal view override returns (address[] memory who) {
        who = new address[](7);
        (who[0], who[1], who[2], who[3]) = (A, B, C, token);
        (who[4], who[5], who[6]) = (good, wrong, closed);
    }

    function stateDigest() internal view override returns (bytes32) {
        address[] memory who = accounts();
        bytes memory words;
        for (uint256 id = 7; id < 10; id++) {
            words = bytes.concat(words, vm.load(token, mapSlot(id, 0)), vm.load(token, mapSlot(id, 2)));
        }
        for (uint256 i = 0; i < who.length; i++) {
            words = bytes.concat(words, vm.load(token, mapSlot(who[i], 1)));
            for (uint256 j = 0; j < who.length; j++) {
                words = bytes.concat(words, vm.load(token, mapSlot(who[j], mapSlot(who[i], 3))));
            }
        }
        return keccak256(words);
    }

    function move(address from, address to, uint256 id) private pure returns (bytes memory) {
        return abi.encodeCall(IErc721.transferFrom, (from, to, id));
    }

    // `abi.encodeCall` cannot tell the overloads apart.
    function safeMove(address from, address to, uint256 id) private pure returns (bytes memory) {
        return abi.encodeWithSignature("safeTransferFrom(address,address,uint256)", from, to, id);
    }

    function safeMove(address from, address to, uint256 id, bytes memory data) private pure returns (bytes memory) {
        return abi.encodeWithSignature("safeTransferFrom(address,address,uint256,bytes)", from, to, id, data);
    }

    /// The only log of a call: `topic`, two addresses and the token.
    function checkOnly(Log[] memory logs, bytes32 topic, address first, address second, uint256 id) private view {
        vm.assertEq(logs.length, 1, "log count");
        checkLog(logs[0], token, topic, first, second, bytes32(id), "");
    }

    function approve(address from, address owner, address to, uint256 id) private {
        checkOnly(act(from, token, abi.encodeCall(IErc721.approve, (to, id))), APPROVAL, owner, to, id);
        checkToken(id, owner, to);
    }

    function setOperator(address owner, address operator, bool approved) private {
        Log[] memory logs = act(owner, token, abi.encodeCall(IErc721.setApprovalForAll, (operator, approved)));
        vm.assertEq(logs.length, 1, "log count");
        checkLog(logs[0], token, APPROVAL_FOR_ALL, owner, operator, approved ? 1 : 0);
        vm.assertTrue(IErc721(token).isApprovedForAll(owner, operator) == approved, "operator");
        vm.assertFalse(IErc721(token).isApprovedForAll(operator, owner), "not the other way round");
    }

    function checkToken(uint256 id, address owner, address approved) private view {
        vm.assertEq(IErc721(token).ownerOf(id), owner, "owner");
        vm.assertEq(IErc721(token).getApproved(id), approved, "approved account");
    }

    function checkCounts(uint256 ofA, uint256 ofB, uint256 ofC) private view {
        vm.assertEq(IErc721(token).balanceOf(A), ofA, "balance of A");
        vm.assertEq(IErc721(token).balanceOf(B), ofB, "balance of B");
        vm.assertEq(IErc721(token).balanceOf(C), ofC, "balance of C");
    }

    /// The transfer comes first, then what the recipient logged: its arguments, and its token without an approval.
    function checkReceived(Log[] memory logs, address operator, uint256 id, bytes memory data, uint256 held) private view {
        vm.assertEq(logs.length, 3, "log count");
        checkLog(logs[0], token, TRANSFER, A, good, bytes32(id), "");
        checkPlainLog(logs[1], good, RECEIVED, abi.encode(token, operator, A, id, data));
        checkPlainLog(logs[2], good, SAW, abi.encode(good, address(0), held));
        checkToken(id, good, address(0));
    }

    function test_interfaces() public view {
        vm.assertTrue(type(IErc721).interfaceId == 0x80ac58cd, "the interface above is the standard's");
        vm.assertTrue(IErc165(token).supportsInterface(0x01ffc9a7), "ERC-165");
        vm.assertTrue(IErc165(token).supportsInterface(0x80ac58cd), "ERC-721");
        vm.assertFalse(IErc165(token).supportsInterface(0xffffffff), "never 0xffffffff");
        vm.assertFalse(IErc165(token).supportsInterface(0xd9b67a26), "not ERC-1155");
    }

    function test_mint() public {
        checkOnly(act(address(this), token, abi.encodeCall(ICollectibleMint.mint, (B, 9))), TRANSFER, address(0), B, 9);
        checkToken(9, B, address(0));
        checkCounts(2, 1, 0);
        refuse(address(this), token, abi.encodeCall(ICollectibleMint.mint, (B, 9)), "");
        refuse(address(this), token, abi.encodeCall(ICollectibleMint.mint, (address(0), 10)), "");
        refuse(A, token, abi.encodeCall(ICollectibleMint.mint, (A, 10)), "");
    }

    function test_unknownTokensAreRefused() public {
        refuse(A, token, abi.encodeCall(IErc721.ownerOf, (9)), "");
        refuse(A, token, abi.encodeCall(IErc721.getApproved, (9)), "");
        refuse(A, token, abi.encodeCall(IErc721.balanceOf, (address(0))), "");
        refuse(A, token, abi.encodeCall(IErc721.approve, (B, 9)), "");
        refuse(A, token, move(A, B, 9), "");
    }

    function test_transferRefusals() public {
        approve(A, A, B, 8);
        refuse(B, token, move(A, B, 7), "");
        refuse(A, token, move(B, C, 7), "");
        refuse(A, token, move(A, address(0), 7), "");
        refuse(A, token, safeMove(A, address(0), 7), "");
        refuse(C, token, safeMove(A, C, 8), "");
        refuse(C, token, abi.encodeCall(IErc721.approve, (C, 7)), "");
        // An approved account may move the token, not approve another.
        refuse(B, token, abi.encodeCall(IErc721.approve, (C, 8)), "");
    }

    /// Only the approval of the token that moved is cleared.
    function test_transferClearsTheApproval() public {
        approve(A, A, C, 8);
        approve(A, A, B, 7);
        checkOnly(act(B, token, move(A, C, 7)), TRANSFER, A, C, 7);
        checkToken(7, C, address(0));
        checkToken(8, A, C);
        checkCounts(1, 0, 1);
        refuse(B, token, move(C, B, 7), "");
        // A transfer to the holder changes no balance, and is still a transfer.
        checkOnly(act(C, token, move(A, A, 8)), TRANSFER, A, A, 8);
        checkToken(8, A, address(0));
        checkCounts(1, 0, 1);
    }

    function test_operatorIsGrantedUsedAndRevoked() public {
        refuse(C, token, move(A, B, 7), "");
        setOperator(A, C, true);
        checkOnly(act(C, token, move(A, B, 7)), TRANSFER, A, B, 7);
        // The operator speaks for A and not for the new owner. It may approve for A.
        refuse(C, token, move(B, A, 7), "");
        approve(C, A, B, 8);
        approve(C, A, address(0), 8);
        setOperator(A, C, false);
        refuse(C, token, move(A, C, 8), "");
        refuse(C, token, safeMove(A, C, 8), "");
        refuse(C, token, abi.encodeCall(IErc721.approve, (C, 8)), "");
        checkCounts(1, 1, 0);
    }

    function test_receiverIsToldTheTransfer() public {
        approve(A, A, B, 7);
        checkReceived(act(B, token, safeMove(A, good, 7, hex"c0de01")), B, 7, hex"c0de01", 1);
        // Without data, the recipient sees empty data.
        checkReceived(act(A, token, safeMove(A, good, 8)), A, 8, "", 2);
        checkCounts(0, 0, 0);
        vm.assertEq(IErc721(token).balanceOf(good), 2, "balance of the recipient");
    }

    /// A wrong answer, a revert and a contract without the callback. The token is such a contract itself.
    function test_rejectionKeepsOwnerAndApproval() public {
        approve(A, A, B, 7);
        refuse(B, token, safeMove(A, wrong, 7), "");
        refuse(B, token, safeMove(A, wrong, 7, hex"c0de"), "");
        refuse(B, token, safeMove(A, closed, 7), CLOSED);
        refuse(B, token, safeMove(A, closed, 7, hex"c0de"), CLOSED);
        refuse(B, token, safeMove(A, token, 7), "");
        checkToken(7, A, B);
        checkCounts(2, 0, 0);
        // The approval is still good. A plain transfer asks nobody.
        checkOnly(act(B, token, move(A, wrong, 7)), TRANSFER, A, wrong, 7);
    }

    function test_ordinaryAccountIsNotAsked() public {
        checkOnly(act(A, token, safeMove(A, B, 7, hex"c0de")), TRANSFER, A, B, 7);
        checkOnly(act(A, token, safeMove(A, B, 8)), TRANSFER, A, B, 8);
        checkCounts(0, 2, 0);
    }

    function test_storageSlots() public {
        approve(A, A, B, 7);
        setOperator(A, C, true);
        vm.assertEq(vm.load(token, mapSlot(7, 0)), word(A), "owner in slot 0");
        vm.assertEq(uint256(vm.load(token, mapSlot(A, 1))), 2, "balance in slot 1");
        vm.assertEq(vm.load(token, mapSlot(7, 2)), word(B), "approved account in slot 2");
        vm.assertEq(vm.load(token, mapSlot(C, mapSlot(A, 3))), ONE, "operator in slot 3");
    }
}
