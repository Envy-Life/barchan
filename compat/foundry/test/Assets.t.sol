// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

import {IAssetMint, IErc1155, IErc165} from "../src/Interfaces.sol";
import {AssetReceiver} from "../src/Receivers.sol";
import {Log, World} from "./World.sol";

/// @notice ERC-1155 as EIP-1155 describes it (RFC 0036, LIB2). COMPAT_T names the contract. This test is its issuer, A
///         holds 10, 20 and 30 of the assets 1, 2 and 3, and the recipients are Solidity contracts.
contract AssetsTest is World {
    bytes32 private constant SINGLE = keccak256("TransferSingle(address,address,address,uint256,uint256)");
    bytes32 private constant BATCH = keccak256("TransferBatch(address,address,address,uint256[],uint256[])");
    bytes32 private constant APPROVAL_FOR_ALL = keccak256("ApprovalForAll(address,address,bool)");
    bytes32 private constant RECEIVED = keccak256("Received(address,address,uint256,uint256,bytes)");
    bytes32 private constant SAW = keccak256("Saw(address,uint256)");
    bytes32 private constant BATCH_RECEIVED = keccak256("BatchReceived(address,address,uint256[],uint256[],bytes)");
    bytes32 private constant SAW_BATCH = keccak256("SawBatch(address,uint256[])");
    bytes private constant CLOSED = abi.encodeWithSignature("Error(string)", "closed");

    address private token;
    address private good;
    address private onlySingle; // answers a batch with the value that accepts a single transfer
    address private closed;

    function setUp() public {
        token = deploy("COMPAT_T", "");
        good = address(new AssetReceiver(0xf23a6e61, 0xbc197c81));
        onlySingle = address(new AssetReceiver(0xf23a6e61, 0xf23a6e61));
        closed = address(new AssetReceiver(0, 0));
        for (uint256 id = 1; id < 4; id++) {
            IAssetMint(token).mint(A, id, 10 * id);
        }
    }

    function accounts() internal view override returns (address[] memory who) {
        who = new address[](7);
        (who[0], who[1], who[2], who[3]) = (A, B, C, token);
        (who[4], who[5], who[6]) = (good, onlySingle, closed);
    }

    function stateDigest() internal view override returns (bytes32) {
        address[] memory who = accounts();
        bytes memory words;
        for (uint256 i = 0; i < who.length; i++) {
            for (uint256 id = 1; id < 5; id++) {
                words = bytes.concat(words, vm.load(token, mapSlot(who[i], mapSlot(id, 0))));
            }
            for (uint256 j = 0; j < who.length; j++) {
                words = bytes.concat(words, vm.load(token, mapSlot(who[j], mapSlot(who[i], 1))));
            }
        }
        return keccak256(words);
    }

    function list(uint256 a, uint256 b) private pure returns (uint256[] memory items) {
        items = new uint256[](2);
        (items[0], items[1]) = (a, b);
    }

    function list(uint256 a, uint256 b, uint256 c) private pure returns (uint256[] memory items) {
        items = new uint256[](3);
        (items[0], items[1], items[2]) = (a, b, c);
    }

    function move(address from, address to, uint256 id, uint256 value, bytes memory data) private pure returns (bytes memory) {
        return abi.encodeCall(IErc1155.safeTransferFrom, (from, to, id, value, data));
    }

    function moveBatch(address from, address to, uint256[] memory ids, uint256[] memory values, bytes memory data)
        private
        pure
        returns (bytes memory)
    {
        return abi.encodeCall(IErc1155.safeBatchTransferFrom, (from, to, ids, values, data));
    }

    function short(uint256 id, uint256 available, uint256 required) private pure returns (bytes memory) {
        return abi.encodeWithSignature("InsufficientBalance(uint256,uint256,uint256)", id, available, required);
    }

    function setOperator(address owner, address operator, bool approved) private {
        Log[] memory logs = act(owner, token, abi.encodeCall(IErc1155.setApprovalForAll, (operator, approved)));
        vm.assertEq(logs.length, 1, "log count");
        checkLog(logs[0], token, APPROVAL_FOR_ALL, owner, operator, approved ? 1 : 0);
        vm.assertTrue(IErc1155(token).isApprovedForAll(owner, operator) == approved, "operator");
        vm.assertFalse(IErc1155(token).isApprovedForAll(operator, owner), "not the other way round");
    }

    function checkHeld(address who, uint256 one, uint256 two, uint256 three) private view {
        vm.assertEq(IErc1155(token).balanceOf(who, 1), one, "balance of asset 1");
        vm.assertEq(IErc1155(token).balanceOf(who, 2), two, "balance of asset 2");
        vm.assertEq(IErc1155(token).balanceOf(who, 3), three, "balance of asset 3");
    }

    function checkSingle(Log[] memory logs, uint256 count, address operator, address from, address to, uint256 id, uint256 value)
        private
        view
    {
        vm.assertEq(logs.length, count, "log count");
        checkLog(logs[0], token, SINGLE, operator, from, word(to), abi.encode(id, value));
    }

    function checkBatch(Log[] memory logs, uint256 count, address operator, address to, uint256[] memory ids, uint256[] memory values)
        private
        view
    {
        vm.assertEq(logs.length, count, "log count");
        checkLog(logs[0], token, BATCH, operator, A, word(to), abi.encode(ids, values));
    }

    function test_interfaces() public view {
        vm.assertTrue(type(IErc1155).interfaceId == 0xd9b67a26, "the interface above is the standard's");
        vm.assertTrue(IErc165(token).supportsInterface(0x01ffc9a7), "ERC-165");
        vm.assertTrue(IErc165(token).supportsInterface(0xd9b67a26), "ERC-1155");
        vm.assertFalse(IErc165(token).supportsInterface(0xffffffff), "never 0xffffffff");
        vm.assertFalse(IErc165(token).supportsInterface(0x80ac58cd), "not ERC-721");
    }

    function test_mint() public {
        bytes memory data = abi.encodeCall(IAssetMint.mint, (B, 1, 5));
        checkSingle(act(address(this), token, data), 1, address(this), address(0), B, 1, 5);
        checkHeld(B, 5, 0, 0);
        checkHeld(A, 10, 20, 30);
        vm.assertEq(IAssetMint(token).balances(1, B), 5, "balances takes the asset first");
        refuse(A, token, abi.encodeCall(IAssetMint.mint, (A, 1, 1)), "");
        refuse(address(this), token, abi.encodeCall(IAssetMint.mint, (address(0), 1, 1)), "");
    }

    function test_balanceOfBatch() public {
        address[] memory who = new address[](3);
        (who[0], who[1], who[2]) = (A, B, A);
        (bool ok, bytes memory output) =
            token.staticcall(abi.encodeCall(IErc1155.balanceOfBatch, (who, list(3, 1, 2))));
        vm.assertTrue(ok, "three balances");
        vm.assertEq(output, abi.encode(list(30, 0, 20)), "balances in the order asked");
        (ok, output) = token.staticcall(abi.encodeCall(IErc1155.balanceOfBatch, (new address[](0), new uint256[](0))));
        vm.assertTrue(ok, "no balances");
        vm.assertEq(output, abi.encode(new uint256[](0)), "an empty list");
        refuse(A, token, abi.encodeCall(IErc1155.balanceOfBatch, (who, list(3, 1))), "");
        refuse(A, token, abi.encodeCall(IErc1155.balanceOfBatch, (new address[](1), list(3, 1))), "");
    }

    /// Neither transfer asks the ordinary account B.
    function test_ordinaryAccountIsNotAsked() public {
        checkSingle(act(A, token, move(A, B, 1, 3, hex"c0de")), 1, A, A, B, 1, 3);
        checkHeld(A, 7, 20, 30);
        checkHeld(B, 3, 0, 0);
        checkBatch(act(A, token, moveBatch(A, B, list(3, 1), list(5, 7), hex"c0de")), 1, A, B, list(3, 1), list(5, 7));
        checkHeld(A, 0, 20, 25);
        checkHeld(B, 10, 0, 5);
    }

    function test_transferRefusals() public {
        refuse(A, token, move(A, B, 1, 11, ""), short(1, 10, 11));
        refuse(A, token, move(A, B, 4, 1, ""), short(4, 0, 1));
        refuse(A, token, move(A, address(0), 1, 1, ""), "");
        refuse(B, token, move(A, B, 1, 1, ""), "");
        refuse(A, token, moveBatch(A, address(0), list(1, 2), list(1, 1), ""), "");
        refuse(B, token, moveBatch(A, B, list(1, 2), list(1, 1), ""), "");
        refuse(A, token, moveBatch(A, B, list(1, 2, 3), list(1, 1), ""), "");
        refuse(A, token, moveBatch(A, B, list(1, 2), list(1, 1, 1), ""), "");
    }

    function test_operatorIsGrantedUsedAndRevoked() public {
        refuse(C, token, move(A, B, 1, 1, ""), "");
        setOperator(A, C, true);
        checkSingle(act(C, token, move(A, B, 1, 4, "")), 1, C, A, B, 1, 4);
        checkBatch(act(C, token, moveBatch(A, B, list(1, 2), list(5, 6), "")), 1, C, B, list(1, 2), list(5, 6));
        // The operator speaks for A and not for the new holder.
        refuse(C, token, move(B, C, 1, 1, ""), "");
        setOperator(A, C, false);
        refuse(C, token, move(A, B, 1, 1, ""), "");
        refuse(C, token, moveBatch(A, B, list(1, 2), list(1, 1), ""), "");
        checkHeld(A, 1, 14, 30);
        checkHeld(B, 9, 6, 0);
    }

    function test_receiverIsToldASingleTransfer() public {
        setOperator(A, C, true);
        Log[] memory logs = act(C, token, move(A, good, 2, 8, hex"c0de01"));
        checkSingle(logs, 3, C, A, good, 2, 8);
        checkPlainLog(logs[1], good, RECEIVED, abi.encode(C, A, 2, 8, hex"c0de01"));
        checkPlainLog(logs[2], good, SAW, abi.encode(token, 8));
        checkHeld(A, 10, 12, 30);
        checkHeld(good, 0, 8, 0);
    }

    /// 4, 20 and 5 leave 6, 0 and 25. The recipient is asked once, when it holds everything.
    function test_receiverIsToldABatch() public {
        setOperator(A, C, true);
        (uint256[] memory ids, uint256[] memory values) = (list(1, 2, 3), list(4, 20, 5));
        Log[] memory logs = act(C, token, moveBatch(A, good, ids, values, hex"c0de01"));
        checkBatch(logs, 3, C, good, ids, values);
        checkPlainLog(logs[1], good, BATCH_RECEIVED, abi.encode(C, A, ids, values, hex"c0de01"));
        checkPlainLog(logs[2], good, SAW_BATCH, abi.encode(token, values));
        checkHeld(A, 6, 0, 25);
        checkHeld(good, 4, 20, 5);
    }

    function test_batchFailsAtItsMiddleItem() public {
        refuse(A, token, moveBatch(A, good, list(1, 2, 3), list(4, 21, 5), ""), short(2, 20, 21));
        refuse(A, token, moveBatch(A, B, list(1, 2, 3), list(4, 21, 5), ""), short(2, 20, 21));
        checkHeld(A, 10, 20, 30);
    }

    /// The second item meets what the first one left.
    function test_batchWithARepeatedId() public {
        refuse(A, token, moveBatch(A, B, list(1, 1), list(6, 6), ""), short(1, 4, 6));
        checkBatch(act(A, token, moveBatch(A, B, list(1, 1), list(6, 4), "")), 1, A, B, list(1, 1), list(6, 4));
        checkHeld(A, 0, 20, 30);
        checkHeld(B, 10, 0, 0);
    }

    /// Nothing moves, and the transfer is still logged and the recipient still asked.
    function test_emptyBatch() public {
        uint256[] memory none = new uint256[](0);
        bytes32 before = stateDigest();
        checkBatch(act(A, token, moveBatch(A, B, none, none, "")), 1, A, B, none, none);
        Log[] memory logs = act(A, token, moveBatch(A, good, none, none, hex"c0de"));
        checkBatch(logs, 3, A, good, none, none);
        checkPlainLog(logs[1], good, BATCH_RECEIVED, abi.encode(A, A, none, none, hex"c0de"));
        checkPlainLog(logs[2], good, SAW_BATCH, abi.encode(token, none));
        vm.assertEq(stateDigest(), before, "no balance changes");
    }

    /// A revert, and a contract without the callback, which the token is itself.
    function test_rejectionKeepsTheBalances() public {
        refuse(A, token, move(A, closed, 1, 4, ""), CLOSED);
        refuse(A, token, move(A, token, 1, 4, ""), "");
        refuse(A, token, moveBatch(A, closed, list(1, 2, 3), list(4, 20, 5), ""), CLOSED);
        refuse(A, token, moveBatch(A, token, list(1, 2, 3), list(4, 20, 5), ""), "");
        checkHeld(A, 10, 20, 30);
    }

    function test_batchRefusesTheSingleAnswer() public {
        refuse(A, token, moveBatch(A, onlySingle, list(1, 2, 3), list(4, 20, 5), ""), "");
        checkSingle(act(A, token, move(A, onlySingle, 1, 4, "")), 3, A, A, onlySingle, 1, 4);
        // And a single transfer refuses the value for a batch.
        address onlyBatch = address(new AssetReceiver(0xbc197c81, 0xbc197c81));
        refuse(A, token, move(A, onlyBatch, 1, 4, ""), "");
        vm.assertEq(IErc1155(token).balanceOf(onlyBatch, 1), 0, "nothing moved");
    }

    function test_storageSlots() public {
        setOperator(A, C, true);
        vm.assertEq(uint256(vm.load(token, mapSlot(A, mapSlot(uint256(3), 0)))), 30, "balance in slot 0");
        vm.assertEq(vm.load(token, mapSlot(C, mapSlot(A, 1))), ONE, "operator in slot 1");
    }
}
