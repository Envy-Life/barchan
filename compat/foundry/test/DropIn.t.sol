// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

import {IPool, IToken} from "../src/Interfaces.sol";
import {Router} from "../src/Router.sol";
import {Log, World} from "./World.sol";

/// @notice The drop-in suite of RFC 0029. Every number is worked out by hand from the pool's rule
///         out = floor(997 d y / (1000 x + 997 d)), never read from the other implementation.
contract DropInTest is World {
    function test_deployedCodeMatchesArtifact() public {
        build(true);
        vm.assertEq(address(x).code, vm.getDeployedCode(vm.envString("COMPAT_X")), "runtime of X");
        vm.assertEq(address(y).code, vm.getDeployedCode(vm.envString("COMPAT_Y")), "runtime of Y");
        vm.assertEq(address(pool).code, vm.getDeployedCode(vm.envString("COMPAT_P")), "runtime of P");
    }

    function test_constructors() public {
        vm.recordLogs();
        build(true);
        Log[] memory logs = vm.getRecordedLogs();
        checkLog(logs[0], address(x), TRANSFER, address(0), A, SUPPLY);
        checkLog(logs[logs.length - 1], address(y), TRANSFER, address(0), A, SUPPLY);
        vm.assertEq(x.totalSupply(), SUPPLY, "supply of X");
        vm.assertEq(pool.tokenX(), address(x), "token X");
        vm.assertEq(pool.tokenY(), address(y), "token Y");
        vm.assertEq(pool.totalShares(), 0, "an empty pool");
    }

    // 997 * 100 * 10000 / (1000 * 1000 + 997 * 100) = 997000000 / 1099700 = 906.6...
    function swap906(bool yAboveX) private {
        seeded(yAboveX);
        approve(A, address(pool), 100, 0);
        vm.recordLogs();
        (bool ok, bytes memory output) = send(A, address(pool), abi.encodeCall(IPool.swapXForY, (100, 906)));
        Log[] memory logs = vm.getRecordedLogs();
        vm.assertTrue(ok, "a minimum of 906 is met");
        vm.assertEq(output, abi.encode(906), "raw return data");
        checkReserves(1100, 9094);
        checkBalances(A, 998900, 990906);
        checkAllowances(A, address(pool), 0, 0);
        vm.assertEq(logs.length, 3, "log count");
        checkLog(logs[0], address(x), TRANSFER, A, address(pool), 100);
        checkLog(logs[1], address(y), TRANSFER, address(pool), A, 906);
        checkLog(logs[2], address(pool), SWAP, A, abi.encode(100, 906, true));
    }

    function test_swapPays906_whenYIsAboveX() public {
        swap906(true);
    }

    function test_swapPays906_whenYIsBelowX() public {
        swap906(false);
    }

    function refuse907(bool yAboveX) private {
        seeded(yAboveX);
        approve(A, address(pool), 100, 0);
        bytes32 before = stateDigest();
        vm.recordLogs();
        checkRevert(A, address(pool), abi.encodeCall(IPool.swapXForY, (100, 907)), "");
        vm.assertEq(vm.getRecordedLogs().length, 0, "no log");
        vm.assertEq(stateDigest(), before, "no surviving write");
        checkReserves(1000, 10000);
        checkBalances(A, 999000, 990000);
        checkAllowances(A, address(pool), 100, 0);
    }

    function test_minimum907Reverts_whenYIsAboveX() public {
        refuse907(true);
    }

    function test_minimum907Reverts_whenYIsBelowX() public {
        refuse907(false);
    }

    // 997 * 1000 * 1000 / (1000 * 10000 + 997 * 1000) = 997000000 / 10997000 = 90.6...
    function test_oppositeDirection() public {
        seeded(true);
        approve(A, address(pool), 0, 1000);
        vm.recordLogs();
        (bool ok, bytes memory output) = send(A, address(pool), abi.encodeCall(IPool.swapYForX, (1000, 90)));
        Log[] memory logs = vm.getRecordedLogs();
        vm.assertTrue(ok, "a minimum of 90 is met");
        vm.assertEq(output, abi.encode(90), "raw return data");
        checkReserves(910, 11000);
        vm.assertEq(logs.length, 3, "log count");
        checkLog(logs[0], address(y), TRANSFER, A, address(pool), 1000);
        checkLog(logs[1], address(x), TRANSFER, address(pool), A, 90);
        checkLog(logs[2], address(pool), SWAP, A, abi.encode(1000, 90, false));
        approve(A, address(pool), 0, 1000);
        checkRevert(A, address(pool), abi.encodeCall(IPool.swapYForX, (1000, 1000)), "");
    }

    function test_approvalOf99Reverts() public {
        seeded(true);
        approve(A, address(pool), 99, 0);
        bytes32 before = stateDigest();
        checkRevert(A, address(pool), abi.encodeCall(IPool.swapXForY, (100, 906)), "");
        vm.assertEq(stateDigest(), before, "no surviving write");
        checkAllowances(A, address(pool), 99, 0);
    }

    // B provides, C trades: 997 * 250 * 3000 / (1000 * 5000 + 997 * 250) = 747750000 / 5249250 = 142.4...
    function test_otherCallersAndReserves() public {
        build(true);
        vm.prank(A);
        x.transfer(B, 5000);
        vm.prank(A);
        y.transfer(B, 3000);
        vm.prank(A);
        x.transfer(C, 250);
        approve(B, address(pool), 5000, 3000);
        vm.prank(B);
        vm.assertEq(pool.seed(5000, 3000), 5000, "shares minted");
        approve(C, address(pool), 250, 0);
        checkRevert(C, address(pool), abi.encodeCall(IPool.swapXForY, (250, 143)), "");
        vm.prank(C);
        vm.assertEq(pool.swapXForY(250, 142), 142, "amount paid");
        checkReserves(5250, 2858);
        checkBalances(C, 0, 142);
        checkBalances(B, 0, 0);
        vm.assertEq(pool.sharesOf(B), 5000, "shares of B");
        vm.assertEq(pool.sharesOf(C), 0, "shares of C");
    }

    // After the 906 swap: 10 of 1000 shares cost ceil(10 * 1100 / 1000) = 11 X and ceil(10 * 9094 / 1000) = 91 Y.
    // Burning them pays floor(10 * 1111 / 1010) = 11 X and floor(10 * 9185 / 1010) = 90 Y.
    function test_liquidity() public {
        swap906(true);
        approve(A, address(pool), 11, 91);
        vm.recordLogs();
        (bool ok, bytes memory output) = send(A, address(pool), abi.encodeCall(IPool.addLiquidity, (10, 11, 91)));
        Log[] memory logs = vm.getRecordedLogs();
        vm.assertTrue(ok, "adding liquidity");
        vm.assertEq(output, abi.encode(11, 91), "raw return data");
        vm.assertEq(logs.length, 3, "log count");
        checkLog(logs[0], address(x), TRANSFER, A, address(pool), 11);
        checkLog(logs[1], address(y), TRANSFER, A, address(pool), 91);
        checkLog(logs[2], address(pool), DEPOSIT, A, abi.encode(10, 11, 91));
        checkReserves(1111, 9185);
        vm.assertEq(pool.totalShares(), 1010, "shares outstanding");

        checkRevert(A, address(pool), abi.encodeCall(IPool.removeLiquidity, (10, 11, 91)), "");
        vm.recordLogs();
        (ok, output) = send(A, address(pool), abi.encodeCall(IPool.removeLiquidity, (10, 11, 90)));
        logs = vm.getRecordedLogs();
        vm.assertTrue(ok, "removing liquidity");
        vm.assertEq(output, abi.encode(11, 90), "raw return data");
        vm.assertEq(logs.length, 3, "log count");
        checkLog(logs[0], address(x), TRANSFER, address(pool), A, 11);
        checkLog(logs[1], address(y), TRANSFER, address(pool), A, 90);
        checkLog(logs[2], address(pool), WITHDRAW, A, abi.encode(10, 11, 90));
        checkReserves(1100, 9095);
        vm.assertEq(pool.sharesOf(A), 1000, "shares of A");
    }

    // The pool pulls X before Y, so the failing Y pull undoes a transfer that had already succeeded.
    function test_failureAfterASuccessfulPull() public {
        seeded(true);
        approve(A, address(pool), 10, 99);
        bytes32 before = stateDigest();
        checkRevert(A, address(pool), abi.encodeCall(IPool.addLiquidity, (10, 10, 100)), "");
        vm.assertEq(stateDigest(), before, "no surviving write");
    }

    /// The pool sends `amount` of `token` to B outside its own rules, so its recorded reserve exceeds what it holds.
    /// A payout larger than the rest then fails inside the real token, whichever language that is in.
    function drain(IToken token, uint256 amount) private {
        vm.prank(address(pool));
        vm.assertTrue(token.transfer(B, amount), "the pool pays B");
    }

    /// B returns `amount`, and the call that had failed for want of it now gives `expected`.
    function returnAndRetry(IToken token, uint256 amount, bytes memory data, bytes memory expected) private {
        vm.prank(B);
        vm.assertTrue(token.transfer(address(pool), amount), "B pays the pool back");
        (bool ok, bytes memory output) = send(A, address(pool), data);
        vm.assertTrue(ok, "only the missing balance made the payout fail");
        vm.assertEq(output, expected, "raw return data");
    }

    // Forge records the logs of reverted frames too, so the client checks from receipts that these calls leave none.
    // The pull of 100 X succeeds, then the payout of 906 Y fails: the pool holds 500. The retry spends the allowance
    // of 100 that the failed call gave back.
    function test_failedPayoutUndoesThePull_xForY() public {
        seeded(true);
        approve(A, address(pool), 100, 0);
        drain(y, 9500);
        bytes memory data = abi.encodeCall(IPool.swapXForY, (100, 906));
        bytes32 before = stateDigest();
        checkRevert(A, address(pool), data, "");
        vm.assertEq(stateDigest(), before, "no surviving write in any peer");
        checkBalances(address(pool), 1000, 500);
        checkAllowances(A, address(pool), 100, 0);
        returnAndRetry(y, 9500, data, abi.encode(906));
        checkReserves(1100, 9094);
    }

    // The pull of 1000 Y succeeds, then the payout of 90 X fails: the pool holds 50.
    function test_failedPayoutUndoesThePull_yForX() public {
        seeded(false);
        approve(A, address(pool), 0, 1000);
        drain(x, 950);
        bytes memory data = abi.encodeCall(IPool.swapYForX, (1000, 90));
        bytes32 before = stateDigest();
        checkRevert(A, address(pool), data, "");
        vm.assertEq(stateDigest(), before, "no surviving write in any peer");
        checkBalances(address(pool), 50, 10000);
        returnAndRetry(x, 950, data, abi.encode(90));
        checkReserves(910, 11000);
    }

    // Burning 100 of 1000 shares pays 100 X, then fails to pay 1000 Y from 500.
    function test_failedPayoutUndoesTheFirstPayout() public {
        seeded(true);
        drain(y, 9500);
        bytes memory data = abi.encodeCall(IPool.removeLiquidity, (100, 100, 1000));
        bytes32 before = stateDigest();
        checkRevert(A, address(pool), data, "");
        vm.assertEq(stateDigest(), before, "no surviving write in any peer");
        vm.assertEq(pool.sharesOf(A), 1000, "shares of A");
        checkBalances(address(pool), 1000, 500);
        returnAndRetry(y, 9500, data, abi.encode(100, 1000));
        checkReserves(900, 9000);
    }

    // The same failure under a caller that carries on: only the pool's frame is undone.
    function test_failedPayoutInsideASuccessfulTransaction() public {
        seeded(true);
        approve(A, address(router), 100, 0);
        drain(y, 9500);
        vm.prank(A);
        (bool ok, bytes memory output) = router.swapLowLevel(pool, 100, 906);
        vm.assertFalse(ok, "the inner swap reverts");
        vm.assertEq(output, "", "inner revert bytes");
        checkBalances(address(pool), 1000, 500);
        checkBalances(address(router), 100, 0);
        checkAllowances(address(router), address(pool), 100, 0);
    }

    function test_storageSlots() public {
        swap906(true);
        approve(A, B, 77, 0);
        vm.assertEq(vm.load(address(pool), 0), word(address(x)), "tokenX in slot 0");
        vm.assertEq(vm.load(address(pool), ONE), word(address(y)), "tokenY in slot 1");
        vm.assertEq(uint256(vm.load(address(pool), bytes32(uint256(2)))), 1100, "reserveX in slot 2");
        vm.assertEq(uint256(vm.load(address(pool), bytes32(uint256(3)))), 9094, "reserveY in slot 3");
        vm.assertEq(uint256(vm.load(address(pool), bytes32(uint256(4)))), 1000, "totalShares in slot 4");
        vm.assertEq(uint256(vm.load(address(pool), mapSlot(A, 5))), 1000, "sharesOf[A] in slot 5");
        vm.assertEq(uint256(vm.load(address(x), 0)), SUPPLY, "supply in slot 0");
        vm.assertEq(uint256(vm.load(address(x), mapSlot(A, 1))), 998900, "balance of A in slot 1");
        vm.assertEq(uint256(vm.load(address(x), allowanceSlot(A, B))), 77, "allowance in slot 2");
    }

    function test_routerTypedCall() public {
        seeded(true);
        approve(A, address(router), 100, 0);
        vm.recordLogs();
        (bool ok, bytes memory output) = send(A, address(router), abi.encodeCall(Router.swap, (pool, 100, 906)));
        Log[] memory logs = vm.getRecordedLogs();
        vm.assertTrue(ok, "a typed call through the router");
        vm.assertEq(output, abi.encode(906), "raw return data");
        vm.assertEq(logs.length, 6, "log count");
        checkLog(logs[0], address(x), TRANSFER, A, address(router), 100);
        checkLog(logs[1], address(x), APPROVAL, address(router), address(pool), 100);
        checkLog(logs[2], address(x), TRANSFER, address(router), address(pool), 100);
        checkLog(logs[3], address(y), TRANSFER, address(pool), address(router), 906);
        checkLog(logs[4], address(pool), SWAP, address(router), abi.encode(100, 906, true));
        checkLog(logs[5], address(y), TRANSFER, address(router), A, 906);
        checkReserves(1100, 9094);
        checkBalances(A, 998900, 990906);
        checkBalances(address(router), 0, 0);
    }

    function test_routerBubblesAndWrapsTheRevert() public {
        seeded(true);
        approve(A, address(router), 100, 0);
        bytes32 before = stateDigest();
        checkRevert(A, address(router), abi.encodeCall(Router.swap, (pool, 100, 907)), "");
        checkRevert(
            A,
            address(router),
            abi.encodeCall(Router.swapOrExplain, (pool, 100, 907)),
            abi.encodeWithSelector(Router.SwapFailed.selector, address(pool), bytes(""))
        );
        vm.assertEq(stateDigest(), before, "no surviving write");
        vm.prank(A);
        vm.assertEq(router.swapOrExplain(pool, 100, 906), 906, "the try branch");
    }

    function test_routerLowLevelCall() public {
        seeded(true);
        approve(A, address(router), 200, 0);
        vm.prank(A);
        (bool ok, bytes memory output) = router.swapLowLevel(pool, 100, 907);
        vm.assertFalse(ok, "the inner swap reverts");
        vm.assertEq(output, "", "inner revert bytes");
        checkReserves(1000, 10000);
        checkBalances(address(router), 100, 0);
        checkAllowances(address(router), address(pool), 100, 0);
        vm.prank(A);
        (ok, output) = router.swapLowLevel(pool, 100, 906);
        vm.assertTrue(ok, "the inner swap succeeds");
        vm.assertEq(output, abi.encode(906), "inner return bytes");
        checkBalances(address(router), 100, 906);
    }

    function test_outerRevertUndoesASuccessfulSwap() public {
        seeded(true);
        approve(A, address(router), 100, 0);
        bytes32 before = stateDigest();
        checkRevert(
            A,
            address(router),
            abi.encodeCall(Router.swapThenAbandon, (pool, 100, 906)),
            abi.encodeWithSelector(Router.Abandoned.selector, uint256(906))
        );
        vm.assertEq(stateDigest(), before, "no surviving write in any peer");
        checkReserves(1000, 10000);
    }

    function test_outerRevertUndoesASuccessfulTransfer() public {
        seeded(true);
        approve(A, address(router), 100, 100);
        bytes32 before = stateDigest();
        bytes memory expected = abi.encodeWithSelector(Router.Abandoned.selector, uint256(100));
        checkRevert(A, address(router), abi.encodeCall(Router.transferThenAbandon, (x, 100)), expected);
        checkRevert(A, address(router), abi.encodeCall(Router.transferThenAbandon, (y, 100)), expected);
        vm.assertEq(stateDigest(), before, "no surviving write in any peer");
    }

    // The inner frame completes the swap and reverts, and the transaction carries on.
    function test_recoveredInnerFrameLeavesNothing() public {
        seeded(true);
        vm.prank(A);
        x.transfer(address(router), 100);
        router.approve(x, address(router), 100);
        bytes32 before = stateDigest();
        vm.prank(A);
        router.recover(abi.encodeCall(Router.swapThenAbandon, (pool, 100, 906)));
        vm.assertEq(stateDigest(), before, "no surviving write in any peer");
        checkBalances(address(router), 100, 0);
    }
}
