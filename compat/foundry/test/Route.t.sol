// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

import {IPool, IToken, IVault, IVaultRouter} from "../src/Interfaces.sol";
import {RoundTrip} from "../src/RoundTrip.sol";
import {Log, World} from "./World.sol";

/// @notice The route of RFC 0036: swap X for Y and deposit through a router, redeem from the vault, swap back on the
///         pool. COMPAT_V names the vault and COMPAT_R the router. Every number is worked out by hand.
contract RouteTest is World {
    bytes32 private constant VAULT_DEPOSIT = keccak256("Deposit(address,address,uint256,uint256)");
    bytes32 private constant VAULT_WITHDRAW = keccak256("Withdraw(address,address,address,uint256,uint256)");
    bytes32 private constant ROUTED = keccak256("Routed(address,address,uint256,uint256,uint256)");
    bytes private constant REASON = hex"c0ffee";

    IVault private vault;
    IVaultRouter private route;
    RoundTrip private trip;

    /// A call that the round trip makes, and whether its caller passes the reason of a failure on. The pool doesn't.
    struct Step {
        address target;
        bytes data;
        bool bubbles;
        bool answers;
    }

    function open(uint256 shareCap) private {
        seeded(true);
        vault = IVault(deploy("COMPAT_V", abi.encode(y, shareCap)));
        route = IVaultRouter(deploy("COMPAT_R", ""));
        trip = new RoundTrip();
    }

    function allow(IToken token, address owner, address spender, uint256 value) private {
        vm.prank(owner);
        vm.assertTrue(token.approve(spender, value), "approve");
    }

    function accounts() internal view override returns (address[] memory who) {
        who = new address[](7);
        (who[0], who[1], who[2], who[3]) = (A, B, address(pool), address(router));
        (who[4], who[5], who[6]) = (address(vault), address(route), address(trip));
    }

    /// Adds the vault's words. The asset and the cap are immutables, so the vault has only the three slots of its shares.
    function stateDigest() internal view override returns (bytes32) {
        address[] memory who = accounts();
        bytes memory words = abi.encode(super.stateDigest(), vm.load(address(vault), 0));
        for (uint256 i = 0; i < who.length; i++) {
            words = bytes.concat(words, vm.load(address(vault), mapSlot(who[i], 1)));
            for (uint256 j = 0; j < who.length; j++) {
                words = bytes.concat(words, vm.load(address(vault), allowanceSlot(who[i], who[j])));
            }
        }
        return keccak256(words);
    }

    function routeCall(uint256 minOut) private view returns (bytes memory) {
        return abi.encodeCall(IVaultRouter.swapAndDeposit, (address(pool), address(vault), 100, minOut, B));
    }

    function tripCall(uint256 minBack) private view returns (bytes memory) {
        return abi.encodeCall(RoundTrip.run, (pool, vault, route, 100, 906, minBack));
    }

    function checkVault(uint256 assets, uint256 shares) private view {
        vm.assertEq(vault.totalAssets(), assets, "assets");
        vm.assertEq(y.balanceOf(address(vault)), assets, "Y in the vault");
        vm.assertEq(vault.totalSupply(), shares, "shares");
    }

    /// The pool pays 906 Y for 100 X, and an empty vault gives one share for each. B receives them.
    function bought() private {
        open(1_000_000);
        allow(x, A, address(route), 100);
        vm.prank(A);
        vm.assertEq(route.swapAndDeposit(address(pool), address(vault), 100, 906, B), 906, "shares");
    }

    function test_swapAndDepositInOneCall() public {
        open(1_000_000);
        allow(x, A, address(route), 100);
        vm.recordLogs();
        (bool ok, bytes memory output) = send(A, address(route), routeCall(906));
        Log[] memory logs = vm.getRecordedLogs();
        vm.assertTrue(ok, "a minimum of 906 is met");
        vm.assertEq(output, abi.encode(906), "raw return data");
        vm.assertEq(logs.length, 10, "log count");
        checkLog(logs[0], address(x), TRANSFER, A, address(route), 100);
        checkLog(logs[1], address(x), APPROVAL, address(route), address(pool), 100);
        checkLog(logs[2], address(x), TRANSFER, address(route), address(pool), 100);
        checkLog(logs[3], address(y), TRANSFER, address(pool), address(route), 906);
        checkLog(logs[4], address(pool), SWAP, address(route), abi.encode(100, 906, true));
        checkLog(logs[5], address(y), APPROVAL, address(route), address(vault), 906);
        checkLog(logs[6], address(y), TRANSFER, address(route), address(vault), 906);
        checkLog(logs[7], address(vault), TRANSFER, address(0), B, 906);
        vm.assertEq(logs[8].topics[2], word(B), "the shares are B's");
        checkLogBody(logs[8], address(vault), VAULT_DEPOSIT, address(route), abi.encode(906, 906));
        vm.assertEq(logs[9].topics[2], word(B), "the receiver is B");
        checkLogBody(logs[9], address(route), ROUTED, A, abi.encode(100, 906, 906));
        checkReserves(1100, 9094);
        checkVault(906, 906);
        checkBalances(A, 998900, 990000);
        checkBalances(address(route), 0, 0);
        checkAllowances(address(route), address(pool), 0, 0);
        checkAllowances(address(route), address(vault), 0, 0);
        checkAllowances(A, address(route), 0, 0);
    }

    // 94 Y of yield make 906 shares worth 1000 Y, so 500 shares pay floor(500 * 1000 / 906) = 551. Swapping those back
    // pays floor(997 * 551 * 1100 / (1000 * 9094 + 997 * 551)) = floor(604281700 / 9643347) = 62 X.
    function test_redeemWithYieldAndSwapBack() public {
        bought();
        vm.prank(A);
        y.transfer(address(vault), 94);
        refuse(B, address(vault), abi.encodeCall(IVault.redeem, (907, B, B)), "");
        refuse(A, address(vault), abi.encodeCall(IVault.redeem, (1, A, B)), "");
        vm.recordLogs();
        (bool ok, bytes memory output) = send(B, address(vault), abi.encodeCall(IVault.redeem, (500, B, B)));
        Log[] memory logs = vm.getRecordedLogs();
        vm.assertTrue(ok, "redeem");
        vm.assertEq(output, abi.encode(551), "raw return data");
        vm.assertEq(logs.length, 3, "log count");
        checkLog(logs[0], address(vault), TRANSFER, B, address(0), 500);
        checkLog(logs[1], address(y), TRANSFER, address(vault), B, 551);
        vm.assertEq(logs[2].topics[2], word(B), "receiver");
        vm.assertEq(logs[2].topics[3], word(B), "owner");
        checkLogBody(logs[2], address(vault), VAULT_WITHDRAW, B, abi.encode(551, 500));
        checkVault(449, 406);
        allow(y, B, address(pool), 551);
        refuse(B, address(pool), abi.encodeCall(IPool.swapYForX, (551, 63)), "");
        vm.prank(B);
        vm.assertEq(pool.swapYForX(551, 62), 62, "X paid back");
        checkBalances(B, 62, 0);
        checkReserves(1038, 9645);
    }

    // Without yield all 906 Y come back, and pay floor(997 * 906 * 1100 / (1000 * 9094 + 997 * 906)) = 99 X.
    function test_roundTripInOneTransaction() public {
        open(906);
        allow(x, A, address(trip), 100);
        refuse(A, address(trip), tripCall(100), "");
        (bool ok, bytes memory output) = send(A, address(trip), tripCall(99));
        vm.assertTrue(ok, "a minimum of 99 is met");
        vm.assertEq(output, abi.encode(99), "raw return data");
        checkReserves(1001, 10000);
        checkVault(0, 0);
        checkBalances(A, 998999, 990000);
        checkBalances(address(trip), 0, 0);
    }

    function test_refusedPullUndoesTheRoute() public {
        open(1_000_000);
        allow(x, A, address(route), 99);
        refuse(A, address(route), routeCall(906), "");
    }

    function test_minimum907UndoesTheRoute() public {
        open(1_000_000);
        allow(x, A, address(route), 100);
        refuse(A, address(route), routeCall(907), "");
    }

    // The pool has 500 Y left, so its payout fails after X has moved to the router and on to the pool.
    function test_failedPayoutUndoesTheRoute() public {
        open(1_000_000);
        allow(x, A, address(route), 100);
        vm.prank(address(pool));
        y.transfer(B, 9500);
        refuse(A, address(route), routeCall(906), "");
        vm.prank(B);
        y.transfer(address(pool), 9500);
        vm.prank(A);
        vm.assertEq(route.swapAndDeposit(address(pool), address(vault), 100, 906, B), 906, "only the Y was missing");
    }

    // The last call fails after two swaps of tokens and the vault's own pull. One more share of room is enough.
    function test_capOf905UndoesTheRoute() public {
        open(905);
        allow(x, A, address(route), 100);
        refuse(A, address(route), routeCall(906), "");
        checkBalances(A, 999000, 990000);
        vault = IVault(deploy("COMPAT_V", abi.encode(y, 906)));
        vm.prank(A);
        vm.assertEq(route.swapAndDeposit(address(pool), address(vault), 100, 906, B), 906, "a cap of 906 is met");
    }

    /// Every call of the round trip that can fail, in order.
    function steps() private view returns (Step[] memory list) {
        list = new Step[](16);
        (address t, address r, address p, address v) = (address(trip), address(route), address(pool), address(vault));
        list[0] = Step(address(x), abi.encodeCall(IToken.transferFrom, (A, t, 100)), true, true);
        list[1] = Step(address(x), abi.encodeCall(IToken.approve, (r, 100)), true, true);
        list[2] = Step(r, abi.encodeCall(IVaultRouter.swapAndDeposit, (p, v, 100, 906, t)), true, false);
        list[3] = Step(address(x), abi.encodeCall(IToken.transferFrom, (t, r, 100)), true, true);
        list[4] = Step(address(x), abi.encodeCall(IToken.approve, (p, 100)), true, true);
        list[5] = Step(p, abi.encodeCall(IPool.swapXForY, (100, 906)), true, false);
        list[6] = Step(address(x), abi.encodeCall(IToken.transferFrom, (r, p, 100)), false, true);
        list[7] = Step(address(y), abi.encodeCall(IToken.transfer, (r, 906)), false, true);
        list[8] = Step(address(y), abi.encodeCall(IToken.approve, (v, 906)), true, true);
        list[9] = Step(v, abi.encodeCall(IVault.deposit, (906, t)), true, false);
        list[10] = Step(address(y), abi.encodeCall(IToken.transferFrom, (r, v, 906)), true, true);
        list[11] = Step(v, abi.encodeCall(IVault.redeem, (906, t, t)), true, false);
        list[12] = Step(address(y), abi.encodeCall(IToken.transfer, (t, 906)), true, true);
        list[13] = Step(address(y), abi.encodeCall(IToken.approve, (p, 906)), true, true);
        list[14] = Step(p, abi.encodeCall(IPool.swapYForX, (906, 99)), true, false);
        list[15] = Step(address(x), abi.encodeCall(IToken.transfer, (t, 99)), false, true);
    }

    /// Refuses each call in turn with `REASON`, which must arrive unless the pool, which hides reasons, is in between.
    function test_eachRefusedCallUndoesTheTrip() public {
        open(906);
        allow(x, A, address(trip), 100);
        Step[] memory list = steps();
        for (uint256 i = 0; i < list.length; i++) {
            vm.mockCallRevert(list[i].target, list[i].data, REASON);
            refuse(A, address(trip), tripCall(99), list[i].bubbles ? REASON : bytes(""));
            vm.clearMockedCalls();
        }
        completes();
    }

    /// Answers `false` to each token call in turn. The router and the client already hold what the trip needs and
    /// have approved it, so one that ignores the answer would carry on with its own tokens.
    function test_eachFalseAnswerUndoesTheTrip() public {
        open(906);
        allow(x, A, address(trip), 100);
        for (uint256 i = 0; i < 2; i++) {
            address holder = i == 0 ? address(route) : address(trip);
            vm.startPrank(A);
            x.transfer(holder, 100);
            y.transfer(holder, 906);
            vm.stopPrank();
            allow(x, holder, address(route), 100);
            approve(holder, address(pool), 100, 906);
            allow(y, holder, address(vault), 906);
        }
        Step[] memory list = steps();
        for (uint256 i = 0; i < list.length; i++) {
            if (!list[i].answers) continue;
            vm.mockCall(list[i].target, list[i].data, abi.encode(false));
            refuse(A, address(trip), tripCall(99), "");
            vm.clearMockedCalls();
        }
        completes();
    }

    /// A vault that ignores the answer would give shares for nothing, or burn them and pay nothing.
    function test_vaultRefusesAFalseAnswer() public {
        bought();
        vm.mockCall(address(y), abi.encodeCall(IToken.transferFrom, (A, address(vault), 100)), abi.encode(false));
        refuse(A, address(vault), abi.encodeCall(IVault.deposit, (100, A)), "");
        vm.mockCall(address(y), abi.encodeCall(IToken.transfer, (B, 906)), abi.encode(false));
        refuse(B, address(vault), abi.encodeCall(IVault.redeem, (906, B, B)), "");
    }

    /// Nothing of the failures is left, so the trip that failed now succeeds.
    function completes() private {
        (bool ok, bytes memory output) = send(A, address(trip), tripCall(99));
        vm.assertTrue(ok, "the trip succeeds once nothing refuses");
        vm.assertEq(output, abi.encode(99), "raw return data");
    }
}
