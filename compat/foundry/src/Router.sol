// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

import {IPool, IToken} from "./Interfaces.sol";

/// @notice A Solidity caller of the pool and both tokens. It takes the input from its caller, trades as itself
///         and forwards the output. It is the same bytecode in every run.
contract Router {
    /// The pool refused the swap; `reason` holds the bytes it reverted with.
    error SwapFailed(address pool, bytes reason);
    /// Raised on purpose after the inner work succeeded.
    error Abandoned(uint256 amount);

    /// The outer transaction survived an inner frame that did not.
    event Recovered(bytes reason);

    /// A typed call: a pool revert bubbles up unchanged.
    function swap(IPool pool, uint256 amountIn, uint256 minOut) public returns (uint256 out) {
        _fund(pool, amountIn);
        out = pool.swapXForY(amountIn, minOut);
        require(IToken(pool.tokenY()).transfer(msg.sender, out));
    }

    /// A low-level call: reports what the pool answered and leaves the input here if it refused.
    function swapLowLevel(IPool pool, uint256 amountIn, uint256 minOut) external returns (bool ok, bytes memory output) {
        _fund(pool, amountIn);
        (ok, output) = address(pool).call(abi.encodeCall(IPool.swapXForY, (amountIn, minOut)));
    }

    /// try/catch: wraps the pool's revert bytes in this contract's own error.
    function swapOrExplain(IPool pool, uint256 amountIn, uint256 minOut) external returns (uint256 out) {
        _fund(pool, amountIn);
        try pool.swapXForY(amountIn, minOut) returns (uint256 paid) {
            out = paid;
        } catch (bytes memory reason) {
            revert SwapFailed(address(pool), reason);
        }
        require(IToken(pool.tokenY()).transfer(msg.sender, out));
    }

    /// Completes the whole swap and then reverts.
    function swapThenAbandon(IPool pool, uint256 amountIn, uint256 minOut) public {
        revert Abandoned(swap(pool, amountIn, minOut));
    }

    /// Completes one token transfer and then reverts.
    function transferThenAbandon(IToken token, uint256 amount) public {
        require(token.transferFrom(msg.sender, address(this), amount));
        revert Abandoned(amount);
    }

    /// Runs `data` on this contract as an inner frame, which must revert. The transaction then succeeds, so only
    /// the inner frame's effects are undone. The inner caller is this contract, which must hold and approve funds.
    function recover(bytes calldata data) external {
        (bool ok, bytes memory reason) = address(this).call(data);
        require(!ok);
        emit Recovered(reason);
    }

    function approve(IToken token, address spender, uint256 amount) external {
        require(token.approve(spender, amount));
    }

    function _fund(IPool pool, uint256 amountIn) private {
        IToken input = IToken(pool.tokenX());
        require(input.transferFrom(msg.sender, address(this), amountIn));
        require(input.approve(address(pool), amountIn));
    }
}
