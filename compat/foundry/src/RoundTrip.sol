// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

import {IPool, IToken, IVault, IVaultRouter} from "./Interfaces.sol";

/// @notice One Solidity client of the whole route of RFC 0036. It takes X from its caller, swaps it for Y and deposits
///         the Y through the router, redeems every share, swaps the Y back on the pool and returns the X.
contract RoundTrip {
    function run(IPool pool, IVault vault, IVaultRouter router, uint256 amountIn, uint256 minOut, uint256 minBack)
        external
        returns (uint256 back)
    {
        (IToken x, IToken y) = (IToken(pool.tokenX()), IToken(pool.tokenY()));
        require(vault.asset() == address(y));
        require(x.transferFrom(msg.sender, address(this), amountIn));
        require(x.approve(address(router), amountIn));
        uint256 shares = router.swapAndDeposit(address(pool), address(vault), amountIn, minOut, address(this));
        uint256 redeemed = vault.redeem(shares, address(this), address(this));
        require(y.approve(address(pool), redeemed));
        back = pool.swapYForX(redeemed, minBack);
        require(x.transfer(msg.sender, back));
    }
}
