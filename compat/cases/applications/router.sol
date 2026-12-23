// SPDX-License-Identifier: Apache-2.0
// Reference router: takes X from the caller, swaps it for Y in a pool and deposits all of the Y in a vault for
// `receiver`. The deposit is the final call, so its failure must undo the swap.
pragma solidity 0.8.30;

interface IRoutedToken {
    function approve(address spender, uint256 value) external returns (bool);
    function transferFrom(address from, address to, uint256 value) external returns (bool);
}

interface IRoutedPool {
    function tokenX() external view returns (address);
    function tokenY() external view returns (address);
    function swapXForY(uint256 amountIn, uint256 minOut) external returns (uint256);
}

interface IRoutedVault {
    function deposit(uint256 assets, address receiver) external returns (uint256);
}

contract Router {
    event Routed(address indexed caller, address indexed receiver, uint256 paid, uint256 bought, uint256 shares);

    function swapAndDeposit(address pool, address vault, uint256 amountIn, uint256 minOut, address receiver)
        external
        returns (uint256 shares)
    {
        IRoutedToken input = IRoutedToken(IRoutedPool(pool).tokenX());
        IRoutedToken output = IRoutedToken(IRoutedPool(pool).tokenY());
        require(input.transferFrom(msg.sender, address(this), amountIn));
        require(input.approve(pool, amountIn));
        uint256 bought = IRoutedPool(pool).swapXForY(amountIn, minOut);
        require(output.approve(vault, bought));
        shares = IRoutedVault(vault).deposit(bought, receiver);
        emit Routed(msg.sender, receiver, amountIn, bought, shares);
    }
}
