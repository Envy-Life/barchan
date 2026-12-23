// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

interface IToken {
    event Transfer(address indexed from, address indexed to, uint256 value);
    event Approval(address indexed owner, address indexed spender, uint256 value);

    function totalSupply() external view returns (uint256);
    function balanceOf(address account) external view returns (uint256);
    function allowance(address owner, address spender) external view returns (uint256);
    function transfer(address to, uint256 value) external returns (bool);
    function approve(address spender, uint256 value) external returns (bool);
    function transferFrom(address from, address to, uint256 value) external returns (bool);
}

interface IPool {
    event Swap(address indexed trader, uint256 amountIn, uint256 amountOut, bool xForY);
    event Deposit(address indexed provider, uint256 shares, uint256 amountX, uint256 amountY);
    event Withdraw(address indexed provider, uint256 shares, uint256 amountX, uint256 amountY);

    function tokenX() external view returns (address);
    function tokenY() external view returns (address);
    function reserves() external view returns (uint256, uint256);
    function totalShares() external view returns (uint256);
    function sharesOf(address account) external view returns (uint256);
    function seed(uint256 amountX, uint256 amountY) external returns (uint256);
    function addLiquidity(uint256 shares, uint256 maxX, uint256 maxY) external returns (uint256, uint256);
    function removeLiquidity(uint256 shares, uint256 minX, uint256 minY) external returns (uint256, uint256);
    function swapXForY(uint256 amountIn, uint256 minOut) external returns (uint256);
    function swapYForX(uint256 amountIn, uint256 minOut) external returns (uint256);
}
