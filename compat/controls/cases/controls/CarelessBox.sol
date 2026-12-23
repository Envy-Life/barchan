// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

// `Box` with three mistakes, each of which one control calls. `next` also reverts with empty data, as Barchan does.
contract CarelessBox {
    uint256 a;
    uint256 b;

    // Writes the other slot, which no getter shows.
    function set(uint256 x) external {
        b = x;
    }

    // Keeps the money.
    function pay(address payable) external payable {}

    // Is wrong at 5.
    function next(uint256 x) external pure returns (uint256) {
        require(x < 10);
        return x == 5 ? 7 : x + 1;
    }
}
