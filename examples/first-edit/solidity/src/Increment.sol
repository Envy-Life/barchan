// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.30;

contract Increment {
    /// @return x + 1
    function increment(uint8 x) external pure returns (uint8) {
        require(x < 255);
        return x + 1;
    }
}
