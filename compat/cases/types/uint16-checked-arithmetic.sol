// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function quote(uint16 x) external pure returns (uint16) {
        return x < 10 ? x + 1 : (x - 10) * 3;
    }
}
