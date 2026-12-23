// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    enum Pair {
        First,
        Second
    }

    function check(bool ok) external pure {
        assert(ok);
    }

    function div(uint256 a, uint256 b) external pure returns (uint256) {
        return a / b;
    }

    function pick(uint256 i) external pure returns (Pair) {
        return Pair(i);
    }

    function at(uint256 i) external pure returns (uint256) {
        uint256[2] memory list = [uint256(7), 8];
        return list[i];
    }
}
