// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256 value;

    modifier below(uint256 v, uint256 limit) {
        require(v < limit);
        _;
    }

    function small(uint256 v) external below(v, 10) {
        value = v;
    }

    function large(uint256 v) external below(v, 100) {
        value = v;
    }
}
