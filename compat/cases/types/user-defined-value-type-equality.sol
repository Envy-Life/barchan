// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

type Id is uint256;

contract C {
    function same(Id a, Id b) external pure returns (bool) {
        return a == b;
    }
}
