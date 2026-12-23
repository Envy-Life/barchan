// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract OffByOne {
    function next(uint256 x) external pure returns (uint256) {
        return x + 2;
    }
}
