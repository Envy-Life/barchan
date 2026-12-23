// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract Debugged {
    function total(uint256 a, uint256 b) public pure returns (uint256 c) {
        c = a + b;
    }

    function twice(uint256 a) external pure returns (uint256) {
        return total(a, a);
    }
}
