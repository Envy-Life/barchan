// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

library Doubler {
    function double(uint256 a) external pure returns (uint256) {
        return 2 * a;
    }
}

contract Linked {
    function run(uint256 a) external pure returns (uint256) {
        return Doubler.double(a);
    }
}
