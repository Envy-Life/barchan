// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract Estimated {
    uint256[] list;

    function clear() external {
        delete list;
    }

    function one() external pure returns (uint256) {
        return 1;
    }
}
