// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract Unknown {
    function get() external pure returns (uint256) {
        return missing;
    }
}
