// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract Fixed {
    uint256 immutable set = block.number;

    function get() external view returns (uint256) {
        return set;
    }
}
