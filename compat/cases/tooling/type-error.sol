// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract Mismatched {
    uint256 private stored;

    function set(bool flag) external {
        stored = flag;
    }
}
