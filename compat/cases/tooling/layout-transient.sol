// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract Transient {
    uint256 kept;
    uint256 transient lock;
    uint128 transient low;
    address keeper;
    bool transient flag;
}
