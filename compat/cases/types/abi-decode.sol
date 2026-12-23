// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function decode(bytes calldata data) external pure returns (uint256, bool) {
        return abi.decode(data, (uint256, bool));
    }
}
