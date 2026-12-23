// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function slice(bytes calldata x, uint256 start, uint256 end) external pure returns (bytes memory) {
        return x[start:end];
    }

    function open(bytes calldata x) external pure returns (bytes memory, bytes memory, bytes1) {
        return (x[:2], x[2:], x[1:][0]);
    }
}
