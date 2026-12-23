// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function known() external pure returns (uint256) {
        return 1;
    }

    fallback(bytes calldata input) external returns (bytes memory) {
        return input;
    }
}
