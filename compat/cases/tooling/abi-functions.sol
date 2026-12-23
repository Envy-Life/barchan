// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract Register {
    uint256 private stored;

    function mul(uint256 a, uint256 b) external pure returns (uint256) {
        return a * b;
    }

    function set(uint256 amount) external {
        stored = amount;
    }

    function value() external view returns (uint256) {
        return stored;
    }
}
