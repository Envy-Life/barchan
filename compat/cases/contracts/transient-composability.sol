// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256 transient multiplier;

    function setMultiplier(uint256 mul) external {
        multiplier = mul;
    }

    function multiply(uint256 value) external view returns (uint256) {
        return value * multiplier;
    }
}

contract Batch {
    function run(C service) external returns (uint256, uint256) {
        service.setMultiplier(42);
        return (service.multiply(1), service.multiply(2));
    }
}
