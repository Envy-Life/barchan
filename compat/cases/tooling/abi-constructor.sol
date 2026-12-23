// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract Founded {
    uint256 private stored;

    constructor(address by, uint256 amount) {
        require(by != address(0));
        stored = amount;
    }

    function value() external view returns (uint256) {
        return stored;
    }
}
