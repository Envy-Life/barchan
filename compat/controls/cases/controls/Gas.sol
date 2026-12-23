// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract Good {
    function run() external pure returns (uint256) {
        return 1;
    }

    function fail() external pure {
        revert();
    }
}

contract Endless {
    function run() external pure returns (uint256) {
        while (true) {}
        return 1;
    }

    function fail() external pure {
        assembly {
            invalid()
        }
    }
}

contract NeverDeployed {
    constructor() {
        while (true) {}
    }

    function run() external pure returns (uint256) {
        return 1;
    }
}
