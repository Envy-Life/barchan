// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract Root {
    function run() internal pure virtual returns (uint256) {
        return 1;
    }
}

contract Middle is Root {}

contract C is Middle {
    function run() internal pure override returns (uint256) {
        return 2;
    }

    function named() external pure returns (uint256) {
        return Middle.run();
    }

    function plain() external pure returns (uint256) {
        return run();
    }
}
