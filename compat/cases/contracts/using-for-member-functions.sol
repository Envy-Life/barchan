// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

function plus(uint256 a, uint256 b) pure returns (uint256) {
    return a + b;
}

library Math {
    function square(uint256 a) internal pure returns (uint256) {
        return a * a;
    }
}

contract C {
    using Math for uint256;
    using {plus} for uint256;

    function f(uint256 x) external pure returns (uint256) {
        return x.square().plus(3);
    }
}
