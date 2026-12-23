// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256[20] x;

    function f() external {
        g(x);
        h(x);
    }

    function g(uint256[20] memory y) internal pure {
        y[2] = 3;
    }

    function h(uint256[20] storage y) internal {
        y[3] = 4;
    }

    function aliased() external pure returns (uint256) {
        uint256[2] memory a;
        uint256[2] memory b = a;
        b[0] = 5;
        return a[0];
    }
}
