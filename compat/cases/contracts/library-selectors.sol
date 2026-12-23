// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

library L {
    struct S {
        uint256 x;
    }

    function f(uint256 v, S storage s) external {
        s.x = v;
    }

    function g(uint256 v) external pure returns (uint256) {
        return v;
    }
}

contract C {
    function ids() external pure returns (bytes4, bytes4) {
        return (L.f.selector, L.g.selector);
    }
}
