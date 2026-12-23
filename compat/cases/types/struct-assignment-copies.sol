// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    struct Point {
        uint256 x;
        uint256 y;
    }

    function f(uint256 x) external pure returns (uint256, uint256) {
        Point memory p = Point(x, 2);
        Point memory q = p;
        q.x += 5;
        return (p.x, q.x);
    }
}
