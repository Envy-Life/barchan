// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

struct Point {
    uint256 x;
    uint256 y;
}

contract C {
    function arrays(uint256 x) external pure returns (uint256, uint256, uint256, uint256) {
        uint256[2] memory a = [x, 2];
        uint256[2] memory b = [a[0], a[1]];
        b[0] = 9;
        return (a[0], a[1], b[0], b[1]);
    }

    function structs(uint256 x) external pure returns (uint256, uint256, uint256, uint256) {
        Point memory p = Point(x, 2);
        Point memory q = Point(p.x, p.y);
        q.x = 9;
        return (p.x, p.y, q.x, q.y);
    }

    function raised(Point memory p) internal pure returns (uint256) {
        Point memory own = Point(p.x, p.y);
        own.x += 1;
        return own.x;
    }

    function arguments(uint256 x) external pure returns (uint256, uint256) {
        Point memory p = Point(x, 2);
        uint256 result = raised(p);
        return (result, p.x);
    }
}
