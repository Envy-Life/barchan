// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

struct Point {
    uint256 x;
    uint256 y;
}

struct Line {
    Point from;
    Point to;
    uint8 tag;
}

contract C {
    function flip(Point memory p) internal pure returns (Point memory) {
        return Point({y: p.x, x: p.y});
    }

    function swapped(uint256 x, uint256 y) external pure returns (uint256, uint256) {
        Point memory p = flip(Point(x, y));
        return (p.x, p.y);
    }

    function nested(uint256 a, uint256 b, uint256 c) external pure returns (uint256, uint256, uint256, uint256) {
        Line memory line = Line(Point(a, b), Point(c, a), 0);
        line.to.y += line.from.x;
        return (line.from.x, line.from.y, line.to.x, line.to.y);
    }

    function total(uint256 a, uint256 b, uint256 c) external pure returns (uint256 sum) {
        Point[3] memory points = [Point(a, 2), Point(b, 3), Point(c, 4)];
        for (uint256 i = 0; i < points.length; i++) {
            sum += points[i].x * points[i].y;
        }
    }

    function tag(uint8 start, uint8 more) external pure returns (uint256, uint256, uint256, uint256, uint256) {
        Line memory line = Line(Point(1, 2), Point(3, 4), start);
        line.tag += more;
        return (line.from.x, line.from.y, line.to.x, line.to.y, line.tag);
    }
}
