// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

struct Point {
    int16 x;
    bytes3 tag;
}

struct Line {
    Point from;
    Point to;
    bool closed;
}

interface IShapes {
    error Rejected(Line line, uint8[2] pair);

    function flip(Line calldata line) external pure returns (Line memory);
    function transpose(uint8[2][3] calldata grid) external pure returns (uint8[3][2] memory);
    function pick(Line[2] calldata lines, uint256 at) external pure returns (Line memory, uint256);
    function refuse(Line calldata line, uint8[2] calldata pair) external pure;
}

contract Shapes is IShapes {
    event Moved(bytes3 indexed tag, Line line, uint8[2] pair);

    function flip(Line calldata line) external pure returns (Line memory) {
        return Line(line.to, line.from, !line.closed);
    }

    function transpose(uint8[2][3] calldata grid) external pure returns (uint8[3][2] memory out) {
        for (uint256 i = 0; i < 3; i++) {
            for (uint256 j = 0; j < 2; j++) {
                out[j][i] = grid[i][j];
            }
        }
    }

    function pick(Line[2] calldata lines, uint256 at) external pure returns (Line memory, uint256) {
        return (lines[at], at);
    }

    function report(Line calldata line, uint8[2] calldata pair) external {
        emit Moved(line.from.tag, line, pair);
    }

    function refuse(Line calldata line, uint8[2] calldata pair) external pure {
        revert Rejected(line, pair);
    }
}

// Sends the same shapes to another contract and passes its answer on.
contract ShapeCaller {
    function flip(IShapes target, Line calldata line) external view returns (Line memory) {
        return target.flip(line);
    }

    function transpose(IShapes target, uint8[2][3] calldata grid) external view returns (uint8[3][2] memory) {
        return target.transpose(grid);
    }

    function second(IShapes target, Line[2] calldata lines) external view returns (uint256, Line memory) {
        (Line memory line, uint256 at) = target.pick(lines, 1);
        return (at, line);
    }

    function refusal(IShapes target, Line calldata line, uint8[2] calldata pair) external view returns (bytes memory) {
        try target.refuse(line, pair) {
            return "";
        } catch (bytes memory why) {
            return why;
        }
    }
}
