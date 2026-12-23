// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract Values {
    enum Mode {
        Off,
        On
    }

    event Sample(
        address indexed who, int16 indexed delta, bytes4 indexed tag, uint8 small, bool flag, uint256 amount, int8 low
    );
    event Ping();

    uint8 public first;
    int16 public second;
    address public third;

    constructor(uint8 a, int16 b, address c) {
        first = a;
        second = b;
        third = c;
    }

    function echo(int16 a, bytes4 b, address c, bool d, uint8 e)
        external
        pure
        returns (int16, bytes4, address, bool, uint8)
    {
        return (a, b, c, d, e);
    }

    function small(uint8 x) external pure returns (uint8) {
        return x;
    }

    function signed(int16 x) external pure returns (int16) {
        return x;
    }

    function tag(bytes4 x) external pure returns (bytes4) {
        return x;
    }

    function flag(bool x) external pure returns (bool) {
        return x;
    }

    function who(address x) external pure returns (address) {
        return x;
    }

    function mode(Mode x) external pure returns (Mode) {
        return x;
    }

    function sample(int16 delta, bytes4 mark, int8 low) external {
        emit Sample(msg.sender, delta, mark, 7, true, 1000, low);
        emit Ping();
    }
}
