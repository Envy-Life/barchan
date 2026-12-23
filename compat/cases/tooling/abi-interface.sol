// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract Described {
    enum Mode {
        Off,
        On
    }

    function describe(uint8 small, int16 signed, bytes4 tag, address who, Mode mode)
        external
        pure
        returns (bool, uint128)
    {
        return (mode == Mode.On && signed < 0 && tag != 0 && who != address(0), small);
    }
}
