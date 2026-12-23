// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

enum Mode {
    Off,
    On
}

library Math {
    enum Rounding {
        Down,
        Up
    }
}

abstract contract Base {
    enum Side {
        Buy,
        Sell
    }
}

contract Enums is Base {
    function pick(Mode mode, Math.Rounding rounding, Side side, uint8 raw) external pure returns (Side, uint8) {
        if (mode == Mode.On && rounding == Math.Rounding.Up) {
            return (Side.Sell, raw);
        }
        return (side, raw);
    }
}

contract Traded is Base {
    event Trade(Side indexed side, Side kind, uint8 raw);
}
