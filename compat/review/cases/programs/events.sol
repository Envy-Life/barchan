// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

enum Mood { Calm, Loud, Off }

contract C {
    event Mixed(int8 indexed a, bytes4 indexed b, bool indexed c, uint24 d, int40 e, bytes3 f, Mood g);
    event Bare();
    event Where(address indexed who, address here, Mood indexed m);
    function all(int8 a, bytes4 b, bool c, uint24 d, int40 e, bytes3 f, Mood g) external {
        emit Mixed(a, b, c, d, e, f, g);
        emit Bare();
        if (c) emit Where(msg.sender, address(this), g);
    }
    function lost(uint8 n) external {
        for (uint8 i = 0; i < n; i++) emit Bare();
        require(n != 3);
        assert(n != 4);
    }
}
