// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

interface IEcho {
    function ping(uint256 v) external;
}

contract Echo is IEcho {
    event Ping(address indexed by, uint256 v);

    function ping(uint256 v) external {
        emit Ping(msg.sender, v);
    }
}

contract C {
    event Bare();
    event Hidden(uint256 indexed a, bytes3 indexed b, address indexed c, bool indexed d, int16 e) anonymous;
    event Plain(address indexed who, bytes3 indexed tag, int16 indexed n, uint256 v, string note);
    event Silent(string note) anonymous;

    function fire(IEcho echo) external {
        emit Plain(msg.sender, 0x616263, -2, 7, "first");
        emit Hidden(1, 0x010203, msg.sender, true, -3);
        echo.ping(9);
        emit Bare();
        emit Silent("last");
    }
}
