// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract Overloads {
    enum Mode {
        Off,
        On
    }

    struct Pair {
        uint256 left;
        address right;
    }

    function set(uint256) external {}
    function set(address) external {}
    function set(uint256, address) external {}
    function store(Pair[] calldata, bytes calldata, uint8[2] calldata) external {}
    function use(Overloads, Mode, address payable) external {}
}
