// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract C {
    uint8 before = 0x11;
    string public text;
    bytes public raw;
    uint8 behind = 0x22;

    function setText(string calldata s) external {
        text = s;
    }

    function setRaw(bytes calldata b) external {
        raw = b;
    }
}
