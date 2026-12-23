// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint8 constant K = 200;
    uint8 constant L = K + 100;

    function k() external pure returns (uint8) {
        return K;
    }

    function l() external pure returns (uint8) {
        return L;
    }
}
