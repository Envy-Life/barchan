// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract C {
    function escaped() external pure returns (bytes memory) {
        return "\n\r\t\"\'\\abc";
    }

    function codes() external pure returns (bytes memory) {
        return "\x41\u00e9\x00\xff";
    }

    function word() external pure returns (bytes32) {
        return "stringliteral";
    }
}
