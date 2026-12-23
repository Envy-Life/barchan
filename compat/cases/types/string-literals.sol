// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function escaped() external pure returns (bytes memory) {
        return "\n\"\'\\abc\
def";
    }

    function joined() external pure returns (string memory) {
        return "foo" 'bar';
    }

    function word() external pure returns (bytes32) {
        return "stringliteral";
    }

    function codes() external pure returns (bytes memory) {
        return "\x41\u00e9";
    }
}
