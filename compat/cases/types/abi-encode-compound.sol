// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

interface Token {
    function pay(address[] calldata to, uint256 value) external;
}

contract C {
    struct Pair {
        int16 number;
        string text;
    }

    function encode(uint8[2] calldata a, Pair calldata p, string[] calldata s) external pure returns (bytes memory) {
        return abi.encode(a, p, s);
    }

    function decode(bytes calldata data) external pure returns (string[] memory, Pair memory, uint8[2] memory) {
        (uint8[2] memory a, Pair memory p, string[] memory s) = abi.decode(data, (uint8[2], Pair, string[]));
        return (s, p, a);
    }

    function pay(address[] calldata to) external pure returns (bytes memory) {
        return abi.encodeCall(Token.pay, (to, 5));
    }
}
