// SPDX-License-Identifier: Apache-2.0
// RFC 0030, LANG1: the hand-written Solidity peer of values.barchan.
pragma solidity 0.8.30;

enum Color {
    Red,
    Green,
    Blue
}

contract Values {
    function addOne(uint8 x) external pure returns (uint8) { return x + 1; }
    function addOneWrapping(uint8 x) external pure returns (uint8) { unchecked { return x + 1; } }
    function addOneGuarded(uint8 x) external pure returns (uint8) { require(x < type(uint8).max); return x + 1; }

    function divide(int8 a, int8 b) external pure returns (int8) { return a / b; }
    function divideWrapping(int8 a, int8 b) external pure returns (int8) { unchecked { return a / b; } }
    function remainder(int8 a, int8 b) external pure returns (int8) { return a % b; }
    function divideUnsigned(uint8 a, uint8 b) external pure returns (uint8) { return a / b; }
    function divideUnsignedWrapping(uint8 a, uint8 b) external pure returns (uint8) { unchecked { return a / b; } }
    function negate(int8 x) external pure returns (int8) { return -x; }
    function negateWrapping(int8 x) external pure returns (int8) { unchecked { return -x; } }

    function shiftRightOne(int8 x) external pure returns (int8) { return x >> 1; }
    function half(int8 x) external pure returns (int8) { return x / 2; }

    function lowByte(uint16 x) external pure returns (uint8) { return uint8(x); }
    function firstByte(bytes2 x) external pure returns (bytes1) { return bytes1(x); }
    function literalLowByte() external pure returns (uint8) { uint16 x = 0x1234; return uint8(x); }
    function literalFirstByte() external pure returns (bytes1) { bytes2 x = 0x1234; return bytes1(x); }

    function widen(int8 x) external pure returns (int256) { return x; }
    function widenBytes(bytes2 x) external pure returns (bytes4) { return x; }
    function addMixed(uint8 a, uint16 b) external pure returns (uint16) { return a + b; }
    function asUnsigned(int8 x) external pure returns (uint8) { return uint8(x); }
    function asSigned(uint8 x) external pure returns (int8) { return int8(x); }
    function asNumber(bytes4 x) external pure returns (uint32) { return uint32(x); }
    function asBytes(uint32 x) external pure returns (bytes4) { return bytes4(x); }

    function addressOf(uint160 x) external pure returns (address) { return address(x); }
    function numberOf(address x) external pure returns (uint160) { return uint160(x); }
    function bytesOf(address x) external pure returns (bytes20) { return bytes20(x); }
    function addressOfBytes(bytes20 x) external pure returns (address) { return address(x); }
    function below(address a, address b) external pure returns (bool) { return a < b; }
    function someone() external pure returns (address) { return 0xf39Fd6e51aad88F6F4ce6aB8827279cffFb92266; }

    function color(uint8 x) external pure returns (uint8) { return uint8(Color(x)); }
    function isGreen(Color c) external pure returns (bool) { return c == Color.Green; }
    function pick(uint256 i) external pure returns (uint256) {
        uint256[4] memory a = [uint256(10), 20, 30, 40];
        return a[i];
    }
    function check(bool ok) external pure { assert(ok); }

    function bounds() external pure returns (uint8, int8, int8, int256) {
        return (type(uint8).max, type(int8).min, type(int8).max, type(int256).min);
    }
    function literals() external pure returns (uint256, uint256, int8) { return (10e18, 1_000, -128); }
}
