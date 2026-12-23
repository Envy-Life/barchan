// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

function sub_uint160(uint160 a, uint160 b) pure returns (uint160) { unchecked { return a - b; } }
function div_uint8(uint8 a, uint8 b) pure returns (uint8) { unchecked { return a / b; } }
function add_uint16(uint16 a, uint16 b) pure returns (uint16) { unchecked { return a + b; } }
function sub_uint16(uint16 a, uint16 b) pure returns (uint16) { unchecked { return a - b; } }
function add_uint8(uint8 a, uint8 b) pure returns (uint8) { unchecked { return a + b; } }
function mul_uint64(uint64 a, uint64 b) pure returns (uint64) { unchecked { return a * b; } }
function sub_uint8(uint8 a, uint8 b) pure returns (uint8) { unchecked { return a - b; } }
function mul_uint40(uint40 a, uint40 b) pure returns (uint40) { unchecked { return a * b; } }
function add_uint40(uint40 a, uint40 b) pure returns (uint40) { unchecked { return a + b; } }

contract C {
    function f0(bytes26 p0, bool p1, uint8 p2) external pure returns (bool) {
        return bytes13(0x8fff5a52f1a05885ac7671863c) != bytes22(uint176(uint8(0) & p2));
    }
    function f1(int128 p0, uint40 p1, bytes26 p2) external pure returns (uint8, uint16, uint64) {
        uint8 v0 = uint8(1);
        uint16 v1 = uint16(26433);
        uint64[3] memory arr = [uint64(1), 2, 3];
        if (!false ? uint24(0) != uint136(87112285931760246646623899502532662132735) : (false ? true : true)) {
            arr[v0 % 3] += (uint64(221) & uint24(7)) - (uint64(0) | uint64(18446744073709551615));
            for (uint256 i12_389958 = 0; i12_389958 < 2; i12_389958++) {
                v0 ^= uint8(p1) * (uint8(254) | v0) * uint8(bytes1(bytes10(0xea981155dcc082e4fbb2)));
                v1 = ((true ? false : false) ? v1 * v1 : uint16(0)) - ((v1 & v1) + uint16(bytes2(0x98a2)));
            }
            v0 = uint8(~uint96(79228162514264337593543950335)) * ((uint8(0) << v0) * uint8(uint40(1)));
            v1 = uint16(sub_uint160(uint160(1461501637330902918203684832716283019655932542974), uint160(0))) / (!false ? uint8(0) - v0 : uint8(1) * v0);
        } else {
            v0 = div_uint8(~v0, uint8(int8(7))) ^ ~uint8(int8(-128));
        }
        for (uint256 i8_438744 = 0; i8_438744 < 1; i8_438744++) {
            v1 -= true ? (uint72(1) < i8_438744 ? v1 : v1 + v1) : uint16(int16(-32768) | int16(7));
        }
        v1 = (add_uint16(uint16(472) - v1, v1 % uint16(141))) / v1;
        v1 = (sub_uint16(uint16(v1), v1 * v1)) / (div_uint8(false ? v0 : v0, add_uint8(uint8(0), v0)));
        return (v0, v1, arr[0] ^ arr[1] ^ arr[2]);
    }
    function f2(int248 p0, bytes11 p1, uint128 p2) external pure returns (bytes13) {
        return ~bytes13(bytes5(0x0000000000) & bytes5(0x5ae32379fa) | bytes2(bytes30(0x000000000000000000000000000000000000000000000000000000000000)));
    }
    function f3(uint8 p0, uint8 p1, bool p2) external pure returns (uint256, int256, uint64) {
        uint256 v0 = uint256(1);
        int256 v1 = int256(57896044618658097711785492504343953926634992332820282019728792003956564819967);
        uint64[3] memory arr = [uint64(1), 2, 3];
        arr[p1 % 3] = mul_uint64(uint40(0) - uint40(767205173879), uint64(18069229515209094361));
        return (v0, v1, arr[0] ^ arr[1] ^ arr[2]);
    }
    function f4(int136 p0, uint8 p1, bytes27 p2) external pure returns (uint8) {
        return (~uint24(7) >= uint64(14092219584700026673) - uint48(240082339112169) ? uint8(bytes1(bytes8(0xffffffffffffffff))) : (sub_uint8(p1, p1)) / (p1 >> p1)) - uint8(~uint248(0)) * (uint8(int8(127)) * (p1 + p1));
    }
    function f5(int64 p0, bool p1, uint8 p2) external pure returns (uint40, bytes7, uint64) {
        uint40 v0 = uint40(7);
        bytes7 v1 = bytes7(0xffffffffffffff);
        uint64[3] memory arr = [uint64(1), 2, 3];
        v0 += (uint48(0) == uint136(180) ? uint40(int40(-549755813888)) : v0 * v0) + uint40(1099511627775);
        v0 -= add_uint40(mul_uint40(~v0, uint16(0) * v0), ~uint32(2034037826) - (uint16(291) + uint32(154)));
        return (v0, v1, arr[0] ^ arr[1] ^ arr[2]);
    }
}
