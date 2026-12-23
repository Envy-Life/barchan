// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

function add_uint8(uint8 a, uint8 b) pure returns (uint8) { unchecked { return a + b; } }
function sub_uint8(uint8 a, uint8 b) pure returns (uint8) { unchecked { return a - b; } }
function sub_int8(int8 a, int8 b) pure returns (int8) { unchecked { return a - b; } }
function add_int16(int16 a, int16 b) pure returns (int16) { unchecked { return a + b; } }
function mul_uint128(uint128 a, uint128 b) pure returns (uint128) { unchecked { return a * b; } }
function div_uint128(uint128 a, uint128 b) pure returns (uint128) { unchecked { return a / b; } }
function add_uint128(uint128 a, uint128 b) pure returns (uint128) { unchecked { return a + b; } }
function sub_uint128(uint128 a, uint128 b) pure returns (uint128) { unchecked { return a - b; } }
function div_uint64(uint64 a, uint64 b) pure returns (uint64) { unchecked { return a / b; } }
function sub_uint16(uint16 a, uint16 b) pure returns (uint16) { unchecked { return a - b; } }

contract C {
    function f0(int40 p0, uint8 p1, bytes29 p2) external pure returns (uint8) {
        return (add_uint8(p1 - uint8(0), p1 - p1)) % (add_uint8(p1 % p1, sub_uint8(uint8(44), p1))) - ((bytes23(0x763f83a5d9b12a6ccd428d10f7bc33bcd473b290e71c23) <= bytes8(0x0000000000000000) ? p1 + p1 : p1 + p1) & ~(p1 ^ p1));
    }
    function f1(bool p0, bool p1, bool p2) external pure returns (uint128, bool, uint64) {
        uint128 v0 = uint128(164);
        bool v1 = true;
        uint64[3] memory arr = [uint64(1), 2, 3];
        if (-int8(7) < sub_int8(int8(48), int8(-53))) {
            v1 = uint16(bytes2(0x4dde) << uint256(1)) != uint16(add_int16(int16(-243), int16(32766)));
            for (uint256 i12_434790 = 0; i12_434790 < 2; i12_434790++) {
                arr[uint8(p0 == p0 ? uint8(0) : 0) % 3] += uint64(18446744073709551614) % uint64(1090649023647766157) >> uint16(7);
                v0 ^= uint128(uint96(132));
                v0 = uint128(int128(-134) / int128(21) % int128(v0));
            }
            for (uint256 i12_277509 = 0; i12_277509 < 4; i12_277509++) {
                v0 -= uint128(uint192(int192(-1)) >> uint8(0) * uint8(0));
                v0 = div_uint128((v0 >> i12_277509) + uint128(0) * uint32(188), mul_uint128(~uint128(340282366920938463463374607431768211455), uint128(uint176(7))));
            }
        } else {
            if (bytes1(uint8(0)) != bytes2(0x0000) | bytes2(0x6159)) {
                arr[uint8(p0 == p0 ? uint8(255) : 0) % 3] += uint64(10685668535643256772) - uint64(4138657761591127088) | uint64(1) % uint56(0);
                arr[uint8(p0 == p0 ? uint8(130) : 0) % 3] += uint64(18446744073709551615);
            } else {
                arr[uint8(p0 == p0 ? uint8(7) : 0) % 4] = uint64(uint216(1) + uint216(68171582593375630145479713447261664759094077198605560193206604613));
            }
            v0 = sub_uint128((p0 ? uint96(79228162514264337593543950335) : uint96(47472497305316986879330142669)) % uint96(68663889343038564756751137204), div_uint128(add_uint128(v0, v0), ~uint56(72057594037927934)));
        }
        if (~uint8(0) > uint8(7) / uint8(7)) {
            v0 += v0 - v0 + uint128(int128(170141183460469231731687303715884105727)) - uint128(bytes16(bytes9(0xffffffffffffffffff)));
        } else {
            v0 = uint128(bytes16(mul_uint128(v0, uint128(37))));
            v0 = ~(div_uint128(uint96(0), uint88(17) % v0));
            arr[uint8(p0 == p0 ? uint8(36) : 0) % 3] += uint64(uint208(258) % uint208(411376139330301510538742295639337626245683966408394965837152255));
            arr[uint8(p0 == p0 ? uint8(254) : 0) % 4] ^= div_uint64(uint64(0) >> uint8(1), uint64(bytes8(0xffbe2cf483665c41)));
        }
        return (v0, v1, arr[0] ^ arr[1] ^ arr[2]);
    }
    function f2(uint256 p0, int104 p1, bytes30 p2) external pure returns (bytes3) {
        return bytes3(bytes6(0x000000000000));
    }
    function f3(bytes13 p0, uint136 p1, bool p2) external pure returns (int104, int64, uint64) {
        int104 v0 = int104(7);
        int64 v1 = int64(-1);
        uint64[3] memory arr = [uint64(1), 2, 3];
        arr[uint8(p0 == p0 ? uint8(254) : 0) % 3] ^= uint64(uint88(bytes11(0xffffffffffffffffffffff)));
        return (v0, v1, arr[0] ^ arr[1] ^ arr[2]);
    }
    function f4(bytes15 p0, bool p1, bool p2) external pure returns (bytes32) {
        return bytes32(bytes21(bytes5(uint40(129))) ^ (p1 ? bytes21(0xffffffffffffffffffffffffffffffffffffffffff) : bytes21(0x000000000000000000000000000000000000000000)) >> (uint256(26255434826151461652328822085497916528111032673056048480294941862488374335523) << uint16(65534)));
    }
    function f5(bytes5 p0, uint8 p1, bool p2) external pure returns (uint256, bool, uint64) {
        uint256 v0 = uint256(7);
        bool v1 = false;
        uint64[3] memory arr = [uint64(1), 2, 3];
        for (uint256 i8_194900 = 0; i8_194900 < 5; i8_194900++) {
            if (!p2 || bytes3(0xffffff) < bytes3(0x000000)) {
                v1 = ~(sub_uint16(uint16(7), uint16(0))) >= uint16(uint208(40981705290399109369373947176949654932373778305110594794239456)) << v0 % uint256(14121893704353629108156897840873402244064127308632048737562503814188974075793);
                arr[p1 % 3] = uint64(14723460946583168964);
                v1 = p2;
            } else {
                arr[p1 % 4] += bytes8(0x0000000000000000) >= bytes26(0x3f58fb122e518c96d7a3be8ce3d1e7b4e2dc1ea09a8e18931795) ? uint64(18446744073709551615) + uint64(0) : uint64(415221918250008264) | uint64(0);
                arr[p1 % 3] += int256(22) == int240(1) ? uint64(0) % uint64(296) : uint64(17118976247149677067) + uint64(0);
                arr[p1 % 3] ^= uint16(7616) * uint64(18446744073709551614) * uint64(7);
                v0 = (uint96(1) < uint128(58090107708072102716909918386714609301) ? uint256(68816700805627690136191154233558593730595135262769599524695813044892616158828) * uint248(0) : v0 >> p1) + (v0 * i8_194900 - v0);
            }
        }
        return (v0, v1, arr[0] ^ arr[1] ^ arr[2]);
    }
}
