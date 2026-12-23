// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

function mul_uint8(uint8 a, uint8 b) pure returns (uint8) { unchecked { return a * b; } }
function sub_uint24(uint24 a, uint24 b) pure returns (uint24) { unchecked { return a - b; } }
function neg_int24(int24 a) pure returns (int24) { unchecked { return -a; } }
function div_int8(int8 a, int8 b) pure returns (int8) { unchecked { return a / b; } }
function neg_int8(int8 a) pure returns (int8) { unchecked { return -a; } }
function div_int24(int24 a, int24 b) pure returns (int24) { unchecked { return a / b; } }
function mul_uint24(uint24 a, uint24 b) pure returns (uint24) { unchecked { return a * b; } }
function add_uint64(uint64 a, uint64 b) pure returns (uint64) { unchecked { return a + b; } }
function sub_uint8(uint8 a, uint8 b) pure returns (uint8) { unchecked { return a - b; } }
function sub_uint64(uint64 a, uint64 b) pure returns (uint64) { unchecked { return a - b; } }
function div_uint104(uint104 a, uint104 b) pure returns (uint104) { unchecked { return a / b; } }
function sub_int184(int184 a, int184 b) pure returns (int184) { unchecked { return a - b; } }
function mul_uint64(uint64 a, uint64 b) pure returns (uint64) { unchecked { return a * b; } }
function add_uint8(uint8 a, uint8 b) pure returns (uint8) { unchecked { return a + b; } }
function div_uint256(uint256 a, uint256 b) pure returns (uint256) { unchecked { return a / b; } }
function sub_uint256(uint256 a, uint256 b) pure returns (uint256) { unchecked { return a - b; } }
function mul_uint256(uint256 a, uint256 b) pure returns (uint256) { unchecked { return a * b; } }

contract C {
    function f0(bytes2 p0, uint8 p1, bool p2) external pure returns (uint104) {
        return (mul_uint8(p1, uint8(0)) != p1 ? uint104(bytes13(0xbb6b384309c9a937a68c8f95ef)) | uint104(236) : ((p2 ? true : false) ? uint104(0) - uint96(65465875247382077068633032447) : uint104(0) % uint64(0))) * (uint104(uint192(6277101735386680763835789423207666416102355444464034512894)) >> (bytes18(0x285db101446a4869650e7a2c54a0da963a45) == bytes12(0xffffffffffffffffffffffff) ? p1 / uint8(7) : (p2 ? p1 : p1)));
    }
    function f1(bytes20 p0, bytes20 p1, bool p2) external pure returns (int24, int8, uint64) {
        int24 v0 = int24(-7945579);
        int8 v1 = int8(1);
        uint64[3] memory arr = [uint64(1), 2, 3];
        v0 &= int24(int248(1) + int200(int200(803469022129495137770981046170581301261101496891396417650687)));
        for (uint256 i8_450191 = 0; i8_450191 < 0; i8_450191++) {
            for (uint256 i12_510332 = 0; i12_510332 < 0; i12_510332++) {
                v0 = int24(sub_uint24(uint24(16777214), uint24(9510742))) + (v0 + v0 & v0 * v1);
            }
            for (uint256 i12_358198 = 0; i12_358198 < 0; i12_358198++) {
                v0 = neg_int24(int24(p2 ? uint24(1) : uint24(16777214)));
            }
            v1 %= neg_int8(div_int8(v1, v1)) >> (uint8(255) & ~uint8(1));
            for (uint256 i12_246591 = 0; i12_246591 < 0; i12_246591++) {
                v1 = (v1 ^ int8(int56(-36028797018963968))) / int8(int80(1) & int80(-604462909807314587353088));
                v0 = div_int24(-v0, true ? v0 : v0) & (v0 | v0) * (int24(1) - v0);
                v1 ^= (v1 - v1) * (v1 - int8(1)) - (v1 - v1 + (v1 - v1));
                arr[uint8(p0 == p0 ? uint8(1) : 0) % 3] = (p2 ? uint24(12845870) : uint24(213)) % (uint64(0) + uint40(1));
            }
        }
        v1 |= v1;
        v0 /= int24(mul_uint24(uint24(1), uint8(255))) + v0;
        return (v0, v1, arr[0] ^ arr[1] ^ arr[2]);
    }
    function f2(bytes11 p0, bytes2 p1, uint8 p2) external pure returns (bool) {
        return bytes1(p0) >> uint8(153) + p2 & (int64(0) != int16(32766) ? bytes1(bytes24(0x000000000000000000000000000000000000000000000000)) : ~bytes1(0x98)) >= (~bytes1(0x80) ^ bytes1(bytes12(0x74b56fbc02783adb1f9b43dd))) << uint8(uint120(1223668330941802264633306109544993395) * uint120(0));
    }
    function f3(bool p0, int64 p1, uint24 p2) external pure returns (int104, bytes7, uint64) {
        int104 v0 = int104(-2801994718404321578351316991659);
        bytes7 v1 = bytes7(0x1b6ece4e5f9c2b);
        uint64[3] memory arr = [uint64(1), 2, 3];
        arr[uint8(p0 == p0 ? uint8(50) : 0) % 3] = add_uint64(uint40(1099511627775), uint64(11853520506821971563)) + uint64(uint152(5708990770823839524233143877797980545530986494));
        arr[uint8(p0 == p0 ? uint8(0) : 0) % 4] ^= uint64(uint192(6277101735386680763835789423207666416102355444464034512895));
        if ((p0 ? int256(1) : int256(-153)) > (p0 ? int8(127) : int8(-128))) {
            v1 ^= bytes7(bytes26(uint208(411376139330301510538742295639337626245683966408394965837152255)) << uint8(int8(-92)));
            v1 = bytes7(uint56(7));
            v1 = bytes7(bytes4(bytes6(0x6485a826b79c)) ^ (p0 ? bytes4(0xffffffff) : bytes4(0x00000000)));
            v0 = (v0 >> uint8(7)) * v0 ^ int104(int72(int144(-1)));
        } else {
            v1 = bytes7(uint56(int56(-36028797018963968) * int8(1)));
            v1 = v1 << uint256(7) ^ ~v1 ^ (v1 & v1) >> sub_uint8(uint8(254), uint8(255));
            for (uint256 i12_99800 = 0; i12_99800 < 5; i12_99800++) {
                arr[uint8(p0 == p0 ? uint8(254) : 0) % 4] = uint64(uint56(71863224920988035)) << (uint8(159) | uint8(255));
                v1 |= !p0 ? bytes7(bytes15(0xefb057cfb36af2c3e811632d13162a)) >> (uint8(112) >> uint8(7)) : (p0 ? bytes7(0x0a84ccc18dabc3) : v1) & bytes7(bytes21(0xffffffffffffffffffffffffffffffffffffffffff));
                arr[uint8(p0 == p0 ? uint8(0) : 0) % 3] += sub_uint64(uint56(uint48(54175905995874)), uint64(18446744073709551615) >> uint8(0));
            }
            if ((p0 ? p0 : p0) || !p0) {
                arr[uint8(p0 == p0 ? uint8(5) : 0) % 4] = sub_uint64(uint64(1265911989193735564), uint56(1)) << ~uint8(228);
                v0 ^= int104(div_uint104(uint104(7), uint104(3806485065342170457961901844586)) << uint8(0) + uint8(7));
                v0 -= v0;
                v0 &= int104(int88(int144(-11150372599265311570767859136324180752990208) / int144(195)));
            } else {
                v1 |= v1;
                arr[uint8(p0 == p0 ? uint8(0) : 0) % 4] += !p0 ? uint64(0) - uint64(14579003159762225043) : uint64(234) >> uint8(243);
                v0 = int104(-int72(-228)) % int104(sub_int184(int184(0), int184(-221)));
            }
        }
        return (v0, v1, arr[0] ^ arr[1] ^ arr[2]);
    }
    function f4(uint8 p0, uint256 p1, uint40 p2) external pure returns (bytes22) {
        return bytes22(~bytes21(bytes6(bytes14(0x8238fefe77406d277fbdffec9afd))));
    }
    function f5(bool p0, uint8 p1, bytes4 p2) external pure returns (uint256, bytes7, uint64) {
        uint256 v0 = uint256(77588008838643167122828495640005783302454356198818588941535693750561448655266);
        bytes7 v1 = bytes7(0xc825ce5e5454c7);
        uint64[3] memory arr = [uint64(1), 2, 3];
        arr[p1 % 3] = p0 ? uint64(uint208(119711918102685065726685990423778337269677144606794364832791508)) : uint64(16549158915469908260) ^ uint64(1);
        if ((false || p0) && (true || p0)) {
            v0 = bytes9(0xde8f17b48e4eb80e9a) ^ bytes16(0x6d50e272f539ad6ba28c1d0822728123) <= bytes1(0xb0) ? v0 : v0 - ~uint136(1);
            if (!p0 || uint128(173489514920711281356308532275782695601) <= uint96(205)) {
                v0 = ~(v0 * v0) << uint8(int8(0) << p1);
            } else {
                arr[p1 % 3] ^= (p0 ? uint64(18446744073709551614) : uint64(18292975788855419895)) - mul_uint64(uint64(0), uint64(0));
                v1 &= (!p0 ? bytes7(uint56(72057594037927934)) : v1 & v1) >> ~(p1 << p1);
                v0 = ~v0 * ~uint256(7) & (v0 + uint256(115792089237316195423570985008687907853269984665640564039457584007913129639934)) % v0;
                arr[p1 % 3] = uint64(int64(9223372036854775807) | int64(-1));
            }
            v0 = div_uint256(uint256(~int256(-57896044618658097711785492504343953926634992332820282019728792003956564819968)), p1 - uint8(0) - (add_uint8(p1, uint8(0))));
        } else {
            v0 = !(uint8(228) == uint8(255)) ? uint256(uint96(0) & uint80(0)) : v0 + v0 >> ~p1;
            for (uint256 i12_815269 = 0; i12_815269 < 4; i12_815269++) {
                v1 = bytes7(0x0486223158645b);
            }
            if (bytes14(0x966b8227dc40a1891f96f7b37517) ^ bytes14(0x0000000000000000000000000000) != p2 ^ bytes4(0x00000000)) {
                v1 = bytes7(uint56(uint248(uint240(0))));
            } else {
                arr[uint8(p0 == p0 ? uint8(0) : 0) % 3] = (uint64(34) >> p1) * uint64(int64(0));
                v1 |= bytes7(uint56(1) % uint56(72057594037927934)) ^ bytes7(bytes13(0x00000000000000000000000000) << uint8(255));
                v0 = (!p0 ? uint64(1) | v0 : uint256(uint56(0))) * (p0 || p0 ? ~v0 : v0 ^ v0);
                v1 = ~(bytes7(0x00000000000000) >> uint8(194) << (uint16(0) & uint16(7)));
            }
        }
        v0 = mul_uint256(uint256(int256(0)), ~uint256(0)) * (sub_uint256(uint168(0) >> uint8(1), p0 ? v0 : v0));
        return (v0, v1, arr[0] ^ arr[1] ^ arr[2]);
    }
}
