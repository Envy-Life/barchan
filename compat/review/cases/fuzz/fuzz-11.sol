// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

function neg_int128(int128 a) pure returns (int128) { unchecked { return -a; } }
function mul_int128(int128 a, int128 b) pure returns (int128) { unchecked { return a * b; } }
function add_int104(int104 a, int104 b) pure returns (int104) { unchecked { return a + b; } }
function sub_int32(int32 a, int32 b) pure returns (int32) { unchecked { return a - b; } }
function mul_int32(int32 a, int32 b) pure returns (int32) { unchecked { return a * b; } }
function div_uint136(uint136 a, uint136 b) pure returns (uint136) { unchecked { return a / b; } }
function mul_uint104(uint104 a, uint104 b) pure returns (uint104) { unchecked { return a * b; } }
function add_uint80(uint80 a, uint80 b) pure returns (uint80) { unchecked { return a + b; } }
function add_uint128(uint128 a, uint128 b) pure returns (uint128) { unchecked { return a + b; } }
function sub_uint128(uint128 a, uint128 b) pure returns (uint128) { unchecked { return a - b; } }
function mul_uint64(uint64 a, uint64 b) pure returns (uint64) { unchecked { return a * b; } }
function neg_int248(int248 a) pure returns (int248) { unchecked { return -a; } }
function div_int256(int256 a, int256 b) pure returns (int256) { unchecked { return a / b; } }

contract C {
    function f0(int128 p0, uint8 p1, bytes26 p2) external pure returns (uint248) {
        return uint248(398515766602885396184076540063002798107130104504202362184589297498901392271);
    }
    function f1(uint128 p0, uint8 p1, uint8 p2) external pure returns (int128, bytes7, uint64) {
        int128 v0 = int128(1);
        bytes7 v1 = bytes7(0x44e41822dc73ab);
        uint64[3] memory arr = [uint64(1), 2, 3];
        v0 = int128(uint128(bytes16(0x9b88b1e5df71b99447331d97080f73bb))) ^ neg_int128(v0 ^ int128(170141183460469231731687303715884105726));
        if (false && (false && false)) {
            if (int32(252436579) % int32(0) >= int64(-1) ^ int64(-6631600857399987455)) {
                v0 |= (!true ? v0 : neg_int128(v0)) - int112(int48(-193) ^ int56(-288));
                v1 = bytes7(0xffffffffffffff) << uint16(65535) >> uint8(uint72(258)) >> (false ? p2 : p1) * (p1 / p1);
            } else {
                v1 = v1;
                v1 = (uint136(0) < uint72(182) ? v1 | v1 : v1 & v1) >> (uint8(uint56(64036719583087418)) << (uint16(65534) ^ uint16(0)));
                v0 = mul_int128(true ? int40(0) : int40(137), mul_int128(int128(41973546328049859851432223120030684301), int24(-2991136))) + (v0 >> uint256(134)) % int128(int72(-19));
                v1 |= (v1 ^ bytes6(0x2b273f90ee4f)) & bytes2(0x0000) >> uint256(0) ^ ~(v1 << p2);
            }
            v0 = v0 - int128(-1) << ~uint256(1) << uint8(~uint120(0));
            v0 = ~((int128(7) + int40(0)) / (int32(-103) * int32(0)));
            v1 = ~v1;
        } else {
            for (uint256 i12_822522 = 0; i12_822522 < 0; i12_822522++) {
                v1 = ~bytes7(0xffffffffffffff) << (p1 & p2) | (bytes6(0xde1c1fc58d83) | bytes6(0xc59ab0fa66fe)) & bytes6(0x7d77ca27e135) << p1;
                v0 = int128(add_int104(int104(10141204801825835211973625643006), int104(10141204801825835211973625643007))) & int64(7) + int96(0) + int96(int248(-113580631124445735813664454678522451666941561190066333324625041646327622142));
                arr[uint8(p0 == p0 ? uint8(113) : 0) % 4] = (p2 << uint8(30)) % uint64(uint240(1));
                arr[p1 % 3] ^= ~uint64(0) << uint16(92) - uint16(190);
            }
            for (uint256 i12_94354 = 0; i12_94354 < 3; i12_94354++) {
                v0 /= int248(-60) + int248(-264) >= int64(9223372036854775807) * int64(-257) ? int128(1) : v0 / int128(-91919012964530810828748745201831391178) + (int128(51) << p1);
            }
            arr[p1 % 3] ^= uint64(uint248(7) - uint232(0));
            for (uint256 i12_574772 = 0; i12_574772 < 2; i12_574772++) {
                arr[p2 % 3] += uint64(uint208(411376139330301510538742295639337626245683966408394965837152254) << uint16(120));
                v1 = bytes7(~bytes22(0x00000000000000000000000000000000000000000000) >> (p2 & p2));
                v0 = (int128(170141183460469231731687303715884105727) >> uint256(1)) * (v0 % v0) ^ mul_int32(int32(224) / int32(2147483646), sub_int32(int32(2147483646), int24(7)));
            }
        }
        v0 |= v0 - v0 + v0 / v0 - int128(int64(int88(-71)));
        return (v0, v1, arr[0] ^ arr[1] ^ arr[2]);
    }
    function f2(int256 p0, uint8 p1, bool p2) external pure returns (uint104) {
        return uint104((p2 ? uint120(1) : uint120(1)) + (uint72(4722366482869645213695) - uint72(509030001026140283758))) / (div_uint136(uint16(0), uint136(0)) >= uint56(1) ? mul_uint104(uint16(1), uint104(1)) >> p1 * p1 : (p2 || p2 ? uint104(174) << p1 : uint104(1218092192854354401121877079304)));
    }
    function f3(uint8 p0, uint8 p1, uint8 p2) external pure returns (uint128, bool, uint64) {
        uint128 v0 = uint128(0);
        bool v1 = false;
        uint64[3] memory arr = [uint64(1), 2, 3];
        for (uint256 i8_788067 = 0; i8_788067 < 1; i8_788067++) {
            if (~bytes23(0xc6a7edcc75d9f6b08761376fce69927e5e13a47e92f87b) > ~bytes18(0xffffffffffffffffffffffffffffffffffff)) continue;
            if (false) {
                v0 %= uint128(~bytes16(0xffffffffffffffffffffffffffffffff)) * (v0 - uint128(84797872399520621215771689958485726426) >> (uint8(81) ^ p2));
                v1 = !(bytes12(uint96(7)) > (v1 ? bytes18(0xffffffffffffffffffffffffffffffffffff) : bytes18(0x27858ad6a94d856c8ae6eb74f9fac8ea0b5e)));
                v0 = add_uint128(v0 >> p1, add_uint80(uint80(0), uint80(1208925819614629174706174))) + ((v1 ? v0 : uint128(0)) << uint8(134) - p1);
            } else {
                v1 = uint88(uint240(0)) / (sub_uint128(uint128(177), uint80(1208925819614629174706175))) >= (uint40(145) ^ uint40(1099511627774)) / (uint40(172) % uint40(0));
                arr[uint8(p0 == p0 ? uint8(7) : 0) % 4] = (v1 ? v1 : v1) ? uint64(int64(9223372036854775806)) : uint64(int64(-169));
                arr[p1 % 3] ^= mul_uint64(uint64(0) - uint64(7), uint64(18446744073709551614));
                v1 = v1 ? uint40(147) > ~p0 : !(uint104(93) >= uint88(0));
            }
            v1 = v1 ? !v1 && bytes4(0xf4274f96) != bytes5(0xffffffffff) : int24(-1) >= int16(184) && !false;
            arr[uint8(p0 == p0 ? uint8(1) : 0) % 3] = ~uint64(0) << uint256(2924385800637491563640139314895882683563039231968510769394448170214866098650);
        }
        v1 = bytes5(uint40(159)) | bytes1(0x0e) ^ bytes5(0x0dcb47f9f5) <= bytes27(0xe118d7fdbca4aa8ea5e5f687a28a3f767c567675da48540c5712a5);
        v1 = int24(int96(1)) >= (v1 ? int24(-8388608) : int24(8388607)) ? v1 : (uint64(3503633231906068213) >= uint136(158) ? v1 && v1 : (v1 ? v1 : v1));
        v1 = !(bytes22(0x7c09e67d4e66be9cfa7376c7db29119017bc2c5759bd) & bytes15(0xffffffffffffffffffffffffffffff) < bytes14(bytes12(0x000000000000000000000000)));
        return (v0, v1, arr[0] ^ arr[1] ^ arr[2]);
    }
    function f4(uint248 p0, bytes8 p1, bool p2) external pure returns (bytes7) {
        return bytes7(0x145ae54eb3410d);
    }
    function f5(uint8 p0, bytes29 p1, int128 p2) external pure returns (uint64, int256, uint64) {
        uint64 v0 = uint64(0);
        int256 v1 = int256(-6477030315632700834658882790479979305346597913030335130886787993789046805290);
        uint64[3] memory arr = [uint64(1), 2, 3];
        v0 = (v0 * uint24(0) >> uint8(254) - p0) / ~(v0 - uint64(1));
        v1 = div_int256(int256(int224(13479973333575319897333507543509815336818572211270286240551805124607)), neg_int248(int248(7))) - int256(int248(7)) % (v1 * v1);
        return (v0, v1, arr[0] ^ arr[1] ^ arr[2]);
    }
}
