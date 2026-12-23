// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

function add_uint8(uint8 a, uint8 b) pure returns (uint8) { unchecked { return a + b; } }
function add_int16(int16 a, int16 b) pure returns (int16) { unchecked { return a + b; } }
function add_int96(int96 a, int96 b) pure returns (int96) { unchecked { return a + b; } }
function sub_int96(int96 a, int96 b) pure returns (int96) { unchecked { return a - b; } }
function mul_uint64(uint64 a, uint64 b) pure returns (uint64) { unchecked { return a * b; } }
function sub_uint64(uint64 a, uint64 b) pure returns (uint64) { unchecked { return a - b; } }
function neg_int40(int40 a) pure returns (int40) { unchecked { return -a; } }
function sub_uint256(uint256 a, uint256 b) pure returns (uint256) { unchecked { return a - b; } }
function mul_uint24(uint24 a, uint24 b) pure returns (uint24) { unchecked { return a * b; } }

contract C {
    function f0(bool p0, bool p1, bytes31 p2) external pure returns (uint24) {
        return (bytes2(0x0000) | bytes14(0x0000000000000000000000000000)) << (p1 ? uint8(0) : uint8(0)) > bytes25(p0 ? bytes9(0xd74d100d8fdaf0105b) : bytes9(0xd095c76ab488bafad9)) ? (bytes20(uint160(1078638319294872789976265866868560517615881190455)) >= bytes25(uint200(7)) ? (p1 ? uint24(7) : uint24(16777215)) - (uint24(0) << uint8(0)) : uint24(4351645) / uint24(16777214) + (false ? uint16(233) : uint16(116))) : (bytes4(0x6c48ae19) < bytes31(uint248(0)) ? (false ? uint24(7) : uint24(197)) * (uint16(194) / uint16(0)) : uint24(int24(-8388608) % int24(8388607)));
    }
    function f1(uint128 p0, uint8 p1, uint16 p2) external pure returns (int16, bool, uint64) {
        int16 v0 = int16(32766);
        bool v1 = true;
        uint64[3] memory arr = [uint64(1), 2, 3];
        if (int32(7) - int32(-114) != int64(uint64(5881072727608718113))) {
            v0 = ~int16(p2) << ~uint256(0);
            if ((v1 ? int72(-1) : int72(1)) > int104(int160(7))) {
                v0 |= p1 << p1 > add_uint8(p1, p1) ? int16(int160(-730750818665451459101842416358141509827966271488) + int160(-26532494999691205031387652985845598882952506144)) : -(-v0);
                v1 = bytes29(v1 ? bytes25(0x00000000000000000000000000000000000000000000000000) : bytes25(0xffffffffffffffffffffffffffffffffffffffffffffffffff)) >= (int48(1) < int136(197) ? ~bytes16(0xbc3dca63afb4669a8d7de89dec86c87f) : (v1 ? bytes16(0xffffffffffffffffffffffffffffffff) : bytes16(0xf319410b9faf776de7310b7a30eecfdc)));
            } else {
                arr[uint8(p0 == p0 ? uint8(0) : 0) % 3] += ~uint64(13689127012879003455);
                v1 = v1;
                v1 = uint80(31880377746706537561237) <= uint128(int128(99751038208793824932917811797223103809)) || bytes3(bytes27(0x25c0502ed5c5444b32ddad2bb8f3a2a1d49ca784b67cea5efd7111)) > bytes3(0xffffff) >> p1;
                v1 = !(!v1 || v0 != v0);
            }
            arr[p1 % 3] += ~(uint64(0) / uint64(18446744073709551614));
            v0 ^= (v1 && v1 ? int8(int232(0)) : int8(127) * int8(-66)) % (int8(126) + int8(-1) - ~v0);
        } else {
            v0 = (int16(-114) & v0) >> (p1 >> p2) >> uint8(bytes1(0xdc)) + uint8(int8(0));
            v0 += int16(add_int96(int96(7), int96(-94))) % (add_int16(v0, add_int16(v0, int16(32766))));
            if (sub_int96(int96(-1), int32(7)) >= int136(uint136(87112285931760246646623899502532662132735))) {
                arr[p1 % 3] += mul_uint64(uint64(7) ^ uint64(16577614672825178416), ~uint64(8159744333852176917));
                arr[p1 % 3] = sub_uint64(uint64(uint152(3650059621156731623541918367216997949433119114)), uint32(718011240) << uint256(115792089237316195423570985008687907853269984665640564039457584007913129639935));
            } else {
                v1 = int32(-1) >> p1 >> p1 % p1 <= neg_int40(-int40(0));
                arr[uint8(p0 == p0 ? uint8(255) : 0) % 3] = uint64(bytes8(bytes1(0xff)));
            }
        }
        arr[p1 % 3] ^= sub_uint64(uint24(int24(3900574)), v1 ? uint64(9418581038795849897) : uint64(18446744073709551615));
        v1 = v1;
        v1 = int104(-1) <= int256(7) || uint248(0) >= uint88(64491645760524222041076556) ? bytes1(0xe8) & bytes1(0xff) != (true ? bytes29(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) : bytes29(0x6ec61de9344da1639d8efb6d975546d7ff17885ec2e6b064f5bd35b33d)) : v1;
        return (v0, v1, arr[0] ^ arr[1] ^ arr[2]);
    }
    function f2(int256 p0, int8 p1, uint8 p2) external pure returns (int64) {
        return int64(int112(-602398681406299022269863536748011) % int80(-604462909807314587353088) + (int24(-164) - int112(18428609376175767279723451337380))) & (bytes6(bytes2(0x88a8)) < ~bytes15(0xe897a82623f0d8606b209494535c65) ? int64(0) : ~int64(7));
    }
    function f3(uint8 p0, uint8 p1, uint8 p2) external pure returns (uint8, bool, uint64) {
        uint8 v0 = uint8(0);
        bool v1 = true;
        uint64[3] memory arr = [uint64(1), 2, 3];
        v1 = int8(126) <= int16(false ? int200(81) : int200(803469022129495137770981046170581301261101496891396417650687));
        arr[uint8(p0 == p0 ? uint8(152) : 0) % 3] = (v1 ? uint64(0) : uint64(18446744073709551615)) + (uint64(0) + uint64(0));
        return (v0, v1, arr[0] ^ arr[1] ^ arr[2]);
    }
    function f4(uint8 p0, uint136 p1, int256 p2) external pure returns (bool) {
        return bytes14(uint56(0) + uint72(0) - uint112(bytes14(0x3cb90471638ee66c829913d94661))) < (true ? bytes5(uint40(463967838216) | uint40(7)) : (false ? bytes5(0xe54b3ef1b8) : bytes5(0xb70d7c488e)) >> sub_uint256(uint256(115792089237316195423570985008687907853269984665640564039457584007913129639934), uint256(0)));
    }
    function f5(bool p0, uint248 p1, int248 p2) external pure returns (int40, uint24, uint64) {
        int40 v0 = int40(-549755813888);
        uint24 v1 = uint24(12944060);
        uint64[3] memory arr = [uint64(1), 2, 3];
        v1 = uint24(uint192(3861015314481588523119760598139268857747578742019455235763) % uint104(1)) >> (uint16(0) ^ uint16(96)) + (uint16(0) + uint16(0));
        v1 = (uint24(uint160(7)) ^ ~v1) / (mul_uint24(uint8(216) >> uint8(25), uint24(uint104(1))));
        return (v0, v1, arr[0] ^ arr[1] ^ arr[2]);
    }
}
