// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

function mul_uint248(uint248 a, uint248 b) pure returns (uint248) { unchecked { return a * b; } }
function add_uint64(uint64 a, uint64 b) pure returns (uint64) { unchecked { return a + b; } }
function div_uint248(uint248 a, uint248 b) pure returns (uint248) { unchecked { return a / b; } }
function sub_uint72(uint72 a, uint72 b) pure returns (uint72) { unchecked { return a - b; } }
function add_uint248(uint248 a, uint248 b) pure returns (uint248) { unchecked { return a + b; } }
function sub_uint248(uint248 a, uint248 b) pure returns (uint248) { unchecked { return a - b; } }
function add_uint40(uint40 a, uint40 b) pure returns (uint40) { unchecked { return a + b; } }
function mul_int256(int256 a, int256 b) pure returns (int256) { unchecked { return a * b; } }
function neg_int256(int256 a) pure returns (int256) { unchecked { return -a; } }
function div_uint48(uint48 a, uint48 b) pure returns (uint48) { unchecked { return a / b; } }
function mul_uint88(uint88 a, uint88 b) pure returns (uint88) { unchecked { return a * b; } }
function mul_int64(int64 a, int64 b) pure returns (int64) { unchecked { return a * b; } }
function div_int48(int48 a, int48 b) pure returns (int48) { unchecked { return a / b; } }
function add_uint16(uint16 a, uint16 b) pure returns (uint16) { unchecked { return a + b; } }
function div_uint16(uint16 a, uint16 b) pure returns (uint16) { unchecked { return a / b; } }
function neg_int248(int248 a) pure returns (int248) { unchecked { return -a; } }
function sub_int128(int128 a, int128 b) pure returns (int128) { unchecked { return a - b; } }
function neg_int8(int8 a) pure returns (int8) { unchecked { return -a; } }

contract C {
    function f0(bytes8 p0, bytes7 p1, bytes1 p2) external pure returns (bool) {
        return true;
    }
    function f1(int128 p0, uint136 p1, uint8 p2) external pure returns (uint40, uint248, uint64) {
        uint40 v0 = uint40(365370786440);
        uint248 v1 = uint248(1);
        uint64[3] memory arr = [uint64(1), 2, 3];
        v1 = mul_uint248(v1 - v1 - uint248(int248(-226156424291633194186662080095093570025917938800079226639565593765455331328)), uint248(false ? int248(-1) : int248(226156424291633194186662080095093570025917938800079226639565593765455331326)));
        v1 = uint248(int248(116042915649109727164291181069036780199878389489256834583258670965002902163) / int248(226156424291633194186662080095093570025917938800079226639565593765455331327) - (true ? int56(36028797018963967) : int56(180)));
        if (bytes5(0x7cceea590b) << uint8(7) <= ~bytes6(0xa78c0a826695)) {
            if (!(uint32(3471418621) == uint64(32))) {
                v1 = uint248(int248(-145421073092834639356303020541058790180310574290071455285469651152684119256) + (int248(226156424291633194186662080095093570025917938800079226639565593765455331327) >> p2));
                v1 %= uint248(uint112(5192296858534827628530496329220094) > uint128(0) ? uint24(0) + uint24(1) : uint24(0) * uint24(11972850));
                arr[p2 % 3] += add_uint64(uint64(int64(-126)), ~uint64(18446744073709551615));
                v1 *= (false ? v1 : v1) / v1 / uint248(int248(226156424291633194186662080095093570025917938800079226639565593765455331327) - int248(226156424291633194186662080095093570025917938800079226639565593765455331326));
            } else {
                v1 = add_uint248(div_uint248(v1, v1) & sub_uint72(uint72(4722366482869645213695), uint72(3337109103628711421084)), uint248(false ? uint112(0) : uint112(0)));
                arr[p2 % 3] ^= int256(1) >= int136(7) ? uint64(18446744073709551615) >> uint256(128) : uint64(18446744073709551615) + uint16(9543);
            }
        } else {
            v1 = sub_uint248(div_uint248(v1, uint248(uint104(332866320642768582308904435303))), uint248(uint168(0)) * (uint104(7) + uint104(0)));
            if (true || false || (false || true)) {
                v0 = uint8(0) - p2 > p2 >> uint16(0) ? uint40(int40(int176(47890485652059026823698344598447161988085597568237566))) : v0 * v0 % (add_uint40(v0, v0));
                arr[p2 % 3] ^= (uint64(1) ^ uint64(2142358487941570485)) + uint64(int64(-9223372036854775808));
            } else {
                v1 -= v1 >> uint16(7);
            }
            v0 |= ~v0;
        }
        return (v0, v1, arr[0] ^ arr[1] ^ arr[2]);
    }
    function f2(uint8 p0, bool p1, bool p2) external pure returns (int256) {
        return ((int256(-57896044618658097711785492504343953926634992332820282019728792003956564819968) | int256(7)) << p0 + p0) / (mul_int256(int256(2020032505049771106170871469354063728584620711482048399590186574269224744191), int72(-1)) % int256(57896044618658097711785492504343953926634992332820282019728792003956564819967)) - neg_int256(int256(uint256(67475185193099039145521891780815909141893238943343987913391315441085511202112)) % (int256(-57896044618658097711785492504343953926634992332820282019728792003956564819968) * int256(7)));
    }
    function f3(bytes5 p0, bool p1, bool p2) external pure returns (int248, bool, uint64) {
        int248 v0 = int248(-226156424291633194186662080095093570025917938800079226639565593765455331328);
        bool v1 = false;
        uint64[3] memory arr = [uint64(1), 2, 3];
        v0 = (int8(42) - ~v0) % (bytes2(0x5db0) >= bytes8(0x0000000000000000) ? int248(-88668470948063715967719637427158362112322333124346512163989343267291633035) + int40(7) : int248(int224(-7264165432821439131004550444192552697056965584984285371748332251610)));
        if (uint64(18446744073709551615) + uint104(0) >= div_uint48(uint48(1), uint48(7))) {
            arr[uint8(p0 == p0 ? uint8(254) : 0) % 3] += uint64(0) >> uint8(0) << (uint8(255) >> uint8(79));
        } else {
            for (uint256 i12_195862 = 0; i12_195862 < 3; i12_195862++) {
                v0 = int248(-int192(-3138550867693340381917894711603833208051177722232017256448)) << (uint8(7) & (uint8(1) & uint8(224)));
            }
        }
        for (uint256 i8_729902 = 0; i8_729902 < 1; i8_729902++) {
            arr[uint8(p0 == p0 ? uint8(7) : 0) % 4] = (uint64(7) | uint64(18446744073709551615)) / (uint64(896500417707427594) - uint64(182));
        }
        return (v0, v1, arr[0] ^ arr[1] ^ arr[2]);
    }
    function f4(bool p0, bool p1, uint8 p2) external pure returns (bool) {
        return !!(bytes25(0x00000000000000000000000000000000000000000000000000) <= bytes21(0x4663372b5689ca4c7918e8881e1b791e3fb8d5ad41)) || (uint136(0) | uint136(155)) % (uint136(274) * uint136(0)) <= uint88(int88(41)) * (mul_uint88(uint88(0), uint88(277)));
    }
    function f5(uint8 p0, bool p1, uint16 p2) external pure returns (uint24, bool, uint64) {
        uint24 v0 = uint24(3200223);
        bool v1 = true;
        uint64[3] memory arr = [uint64(1), 2, 3];
        v1 = mul_int64(int64(183) - int16(181), int64(int128(-232))) == div_int48(int48(199) - int48(-271), int24(int144(222)));
        if (int8(int72(7)) != int8(126) % int8(-78)) {
            v1 = div_uint16(add_uint16(p2, uint16(68)), p2 + p2) != p0 * p0 << uint8(int8(126));
            v0 -= ~(~(uint24(16777215) / v0));
            v1 = !((p1 ? p1 : v1) || int16(-32768) != int40(549755813886));
            v1 = uint88(1) / uint88(309485009821345068724781054) >> uint8(0) - p2 < uint104(7);
        } else {
            v0 = uint24(int24(-4368222));
            arr[p0 % 4] = (uint64(18446744073709551615) & uint64(0)) * (uint32(2402949484) + uint32(7));
            arr[p0 % 3] = ~(uint64(7) & uint48(281474976710655));
        }
        if (~uint40(50) <= uint40(586561833520)) {
            if (bytes22(0x752990fa9041cd618f42fe42a3f162e267605b199405) << uint8(13) == bytes16(bytes15(0x2ec07c830c14d459e488cc74647e94))) {
                v0 = uint24(uint248(243107249100356221745918399947932317348512513862266680348169716411430860536) != uint80(7) ? uint256(1) : ~uint256(43603040107430042990385202142224847024627901119201778360945446620511574017983));
                v0 = v0 - v0;
                v1 = p1 || v1 || (v1 ? p1 : p1) || neg_int248(int248(0)) == ~int224(7);
            } else {
                arr[p0 % 4] += (uint64(146) - uint64(200)) * uint64(uint72(0));
                v0 &= int16(-32768) == int8(0) >> p2 ? uint24(0) % v0 + uint24(int24(1884149)) : v0 % v0 % (v0 % p0);
                v0 = ~uint24(uint72(uint144(22300745198530623141535718272648361505980414)));
            }
            v1 = int8(p0 >> uint8(0)) > (sub_int128(int128(1), int128(0))) * int128(uint128(0));
        } else {
            v1 = uint56(0) ^ uint56(7) <= uint64(18446744073709551615) << p0 && int256(264) - int256(-1) >= int216(17785530920148996614943521973947387251485516642850742395255534570);
            v1 = int64(9223372036854775806) / int64(-9223372036854775808) << uint8(7) / p0 == (int248(87) <= int216(52656145834278593348959013841835216159447547700274555627155488766) ? neg_int8(int8(-30)) : int8(int96(39614081257132168796771975166)));
        }
        v0 /= uint24(bytes3(~v0));
        return (v0, v1, arr[0] ^ arr[1] ^ arr[2]);
    }
}
