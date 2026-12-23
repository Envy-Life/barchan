// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

function neg_int8(int8 a) pure returns (int8) { unchecked { return -a; } }
function div_int128(int128 a, int128 b) pure returns (int128) { unchecked { return a / b; } }
function add_uint248(uint248 a, uint248 b) pure returns (uint248) { unchecked { return a + b; } }
function sub_uint240(uint240 a, uint240 b) pure returns (uint240) { unchecked { return a - b; } }

contract C {
    function f0(uint64 p0, bytes14 p1, bytes25 p2) external pure returns (uint104) {
        return uint104((p1 >= bytes13(0xfa09974b85f2306d4a8a2ad16e) ? p0 * uint200(0) : uint200(0) + uint200(0)) + (uint40(0) << uint8(1)) % (uint40(1002277038523) - uint40(995233950667)));
    }
    function f1(uint8 p0, uint128 p1, uint8 p2) external pure returns (uint256, bool, uint64) {
        uint256 v0 = uint256(115792089237316195423570985008687907853269984665640564039457584007913129639934);
        bool v1 = false;
        uint64[3] memory arr = [uint64(1), 2, 3];
        arr[uint8(p0 == p0 ? uint8(0) : 0) % 3] = uint64(int64(int96(-39614081257132168796771975168)));
        arr[p0 % 3] ^= (uint64(0) >> p0) / (uint32(0) ^ uint64(0));
        v1 = bytes8(bytes31(0x6585d0073890738c290e3414d5100a46a60f8671df7330ffb20dca0dfa2890) ^ bytes31(0xcd531ea66c7fa1821c6b2fc40c04348391cf290ecd054bb0d593a7c886ecc8)) < bytes5(bytes1(0xff)) & bytes8(bytes30(0xa149ebf52c10056d2899d70586c165d188649804037cb84fb0bb3c937ed8));
        return (v0, v1, arr[0] ^ arr[1] ^ arr[2]);
    }
    function f2(int64 p0, bytes24 p1, uint256 p2) external pure returns (uint248) {
        return (int64(272) >= p0 ? bytes7(bytes19(0xffffffffffffffffffffffffffffffffffffff)) : bytes7(0x00000000000000) >> uint8(0)) <= ~bytes16(0xe2b747b753e997acef0575560ed1f3c5) ^ (bytes16(0xb25b2ffb23c7bb3006f0ccec350b56d3) ^ bytes9(0xffffffffffffffffff)) ? uint176(bytes22(0x1c0f678a8e7187726a86bd2e5ef5313d28df546a2649)) * (uint248(66) + uint248(7)) >> p2 : uint248(uint72(7) % uint72(4722366482869645213695)) * (~uint248(452312848583266388373324160190187140051835877600158453279131187530910662654) % uint120(4));
    }
    function f3(uint128 p0, int136 p1, bool p2) external pure returns (int8, bytes7, uint64) {
        int8 v0 = int8(1);
        bytes7 v1 = bytes7(0x00000000000000);
        uint64[3] memory arr = [uint64(1), 2, 3];
        v1 = v1;
        if (int32(-830827310) == int248(-67) ? int24(8388606) <= int16(-12653) : p1 <= int48(1)) {
            arr[uint8(p0 == p0 ? uint8(169) : 0) % 3] ^= (uint64(16759495341577187278) | uint64(18446744073709551615)) / uint64(208);
            v1 ^= ~bytes7(uint16(18516) & uint56(72057594037927935));
        } else {
            v0 = neg_int8(v0 % int8(0)) << (uint24(16777215) >= uint40(1099511627775) ? uint8(uint112(5192296858534827628530496329220094)) : uint8(0) & uint8(254));
            v0 = ((p2 ? v0 : v0) | v0 % v0) - (v0 << uint256(115792089237316195423570985008687907853269984665640564039457584007913129639934)) % int8(int216(52656145834278593348959013841835216159447547700274555627155488766));
            v0 = int8(int184(div_int128(int128(-233), int128(1))));
        }
        for (uint256 i8_978968 = 0; i8_978968 < 4; i8_978968++) {
            if (!p2 ? uint88(0) != i8_978968 : bytes19(0xffffffffffffffffffffffffffffffffffffff) <= bytes11(0x91c633d3d45b8f6e463a71)) break;
            if (!(int256(1) != int192(3138550867693340381917894711603833208051177722232017256446))) break;
            v1 |= bytes4(0x00000000) | ~v1 | bytes1(0x52) & bytes1(0xff) & bytes1(0xe9) << uint8(255);
        }
        return (v0, v1, arr[0] ^ arr[1] ^ arr[2]);
    }
    function f4(bool p0, bytes16 p1, bool p2) external pure returns (int40) {
        return int40(1);
    }
    function f5(uint24 p0, int40 p1, int104 p2) external pure returns (uint248, bool, uint64) {
        uint248 v0 = uint248(452312848583266388373324160190187140051835877600158453279131187530910662654);
        bool v1 = true;
        uint64[3] memory arr = [uint64(1), 2, 3];
        v0 = ~(v0 << uint8(1) & add_uint248(v0, v0));
        if (sub_uint240(uint240(0), uint216(105312291668557186697918027683670432318895095400549111254310977535)) > uint256(0)) {
            for (uint256 i12_321675 = 0; i12_321675 < 1; i12_321675++) {
                v0 = uint248(int248(-226156424291633194186662080095093570025917938800079226639565593765455331328) << uint8(1) ^ int248(226156424291633194186662080095093570025917938800079226639565593765455331327) / int248(0));
                v1 = int16(int96(-14)) >> uint16(20003) - uint16(65535) < int8(uint8(7)) >> (uint8(0) & uint8(0));
                v1 = !(int16(241) & int16(30620) >= int16(0) / int8(1));
                arr[uint8(p0 == p0 ? uint8(254) : 0) % 3] ^= uint64(279);
            }
            arr[uint8(p0 == p0 ? uint8(7) : 0) % 3] ^= uint64(228) + uint8(88) >> ~uint8(1);
            arr[uint8(p0 == p0 ? uint8(1) : 0) % 3] ^= uint64(7) % uint64(18446744073709551615) / uint64(int64(1));
        } else {
            for (uint256 i12_993198 = 0; i12_993198 < 2; i12_993198++) {
                v0 = ~(v0 | v0) % ((uint248(1) | uint8(98)) - uint120(uint160(906529591776678923919161574438681926178348210873)));
                v1 = bytes32(i12_993198 - uint64(0)) < (bytes8(0xab655e60bcd8d79e) & bytes8(0x0241ee775cc20c43)) >> uint8(uint208(386111662319787886995982271736958633868588383027499439850727624));
                v0 = bytes9(bytes1(0x22)) == bytes15(0xffffffffffffffffffffffffffffff) << uint16(59) ? v0 * v0 + (v0 << uint8(255)) : add_uint248(uint176(116) ^ uint64(13), v0 | v0);
            }
            if (uint64(188) != uint64(0) && (v1 ? v1 : v1)) {
                v1 = ~uint256(33) | uint256(1) / uint256(0) <= ~(~uint88(259));
            } else {
                arr[uint8(p0 == p0 ? uint8(0) : 0) % 4] += ~(~uint64(10286359123312869036));
            }
            arr[uint8(p0 == p0 ? uint8(254) : 0) % 4] = uint64(bytes8(bytes3(0xffffff)));
            v0 = ~((add_uint248(uint248(1), uint112(20))) % ~v0);
        }
        return (v0, v1, arr[0] ^ arr[1] ^ arr[2]);
    }
}
