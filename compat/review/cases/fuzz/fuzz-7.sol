// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

function add_int8(int8 a, int8 b) pure returns (int8) { unchecked { return a + b; } }
function add_int128(int128 a, int128 b) pure returns (int128) { unchecked { return a + b; } }
function add_int248(int248 a, int248 b) pure returns (int248) { unchecked { return a + b; } }
function add_uint128(uint128 a, uint128 b) pure returns (uint128) { unchecked { return a + b; } }
function mul_uint96(uint96 a, uint96 b) pure returns (uint96) { unchecked { return a * b; } }
function div_uint40(uint40 a, uint40 b) pure returns (uint40) { unchecked { return a / b; } }
function mul_uint64(uint64 a, uint64 b) pure returns (uint64) { unchecked { return a * b; } }
function div_uint64(uint64 a, uint64 b) pure returns (uint64) { unchecked { return a / b; } }
function mul_uint8(uint8 a, uint8 b) pure returns (uint8) { unchecked { return a * b; } }
function div_int8(int8 a, int8 b) pure returns (int8) { unchecked { return a / b; } }

contract C {
    function f0(int16 p0, uint64 p1, uint104 p2) external pure returns (bytes4) {
        return bytes4(0x2217bead);
    }
    function f1(uint8 p0, bool p1, bool p2) external pure returns (int16, bool, uint64) {
        int16 v0 = int16(14963);
        bool v1 = false;
        uint64[3] memory arr = [uint64(1), 2, 3];
        arr[p0 % 3] += uint24(uint176(95780971304118053647396689196894323976171195136475135)) & uint64(int64(518527646805895210));
        v1 = bytes6(bytes28(bytes6(0xffffffffffff))) < bytes1(bytes23(0x0000000000000000000000000000000000000000000000) ^ bytes23(0x487a6a2c1eea1f265974a7cc966f46c6aa7d550101b811));
        if (p1) {
            if ((v1 ? p1 : p2) ? !false : uint64(7) > uint104(9798238402444708192365498862932)) {
                v1 = p2;
                arr[p0 % 3] ^= int8(4) <= int8(-128) ? (false ? uint64(18446744073709551615) : uint64(0)) : uint64(0) % uint64(3341553327520722793);
                v1 = !(int8(67) > int24(0)) || p2;
            } else {
                v1 = !(int8(-128) != int8(127) ? !true : !p2);
                arr[uint8(p0 == p0 ? uint8(255) : 0) % 3] += uint64(0);
                v0 = p0 ^ uint16(17490) >= uint24(101) ? int16(uint16(107) % uint16(37956)) : int16(uint16(uint256(0)));
                arr[p0 % 3] = (uint40(85) ^ uint16(65152)) + uint64(0) / uint64(0);
            }
        } else {
            if (p2) {
                v1 = add_int8(int8(89) - int8(1), int8(-1)) == int8(v1 ? uint8(255) : p0);
                v1 = add_int128(int128(1), int128(1660030122743845831001075669191347395) << uint8(55)) < -(int64(9223372036854775806) / int64(1));
            } else {
                v1 = p2 && int208(int168(0)) == int256(1);
                arr[p0 % 3] = uint64(int64(9223372036854775806)) << uint8(uint56(72057594037927935));
            }
            v0 = ~int8(1) / (v0 >> p0) - v0;
            for (uint256 i12_559936 = 0; i12_559936 < 0; i12_559936++) {
                v1 = int256(-39074667930180636755421416060906449844808026785854269278330095593830189745910) != -int216(uint216(0));
                v0 ^= ~(v0 - int8(1)) / ~(int8(-1) | int8(-128));
            }
        }
        v0 = v0 % v0 % (int16(32766) - int16(-233)) - int16(uint16(0) << p0);
        return (v0, v1, arr[0] ^ arr[1] ^ arr[2]);
    }
    function f2(bytes9 p0, uint248 p1, bool p2) external pure returns (int248) {
        return (add_int248((int248(226156424291633194186662080095093570025917938800079226639565593765455331327) ^ int248(-226156424291633194186662080095093570025917938800079226639565593765455331328)) % (int88(1) ^ int88(-1)), (int248(-226156424291633194186662080095093570025917938800079226639565593765455331328) ^ int224(-6439124004132533352835965794192473342856544678833244208343045292661)) / (p2 ? int248(168312380513394826232311662308981612895254718785520083177920087436295911255) : int248(-188)))) * ~int248(161078409246359434277825643313489069227232258423244519921090541875027337534);
    }
    function f3(bool p0, uint8 p1, uint248 p2) external pure returns (uint128, int16, uint64) {
        uint128 v0 = uint128(1);
        int16 v1 = int16(32767);
        uint64[3] memory arr = [uint64(1), 2, 3];
        arr[p1 % 4] = p0 && p0 ? uint64(212) & uint64(184) : uint64(uint112(5192296858534827628530496329220094));
        if (!false ? p0 : true) {
            v1 = (p0 ? v1 : v1) % (v1 - v1) - int16(int96(-1) / int8(127));
        } else {
            v0 |= (p0 ? p0 : p0) || p0 && p0 ? ~v0 >> (false ? uint256(115792089237316195423570985008687907853269984665640564039457584007913129639934) : uint256(115792089237316195423570985008687907853269984665640564039457584007913129639935)) : ~(add_uint128(v0, v0));
        }
        arr[p1 % 3] += uint48(143) + uint48(190) ^ uint64(bytes8(0x306c3a5a33adba6f));
        return (v0, v1, arr[0] ^ arr[1] ^ arr[2]);
    }
    function f4(uint256 p0, bytes9 p1, bytes24 p2) external pure returns (uint40) {
        return div_uint40(uint40(mul_uint96(uint96(144), uint96(0))) - (uint24(int24(28)) << uint8(bytes1(0xff))), uint40(uint16(25570)));
    }
    function f5(bool p0, uint64 p1, uint8 p2) external pure returns (uint128, int8, uint64) {
        uint128 v0 = uint128(340282366920938463463374607431768211454);
        int8 v1 = int8(1);
        uint64[3] memory arr = [uint64(1), 2, 3];
        for (uint256 i8_753365 = 0; i8_753365 < 4; i8_753365++) {
            arr[p2 % 3] ^= uint56(1) - uint16(0) * uint64(206);
            arr[p2 % 3] ^= ~(mul_uint64(p1, p1));
        }
        arr[p2 % 3] += div_uint64(uint48(1), p1) / uint64(int64(9223372036854775807));
        v0 = (p0 ? v0 : v0) << mul_uint8(p2, p2) << p2;
        if (!!p0) {
            v1 = (v1 >> p2) + int8(int232(7)) - int8(p0 ? int128(170141183460469231731687303715884105726) : int128(-99895750724912419947948773012625767399));
        } else {
            arr[p2 % 3] = false ? p1 : ~p1;
            v0 |= ((p0 ? p0 : false) ? v0 * v0 : uint128(uint136(87112285931760246646623899502532662132735))) | v0 << uint8(100);
            if ((p0 ? p0 : true) && bytes3(0x000000) > bytes29(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)) {
                v1 = int8(uint8(uint48(int48(-83264318388464))));
            } else {
                v1 = (p0 ? v1 + int8(7) : v1 >> p2) - div_int8(int8(uint8(255)), int8(127) ^ int8(66));
                arr[uint8(p0 == p0 ? uint8(1) : 0) % 3] += p1 >> p2 << ~p2;
            }
        }
        return (v0, v1, arr[0] ^ arr[1] ^ arr[2]);
    }
}
