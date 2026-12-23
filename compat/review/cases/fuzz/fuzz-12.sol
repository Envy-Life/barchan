// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

function sub_int24(int24 a, int24 b) pure returns (int24) { unchecked { return a - b; } }
function mul_int128(int128 a, int128 b) pure returns (int128) { unchecked { return a * b; } }
function add_int128(int128 a, int128 b) pure returns (int128) { unchecked { return a + b; } }
function add_uint64(uint64 a, uint64 b) pure returns (uint64) { unchecked { return a + b; } }

contract C {
    function f0(int40 p0, bool p1, bytes10 p2) external pure returns (int24) {
        return int24(-8388608);
    }
    function f1(uint248 p0, int256 p1, int40 p2) external pure returns (int40, bytes7, uint64) {
        int40 v0 = int40(0);
        bytes7 v1 = bytes7(0xffffffffffffff);
        uint64[3] memory arr = [uint64(1), 2, 3];
        arr[uint8(p0 == p0 ? uint8(7) : 0) % 4] += v1 != bytes3(0xffffff) ? uint64(18446744073709551614) / uint24(1) : (false ? uint64(5461229443332003467) : uint64(1));
        arr[uint8(p0 == p0 ? uint8(7) : 0) % 3] += uint64(int64(-1)) >> (uint8(16) >> uint8(134));
        arr[uint8(p0 == p0 ? uint8(0) : 0) % 3] ^= (false ? uint64(18446744073709551614) : uint64(16801348221251840982)) / ~uint16(182);
        v1 = v1;
        return (v0, v1, arr[0] ^ arr[1] ^ arr[2]);
    }
    function f2(uint8 p0, int24 p1, bytes13 p2) external pure returns (int24) {
        return p1 * (sub_int24(int24(int224(228)) << ~p0, (true ? p1 : p1) % (false ? p1 : p1)));
    }
    function f3(int8 p0, uint64 p1, bool p2) external pure returns (int128, bool, uint64) {
        int128 v0 = int128(-170141183460469231731687303715884105728);
        bool v1 = true;
        uint64[3] memory arr = [uint64(1), 2, 3];
        v0 = -int128(int56(17)) ^ add_int128(p2 ? int128(-1) : v0, mul_int128(v0, v0));
        return (v0, v1, arr[0] ^ arr[1] ^ arr[2]);
    }
    function f4(int248 p0, int248 p1, uint128 p2) external pure returns (bytes15) {
        return bytes15(bytes10(0x221a3a7e3ce8c0816fa0)) << (uint24(15885015) * uint24(212) > add_uint64(uint64(0), uint32(5)) ? uint8(uint144(0)) << ~uint8(0) : uint8(255) / uint8(0) << ~uint16(7));
    }
    function f5(bytes20 p0, bool p1, uint8 p2) external pure returns (uint40, bytes7, uint64) {
        uint40 v0 = uint40(310570521265);
        bytes7 v1 = bytes7(0xffffffffffffff);
        uint64[3] memory arr = [uint64(1), 2, 3];
        v1 = bytes7(bytes17(true ? bytes11(0x6428da761dca64163d63b3) : bytes11(0xffffffffffffffffffffff)));
        v1 &= bytes7(uint56(int56(-22790036513445598)) & uint56(79) + uint56(7808914703045031));
        return (v0, v1, arr[0] ^ arr[1] ^ arr[2]);
    }
}
