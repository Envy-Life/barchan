// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

function sub_int232(int232 a, int232 b) pure returns (int232) { unchecked { return a - b; } }
function sub_int16(int16 a, int16 b) pure returns (int16) { unchecked { return a - b; } }
function add_uint64(uint64 a, uint64 b) pure returns (uint64) { unchecked { return a + b; } }
function mul_uint16(uint16 a, uint16 b) pure returns (uint16) { unchecked { return a * b; } }
function add_uint16(uint16 a, uint16 b) pure returns (uint16) { unchecked { return a + b; } }
function mul_uint64(uint64 a, uint64 b) pure returns (uint64) { unchecked { return a * b; } }

contract C {
    function f0(int248 p0, int128 p1, int64 p2) external pure returns (bool) {
        return (true ? int256(p0) << (true ? uint256(17332702172991945239168972886518137077609910105488203250611183085941129425583) : uint256(7)) : int256(int176(-47890485652059026823698344598447161988085597568237568) ^ int40(-1))) > sub_int232(!false ? int232(-134) | int232(-2103245903342825563015463175887882956651072732371613241079301774035307) : int232(7) ^ int232(114), int232(-139) - int232(3450873173395281893717377931138512726225554486085193277581262111899647) & int232(131));
    }
    function f1(bool p0, bytes26 p1, uint128 p2) external pure returns (int104, bytes7, uint64) {
        int104 v0 = int104(7);
        bytes7 v1 = bytes7(0x963d5aac981167);
        uint64[3] memory arr = [uint64(1), 2, 3];
        v0 = v0 / int104(-10141204801825835211973625643008) % (v0 | v0) * (p0 || p0 ? int104(int24(0)) : (p0 ? v0 : v0));
        v1 = (v1 & bytes7(bytes19(0xf8ce135c15ba7eb73ee628b905bf72aa64f6bd))) >> uint16(sub_int16(int16(32766), int16(-21451)));
        for (uint256 i8_443813 = 0; i8_443813 < 5; i8_443813++) {
            arr[uint8(p0 == p0 ? uint8(1) : 0) % 3] += uint64(int64(-4747532804031673772) << uint8(255));
            v1 = bytes7(uint56(v1)) ^ (bytes7(0x45a8d198b43e02) ^ bytes4(0x10f497a0)) << uint8(17) * uint8(7);
        }
        if (bytes13(0x00000000000000000000000000) > bytes11(0xffffffffffffffffffffff) ? !p0 : int32(2147483647) > int256(-1)) {
            v0 = v0 * int64(-9223372036854775808) + (v0 - v0) - int104(7) / (int8(-128) % int104(887710934185112463076318866772));
            arr[uint8(p0 == p0 ? uint8(0) : 0) % 3] += uint64(116);
            v0 = int104(int152(-2854495385411919762116571938898990272765493248) + int152(7)) * int48(~int200(1));
            for (uint256 i12_709963 = 0; i12_709963 < 2; i12_709963++) {
                arr[uint8(p0 == p0 ? uint8(7) : 0) % 3] ^= (p0 ? uint64(9158359657284562683) : uint64(1)) % (uint24(0) | uint24(186));
                arr[uint8(p0 == p0 ? uint8(25) : 0) % 3] ^= (p0 ? uint64(18446744073709551614) : uint64(18446744073709551615)) | uint24(0) << uint8(7);
            }
        } else {
            v1 |= v1;
            v0 = int104(int16(-32768) / (int40(268902943759) - int40(0)));
        }
        return (v0, v1, arr[0] ^ arr[1] ^ arr[2]);
    }
    function f2(bytes23 p0, uint8 p1, uint256 p2) external pure returns (bytes22) {
        return bytes22(bytes5(bytes3(0xcc83da) << uint8(0)) >> uint8(false ? uint176(44992974940681497354484623029682546661654407265867946) : uint176(95780971304118053647396689196894323976171195136475135)));
    }
    function f3(bytes8 p0, uint8 p1, bytes15 p2) external pure returns (uint64, uint16, uint64) {
        uint64 v0 = uint64(169);
        uint16 v1 = uint16(7);
        uint64[3] memory arr = [uint64(1), 2, 3];
        arr[p1 % 3] += (false ? true : true) ? (false ? v0 : v0) : v0 & uint56(0);
        v1 = uint16(uint232(6901746346790563787434755862277025452451108972170386555162524223799294) & uint232(7)) >> (p1 >> uint256(uint72(7)));
        if (false || false || (false ? true : true)) {
            v0 = ~(v0 / uint64(p0));
        } else {
            arr[uint8(p0 == p0 ? uint8(254) : 0) % 3] = add_uint64(v0 * v0, uint64(bytes8(0xffffffffffffffff)));
            if (bytes12(0x000000000000000000000000) > bytes26(0xffffffffffffffffffffffffffffffffffffffffffffffffffff) && (true || true)) {
                v0 = uint64(bytes8(bytes10(uint80(60697125504152214272485))));
            } else {
                v1 = ~v1 - v1 >> uint8(uint96(int96(8165239069446137610767191151)));
                v0 ^= uint64(v1 / uint168(284813748377345509656847730161042275648026597764241) >> p1 / v1);
                v1 /= v1 % ~(uint16(13951) / v1);
            }
            if (bytes4(0x00000000) <= bytes1(0x43) ? bytes7(0xffffffffffffff) < bytes24(0x000000000000000000000000000000000000000000000000) : true || true) {
                arr[p1 % 4] ^= v0 + v0 & mul_uint16(uint16(279), uint16(0));
                v1 = uint8(uint128(0)) * ~p1 / (uint16(bytes2(0x8c22)) ^ add_uint16(v1, v1));
            } else {
                arr[p1 % 4] ^= uint64(int64(-799656944870749283) ^ int32(2147483646));
            }
        }
        return (v0, v1, arr[0] ^ arr[1] ^ arr[2]);
    }
    function f4(bool p0, uint104 p1, bytes8 p2) external pure returns (bool) {
        return bytes24(0x000000000000000000000000000000000000000000000000) >> uint8(0) <= bytes20(~bytes23(0x0000000000000000000000000000000000000000000000)) >> (uint8(0) << uint8(1) >> (uint8(16) >> uint8(91)));
    }
    function f5(int104 p0, bool p1, bytes12 p2) external pure returns (uint256, int256, uint64) {
        uint256 v0 = uint256(78082602047096565258110442701065667686400690669292920673335376157562683808823);
        int256 v1 = int256(1);
        uint64[3] memory arr = [uint64(1), 2, 3];
        v0 = uint256(int256(1) / v1 | int256(int136(-43556142965880123323311949751266331066368)));
        arr[uint8(p0 == p0 ? uint8(0) : 0) % 4] += mul_uint64(uint64(0), uint64(0) % uint64(18446744073709551615));
        return (v0, v1, arr[0] ^ arr[1] ^ arr[2]);
    }
}
