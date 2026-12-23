// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

function add_uint128(uint128 a, uint128 b) pure returns (uint128) { unchecked { return a + b; } }
function div_uint64(uint64 a, uint64 b) pure returns (uint64) { unchecked { return a / b; } }
function add_uint104(uint104 a, uint104 b) pure returns (uint104) { unchecked { return a + b; } }
function mul_uint104(uint104 a, uint104 b) pure returns (uint104) { unchecked { return a * b; } }
function add_uint120(uint120 a, uint120 b) pure returns (uint120) { unchecked { return a + b; } }
function div_int80(int80 a, int80 b) pure returns (int80) { unchecked { return a / b; } }
function mul_int40(int40 a, int40 b) pure returns (int40) { unchecked { return a * b; } }

contract C {
    function f0(int8 p0, uint8 p1, int136 p2) external pure returns (int256) {
        return (int248(226156424291633194186662080095093570025917938800079226639565593765455331326) ^ int248(1)) / int192(0) - (true ? int248(7) : int248(226156424291633194186662080095093570025917938800079226639565593765455331326)) % (int248(-1) % int248(226156424291633194186662080095093570025917938800079226639565593765455331326)) | (uint256(uint16(7)) >= (false ? uint104(6875266043228146921961136893979) : uint104(125)) ? -int256(0) + int256(uint256(93)) : int256(int32(2147483647) ^ int16(-262)));
    }
    function f1(uint8 p0, int256 p1, uint8 p2) external pure returns (uint128, bool, uint64) {
        uint128 v0 = uint128(112593456830624931557417810005075824482);
        bool v1 = false;
        uint64[3] memory arr = [uint64(1), 2, 3];
        if (!(v1 || v1)) {
            v0 = v0 >> p2 | uint128(int128(0)) | add_uint128(v0 * v0, v0 - v0);
            for (uint256 i12_324248 = 0; i12_324248 < 2; i12_324248++) {
                v0 &= uint128(bytes16(0xffffffffffffffffffffffffffffffff) << uint16(1) & bytes16(bytes32(0x0000000000000000000000000000000000000000000000000000000000000000)));
                v1 = !(v1 && v1) || !(uint24(0) < v0);
                v0 += uint128(7);
                v0 = v0;
            }
            arr[p2 % 4] ^= div_uint64(uint64(189) + uint64(13504731210341978513), uint64(537431100319927463) * uint64(102));
        } else {
            arr[p2 % 3] += (uint64(131) >> p0) - uint32(0) * uint32(0);
        }
        return (v0, v1, arr[0] ^ arr[1] ^ arr[2]);
    }
    function f2(uint40 p0, uint8 p1, bool p2) external pure returns (bool) {
        return p2;
    }
    function f3(bytes12 p0, int256 p1, bool p2) external pure returns (uint104, bytes7, uint64) {
        uint104 v0 = uint104(0);
        bytes7 v1 = bytes7(0x00000000000000);
        uint64[3] memory arr = [uint64(1), 2, 3];
        v0 = mul_uint104((v0 >> uint8(120)) + (add_uint104(v0, v0)), uint16(uint88(155)) - uint16(1) % uint16(65535));
        return (v0, v1, arr[0] ^ arr[1] ^ arr[2]);
    }
    function f4(uint128 p0, bytes8 p1, bytes13 p2) external pure returns (uint248) {
        return (add_uint120(~uint120(1329227995784915872903807060280344574), uint120(184) - uint120(1237137443186551472153072217500200166)) + (false ? uint120(1329227995784915872903807060280344574) : uint120(1329227995784915872903807060280344574)) * (uint120(276) - uint120(1329227995784915872903807060280344574))) * (uint104(27) + uint104(2721552274252953493897555039977) << ~uint8(0) & (uint248(0) << uint8(1)) * uint248(uint104(136)));
    }
    function f5(bool p0, uint8 p1, int16 p2) external pure returns (int40, int40, uint64) {
        int40 v0 = int40(-549755813888);
        int40 v1 = int40(0);
        uint64[3] memory arr = [uint64(1), 2, 3];
        v0 = int40(div_int80(int80(364953015621598039722647), int80(0))) / (int40(int56(-282)) & int24(-4357020) + int24(-8388608));
        v0 = p0 ? mul_int40(int40(7), int40(285994412794)) << uint256(0) : (int24(-226) >> uint16(0)) * (false ? v0 : int40(-189));
        return (v0, v1, arr[0] ^ arr[1] ^ arr[2]);
    }
}
