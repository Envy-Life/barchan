// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract C {
    function chain(uint256 x) external pure returns (uint8, int8, int64, uint64, uint24) {
        uint8 low = uint8(x);
        int8 s = int8(low);
        int64 wide = s;
        return (low, s, wide, uint64(wide), uint24(uint64(wide)));
    }
    function bytes_and_ints(bytes4 b) external pure returns (uint32, bytes2, bytes8, uint64) {
        return (uint32(b), bytes2(b), bytes8(b), uint64(bytes8(b)));
    }
    function account(address a) external pure returns (uint160, bytes20, address) {
        return (uint160(a), bytes20(a), address(uint160(a) ^ 0xff));
    }
}
