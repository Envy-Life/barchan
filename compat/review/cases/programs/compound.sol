// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract C {
    mapping(uint256 => uint256) internal at;
    uint256 internal cursor;
    function next() internal returns (uint256) { cursor += 1; return cursor; }
    function spread(uint256 n) external returns (uint256) {
        for (uint256 i = 0; i < n; i++) {
            at[i % 4] += next() * 10;
            at[next()] = i;
        }
        uint256 k = next();
        at[k] ^= 0xabc;
        at[k] <<= 3;
        at[k] %= 1001;
        at[k] /= 7;
        return at[k];
    }
    function read(uint256 i) external view returns (uint256) { return at[i]; }
}
