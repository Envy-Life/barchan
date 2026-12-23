// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract C {
    uint256 internal hits;
    function hit(uint8 bit_, bool answer) internal returns (bool) { hits |= uint256(1) << bit_; return answer; }
    function logic(bool a, bool b, bool c) external returns (bool) { return hit(0, a) && hit(1, b) || hit(2, c); }
    function choose(bool a) external returns (uint256) { bool r = hit(4, a) ? hit(5, true) : hit(6, false); return r ? hits : hits + 1000; }
    function read() external view returns (uint256) { return hits; }
    function guard(uint256 d) external pure returns (bool) { return d == 0 || 100 / d > 9; }
}
