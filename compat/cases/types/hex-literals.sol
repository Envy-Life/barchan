// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function single() external pure returns (bytes memory) {
        return hex"0011_22_FF";
    }

    function joined() external pure returns (bytes8) {
        return hex"00112233" hex"44556677";
    }
}
