// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract C {
    function dynamic() external pure returns (bytes memory) {
        return hex"0011_22_FF";
    }

    function word() external pure returns (bytes8) {
        return hex"0011223344556677";
    }

    function none() external pure returns (bytes memory) {
        return hex"";
    }
}
