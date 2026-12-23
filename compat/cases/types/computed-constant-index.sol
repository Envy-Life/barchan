// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function at(uint256 i) external pure returns (uint256) {
        uint256[3] memory a = [uint256(10), 20, 30];
        return a[i];
    }

    function past() external pure returns (uint256) {
        uint256[3] memory a = [uint256(10), 20, 30];
        return a[uint8(7) % 4];
    }
}
