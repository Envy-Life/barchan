// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function written() external pure returns (uint256, uint256) {
        uint256[2] memory a = [uint256(3), 4];
        uint256[2] memory b = a;
        b[0] = 5;
        return (b[0], b[1]);
    }

    function aliased() external pure returns (uint256, uint256, uint256, uint256) {
        uint256[2] memory a = [uint256(3), 4];
        uint256[2] memory b = a;
        b[0] = 5;
        return (a[0], a[1], b[0], b[1]);
    }
}
