// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function allocate(uint256 n) external pure returns (uint256 length, uint256 sum) {
        uint256[] memory a = new uint256[](n);
        for (uint256 i = 0; i < a.length; i++) sum += a[i];
        return (a.length, sum);
    }
}
