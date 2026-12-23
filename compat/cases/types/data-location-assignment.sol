// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256[] s;

    function memoryAlias() external pure returns (uint256) {
        uint256[] memory a = new uint256[](1);
        uint256[] memory b = a;
        b[0] = 9;
        return a[0];
    }

    function storageCopy() external returns (uint256, uint256) {
        uint256[] memory m = new uint256[](1);
        m[0] = 1;
        s = m;
        m[0] = 2;
        uint256[] memory copy = s;
        copy[0] = 9;
        return (s[0], copy[0]);
    }

    function storageAlias() external returns (uint256) {
        s.push(1);
        uint256[] storage p = s;
        p[0] = 5;
        return s[0];
    }
}
