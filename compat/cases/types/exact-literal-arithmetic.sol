// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function values() external pure returns (uint256, uint256, uint256, uint256, uint256, uint256, uint8) {
        return ((1e240 + 1) - 1e240, 2 * 3 - 10 + 5, 10e18, 1e18 * 3 / 2, 123_000, 0x2eff_abde, 200 + 100 - 50);
    }
}
