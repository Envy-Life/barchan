// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function values() external pure returns (uint256, uint256, uint256, uint256, uint256, uint256) {
        return ((2 ** 800 + 1) - 2 ** 800, .5 * 8, 5 / 2 * 2, 2.5e1, 123_000, 0x2eff_abde);
    }
}
