// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f() external pure returns (uint256 free, uint256 zero, uint256 next) {
        assembly ("memory-safe") {
            free := mload(0x40)
            zero := mload(0x60)
            mstore(free, 2)
            mstore(0x40, add(free, 0x60))
        }
        uint256[] memory later = new uint256[](1);
        assembly ("memory-safe") {
            next := later
        }
    }
}
