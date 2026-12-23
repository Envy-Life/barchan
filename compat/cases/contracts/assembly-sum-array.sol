// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function sum(uint256[] memory data) external pure returns (uint256 total) {
        assembly ("memory-safe") {
            let end := add(add(data, 0x20), mul(mload(data), 0x20))
            for { let at := add(data, 0x20) } lt(at, end) { at := add(at, 0x20) } {
                total := add(total, mload(at))
            }
        }
    }
}
