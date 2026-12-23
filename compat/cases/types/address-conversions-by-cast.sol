// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function truncate(bytes32 b) external pure returns (address, address) {
        return (address(uint160(bytes20(b))), address(uint160(uint256(b))));
    }

    function less(address x, address y) external pure returns (bool) {
        return x < y;
    }

    function parts(address x) external pure returns (uint160, bytes20, address) {
        return (uint160(x), bytes20(x), address(0));
    }
}
