// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function truncate(bytes32 b) external pure returns (address, address) {
        return (address(uint160(bytes20(b))), address(uint160(uint256(b))));
    }

    function less(address x, address y) external pure returns (bool) {
        return x < y;
    }

    function zero() external pure returns (address payable) {
        return payable(0);
    }
}
