// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function self() external view returns (bool, bool) {
        bytes memory code = address(this).code;
        return (code.length > 0, keccak256(code) == address(this).codehash);
    }

    function inspect(address who) external view returns (uint256, bytes32) {
        return (who.code.length, who.codehash);
    }
}
