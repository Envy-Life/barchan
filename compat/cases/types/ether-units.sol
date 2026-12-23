// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function units() external pure returns (uint256, uint256, uint256, uint256) {
        return (1 wei, 1 gwei, 1 ether, 0.5 ether);
    }
}
