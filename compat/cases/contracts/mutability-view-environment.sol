// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function self() external view returns (address) {
        return address(this);
    }

    function who() external view returns (address) {
        return msg.sender;
    }
}
