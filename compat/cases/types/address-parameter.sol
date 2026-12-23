// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function echo(address who) external pure returns (address) {
        return who;
    }
}
