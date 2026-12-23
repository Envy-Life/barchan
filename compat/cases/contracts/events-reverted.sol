// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256 value;

    event Set(uint256 v);

    function set(uint256 v) external {
        value = v;
        emit Set(v);
        require(v != 0);
    }
}
