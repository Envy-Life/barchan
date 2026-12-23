// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    event Named(string indexed key, string value);

    function fire() external {
        emit Named("hello", "world");
    }
}
