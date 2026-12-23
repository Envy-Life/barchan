// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256 public count;

    event Step(uint256 at);

    modifier trace(uint256 n) {
        emit Step(n);
        _;
        emit Step(n + 10);
    }

    modifier unless(bool skip) {
        if (!skip) {
            _;
        }
    }

    modifier twice() {
        _;
        _;
    }

    function nested() external trace(1) trace(2) returns (uint256) {
        emit Step(5);
        return 7;
    }

    function maybe(bool skip) external pure unless(skip) returns (uint256) {
        return 3;
    }

    function bump() external twice {
        count += 1;
    }
}
