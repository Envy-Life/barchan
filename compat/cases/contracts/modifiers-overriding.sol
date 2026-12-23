// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract Base {
    modifier limit(uint256 x) virtual {
        require(x < 10);
        _;
    }

    function f(uint256 x) external pure limit(x) returns (uint256) {
        return x;
    }
}

contract Derived is Base {
    modifier limit(uint256 x) override {
        require(x < 100);
        _;
    }
}
