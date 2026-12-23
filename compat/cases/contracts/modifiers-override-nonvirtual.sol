// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract Base {
    modifier guard() {
        _;
    }
}

contract C is Base {
    modifier guard() override {
        _;
    }
}
