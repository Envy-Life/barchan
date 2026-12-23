// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

abstract contract Base {
    uint256 private count;

    function bump() private returns (uint256) {
        count += 1;
        return count;
    }

    function twice() internal returns (uint256) {
        bump();
        return bump();
    }

    function once() public returns (uint256) {
        return bump();
    }

    function peek() external view returns (uint256) {
        return count;
    }
}

contract C is Base {
    function thrice() external returns (uint256) {
        twice();
        return once();
    }
}
