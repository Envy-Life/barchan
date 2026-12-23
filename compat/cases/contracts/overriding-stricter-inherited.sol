// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

abstract contract Base {
    uint256 total = 5;

    function a() external virtual returns (uint256) {
        total = 99;
        return 1;
    }

    function b() external view virtual returns (uint256) {
        return total;
    }
}

contract C is Base {
    function a() public view override returns (uint256) {
        return total + 15;
    }

    function b() public pure override returns (uint256) {
        return 2;
    }

    function both() external view returns (uint256) {
        return a() + b();
    }
}
