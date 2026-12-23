// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

abstract contract Base {
    function a() external virtual returns (uint256) {
        return 1;
    }

    function b() external view virtual returns (uint256) {
        return 1;
    }

    function total() external view virtual returns (uint256);
}

contract C is Base {
    uint256 public override total = 5;

    function a() public view override returns (uint256) {
        return total + 15;
    }

    function b() public pure override returns (uint256) {
        return 2;
    }

    function via() external returns (uint256) {
        return Base(this).a() + Base(this).b();
    }
}
