// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

abstract contract Base {
    function a() external virtual returns (address) {
        return address(0);
    }

    function b() external view virtual returns (uint256) {
        return 1;
    }
}

contract C is Base {
    function a() public view override returns (address) {
        return msg.sender;
    }

    function b() public pure override returns (uint256) {
        return 2;
    }

    function via() external returns (address, address, uint256) {
        return (a(), Base(this).a(), Base(this).b());
    }
}
