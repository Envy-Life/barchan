// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

abstract contract Base {
    function unit() public pure virtual returns (uint256);

    function twice() external pure returns (uint256) {
        return 2 * unit();
    }
}

contract C is Base {
    function unit() public pure override returns (uint256) {
        return 21;
    }
}
