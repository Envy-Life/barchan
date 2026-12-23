// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

abstract contract Base {
    uint256 public value;

    function limit() internal view virtual returns (uint256) {
        return 10;
    }

    function set(uint256 v) external {
        require(v < limit());
        value = v;
    }
}

contract Narrow is Base {}

contract Wide is Base {
    function limit() internal view override returns (uint256) {
        return super.limit() * 10;
    }
}
