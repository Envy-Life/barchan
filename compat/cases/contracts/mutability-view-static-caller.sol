// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256 value;

    function bump(uint256 v) external returns (uint256) {
        value = v;
        return v;
    }

    function double(uint256 v) external pure returns (uint256) {
        return 2 * v;
    }
}

interface IViewed {
    function bump(uint256 v) external view returns (uint256);
    function double(uint256 v) external view returns (uint256);
}

contract Reader {
    function ask(address target, uint256 v) external view returns (uint256) {
        return IViewed(target).bump(v);
    }

    function askDouble(address target, uint256 v) external view returns (uint256) {
        return IViewed(target).double(v);
    }
}
