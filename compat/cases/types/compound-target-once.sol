// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256 counter;
    mapping(uint256 => uint256) values;

    function next() internal returns (uint256) {
        counter += 1;
        return counter;
    }

    function bump() external returns (uint256) {
        values[next()] += 5;
        return counter;
    }

    function seed(uint256 key, uint256 value) external {
        values[key] = value;
    }

    function at(uint256 key) external view returns (uint256) {
        return values[key];
    }
}
