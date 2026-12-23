// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function (uint256) returns (uint256) unset;

    function double(uint256 x) internal pure returns (uint256) {
        return 2 * x;
    }

    function square(uint256 x) internal pure returns (uint256) {
        return x * x;
    }

    function pick(bool squared, uint256 x) external returns (uint256) {
        function (uint256) returns (uint256) f = squared ? square : double;
        return f(x);
    }

    function callUnset() external returns (uint256) {
        return unset(1);
    }

    function callDeleted() external returns (uint256) {
        function (uint256) returns (uint256) f = double;
        delete f;
        return f(1);
    }
}
