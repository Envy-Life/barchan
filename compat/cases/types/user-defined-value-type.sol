// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

type UFixed is uint256;

library FixedMath {
    uint256 constant ONE = 10 ** 18;

    function add(UFixed a, UFixed b) internal pure returns (UFixed) {
        return UFixed.wrap(UFixed.unwrap(a) + UFixed.unwrap(b));
    }

    function floor(UFixed a) internal pure returns (uint256) {
        return UFixed.unwrap(a) / ONE;
    }

    function toUFixed(uint256 a) internal pure returns (UFixed) {
        return UFixed.wrap(a * ONE);
    }
}

contract C {
    function add(UFixed a, UFixed b) external pure returns (UFixed) {
        return FixedMath.add(a, b);
    }

    function floor(UFixed a) external pure returns (uint256) {
        return FixedMath.floor(a);
    }

    function convert(uint256 a) external pure returns (UFixed, UFixed) {
        return (FixedMath.toUFixed(a), UFixed.wrap(a));
    }
}
