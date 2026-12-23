// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function pow(uint256 base, uint256 exponent) external pure returns (uint256) {
        return base ** exponent;
    }

    function pow8(uint8 base, uint256 exponent) external pure returns (uint8) {
        return base ** exponent;
    }

    function pow8Unchecked(uint8 base, uint256 exponent) external pure returns (uint8) {
        unchecked {
            return base ** exponent;
        }
    }

    function powSigned(int256 base, uint256 exponent) external pure returns (int256) {
        return base ** exponent;
    }
}
