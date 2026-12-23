// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

struct Split {
    uint256 fee;
    uint256 rest;
}

library Fees {
    uint256 internal constant UNIT = 10000;

    function ceilBps(uint256 amount, uint256 bps) private pure returns (uint256) {
        return (amount * bps + UNIT - 1) / UNIT;
    }

    function split(uint256 amount, uint256 bps) internal pure returns (Split memory) {
        uint256 fee = ceilBps(amount, bps);
        return Split(fee, amount - fee);
    }
}

contract C {
    uint256 kept;

    function take(uint256 amount) external returns (uint256) {
        Split memory s = Fees.split(amount, 30);
        kept += s.fee;
        return s.rest;
    }
}
