// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract Base {
    function listPrice() external pure returns (uint256) {
        return rate();
    }

    function rate() private pure returns (uint256) {
        return 3;
    }
}

contract C is Base {
    function price() external pure returns (uint256) {
        return rate();
    }

    function rate() private pure override returns (uint256) {
        return 5;
    }
}
