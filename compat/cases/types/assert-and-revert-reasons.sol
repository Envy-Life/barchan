// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function f(uint256 how) external pure returns (uint256) {
        assert(how != 1);
        require(how != 2, "low");
        if (how == 3) revert();
        if (how == 4) revert("stop");
        return how;
    }
}
