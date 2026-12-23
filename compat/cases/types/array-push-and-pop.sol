// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256[] s;

    function grow() external returns (uint256) {
        s.push(7);
        s.push() = 8;
        s.push();
        return s.length;
    }

    function all() external view returns (uint256[] memory) {
        return s;
    }

    function popAndPush() external {
        s.pop();
        s.pop();
        s.push();
    }

    function popEmpty() external {
        delete s;
        s.pop();
    }
}
