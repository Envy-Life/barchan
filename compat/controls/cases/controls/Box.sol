// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract Box {
    uint256 a;
    uint256 b;

    function set(uint256 x) external {
        a = x;
    }

    function pay(address payable to) external payable {
        to.transfer(msg.value);
    }

    function next(uint256 x) external pure returns (uint256) {
        require(x < 10, "too large");
        return x + 1;
    }
}
