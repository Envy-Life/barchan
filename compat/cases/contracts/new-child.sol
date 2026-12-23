// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract Child {
    uint256 public x;
    address public maker;

    constructor(uint256 a) payable {
        require(a != 0, "zero");
        x = a;
        maker = msg.sender;
    }
}

contract C {
    function make(uint256 a) external payable returns (uint256, address, uint256) {
        Child child = new Child{value: msg.value}(a);
        return (child.x(), child.maker(), address(child).balance);
    }
}
