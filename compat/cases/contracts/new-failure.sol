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
    function make(uint256 a) external returns (Child) {
        return new Child(a);
    }

    function attempt(uint256 a) external returns (string memory) {
        try new Child(a) returns (Child) {
            return "created";
        } catch Error(string memory reason) {
            return reason;
        }
    }
}
