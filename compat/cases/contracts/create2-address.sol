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
    function make(uint256 a, bytes32 salt) external returns (bool) {
        bytes32 hash = keccak256(abi.encodePacked(type(Child).creationCode, abi.encode(a)));
        address predicted = address(uint160(uint256(keccak256(abi.encodePacked(bytes1(0xff), address(this), salt, hash)))));
        return address(new Child{salt: salt}(a)) == predicted;
    }
}
