// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

interface Parent {
    function inherited() external;
}

interface Both is Parent {
    function ping() external;
    function transfer(address to, uint256 value) external;
}

contract Child {
    uint256 public x;
}

contract C {
    function info() external pure returns (string memory, bytes4) {
        return (type(Child).name, type(Both).interfaceId);
    }

    function deployed() external returns (bool) {
        Child child = new Child();
        return keccak256(address(child).code) == keccak256(type(Child).runtimeCode);
    }
}
