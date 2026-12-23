// SPDX-License-Identifier: Apache-2.0
// Reference factory: deploys children with CREATE and CREATE2 at addresses it works out beforehand from
// EIP-1014 and from the address of a CREATE at account nonce 1.
pragma solidity 0.8.30;

contract Child {
    uint256 public immutable value;
    address public immutable parent;

    constructor(uint256 value_) payable {
        require(value_ != 0);
        value = value_;
        parent = msg.sender;
    }
}

contract Factory {
    event Created(bytes32 indexed salt, uint256 value);

    /// keccak256(0xff ++ factory ++ salt ++ keccak256(init code)), the last 20 bytes.
    function predict(bytes32 salt, uint256 value) public view returns (address) {
        bytes32 initHash = keccak256(abi.encodePacked(type(Child).creationCode, abi.encode(value)));
        return address(uint160(uint256(keccak256(abi.encodePacked(bytes1(0xff), address(this), salt, initHash)))));
    }

    /// Whether the child landed at the predicted address.
    function create2(bytes32 salt, uint256 value) external payable returns (bool) {
        address expected = predict(salt, value);
        require(expected.code.length == 0);
        Child child = new Child{salt: salt, value: msg.value}(value);
        emit Created(salt, value);
        return address(child) == expected;
    }

    /// The factory's first CREATE uses nonce 1: keccak256(rlp([factory, 1])), the last 20 bytes.
    function createFirst(uint256 value) external returns (bool) {
        address expected = address(uint160(uint256(keccak256(abi.encodePacked(hex"d694", address(this), hex"01")))));
        return address(new Child(value)) == expected;
    }

    /// What the child at the predicted address reports, and the ether it holds.
    function inspect(bytes32 salt, uint256 value) external view returns (uint256, address, uint256) {
        address child = predict(salt, value);
        return (Child(child).value(), Child(child).parent(), child.balance);
    }

    /// Whether anything is deployed at the predicted address.
    function exists(bytes32 salt, uint256 value) external view returns (bool) {
        return predict(salt, value).code.length != 0;
    }
}
