// SPDX-License-Identifier: Apache-2.0
// Reference upgradeable proxy. The proxy keeps its implementation and admin in the EIP-1967 slots, so the
// implementation's own variables start at slot 0. An upgrade may call the new implementation to migrate.
pragma solidity 0.8.30;

contract UpgradeableProxy {
    event Upgraded(address indexed implementation);

    // keccak256("eip1967.proxy.implementation") - 1 and keccak256("eip1967.proxy.admin") - 1.
    bytes32 private constant IMPLEMENTATION = bytes32(uint256(keccak256("eip1967.proxy.implementation")) - 1);
    bytes32 private constant ADMIN = bytes32(uint256(keccak256("eip1967.proxy.admin")) - 1);

    constructor(address implementation) {
        bytes32 slot = ADMIN;
        assembly {
            sstore(slot, caller())
        }
        _upgrade(implementation);
    }

    function upgradeToAndCall(address implementation, bytes calldata data) external {
        bytes32 slot = ADMIN;
        address admin;
        assembly {
            admin := sload(slot)
        }
        require(msg.sender == admin);
        _upgrade(implementation);
        if (data.length != 0) {
            (bool ok, bytes memory reply) = implementation.delegatecall(data);
            if (!ok) {
                assembly {
                    revert(add(reply, 32), mload(reply))
                }
            }
        }
    }

    function _upgrade(address implementation) private {
        require(implementation.code.length != 0);
        bytes32 slot = IMPLEMENTATION;
        assembly {
            sstore(slot, implementation)
        }
        emit Upgraded(implementation);
    }

    fallback() external payable {
        bytes32 slot = IMPLEMENTATION;
        assembly {
            calldatacopy(0, 0, calldatasize())
            let ok := delegatecall(gas(), sload(slot), 0, calldatasize(), 0, 0)
            returndatacopy(0, 0, returndatasize())
            if iszero(ok) { revert(0, returndatasize()) }
            return(0, returndatasize())
        }
    }
}

/// Passes an upgrade on, so that the proxy sees this contract as its caller and the account behind it only as the origin.
contract Operator {
    function upgrade(UpgradeableProxy proxy, address implementation, bytes calldata data) external {
        proxy.upgradeToAndCall(implementation, data);
    }
}

// total at slot 0, credits at slot 1. `credit` records the caller, which a delegated call must preserve.
contract RegistryV1 {
    event Credited(address indexed account, uint256 value);

    uint256 public total;
    mapping(address => uint256) public credits;

    function credit(uint256 value) external {
        credits[msg.sender] += value;
        total += value;
        emit Credited(msg.sender, value);
    }
}

// Keeps the variables of V1 in place, appends fee at slot 2 and adds debits.
contract RegistryV2 {
    event Credited(address indexed account, uint256 value);
    event Debited(address indexed account, uint256 value);

    error FeeTooHigh(uint256 fee, uint256 limit);

    uint256 public total;
    mapping(address => uint256) public credits;
    uint256 public fee;

    function migrate(uint256 fee_) external {
        fee = fee_;
        if (fee_ > 10) revert FeeTooHigh(fee_, 10);
    }

    function credit(uint256 value) external {
        credits[msg.sender] += value - fee;
        total += value - fee;
        emit Credited(msg.sender, value - fee);
    }

    function debit(uint256 value) external {
        require(credits[msg.sender] >= value);
        credits[msg.sender] -= value;
        total -= value;
        emit Debited(msg.sender, value);
    }
}
