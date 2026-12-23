// SPDX-License-Identifier: Apache-2.0
// A store and versions of it with one mistake in its layout or its encoding.
pragma solidity 0.8.30;

contract Store {
    uint8 public kind;
    uint64 public count;
    string public label;

    event Counted(address indexed by, uint64 count);

    function setCount(uint64 v) external virtual {
        count = v;
        emit Counted(msg.sender, v);
    }

    function setLabel(string calldata v) external virtual {
        label = v;
    }

    function both() external view virtual returns (bytes memory, bytes memory) {
        return (hex"beef", bytes(label));
    }
}

// Right in itself, but `count` lies one byte further.
contract ShiftedStore {
    uint8 public kind;
    uint8 private gap;
    uint64 public count;
    string public label;

    event Counted(address indexed by, uint64 count);

    function setCount(uint64 v) external {
        count = v;
        emit Counted(msg.sender, v);
    }
}

// Logs the same words under the hash of another signature.
contract WrongTopicStore is Store {
    event Counted(address indexed by, uint256 count);

    function setCount(uint64 v) external override {
        count = v;
        emit Counted(msg.sender, uint256(v));
    }
}

// Leaves an unused word before the first tail. A lenient decoder reads the same values.
contract WrongOffsetStore is Store {
    function both() external view override returns (bytes memory, bytes memory) {
        bytes memory strict = abi.encode(hex"beef", bytes(label));
        assembly {
            let size := mload(strict)
            let out := mload(0x40)
            mstore(out, add(mload(add(strict, 0x20)), 0x20))
            mstore(add(out, 0x20), add(mload(add(strict, 0x40)), 0x20))
            mstore(add(out, 0x40), 0)
            mcopy(add(out, 0x60), add(strict, 0x60), sub(size, 0x40))
            return(out, add(size, 0x20))
        }
    }
}

// Writes a short label over a long one and leaves the data of the long one behind.
contract UnclearedStore is Store {
    function setLabel(string calldata v) external override {
        if (bytes(v).length > 31) {
            label = v;
            return;
        }
        bytes32 word;
        assembly {
            word := or(calldataload(v.offset), mul(v.length, 2))
            sstore(label.slot, word)
        }
    }
}

contract Reader {
    function hashes(Store store) external view returns (bytes32, bytes32) {
        (bytes memory a, bytes memory b) = store.both();
        return (keccak256(a), keccak256(b));
    }
}
