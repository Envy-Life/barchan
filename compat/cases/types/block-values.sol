// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract C {
    function read() external view returns (uint256, uint256, uint256, uint256, uint256, address, uint256) {
        return (
            block.number, block.timestamp, block.chainid, block.basefee, tx.gasprice, block.coinbase, block.blobbasefee
        );
    }

    /// What differs from run to run, the block gas limit, and who asks.
    function rest() external view returns (uint256, bytes32, bytes32, bytes32, uint256, address, address) {
        return (
            block.prevrandao,
            blockhash(block.number - 1),
            blockhash(block.number - 2),
            blockhash(block.number),
            block.gaslimit,
            msg.sender,
            tx.origin
        );
    }
}

/// Asks C for another account.
contract Relay {
    C to;

    constructor(C to_) {
        to = to_;
    }

    function read() external view returns (uint256, uint256, uint256, uint256, uint256, address, uint256) {
        return to.read();
    }

    function rest() external view returns (uint256, bytes32, bytes32, bytes32, uint256, address, address) {
        return to.rest();
    }
}

/// Reads the same values as C in the same transaction and fails with the name of one that C reads otherwise.
contract Witness {
    event Agreed(address origin);

    /// Asks `direct` itself, and through `one` and `two`, each of which `direct` must then see as its caller.
    function check(C direct, C one, C two) external {
        // Two values that are the same could stand for each other.
        require(block.prevrandao != 0, "no prevrandao");
        require(blockhash(block.number - 1) != blockhash(block.number - 2), "one hash");
        require(blockhash(block.number - 2) != 0, "no hash");
        _read(direct);
        _read(one);
        _read(two);
        _rest(direct, address(this));
        _rest(one, address(one));
        _rest(two, address(two));
        emit Agreed(tx.origin);
    }

    function _read(C from) private view {
        (uint256 number, uint256 time, uint256 chain, uint256 fee, uint256 price, address coinbase, uint256 blobs) =
            from.read();
        require(number == block.number, "number");
        require(time == block.timestamp, "timestamp");
        require(chain == block.chainid, "chainid");
        require(fee == block.basefee, "basefee");
        require(price == tx.gasprice, "gasprice");
        require(coinbase == block.coinbase, "coinbase");
        require(blobs == block.blobbasefee, "blobbasefee");
    }

    function _rest(C from, address asks) private view {
        (uint256 random, bytes32 parent, bytes32 before, bytes32 current, uint256 limit, address sender, address origin)
        = from.rest();
        require(random == block.prevrandao, "prevrandao");
        require(parent == blockhash(block.number - 1), "parent hash");
        require(before == blockhash(block.number - 2), "hash before");
        require(current == 0, "current hash");
        require(limit == block.gaslimit, "gaslimit");
        require(sender == asks, "sender");
        require(origin == tx.origin, "origin");
    }
}
