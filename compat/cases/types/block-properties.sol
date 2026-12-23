// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint256 number;
    uint256 time;
    uint256 chain;

    constructor() {
        number = block.number;
        time = block.timestamp;
        chain = block.chainid;
    }

    function advanced() external {
        require(block.number > number, "number");
        require(block.timestamp >= time && time != 0, "timestamp");
        require(block.chainid == chain && chain != 0, "chainid");
        require(blockhash(block.number - 1) != 0, "parent hash");
        require(blockhash(block.number - 1) != blockhash(block.number - 2), "hash before");
        require(blockhash(block.number) == 0 && blockhash(block.number + 1) == 0, "future hash");
        require(blobhash(0) == 0, "blobhash");
        require(block.blobbasefee >= 1, "blobbasefee");
        require(block.difficulty == block.prevrandao, "difficulty");
        require(block.gaslimit >= gasleft(), "gaslimit");
        require(block.gaslimit == 30_000_000, "exact gaslimit");
        require(block.coinbase == address(uint160(uint256(uint160(address(block.coinbase))))), "coinbase");
    }
}
