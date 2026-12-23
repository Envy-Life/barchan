// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract C {
    function same() external view returns (bool, bool) {
        return (block.difficulty == block.prevrandao, block.difficulty != 0);
    }
}
