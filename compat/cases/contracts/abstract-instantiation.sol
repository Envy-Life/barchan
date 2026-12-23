// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

abstract contract Feline {
    function utterance() public virtual returns (bytes32);
}

contract C {
    function make() external returns (Feline) {
        return new Feline();
    }
}
