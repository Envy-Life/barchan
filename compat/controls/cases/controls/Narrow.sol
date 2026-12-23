// SPDX-License-Identifier: Apache-2.0
// A field that shares its slot with none. Solidity keeps it in the low bytes of the slot.
pragma solidity 0.8.30;

contract Narrow {
    bytes3 public tag;
    uint256 public between;
    int16 public level;
    mapping(address => bytes3) public tagOf;
    mapping(address => int16) public levelOf;

    function set(bytes3 t, int16 l) external {
        (tag, level) = (t, l);
        (tagOf[msg.sender], levelOf[msg.sender]) = (t, l);
    }
}
