// SPDX-License-Identifier: UNLICENSED
// RFC 0006: solc's own storage layout for address mappings at roots 0 and 7. `tests/stateful.rs` records
// where each setter's SSTORE lands in `layout.txt`. Test input only: it never stands in for a generated runtime.
pragma solidity 0.8.30;

contract Layout {
    mapping(address => uint256) one; // root 0
    uint256[6] pad; // roots 1 to 6
    mapping(address => mapping(address => uint256)) two; // root 7: owner, then spender

    function setOne(address key, uint256 value) external {
        one[key] = value;
    }

    function setTwo(address owner, address spender, uint256 value) external {
        two[owner][spender] = value;
    }
}
