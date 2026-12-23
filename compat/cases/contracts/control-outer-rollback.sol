// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

interface INote {
    function note(uint256 v) external returns (uint256);
}

contract C {
    uint256 last;

    function run(address peer, uint256 v, uint256 want) external {
        last = v;
        uint256 count = INote(peer).note(v);
        require(count == want);
    }
}

contract Peer {
    uint256 count;

    event Noted(uint256 v);

    function note(uint256 v) external returns (uint256) {
        count += 1;
        emit Noted(v);
        return count;
    }
}
