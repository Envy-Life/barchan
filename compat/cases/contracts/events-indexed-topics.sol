// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    event Moved(address indexed from, address indexed to, uint256 indexed id, uint256 amount, bool done);

    function move(address to, uint256 id, uint256 amount) external {
        emit Moved(msg.sender, to, id, amount, true);
    }
}
