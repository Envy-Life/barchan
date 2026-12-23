// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract Announcer {
    event Closed(address indexed by);
    event Opened(address indexed by, uint256 amount, bool first);

    function run(uint256 amount) external {
        emit Opened(msg.sender, amount, true);
        emit Closed(msg.sender);
    }
}
