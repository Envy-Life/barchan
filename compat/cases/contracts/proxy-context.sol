// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

/// Says where it runs. Behind a proxy, all of this is about the proxy.
contract Implementation {
    uint256 calls;

    event Ran(address indexed self, address indexed sender, uint256 value, uint256 balance);

    function run() external payable returns (address, address, uint256) {
        calls += 1;
        emit Ran(address(this), msg.sender, msg.value, address(this).balance);
        return (address(this), msg.sender, calls);
    }
}

/// Calls `to` for another account, so that the sender and the origin are not the same.
contract Passer {
    function pass(Implementation to) external payable returns (address, address, uint256) {
        return to.run{value: msg.value}();
    }
}
