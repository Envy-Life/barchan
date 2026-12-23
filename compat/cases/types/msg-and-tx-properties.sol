// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function inspect(uint256) external payable returns (uint256, bool, uint256, bool) {
        return (msg.data.length, msg.sig == this.inspect.selector, msg.value, tx.origin == msg.sender);
    }

    function origin() external view returns (address) {
        return tx.origin;
    }

    function priced() external {
        require(tx.gasprice >= block.basefee);
    }
}

contract Outer {
    function origin(C c) external view returns (address) {
        return c.origin();
    }
}
