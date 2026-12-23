// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    function who() public view returns (address) {
        return msg.sender;
    }

    function both() external view returns (address, address) {
        return (who(), this.who());
    }
}
