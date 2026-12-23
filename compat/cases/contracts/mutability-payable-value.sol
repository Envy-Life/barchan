// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    mapping(address => uint256) credit;

    function deposit() external payable returns (uint256) {
        credit[msg.sender] += msg.value;
        return address(this).balance;
    }
}
