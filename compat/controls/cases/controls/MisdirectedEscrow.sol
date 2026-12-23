// SPDX-License-Identifier: Apache-2.0
// The Escrow of applications/escrow.sol, except that a contract's refund goes to account c.
pragma solidity 0.8.30;

contract MisdirectedEscrow {
    event Funded(address indexed depositor, uint256 value);
    event Refunded(address indexed depositor, uint256 value);

    address immutable arbiter;
    mapping(address => uint256) public deposits;

    constructor(address arbiter_, address) {
        arbiter = arbiter_;
    }

    function fund() external payable {
        require(msg.value != 0);
        deposits[msg.sender] += msg.value;
        emit Funded(msg.sender, msg.value);
    }

    function refund(address depositor) external {
        require(msg.sender == arbiter);
        uint256 value = deposits[depositor];
        require(value != 0);
        deposits[depositor] = 0;
        address to = depositor.code.length == 0 ? depositor : 0x3333333333333333333333333333333333333333;
        (bool ok,) = to.call{value: value}("");
        require(ok);
        emit Refunded(depositor, value);
    }
}
