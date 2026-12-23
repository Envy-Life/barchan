// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

// Sends its money to an account that no case names.
contract Donor {
    function give() external payable {
        payable(address(0x9901)).transfer(msg.value);
    }
}

contract MisdirectedDonor {
    function give() external payable {
        payable(address(0x9902)).transfer(msg.value);
    }
}
