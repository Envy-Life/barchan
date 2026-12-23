// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract Base {
    uint256 first;
    uint8 second;
}

contract Middle {
    address third;
}

contract Derived is Base, Middle {
    bool fourth;
    uint256 fifth;
}

contract Based layout at 0xabc {
    uint256 first;
    uint8 second;
    uint8 third;
}
