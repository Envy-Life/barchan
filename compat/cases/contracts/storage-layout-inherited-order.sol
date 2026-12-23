// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

abstract contract Root {
    uint256 r;
}

abstract contract Left is Root {
    uint256 l0;
    mapping(address => uint256) l1;
}

abstract contract Right is Root {
    uint256 r0;
}

contract C is Left, Right {
    uint256 own;

    function fill() external {
        own = 5;
        r0 = 4;
        l1[msg.sender] = 3;
        l0 = 2;
        r = 1;
    }
}
