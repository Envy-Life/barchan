// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract C {
    uint8 small;

    function read() external view returns (uint8) {
        return small;
    }
}

contract Shell {
    uint256 word;
    address immutable logic;

    constructor(address code) {
        logic = code;
    }

    function fill(uint256 x) external {
        word = x;
    }

    fallback() external {
        address to = logic;
        assembly {
            calldatacopy(0, 0, calldatasize())
            let ok := delegatecall(gas(), to, 0, calldatasize(), 0, 0)
            returndatacopy(0, 0, returndatasize())
            if ok { return(0, returndatasize()) }
            revert(0, returndatasize())
        }
    }
}
