// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract Logic {
    uint256 value;
    address sender;

    function set(uint256 v) external {
        value = v;
        sender = msg.sender;
        require(v != 0);
    }
}

contract C {
    uint256 value;
    address sender;

    function run(address logic, uint256 v) external {
        (bool ok, ) = logic.delegatecall(abi.encodeCall(Logic.set, (v)));
        require(ok);
    }
}
