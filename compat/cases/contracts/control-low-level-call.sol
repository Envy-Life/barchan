// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

contract Peer {
    uint256 touched;

    function fail() external {
        touched = 1;
        revert("no");
    }
}

contract C {
    uint256 done;

    function probe(address target) external returns (bool ok, bytes memory data) {
        (ok, data) = target.call(abi.encodeWithSignature("fail()"));
        done = 1;
    }
}
