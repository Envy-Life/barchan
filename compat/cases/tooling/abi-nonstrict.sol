// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract Decoder {
    function echo(bytes calldata a, bytes calldata b) external pure returns (bytes memory, bytes memory) {
        return (a, b);
    }
}
