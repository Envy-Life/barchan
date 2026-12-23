// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract Strict {
    error TooMuch(uint256 asked, address by);

    function fail(uint256 asked) external view {
        revert TooMuch(asked, msg.sender);
    }
}
