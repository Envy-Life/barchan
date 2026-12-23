// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract Misdocumented {
    /// @param missing no such parameter
    function run(uint256 given) external {}
}
