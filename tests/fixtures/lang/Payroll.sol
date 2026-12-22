// SPDX-License-Identifier: Apache-2.0
// RFC 0030: the hand-written Solidity peer of rattle/examples/batch.
pragma solidity 0.8.30;

import {Ledger, Owned} from "./Shared.sol";

contract Payroll is Ledger {
    constructor(address first, uint256 initial) Owned(first) Ledger(first, initial) {}
}
