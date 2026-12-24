// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.30;

import {Increment} from "../src/Increment.sol";
import {Assertions} from "./Assertions.sol";

/// Runs the assertions against a new deployment of the current source.
contract IncrementTest is Assertions {
    function deployed() internal override returns (address) {
        return address(new Increment());
    }
}
