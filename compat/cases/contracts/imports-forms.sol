// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

import {plus as add, OFFSET as SHIFT} from "./imports-forms.sol";
import * as Lib from "./imports-forms.sol";
import "./imports-forms.sol" as Again;

uint256 constant OFFSET = 40;
uint256 constant STEP = 100;

function plus(uint256 a, uint256 b) pure returns (uint256) {
    return a + b;
}

contract C {
    function f(uint256 x) external pure returns (uint256) {
        return add(x, SHIFT) + Lib.STEP;
    }

    function same() external pure returns (bool) {
        return Again.STEP == Lib.STEP;
    }
}
