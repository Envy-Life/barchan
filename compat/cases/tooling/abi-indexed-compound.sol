// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract Compounds {
    struct Pair {
        int16 number;
        string text;
    }

    event Compound(uint256[] indexed list, Pair indexed pair, bytes indexed raw);

    function fire(uint256[] calldata list, Pair calldata pair, bytes calldata raw) external {
        emit Compound(list, pair, raw);
    }
}
