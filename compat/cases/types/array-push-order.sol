// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract C {
    uint256[] seen;
    uint256[][] rows;

    function note(uint256 x) internal returns (uint256) {
        seen.push(x);
        return x;
    }

    function run() external returns (uint256[] memory, uint256) {
        rows.push();
        rows.push();
        rows[note(1)].push(note(2));
        return (seen, rows[1][0]);
    }
}
