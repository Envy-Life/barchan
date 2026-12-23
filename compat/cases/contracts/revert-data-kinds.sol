// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract Fails {
    uint256 public stored;

    event Wrote(uint256 kind);

    error Custom(uint256 code, string why);

    function fail(uint256 kind) external {
        stored = kind + 1;
        emit Wrote(kind);
        if (kind == 1) revert Custom(7, "no");
        if (kind == 2) stored -= 4;
        if (kind == 3) revert("no");
        if (kind == 4) revert();
        if (kind == 5) revert Custom(0, "");
    }
}

contract Catcher {
    uint256 public tries;

    event Caught(bytes why);

    function attempt(Fails target, uint256 kind) external returns (bool) {
        tries++;
        try target.fail(kind) {
            return true;
        } catch (bytes memory why) {
            emit Caught(why);
            return false;
        }
    }
}
