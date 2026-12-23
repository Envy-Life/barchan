// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

interface Failing {
    function fail() external;
}

interface Next {
    function next(uint256 x) external returns (uint256);
}

/// Hides how a call to another contract failed.
contract Caller {
    function relay(Failing f) external {
        f.fail();
    }

    function caught(Failing f) external returns (bool) {
        try f.fail() {
            return false;
        } catch {
            return true;
        }
    }
}

contract Asker {
    function ask(Next n) external returns (uint256) {
        return n.next(4);
    }
}

/// Does what `Asker` does if the other contract is right.
contract StrictAsker {
    function ask(Next n) external returns (uint256) {
        uint256 answer = n.next(4);
        require(answer == 5);
        return answer;
    }
}
