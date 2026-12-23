// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

/// Takes Ether, keeps count of it, and passes one wei on.
contract Till {
    uint256 taken;

    event Taken(address indexed from, uint256 value);

    error Full(uint256 value);

    function take(address payable to, bool full) external payable returns (uint256) {
        taken += msg.value;
        emit Taken(msg.sender, msg.value);
        (bool ok, ) = to.call{value: 1}("");
        require(ok);
        if (full) revert Full(msg.value);
        return taken;
    }
}

contract Buyer {
    uint256 tries;

    event Bought(uint256 total);
    event Refused(bytes32 why);

    constructor() payable {}

    /// Tries to pay 3 wei, and goes on if that fails.
    function attempt(Till till, address payable to, bool full) external {
        tries += 1;
        try till.take{value: 3}(to, full) returns (uint256 total) {
            emit Bought(total);
        } catch (bytes memory why) {
            emit Refused(keccak256(why));
        }
        tries += 10;
    }

    /// Pays 3 wei and then gives up.
    function undo(Till till, address payable to) external {
        tries += 1;
        emit Bought(till.take{value: 3}(to, false));
        revert("changed my mind");
    }
}
