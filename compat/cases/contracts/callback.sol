// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

interface IReceiver {
    function received(address from, uint256 amount, bytes calldata data) external returns (bytes4);
}

/// Moves credit first and tells the receiver afterwards, while its own state already shows the move.
contract Bank {
    mapping(address => uint256) credit;

    event Sent(address indexed from, address indexed to, uint256 amount);
    event Refused(address indexed to, bytes32 why);

    constructor() {
        credit[msg.sender] = 100;
    }

    function creditOf(address who) external view returns (uint256) {
        return credit[who];
    }

    /// Fails if the receiver fails or gives another answer.
    function send(address to, uint256 amount, bytes calldata data) external {
        _move(to, amount);
        require(IReceiver(to).received(msg.sender, amount, data) == IReceiver.received.selector, "refused");
    }

    /// Goes on if the receiver fails.
    function notify(address to, uint256 amount, bytes calldata data) external {
        _move(to, amount);
        try IReceiver(to).received(msg.sender, amount, data) returns (bytes4) {}
        catch (bytes memory why) {
            emit Refused(to, keccak256(why));
        }
    }

    function _move(address to, uint256 amount) private {
        credit[msg.sender] -= amount;
        credit[to] += amount;
        emit Sent(msg.sender, to, amount);
    }
}

/// Reads the bank's state while the bank is still in its call. Then it accepts (0), gives another answer (1) or reverts.
contract Receiver {
    uint256 mode;
    uint256 calls;

    event Seen(uint256 sender, uint256 mine, bytes32 data, uint256 amount);

    constructor(uint256 mode_) {
        mode = mode_;
    }

    function received(address from, uint256 amount, bytes calldata data) external returns (bytes4) {
        calls += 1;
        emit Seen(
            Bank(msg.sender).creditOf(from), Bank(msg.sender).creditOf(address(this)), keccak256(data), amount
        );
        if (mode > 1) revert("not today");
        return mode == 0 ? IReceiver.received.selector : bytes4(0xffffffff);
    }
}
