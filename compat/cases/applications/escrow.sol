// SPDX-License-Identifier: Apache-2.0
// Reference escrow: anyone funds it with ether, the arbiter releases a deposit to the payee or refunds it to the
// account that made it. It has no receive or fallback function, so ether without a call is rejected.
pragma solidity 0.8.30;

contract Escrow {
    event Funded(address indexed depositor, uint256 value);
    event Released(address indexed depositor, address indexed payee, uint256 value);
    event Refunded(address indexed depositor, uint256 value);

    address public immutable arbiter;
    address public immutable payee;
    mapping(address => uint256) public deposits;

    constructor(address arbiter_, address payee_) {
        arbiter = arbiter_;
        payee = payee_;
    }

    function fund() external payable {
        require(msg.value != 0);
        deposits[msg.sender] += msg.value;
        emit Funded(msg.sender, msg.value);
    }

    function release(address depositor) external {
        uint256 value = _take(depositor);
        _pay(payee, value);
        emit Released(depositor, payee, value);
    }

    function refund(address depositor) external {
        uint256 value = _take(depositor);
        _pay(depositor, value);
        emit Refunded(depositor, value);
    }

    function _take(address depositor) private returns (uint256 value) {
        require(msg.sender == arbiter);
        value = deposits[depositor];
        require(value != 0);
        deposits[depositor] = 0;
    }

    function _pay(address to, uint256 value) private {
        (bool ok,) = to.call{value: value}("");
        require(ok);
    }
}

/// A contract account that funds an escrow with the ether it is given and accepts ether while `open`.
contract EscrowParty {
    bool public open = true;

    function fund(address escrow) external payable {
        Escrow(escrow).fund{value: msg.value}();
    }

    /// Asks for a payment on behalf of the account that calls this, which the escrow then sees only as the origin.
    function askRefund(address escrow, address depositor) external {
        Escrow(escrow).refund(depositor);
    }

    function askRelease(address escrow, address depositor) external {
        Escrow(escrow).release(depositor);
    }

    function setOpen(bool open_) external {
        open = open_;
    }

    receive() external payable {
        require(open);
    }
}

/// A contract account that logs, whenever an escrow pays it, what the escrow still owes `depositor`.
contract EscrowObserver {
    event Owed(uint256 deposit);

    address immutable depositor;

    /// The zero address stands for this contract.
    constructor(address depositor_) {
        depositor = depositor_ == address(0) ? address(this) : depositor_;
    }

    function fund(address escrow) external payable {
        Escrow(escrow).fund{value: msg.value}();
    }

    receive() external payable {
        emit Owed(Escrow(msg.sender).deposits(depositor));
    }
}
