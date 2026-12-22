// SPDX-License-Identifier: Apache-2.0
// RFC 0030: the hand-written Solidity peer of rattle/examples/batch_alt.
pragma solidity 0.8.30;

import {Ledger, Owned, Payment} from "./Shared.sol";

abstract contract Operated is Owned {
    address public operator;

    event OperatorChanged(address indexed previous, address indexed next);

    constructor(address first) {
        _appoint(first);
    }

    function setOperator(address next) external onlyOwner {
        _appoint(next);
    }

    function _appoint(address next) internal {
        emit OperatorChanged(operator, next);
        operator = next;
    }

    function authorized(address who) internal view virtual override returns (bool) {
        return super.authorized(who) || (who != address(0) && who == operator);
    }
}

abstract contract Capped is Ledger {
    uint256 public cap;

    constructor(uint256 most) {
        cap = most;
    }

    function _beforePayment(address from, Payment memory payment) internal view virtual override {
        super._beforePayment(from, payment);
        require(payment.amount <= cap);
    }
}

contract Treasury is Operated, Capped {
    uint256 private constant UNIT = 100;

    constructor(address first, address agent, uint256 units, uint256 most)
        Owned(first)
        Operated(agent)
        Ledger(agent, units * UNIT)
        Capped(most)
    {}

    function authorized(address who) internal view override(Operated, Owned) returns (bool) {
        return super.authorized(who);
    }

    function setOwner(address next) public override {
        super.setOwner(next);
        _appoint(address(0));
    }
}
