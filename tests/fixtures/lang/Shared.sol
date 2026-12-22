// SPDX-License-Identifier: Apache-2.0
// RFC 0030: hand-written Solidity peers of rattle/examples/batch_lib. Not compiler output. A failed `require` has no
// message, so it reverts with empty data as Barchan's does. Checked arithmetic is left to panic.
pragma solidity 0.8.30;

struct Payment {
    address to;
    uint256 amount;
}

struct Tally {
    uint256 paid;
    uint256 total;
}

enum Mode {
    Strict,
    StopAtZero
}

interface IOwned {
    function owner() external view returns (address);
    function setOwner(address next) external;
}

abstract contract Owned is IOwned {
    address private admin;

    event OwnerChanged(address indexed previous, address indexed next);

    modifier onlyAuthorized() {
        require(authorized(msg.sender));
        _;
    }

    modifier onlyOwner() {
        require(msg.sender == admin);
        _;
    }

    constructor(address first) {
        require(first != address(0));
        admin = first;
        emit OwnerChanged(address(0), first);
    }

    function owner() external view returns (address) {
        return admin;
    }

    function authorized(address who) internal view virtual returns (bool) {
        return who == admin;
    }

    function setOwner(address next) public virtual onlyOwner {
        require(next != address(0));
        emit OwnerChanged(admin, next);
        admin = next;
    }
}

interface ILedger {
    function totalSupply() external view returns (uint256);
    function balanceOf(address who) external view returns (uint256);
}

abstract contract Ledger is Owned, ILedger {
    uint256 public totalSupply;
    mapping(address => uint256) public balanceOf;

    event Transfer(address indexed from, address indexed to, uint256 value);
    event BatchPaid(address indexed from, Mode mode, uint256 paid, uint256 total);

    constructor(address holder, uint256 initial) {
        require(holder != address(0));
        totalSupply = initial;
        balanceOf[holder] = initial;
        emit Transfer(address(0), holder, initial);
    }

    function pay(
        Mode mode,
        uint256 count,
        address to0,
        uint256 amount0,
        address to1,
        uint256 amount1,
        address to2,
        uint256 amount2,
        address to3,
        uint256 amount3
    ) external onlyAuthorized returns (uint256, uint256) {
        Payment[4] memory batch;
        batch[0] = Payment(to0, amount0);
        batch[1] = Payment(to1, amount1);
        batch[2] = Payment(to2, amount2);
        batch[3] = Payment(to3, amount3);
        return _run(mode, batch, count);
    }

    function _run(Mode mode, Payment[4] memory batch, uint256 count) private returns (uint256, uint256) {
        require(count <= batch.length);
        Tally memory tally;
        for (uint256 i = 0; i < count; i++) {
            Payment memory payment = batch[i];
            if (payment.amount == 0) {
                require(mode == Mode.StopAtZero);
                break;
            }
            _settle(msg.sender, payment);
            tally.paid += 1;
            tally.total += payment.amount;
        }
        emit BatchPaid(msg.sender, mode, tally.paid, tally.total);
        return (tally.paid, tally.total);
    }

    function _beforePayment(address from, Payment memory payment) internal view virtual {
        require(from != address(0));
        require(payment.to != address(0));
    }

    function _settle(address from, Payment memory payment) private {
        _beforePayment(from, payment);
        require(payment.amount <= balanceOf[from]);
        balanceOf[from] -= payment.amount;
        balanceOf[payment.to] += payment.amount;
        emit Transfer(from, payment.to, payment.amount);
    }
}
