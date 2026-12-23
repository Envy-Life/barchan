// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

// A fee-taking token vault in the usual Solidity shape: an access policy, a second role that widens it, a ledger with
// hooks, and two bases that adjust the fee. Every variable fills a slot, so nothing is packed.

interface IOwned {
    function owner() external view returns (address);
    function transferOwnership(address next) external;
}

abstract contract Owned is IOwned {
    address private admin;

    event OwnerSet(address indexed next);

    modifier onlyAllowed() {
        require(allowed(msg.sender));
        _;
    }

    constructor(address first) {
        require(first != address(0));
        admin = first;
        emit OwnerSet(first);
    }

    function owner() public view returns (address) {
        return admin;
    }

    function allowed(address who) internal view virtual returns (bool) {
        return who == admin;
    }

    function transferOwnership(address next) public virtual {
        require(msg.sender == admin);
        require(next != address(0));
        admin = next;
        emit OwnerSet(next);
    }
}

abstract contract Guarded is Owned {
    address public guardian;
    uint256 public paused;

    event GuardianSet(address indexed next);

    constructor(address first) {
        appoint(first);
    }

    function appoint(address next) internal {
        guardian = next;
        emit GuardianSet(next);
    }

    function allowed(address who) internal view virtual override returns (bool) {
        return super.allowed(who) || who == guardian;
    }

    function setPaused(uint256 level) external onlyAllowed {
        paused = level;
    }
}

abstract contract Ledger is Owned {
    uint256 public total;
    mapping(address => uint256) public balanceOf;

    event Transfer(address indexed from, address indexed to, uint256 value);

    constructor(address holder, uint256 supply) {
        total = supply;
        balanceOf[holder] = supply;
        emit Transfer(address(0), holder, supply);
    }

    function beforeMove(address to) internal view virtual {
        require(to != address(0));
    }

    function fee(address, uint256) internal view virtual returns (uint256) {
        return 2;
    }

    function transfer(address to, uint256 amount) external returns (uint256) {
        beforeMove(to);
        uint256 cut = fee(msg.sender, amount);
        balanceOf[msg.sender] -= amount;
        balanceOf[to] += amount - cut;
        if (cut != 0) {
            balanceOf[owner()] += cut;
            emit Transfer(msg.sender, owner(), cut);
        }
        emit Transfer(msg.sender, to, amount - cut);
        return cut;
    }
}

abstract contract Taxed is Ledger {
    uint256 private rate;

    event RateSet(uint256 bps);

    constructor(uint256 bps) {
        rate = bps;
        emit RateSet(bps);
    }

    function fee(address from, uint256 amount) internal view virtual override returns (uint256) {
        return super.fee(from, amount) + amount * rate / 10000;
    }
}

abstract contract Loyalty is Ledger {
    mapping(address => bool) private loyal;

    function setLoyal(address who, bool on) external onlyAllowed {
        loyal[who] = on;
    }

    function fee(address from, uint256 amount) internal view virtual override returns (uint256) {
        uint256 full = super.fee(from, amount);
        return loyal[from] ? full / 2 : full;
    }
}

contract Vault is Guarded, Taxed, Loyalty {
    constructor(address first, address guard, uint256 supply, uint256 bps)
        Taxed(bps)
        Ledger(first, supply)
        Guarded(guard)
        Owned(first)
    {
        require(bps <= 10000);
    }

    function allowed(address who) internal view override(Guarded, Owned) returns (bool) {
        return super.allowed(who);
    }

    function beforeMove(address to) internal view override {
        super.beforeMove(to);
        require(paused == 0);
    }

    function fee(address from, uint256 amount) internal view override(Taxed, Loyalty) returns (uint256) {
        return from == owner() ? 0 : super.fee(from, amount);
    }

    function transferOwnership(address next) public override {
        super.transferOwnership(next);
        appoint(address(0));
    }
}
