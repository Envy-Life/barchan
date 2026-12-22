// SPDX-License-Identifier: MIT
pragma solidity 0.8.30;

// Hand-written from the till's documentation as one flat contract. It shares no structure with the Barchan sources,
// and its storage slots differ.
contract Till {
    address public owner;
    address public partnerOf;
    uint8 public phaseOf; // 0 open, 1 paused, 2 lifting
    address lifter;
    uint256 public totalSupply;
    mapping(address => uint256) public balanceOf;
    mapping(address => uint16) public usedBy;
    uint16 immutable most;

    event OwnerChanged(address indexed, address indexed);
    event PartnerChanged(address indexed);
    event PhaseChanged(uint8, uint8 indexed, address);
    event Transfer(address indexed, address indexed, uint256);
    event BatchPaid(address indexed, uint8, uint256, uint256);

    function no() private pure {
        assembly { revert(0, 0) }
    }

    constructor(address a, address b, uint256 supply, uint16 m) {
        if (a == address(0)) no();
        owner = a;
        emit OwnerChanged(address(0), a);
        if (b == address(0)) no();
        partnerOf = b;
        emit PartnerChanged(b);
        totalSupply = supply;
        balanceOf[b] = supply;
        emit Transfer(address(0), b, supply);
        most = m;
    }

    function member(address who) private view returns (bool) {
        return who == owner || who == partnerOf;
    }

    function move(uint8 next) private {
        emit PhaseChanged(phaseOf, next, msg.sender);
        phaseOf = next;
    }

    function setPartner(address next) external {
        if (msg.sender != partnerOf) no();
        partnerOf = next;
        emit PartnerChanged(next);
    }

    function setOwner(address next) external {
        if (next == msg.sender || msg.sender != owner || next == address(0)) no();
        emit OwnerChanged(owner, next);
        owner = next;
    }

    function pause() external {
        if (!member(msg.sender) || phaseOf == 1) no();
        move(1);
        lifter = address(0);
    }

    function lift() external {
        if (!member(msg.sender)) no();
        if (phaseOf == 1) {
            lifter = msg.sender;
            move(2);
        } else {
            if (phaseOf != 2 || lifter == msg.sender) no();
            move(0);
        }
    }

    function charge(address to, uint16 by) external {
        if (msg.sender != owner) no();
        usedBy[to] += by;
    }

    function pay(uint8 mode, uint256 count, address, uint256, address, uint256, address, uint256, address, uint256)
        external
        returns (uint256 paid, uint256 total)
    {
        if (mode > 1 || phaseOf != 0 || !member(msg.sender) || count > 4) no();
        // Every recipient must be a canonical address, whatever the count.
        for (uint256 i; i < 4; ++i) {
            uint256 raw;
            assembly { raw := calldataload(add(68, mul(i, 64))) }
            if (raw >> 160 != 0) no();
        }
        for (; paid < count; ++paid) {
            address to;
            uint256 v;
            uint256 at = 68 + paid * 64;
            assembly {
                to := calldataload(at)
                v := calldataload(add(at, 32))
            }
            if (v == 0) {
                if (mode == 0) no();
                break;
            }
            if (to == address(0)) no();
            assert(to != address(this));
            if (to != msg.sender && usedBy[to] + v > most) no();
            if (balanceOf[msg.sender] < v) no();
            unchecked {
                balanceOf[msg.sender] -= v;
                balanceOf[to] += v;
            }
            emit Transfer(msg.sender, to, v);
            total += v;
        }
        emit BatchPaid(msg.sender, mode, paid, total);
    }
}
