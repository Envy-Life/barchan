// SPDX-License-Identifier: Apache-2.0
// The RFC 0007 reference token: a hand-written fixed-supply ERC-20 with exactly the RFC's policy.
// It is a differential fixture for the independent model and the compiled token, not compiler output.
// Every failure reverts with empty data: each check uses `require` without a message and runs before any
// arithmetic, so no checked-arithmetic panic data can reach a caller. Build with the pinned solc 0.8.30.
pragma solidity 0.8.30;

contract ReferenceToken {
    event Transfer(address indexed from, address indexed to, uint256 value);
    event Approval(address indexed owner, address indexed spender, uint256 value);

    uint256 public totalSupply;
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;

    constructor(address holder, uint256 supply) {
        require(holder != address(0));
        totalSupply = supply;
        balanceOf[holder] = supply;
        emit Transfer(address(0), holder, supply);
    }

    function transfer(address to, uint256 value) external returns (bool) {
        _move(msg.sender, to, value);
        return true;
    }

    function approve(address spender, uint256 value) external returns (bool) {
        require(msg.sender != address(0) && spender != address(0));
        allowance[msg.sender][spender] = value;
        emit Approval(msg.sender, spender, value);
        return true;
    }

    /// Spends allowance on every delegated transfer, including the owner's own and a self-transfer. The
    /// maximum allowance is finite like any other.
    function transferFrom(address from, address to, uint256 value) external returns (bool) {
        uint256 allowed = allowance[from][msg.sender];
        require(value <= allowed);
        _move(from, to, value);
        unchecked {
            allowance[from][msg.sender] = allowed - value;
        }
        return true;
    }

    /// A self-transfer still needs the balance and writes nothing. The credit is checked even though a
    /// fixed supply already bounds it.
    function _move(address from, address to, uint256 value) private {
        require(from != address(0) && to != address(0));
        uint256 available = balanceOf[from];
        require(value <= available);
        if (from != to) {
            uint256 credited = balanceOf[to];
            require(value <= type(uint256).max - credited);
            unchecked {
                balanceOf[from] = available - value;
                balanceOf[to] = credited + value;
            }
        }
        emit Transfer(from, to, value);
    }
}
