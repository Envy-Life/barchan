// SPDX-License-Identifier: Apache-2.0
// One reusable ERC-20 without strings, and two tokens that configure it.
pragma solidity 0.8.30;

abstract contract ConfiguredToken {
    event Transfer(address indexed from, address indexed to, uint256 value);
    event Approval(address indexed owner, address indexed spender, uint256 value);

    uint8 public decimals;
    uint256 public totalSupply;
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;

    constructor(uint8 decimals_, address holder, uint256 whole) {
        decimals = decimals_;
        uint256 supply = whole * 10 ** decimals_;
        totalSupply = supply;
        balanceOf[holder] = supply;
        emit Transfer(address(0), holder, supply);
    }

    function transfer(address to, uint256 value) external returns (bool) {
        _move(msg.sender, to, value);
        return true;
    }

    function approve(address spender, uint256 value) external returns (bool) {
        allowance[msg.sender][spender] = value;
        emit Approval(msg.sender, spender, value);
        return true;
    }

    function transferFrom(address from, address to, uint256 value) external returns (bool) {
        require(value <= allowance[from][msg.sender]);
        allowance[from][msg.sender] -= value;
        _move(from, to, value);
        return true;
    }

    function _beforeMove(address to, uint256 value) internal view virtual {
        require(to != address(0));
    }

    function _move(address from, address to, uint256 value) private {
        _beforeMove(to, value);
        require(value <= balanceOf[from]);
        balanceOf[from] -= value;
        balanceOf[to] += value;
        emit Transfer(from, to, value);
    }
}

contract SixToken is ConfiguredToken {
    constructor(address holder, uint256 whole) ConfiguredToken(6, holder, whole) {}
}

/// Moves whole tokens only.
contract EighteenToken is ConfiguredToken {
    constructor(address holder, uint256 whole) ConfiguredToken(18, holder, whole) {}

    function _beforeMove(address to, uint256 value) internal view override {
        super._beforeMove(to, value);
        require(value % 1e18 == 0);
    }
}
