// SPDX-License-Identifier: Apache-2.0
// Reference managed-supply ERC-20 with the rules of rattle/examples/managed_token: a fixed owner grants and
// revokes minting, a minter mints to a nonzero account and any holder burns its own balance.
// Every failure is a `require` without a message that runs before any arithmetic, so reverts carry no data.
pragma solidity 0.8.30;

contract ManagedToken {
    event Transfer(address indexed from, address indexed to, uint256 value);
    event Approval(address indexed owner, address indexed spender, uint256 value);
    event MinterSet(address indexed account, bool allowed);

    // The example's roots: supply @ 0, balances @ 1, allowances @ 2, owner @ 3, minters @ 4.
    uint256 public totalSupply;
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;
    address public owner;
    mapping(address => bool) public isMinter;

    constructor(address owner_, address holder, uint256 supply) {
        require(owner_ != address(0) && holder != address(0));
        owner = owner_;
        totalSupply = supply;
        balanceOf[holder] = supply;
        emit Transfer(address(0), holder, supply);
    }

    function grantMinter(address account) external {
        _setMinter(account, true);
    }

    function revokeMinter(address account) external {
        _setMinter(account, false);
    }

    function mint(address to, uint256 value) external {
        require(isMinter[msg.sender] && to != address(0));
        require(value <= type(uint256).max - totalSupply);
        totalSupply += value;
        balanceOf[to] += value;
        emit Transfer(address(0), to, value);
    }

    function burn(uint256 value) external {
        require(msg.sender != address(0) && value <= balanceOf[msg.sender]);
        balanceOf[msg.sender] -= value;
        totalSupply -= value;
        emit Transfer(msg.sender, address(0), value);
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

    function transferFrom(address from, address to, uint256 value) external returns (bool) {
        require(value <= allowance[from][msg.sender]);
        allowance[from][msg.sender] -= value;
        _move(from, to, value);
        return true;
    }

    function _setMinter(address account, bool allowed) private {
        require(msg.sender == owner);
        isMinter[account] = allowed;
        emit MinterSet(account, allowed);
    }

    function _move(address from, address to, uint256 value) private {
        require(from != address(0) && to != address(0) && value <= balanceOf[from]);
        balanceOf[from] -= value;
        balanceOf[to] += value;
        emit Transfer(from, to, value);
    }
}
