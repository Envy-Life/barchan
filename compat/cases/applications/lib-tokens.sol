// SPDX-License-Identifier: Apache-2.0
// References for rattle/examples/cash_token and rattle/examples/points_token.
// Every rule is a `require` without a message that runs before any arithmetic, so reverts carry no data.
pragma solidity 0.8.30;

abstract contract Token {
    event Transfer(address indexed from, address indexed to, uint256 value);
    event Approval(address indexed owner, address indexed spender, uint256 value);

    uint256 public totalSupply;
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;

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
        _spend(from, msg.sender, value);
        _move(from, to, value);
        return true;
    }

    function _spend(address from, address spender, uint256 value) internal virtual {
        require(value <= allowance[from][spender]);
        allowance[from][spender] -= value;
    }

    function _move(address from, address to, uint256 value) internal virtual {
        require(from != address(0) && to != address(0) && value <= balanceOf[from]);
        balanceOf[from] -= value;
        balanceOf[to] += value;
        emit Transfer(from, to, value);
    }

    function _mint(address to, uint256 value) internal {
        require(to != address(0));
        require(value <= type(uint256).max - totalSupply);
        totalSupply += value;
        balanceOf[to] += value;
        emit Transfer(address(0), to, value);
    }
}

/// The owner appoints minters. A minter mints to anyone and burns its own balance.
contract CashToken is Token {
    event MinterSet(address indexed account, bool allowed);

    address public owner;
    mapping(address => bool) public isMinter;
    string public name = "Cash Token";
    string public symbol = "CASH";
    uint8 public immutable decimals = 6;

    modifier onlyMinter() {
        require(isMinter[msg.sender]);
        _;
    }

    constructor(address owner_, address holder, uint256 initial) {
        require(owner_ != address(0));
        owner = owner_;
        _mint(holder, initial);
    }

    function grantMinter(address account) external {
        _setMinter(account, true);
    }

    function revokeMinter(address account) external {
        _setMinter(account, false);
    }

    function mint(address to, uint256 value) external onlyMinter {
        _mint(to, value);
    }

    function burn(uint256 value) external onlyMinter {
        require(msg.sender != address(0) && value <= balanceOf[msg.sender]);
        balanceOf[msg.sender] -= value;
        totalSupply -= value;
        emit Transfer(msg.sender, address(0), value);
    }

    function _setMinter(address account, bool allowed) private {
        require(msg.sender == owner);
        isMinter[account] = allowed;
        emit MinterSet(account, allowed);
    }
}

/// A fixed supply. The largest allowance is unlimited, and the token refuses to receive itself.
contract PointsToken is Token {
    string public name = "Loyalty Points";
    string public symbol = "PTS";
    uint8 public immutable decimals = 18;

    constructor(address holder, uint256 total) {
        _mint(holder, total);
    }

    function _spend(address from, address spender, uint256 value) internal override {
        if (allowance[from][spender] != type(uint256).max) {
            super._spend(from, spender, value);
        }
    }

    function _move(address from, address to, uint256 value) internal override {
        require(to != address(this));
        super._move(from, to, value);
    }
}
