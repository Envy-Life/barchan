// SPDX-License-Identifier: Apache-2.0
// Assets that misbehave, for the vault and router cases. They run unchanged on both sides.
pragma solidity 0.8.30;

abstract contract Asset {
    event Transfer(address indexed from, address indexed to, uint256 value);
    event Approval(address indexed owner, address indexed spender, uint256 value);

    mapping(address => uint256) internal balances;
    mapping(address => mapping(address => uint256)) public allowance;

    constructor(address holder, uint256 supply) {
        balances[holder] = supply;
        emit Transfer(address(0), holder, supply);
    }

    function _approve(address spender, uint256 value) internal {
        allowance[msg.sender][spender] = value;
        emit Approval(msg.sender, spender, value);
    }

    function _spend(address from, uint256 value) internal {
        require(allowance[from][msg.sender] >= value);
        allowance[from][msg.sender] -= value;
    }

    function _move(address from, address to, uint256 value) internal {
        require(balances[from] >= value);
        balances[from] -= value;
        balances[to] += value;
        emit Transfer(from, to, value);
    }
}

/// Does what a call asks for and only then fails it, so a caller that goes on is seen to keep the change.
contract FaultyAsset is Asset {
    error Refused(bytes4 selector);

    bytes4 private failing;
    uint8 private how;
    address private by;

    constructor(address holder, uint256 supply) Asset(holder, supply) {}

    /// Calls of `selector` by `by_`, or by anyone if that is zero, answer: 1 `false`, 2 nothing, 3 the word 2, 4 a reason, 5 a custom error.
    function fail(bytes4 selector, uint8 how_, address by_) external {
        failing = selector;
        how = how_;
        by = by_;
    }

    /// Takes tokens out of circulation, whoever holds them.
    function seize(address from, uint256 value) external {
        _move(from, address(0), value);
    }

    function balanceOf(address account) external view returns (uint256) {
        _answer();
        return balances[account];
    }

    function approve(address spender, uint256 value) external returns (bool) {
        _approve(spender, value);
        return _answer();
    }

    function transfer(address to, uint256 value) external returns (bool) {
        _move(msg.sender, to, value);
        return _answer();
    }

    function transferFrom(address from, address to, uint256 value) external returns (bool) {
        _spend(from, value);
        _move(from, to, value);
        return _answer();
    }

    function _answer() private view returns (bool) {
        if (msg.sig != failing || (by != address(0) && by != msg.sender)) return true;
        if (how == 2) assembly { return(0, 0) }
        if (how == 3) assembly { mstore(0, 2) return(0, 32) }
        if (how == 4) revert("asset refuses");
        if (how == 5) revert Refused(msg.sig);
        return how != 1;
    }
}

/// Makes one prepared call during its next transfer, and logs what came back.
contract CallingAsset is Asset {
    event Called(bool ok, bytes output);

    address private target;
    bytes private data;
    bool private before;

    constructor(address holder, uint256 supply) Asset(holder, supply) {}

    /// `before_` says whether the call comes before or after the balances change.
    function arm(address target_, bytes calldata data_, bool before_) external {
        (target, data, before) = (target_, data_, before_);
    }

    /// Calls as the asset itself.
    function act(address to, bytes calldata data_) external {
        (bool ok,) = to.call(data_);
        require(ok);
    }

    function balanceOf(address account) external view returns (uint256) {
        return balances[account];
    }

    function approve(address spender, uint256 value) external returns (bool) {
        _approve(spender, value);
        return true;
    }

    function transfer(address to, uint256 value) external returns (bool) {
        _moveAndCall(msg.sender, to, value);
        return true;
    }

    function transferFrom(address from, address to, uint256 value) external returns (bool) {
        _spend(from, value);
        _moveAndCall(from, to, value);
        return true;
    }

    function _moveAndCall(address from, address to, uint256 value) private {
        if (before) _call();
        _move(from, to, value);
        _call();
    }

    function _call() private {
        address to = target;
        if (to == address(0)) return;
        target = address(0);
        (bool ok, bytes memory output) = to.call(data);
        emit Called(ok, output);
    }
}

/// Leaves one STOP as its code. It answers each call as an account without code does: success and no data.
contract Silent {
    constructor() {
        assembly { return(0, 1) }
    }
}
