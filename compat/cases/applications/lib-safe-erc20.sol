// SPDX-License-Identifier: Apache-2.0
// Tokens that answer in unusual ways, and a holder that copes with them as OpenZeppelin's SafeERC20 does.
pragma solidity 0.8.30;

interface IERC20 {
    function transfer(address to, uint256 value) external returns (bool);
    function transferFrom(address from, address to, uint256 value) external returns (bool);
    function approve(address spender, uint256 value) external returns (bool);
}

contract TokenHolder {
    function pay(address token, address to, uint256 value) external {
        _must(token, abi.encodeCall(IERC20.transfer, (to, value)));
    }

    /// Only takes from the caller.
    function collect(address token, address to, uint256 value) external {
        _must(token, abi.encodeCall(IERC20.transferFrom, (msg.sender, to, value)));
    }

    function allow(address token, address spender, uint256 value) external {
        bytes memory approval = abi.encodeCall(IERC20.approve, (spender, value));
        (bool done,) = _ask(token, approval);
        if (!done) {
            _must(token, abi.encodeCall(IERC20.approve, (spender, 0)));
            _must(token, approval);
        }
    }

    function _must(address token, bytes memory data) private {
        (bool done, bytes memory reason) = _ask(token, data);
        if (!done) {
            assembly ("memory-safe") {
                revert(add(reason, 32), mload(reason))
            }
        }
    }

    function _ask(address token, bytes memory data) private returns (bool, bytes memory) {
        (bool ok, bytes memory reply) = token.call(data);
        if (!ok) return (false, reply);
        if (reply.length == 0) return (token.code.length != 0, "");
        return (reply.length >= 32 && uint256(bytes32(reply)) == 1, "");
    }
}

/// Returns nothing, and `approve` refuses to replace a nonzero allowance with another one.
contract SilentToken {
    event Transfer(address indexed from, address indexed to, uint256 value);
    event Approval(address indexed owner, address indexed spender, uint256 value);

    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;

    constructor(address holder, uint256 supply) {
        balanceOf[holder] = supply;
    }

    function transfer(address to, uint256 value) external {
        _move(msg.sender, to, value);
    }

    function transferFrom(address from, address to, uint256 value) external {
        require(value <= allowance[from][msg.sender], "allowance");
        allowance[from][msg.sender] -= value;
        _move(from, to, value);
    }

    function approve(address spender, uint256 value) external {
        require(value == 0 || allowance[msg.sender][spender] == 0, "set it to 0 first");
        allowance[msg.sender][spender] = value;
        emit Approval(msg.sender, spender, value);
    }

    function _move(address from, address to, uint256 value) private {
        require(value <= balanceOf[from], "balance");
        balanceOf[from] -= value;
        balanceOf[to] += value;
        emit Transfer(from, to, value);
    }
}

/// Counts and logs each call, then gives the answer it was told to give, whatever the call was.
contract ScriptedToken {
    event Called(bytes4 indexed selector);

    uint256 public calls;
    bool private refuses;
    bytes private answer;

    function script(bool refuses_, bytes calldata answer_) external {
        refuses = refuses_;
        answer = answer_;
    }

    fallback() external {
        calls += 1;
        emit Called(msg.sig);
        bytes memory data = answer;
        if (refuses) {
            assembly ("memory-safe") {
                revert(add(data, 32), mload(data))
            }
        }
        assembly ("memory-safe") {
            return(add(data, 32), mload(data))
        }
    }
}

/// `approve` answers `false`, and changes nothing, in place of replacing a nonzero allowance.
/// It never approves the spender it was created with.
contract PoliteToken {
    event Approval(address indexed owner, address indexed spender, uint256 value);
    error Blocked(address spender);

    mapping(address => mapping(address => uint256)) public allowance;
    address private immutable blocked;

    constructor(address blocked_) {
        blocked = blocked_;
    }

    function approve(address spender, uint256 value) external returns (bool) {
        if (spender == blocked) revert Blocked(spender);
        if (value != 0 && allowance[msg.sender][spender] != 0) return false;
        allowance[msg.sender][spender] = value;
        emit Approval(msg.sender, spender, value);
        return true;
    }
}
