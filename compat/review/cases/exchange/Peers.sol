// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

interface IToken {
    function transfer(address to, uint256 value) external returns (bool);
    function transferFrom(address from, address to, uint256 value) external returns (bool);
    function approve(address spender, uint256 value) external returns (bool);
}

interface IPool {
    function swapXForY(uint256 amountIn, uint256 minOut) external returns (uint256);
    function swapYForX(uint256 amountIn, uint256 minOut) external returns (uint256);
}

/// Pulls from its caller, swaps through the pool and pays the caller.
contract Router {
    event Tried(bool ok, uint256 out, uint256 dataLength);

    error Short(uint256 got, uint256 wanted);

    IPool immutable pool;
    IToken immutable x;
    IToken immutable y;

    constructor(IPool pool_, IToken x_, IToken y_) {
        (pool, x, y) = (pool_, x_, y_);
    }

    function _swap(uint256 amountIn, uint256 minOut) private returns (uint256 out) {
        require(x.transferFrom(msg.sender, address(this), amountIn), "pull");
        require(x.approve(address(pool), amountIn), "approve");
        out = pool.swapXForY(amountIn, minOut);
        require(y.transfer(msg.sender, out), "pay");
    }

    /// The pool enforces no minimum, so the check here fails only after both inner transfers.
    function swapThenCheck(uint256 amountIn, uint256 wanted) external returns (uint256 out) {
        out = _swap(amountIn, 0);
        if (out < wanted) revert Short(out, wanted);
    }

    /// Two swaps: the second one's minimum can undo the first.
    function swapTwice(uint256 first, uint256 second, uint256 minSecond) external returns (uint256, uint256) {
        return (_swap(first, 0), _swap(second, minSecond));
    }

    /// Goes on after the pool fails, with the pulled input still here.
    function trySwap(uint256 amountIn, uint256 minOut) external {
        require(x.transferFrom(msg.sender, address(this), amountIn), "pull");
        require(x.approve(address(pool), amountIn), "approve");
        try pool.swapXForY(amountIn, minOut) returns (uint256 out) {
            emit Tried(true, out, 0);
        } catch (bytes memory data) {
            emit Tried(false, 0, data.length);
        }
    }
}

/// An ERC-20 whose owner chooses how `transfer` behaves: 0 honest, 1 reverts with a reason, 2 returns nothing,
/// 3 returns true and one more word, 4 swaps back into the pool before it pays, 5 burns all its gas,
/// 6 returns false and moves nothing.
contract Moody {
    event Transfer(address indexed from, address indexed to, uint256 value);
    event Approval(address indexed owner, address indexed spender, uint256 value);

    uint256 public totalSupply;
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;
    uint256 public mood;
    uint256 public reentered;

    constructor(address holder, uint256 supply) {
        totalSupply = supply;
        balanceOf[holder] = supply;
        emit Transfer(address(0), holder, supply);
    }

    function setMood(uint256 next) external {
        mood = next;
    }

    /// Lets the reentrant swap spend this contract's own balance.
    function fund(address pool, uint256 value) external {
        _move(msg.sender, address(this), value);
        allowance[address(this)][pool] = value;
        emit Approval(address(this), pool, value);
    }

    function approve(address spender, uint256 value) external returns (bool) {
        allowance[msg.sender][spender] = value;
        emit Approval(msg.sender, spender, value);
        return true;
    }

    function transferFrom(address from, address to, uint256 value) external returns (bool) {
        require(allowance[from][msg.sender] >= value);
        allowance[from][msg.sender] -= value;
        _move(from, to, value);
        return true;
    }

    function transfer(address to, uint256 value) external returns (bool) {
        uint256 m = mood;
        require(m != 1, "frozen");
        if (m == 6) return false;
        if (m == 4) {
            mood = 0;
            reentered = IPool(msg.sender).swapYForX(77, 0);
        }
        _move(msg.sender, to, value);
        if (m == 2) {
            assembly {
                return(0, 0)
            }
        }
        if (m == 3) {
            assembly {
                mstore(0, 1)
                mstore(32, 1)
                return(0, 64)
            }
        }
        if (m == 5) {
            assembly {
                invalid()
            }
        }
        return true;
    }

    function _move(address from, address to, uint256 value) private {
        require(balanceOf[from] >= value);
        balanceOf[from] -= value;
        balanceOf[to] += value;
        emit Transfer(from, to, value);
    }
}
