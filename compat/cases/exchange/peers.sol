// SPDX-License-Identifier: Apache-2.0
// Two tokens that show what a pool does around its token calls. No case replaces them.
pragma solidity 0.8.30;

interface IPool {
    function reserves() external view returns (uint256, uint256);
    function totalShares() external view returns (uint256);
    function sharesOf(address) external view returns (uint256);
}

/// A token that logs its caller's state in the middle of each transfer. The shares are those of the account that
/// pays the pool or is paid by it.
contract Watcher {
    event Transfer(address indexed from, address indexed to, uint256 value);
    event Approval(address indexed owner, address indexed spender, uint256 value);
    event Seen(uint256 reserveX, uint256 reserveY, uint256 totalShares, uint256 shares);

    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;

    constructor(address holder, uint256 supply) {
        balanceOf[holder] = supply;
        emit Transfer(address(0), holder, supply);
    }

    function approve(address spender, uint256 value) external returns (bool) {
        allowance[msg.sender][spender] = value;
        emit Approval(msg.sender, spender, value);
        return true;
    }

    function transfer(address to, uint256 value) external returns (bool) {
        _move(msg.sender, to, value);
        _look(to);
        return true;
    }

    function transferFrom(address from, address to, uint256 value) external returns (bool) {
        allowance[from][msg.sender] -= value;
        _move(from, to, value);
        _look(from);
        return true;
    }

    function _move(address from, address to, uint256 value) private {
        balanceOf[from] -= value;
        balanceOf[to] += value;
        emit Transfer(from, to, value);
    }

    function _look(address provider) private {
        IPool pool = IPool(msg.sender);
        (uint256 x, uint256 y) = pool.reserves();
        emit Seen(x, y, pool.totalShares(), pool.sharesOf(provider));
    }
}

/// A token without balances whose call number `nth` reverts with the word 1, the data of a success.
contract TrueReverter {
    uint256 public immutable nth;
    uint256 public calls;

    constructor(uint256 nth_) {
        nth = nth_;
    }

    function transfer(address, uint256) external returns (bool) {
        return _answer();
    }

    function transferFrom(address, address, uint256) external returns (bool) {
        return _answer();
    }

    function _answer() private returns (bool) {
        calls += 1;
        if (calls == nth) {
            assembly {
                mstore(0, 1)
                revert(0, 32)
            }
        }
        return true;
    }
}
