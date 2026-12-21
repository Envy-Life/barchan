// SPDX-License-Identifier: Apache-2.0
// An RFC 0018 test double: RFC 0007's reference token that misbehaves on chosen `transfer` and `transferFrom`
// calls, so the pool's settlement checks can be exercised. `src/oracle/double.rs` models the same table.
// `constructor(holder, supply, mode, nth)`: counted call k (from 1; a reverted call is rolled back with its
// count) misbehaves when nth == 0 or k == nth. Modes: 0 honest; 1 returns false and moves nothing; 2 moves,
// then returns no data; 3 moves, then returns 31 zero bytes; 4 moves, then returns true and a zero word;
// 5 moves, then returns the word 2; 6 reverts. `approve` is always honest and uncounted. Build with the
// pinned solc 0.8.30.
pragma solidity 0.8.30;

contract TokenDouble {
    event Transfer(address indexed from, address indexed to, uint256 value);
    event Approval(address indexed owner, address indexed spender, uint256 value);

    uint256 public totalSupply;
    mapping(address => uint256) public balanceOf;
    mapping(address => mapping(address => uint256)) public allowance;
    uint256 public mode;
    uint256 public nth;
    uint256 public calls;

    constructor(address holder, uint256 supply, uint256 mode_, uint256 nth_) {
        require(holder != address(0) && mode_ <= 6);
        totalSupply = supply;
        balanceOf[holder] = supply;
        mode = mode_;
        nth = nth_;
        emit Transfer(address(0), holder, supply);
    }

    function approve(address spender, uint256 value) external returns (bool) {
        require(msg.sender != address(0) && spender != address(0));
        allowance[msg.sender][spender] = value;
        emit Approval(msg.sender, spender, value);
        return true;
    }

    function transfer(address to, uint256 value) external returns (bool) {
        uint256 m = _count();
        if (m != 1) {
            _move(msg.sender, to, value);
        }
        _reply(m);
    }

    function transferFrom(address from, address to, uint256 value) external returns (bool) {
        uint256 m = _count();
        if (m != 1) {
            uint256 allowed = allowance[from][msg.sender];
            require(value <= allowed);
            _move(from, to, value);
            unchecked {
                allowance[from][msg.sender] = allowed - value;
            }
        }
        _reply(m);
    }

    /// Counts the call and returns the mode it runs in: the double's own if it misbehaves, else 0.
    function _count() private returns (uint256 m) {
        uint256 k = calls + 1;
        m = (nth == 0 || k == nth) ? mode : 0;
        require(m != 6);
        calls = k;
    }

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

    /// Ends the call with the return data of mode m.
    function _reply(uint256 m) private pure {
        assembly {
            switch m
            case 0 { mstore(0, 1) return(0, 32) }
            case 1 { mstore(0, 0) return(0, 32) }
            case 2 { return(0, 0) }
            case 3 { mstore(0, 0) return(0, 31) }
            case 4 { mstore(0, 1) mstore(32, 0) return(0, 64) }
            default { mstore(0, 2) return(0, 32) }
        }
    }
}
