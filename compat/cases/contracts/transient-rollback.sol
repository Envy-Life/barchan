// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract C {
    uint256 transient lock;
    uint256 public kept;

    function peek() external view returns (uint256) {
        return lock;
    }

    function put(uint256 v) external {
        lock = v;
        kept = v;
    }

    function putAndFail(uint256 v) external {
        lock = v;
        kept = v;
        require(lock != v);
    }

    // What a nested call sees, what is left after one that reverts, and what is left after one that succeeds.
    function run() external returns (uint256 seen, uint256 rolled, uint256 stored, uint256 put_) {
        kept = 7;
        lock = 42;
        seen = this.peek();
        try this.putAndFail(99) {} catch {}
        rolled = lock;
        stored = kept;
        this.put(43);
        put_ = lock;
    }
}
