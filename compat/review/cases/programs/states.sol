// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

contract C {
    enum State { Draft, Open, Sold, Void }
    State internal state;
    uint8 internal bids;
    uint64 internal best;
    event Moved(State indexed from, State to);
    function move_to(State next) internal { emit Moved(state, next); state = next; }
    function open() external { require(state == State.Draft); move_to(State.Open); }
    function bid(uint64 v) external { require(state == State.Open); require(v > best); best = v; bids += 100; if (bids > 150) move_to(State.Sold); }
    function jump(uint8 n) external { move_to(State(n)); }
    function read() external view returns (State, uint8, uint64, bool) { return (state, bids, best, state >= State.Sold); }
}
