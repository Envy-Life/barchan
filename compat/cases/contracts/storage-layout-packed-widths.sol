// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

interface Peer {}

contract C {
    enum Mode { Off, On, Auto }

    Mode mode;
    uint8 count;
    Peer peer;
    uint64 last;
    address[] who;

    function set(Mode mode_, uint8 count_, address peer_, uint64 last_) external {
        (last, peer, count, mode) = (last_, Peer(peer_), count_, mode_);
    }

    function setMode(Mode v) external { mode = v; }
    function setPeer(address v) external { peer = Peer(v); }
    function add(address v) external { who.push(v); }
}
