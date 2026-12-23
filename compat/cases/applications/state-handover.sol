// SPDX-License-Identifier: Apache-2.0
// Every storage shape that an upgrade must read as it was left. The next implementation keeps the same variables.
pragma solidity 0.8.30;

contract Store {
    struct Order {
        uint128 amount;
        uint64 expiry;
        bool filled;
        string memo;
        uint32[] parts;
    }

    address public owner;
    uint64 public nonce;
    bool public open;
    uint24 public rate;
    mapping(address => uint256) public balances;
    string public title;
    mapping(uint256 => Order) public orders;
    uint32[] public history;
    mapping(string => int64) public tags;

    function setHead(address owner_, uint64 nonce_, bool open_, uint24 rate_) external {
        (owner, nonce, open, rate) = (owner_, nonce_, open_, rate_);
    }

    function setRate(uint24 v) external {
        rate = v;
    }

    function setNonce(uint64 v) external {
        nonce = v;
    }

    function credit(address who, uint256 v) external {
        balances[who] += v;
    }

    function setTitle(string calldata v) external {
        title = v;
    }

    function setOrder(uint256 id, uint128 amount, uint64 expiry, bool filled, string calldata memo) external {
        Order storage o = orders[id];
        (o.amount, o.expiry, o.filled, o.memo) = (amount, expiry, filled, memo);
    }

    function fillOrder(uint256 id, uint32 part) external {
        orders[id].filled = true;
        orders[id].parts.push(part);
    }

    function partsOf(uint256 id) external view returns (uint32[] memory) {
        return orders[id].parts;
    }

    function log(uint32 v) external {
        history.push(v);
    }

    function forget() external {
        history.pop();
    }

    function setTag(string calldata name, int64 v) external {
        tags[name] = v;
    }

    function all() external view returns (uint32[] memory) {
        return history;
    }
}
