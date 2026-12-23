// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

interface IVault { function put(uint128 v) external; function total() external view returns (uint256); }

abstract contract Pausable {
    address private boss;
    uint256 private uses;
    uint256 private cap;
    event Paused(address indexed by, uint256 uses);
    constructor(address first, uint256 most) { require(first != address(0)); boss = first; cap = most; }
    function limit() internal view virtual returns (uint256) { return cap; }
    function live() internal { uses += 1; require(uses <= limit()); }
    function reset() external { require(msg.sender == boss); emit Paused(msg.sender, uses); uses = 0; }
}

contract C is IVault, Pausable {
    mapping(address => uint256) internal held;
    uint256 internal sum;
    event Put(address indexed who, uint128 v, uint256 sum);
    constructor(address boss_) Pausable(boss_, 3) {}
    function put(uint128 v) external { live(); held[msg.sender] += v; sum += v; emit Put(msg.sender, v, sum); }
    function take(uint128 v) external { live(); held[msg.sender] -= v; sum -= v; }
    function total() external view returns (uint256) { return sum; }
    function limit() internal view override returns (uint256) { return super.limit() + 1; }
}
