// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

abstract contract Root {
    uint256 internal trail;
    event Ran(uint8 indexed who, uint256 trail);
    constructor(uint256 start) { trail = start; emit Ran(0, trail); }
    function step(uint256 n) public virtual returns (uint256) { trail = trail * 10 + 1; emit Ran(1, trail); return n + 1; }
}
abstract contract Left is Root {
    constructor(uint256 l) { trail = trail * 10 + l; emit Ran(2, trail); }
    function step(uint256 n) public virtual override returns (uint256) { trail = trail * 10 + 2; return super.step(n * 2); }
}
abstract contract Right is Root {
    constructor(uint256 r) { trail = trail * 10 + r; emit Ran(3, trail); }
    function step(uint256 n) public virtual override returns (uint256) { trail = trail * 10 + 3; return super.step(n * 3) + 7; }
}
contract C is Left, Right {
    constructor(uint256 a) Root(a + 1) Left(a + 2) Right(a + 3) { trail = trail * 10 + 9; }
    function step(uint256 n) public override(Left, Right) returns (uint256) { return super.step(n) * 5; }
    function left(uint256 n) external returns (uint256) { return Left.step(n); }
    function read() external view returns (uint256) { return trail; }
}
