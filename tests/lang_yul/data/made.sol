// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

struct P { int16 a; bytes3 b; }
struct D { uint64 id; string name; uint16[] tags; P p; }
contract Made {
    D public d;
    uint8[][2] public grid;
    P[2] public ps;
    bytes32 public hash;
    event Began(D d, P[2] ps);
    constructor(D memory x, uint8[][2] memory y, P[2] memory z, string memory s) {
        d = x; grid = y; ps[0] = z[0]; ps[1] = z[1];
        hash = keccak256(abi.encode(s, x, y));
        emit Began(x, z);
    }
    function tags() external view returns (uint16[] memory) { return d.tags; }
}
