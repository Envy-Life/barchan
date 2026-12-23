// SPDX-License-Identifier: Apache-2.0
pragma solidity 0.8.30;

enum Kind { A, B, C }
struct P { int16 a; bytes3 b; }
struct D { uint64 id; string name; uint16[] tags; P p; }
struct N { D[] ds; bytes[] raw; uint8[][2] grid; P[] ps; Kind kind; }
struct Wide { P[2][3] pairs; address who; bool on; }

error Bad(uint8 code, D d);
error Many(string[2][] rows, Wide w);

interface IOther {
    function unknown() external view returns (N memory, uint64);
    function flat() external view returns (Wide memory);
    function echo_n(N memory n) external view returns (N memory);
    function put(D memory d, Wide memory w, string memory s) external pure returns (string memory, Wide memory, D memory);
}

contract Codec {
    bytes answer;

    fallback(bytes calldata) external returns (bytes memory) { return answer; }
    function set_answer(bytes memory x) external { answer = x; }

    function bar(bytes3[2] memory x) external pure returns (bytes3[2] memory) { return x; }
    function words(uint8 a, int72 b, bool c, address d, Kind k) external pure returns (Kind, address, bool, int72, uint8) { return (k, d, c, b, a); }
    function echo_n(N memory n) external pure returns (N memory) { return n; }
    function echo_d(D memory d, P[] memory ps, string memory s) external pure returns (string memory, P[] memory, D memory) { return (s, ps, d); }
    function echo_w(Wide memory w, uint8[] memory xs) external pure returns (uint8[] memory, Wide memory) { return (xs, w); }
    function deep(string[][2] memory x, uint8[3][][] memory y, Kind[] memory z) external pure returns (Kind[] memory, uint8[3][][] memory, string[][2] memory) { return (z, y, x); }
    function ignored(N memory, bytes3[2] memory) external pure returns (uint256) { return 7; }

    function encode(N memory n, Wide memory w, string memory s) external pure returns (bytes memory) { return abi.encode(n, w, s, uint8(3)); }
    function encode_one(D memory d) external pure returns (bytes memory) { return abi.encode(d); }
    function encode_with(D memory d, bytes4 sel) external pure returns (bytes memory) { return abi.encodeWithSelector(sel, d, "text"); }
    function encode_call(D memory d, Wide memory w, string memory s) external pure returns (bytes memory) { return abi.encodeCall(IOther.put, (d, w, s)); }
    function packed(uint8[] memory a, bytes3[2] memory b, string memory c, int16 d, Kind[] memory e, bool f) external pure returns (bytes memory) { return abi.encodePacked(a, b, c, d, e, f, b); }
    function decode_n(bytes memory x) external pure returns (N memory, uint64) { return abi.decode(x, (N, uint64)); }
    function decode_w(bytes memory x) external pure returns (Wide memory) { return abi.decode(x, (Wide)); }
    function decode_d(bytes memory x) external pure returns (string memory, D memory) { (D memory d, string memory s) = abi.decode(x, (D, string)); return (s, d); }

    function call_n(N memory n) external view returns (N memory) { return IOther(address(this)).echo_n(n); }
    function call_put(D memory d, Wide memory w, string memory s) external view returns (string memory, Wide memory, D memory) { return IOther(address(this)).put(d, w, s); }
    function put(D memory d, Wide memory w, string memory s) external pure returns (string memory, Wide memory, D memory) { return (s, w, d); }
    function fetch() external view returns (N memory, uint64) { return IOther(address(this)).unknown(); }
    function fetch_w() external view returns (Wide memory) { return IOther(address(this)).flat(); }
    function refuse(D memory d) external pure { revert Bad(3, d); }
    function refuse_many(string[2][] memory rows, Wide memory w) external pure { revert Many(rows, w); }
    function require_text(string memory s) external pure { require(bytes(s).length == 0, s); }
}
