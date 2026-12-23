pragma solidity 0.8.30;
enum Mode { A, B, C }
interface IThing { function act(uint256 a, bytes calldata b, bool c) external; }
contract Env {
    uint256 last;
    mapping(address => uint256) by;
    event Two(bytes32 a, bytes32 b);
    event Four(bytes32 indexed a, bytes32 b, uint256 c, address d, bytes20 e);
    constructor() payable { }
    function logs(bytes calldata b, bytes32 h) external returns (uint256) {
        emit Two(sha256(b), keccak256(abi.encode(b, sha256("x"))));
        emit Four(sha256(abi.encode(b)), sha256(b), abi.encodePacked(b, b).length, ecrecover(h, 28, h, h), ripemd160(b));
        by[address(uint160(uint256(sha256(b))))] += uint256(keccak256(abi.encode(b, h))) >> 8;
        by[address(uint160(uint256(sha256(b))))] += b.length;
        return by[address(uint160(uint256(sha256(b))))];
    }
    function chain() external view returns (uint256, uint256, uint256, uint256, uint256, uint256, uint256, address) {
        return (block.number, block.timestamp, block.chainid, block.basefee, block.blobbasefee, block.prevrandao, block.gaslimit, block.coinbase);
    }
    function message(uint256 a, bytes calldata b) external payable returns (uint256, bytes memory, bytes4, address, address, uint256) {
        require(a == b.length);
        return (msg.value, msg.data, msg.sig, msg.sender, tx.origin, tx.gasprice);
    }
    function hashes_of(uint256 n) external view returns (bytes32, bytes32) { return (blockhash(n), blobhash(n)); }
    function account(address a) external view returns (uint256, uint256, bytes32, bytes memory) {
        return (a.balance, a.code.length, a.codehash, a.code);
    }
    function own() external view returns (uint256, bool, bool) {
        return (address(this).balance, address(this).code.length > 0, keccak256(address(this).code) == address(this).codehash);
    }
    function gas_falls() external pure returns (bool) { return true; }
    function digests(bytes calldata b) external pure returns (bytes32, bytes32, bytes20) {
        return (keccak256(b), sha256(b), ripemd160(b));
    }
    function recover(bytes32 h, uint8 v, bytes32 r, bytes32 s) external pure returns (address) { return ecrecover(h, v, r, s); }
    function encodes(uint256 a, bytes calldata b, int16 c, string calldata s, bool f, bytes3 t, address who, Mode m) external pure returns (bytes memory) {
        return abi.encode(a, b, c, s, f, t, who, m, IThing(who));
    }
    function packs(uint24 a, bytes calldata b, int16 c, string calldata s, bool f, bytes3 t, address who, Mode m) external pure returns (bytes memory) {
        bytes memory head = abi.encodePacked(a, b, c, uint256(a), s);
        return abi.encodePacked(head, f, t, bytes32(t), who, m, IThing(who));
    }
    function packs_words(uint8 a, uint256 b, int256 c) external pure returns (bytes memory, bytes32) {
        return (abi.encodePacked(a, b, c, true), keccak256(abi.encodePacked(a, a, a)));
    }
    function nothing() external pure returns (bytes memory, bytes memory) { return (abi.encode(), abi.encodePacked()); }
    function messages(uint256 a, bytes calldata b, bool c, bytes4 s) external pure returns (bytes memory, bytes memory, bytes memory, bytes4) {
        return (abi.encodeCall(IThing.act, (a, b, c)), abi.encodeWithSelector(s, b, a), abi.encodeWithSelector(s), IThing.act.selector);
    }
    function nested(bytes calldata b, string calldata s) external pure returns (bytes memory) {
        return abi.encode(abi.encode(b, s), abi.encodePacked(b, abi.encode(s)), s);
    }
    // `calldata` slices, because Solidity panics on an impossible length only in memory.
    function decodes(bytes calldata d) external pure returns (uint256, bytes memory, int16, string memory, address) {
        return abi.decode(d, (uint256, bytes, int16, string, address));
    }
    function decodes_words(bytes calldata d) external pure returns (uint8, bool, bytes3, Mode) { return abi.decode(d, (uint8, bool, bytes3, Mode)); }
    function decodes_bytes(bytes calldata d) external pure returns (bytes memory) { return abi.decode(d, (bytes)); }
    function decodes_and_drops(bytes calldata d) external pure returns (uint256) {
        (, uint256 x, ) = abi.decode(d, (uint8, uint256, string));
        return x;
    }
    function decodes_in_place(bytes calldata d) external pure returns (bytes memory) {
        (bytes memory a, bytes memory b) = abi.decode(d, (bytes, bytes));
        return abi.encode(b, a, b.length);
    }
    function texts() external pure returns (string memory, string memory, bytes memory, uint256) {
        string memory long = "0123456789012345678901234567890123456789012345678901234567890123456789";
        return ("", "0123456789012345678901234567890", "01234567890123456789012345678901", bytes(long).length);
    }
    function texts_too() external pure returns (string memory, bytes memory) { return ("012345678901234567890123456789012", "0123456789012345678901234567890123456789012345678901234567890123"); }
    function converts(bytes calldata b) external pure returns (string memory, uint256) { return (string(b), b.length * 2); }
    function grows(bytes calldata b, uint256 n) external pure returns (bytes memory acc) {
        acc = b;
        for (uint256 i = 0; i < n; i++) { acc = abi.encodePacked(acc, uint8(i % 256), acc.length); if (acc.length > 200) break; }
    }
    function picks(bool c, bytes memory a, bytes memory b) external pure returns (bytes memory, bytes memory) {
        bytes memory x = a; bytes memory y = b;
        if (c) (x, y) = (y, x);
        return (c ? x : y, c && keccak256(a) == keccak256(b) ? a : x);
    }
    function keeps_twice(bytes calldata a, bytes calldata b) external pure returns (bytes memory, bytes memory, uint256) {
        return (abi.encode(a, a.length), abi.encode(b, b.length), a.length * 1000 + b.length);
    }
    function repeats(bytes memory b, uint256 n) internal pure returns (bytes memory) {
        if (n == 0) return b;
        return abi.encodePacked(repeats(b, n - 1), uint8(n), b);
    }
    function repeats_out(bytes calldata b, uint256 n) external pure returns (bytes memory) { return repeats(b, n); }
}
