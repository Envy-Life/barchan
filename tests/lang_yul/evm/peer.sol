pragma solidity 0.8.30;
interface ISubject { function bump() external returns (uint256); function value() external view returns (uint256); }
interface IBack { function back(uint256 how) external; }
/// Does what each call asks for: `how`, then the raw bytes to answer with.
contract Peer {
    uint256 public stored;
    event Did(uint256 how, address who, uint256 value);
    error Custom(uint256 a, string b);
    constructor() payable { }
    fallback(bytes calldata input) external payable returns (bytes memory) {
        (uint256 how, bytes memory raw) = abi.decode(input[4:], (uint256, bytes));
        if (how == 0) return raw;
        if (how == 1) { assembly { revert(add(raw, 32), mload(raw)) } }
        if (how == 2) { stored = raw.length + 1; emit Did(how, msg.sender, msg.value); return raw; }
        if (how == 3) { stored = 77; emit Did(how, msg.sender, msg.value); assembly { revert(add(raw, 32), mload(raw)) } }
        if (how == 4) assert(raw.length > 1000);
        if (how == 5) revert("a reason that is longer than one word of memory");
        if (how == 6) revert Custom(7, "seven");
        if (how == 7) return abi.encode(gasleft(), "");
        if (how == 8) return abi.encode(msg.value, abi.encode(msg.sender, tx.origin, input));
        if (how == 9) { assembly { invalid() } }
        if (how == 10) return abi.encode(ISubject(msg.sender).bump());
        if (how == 11) return abi.encode(ISubject(msg.sender).value());
        if (how == 12) { stored = ISubject(msg.sender).value(); ISubject(msg.sender).bump(); return abi.encode(ISubject(msg.sender).value(), raw); }
        if (how == 13) { (bool ok, bytes memory out) = msg.sender.call(raw); require(ok, string(out)); return out; }
        revert();
    }
    receive() external payable {
        emit Did(100, msg.sender, msg.value);
        if (msg.value == 13) revert("unlucky");
        if (msg.value == 14) IBack(msg.sender).back(14);
    }
}
/// Code to delegate to. Slot 0 is the caller's own.
contract Logic {
    uint256 slot0;
    event Ran(address self, address who, uint256 value);
    function write(uint256 x, bool fail) external payable returns (address, address, uint256, uint256) {
        slot0 = x;
        emit Ran(address(this), msg.sender, msg.value);
        require(!fail, "after the write");
        return (address(this), msg.sender, msg.value, address(this).balance);
    }
}
