pragma solidity 0.8.30;
error Refused(uint256 code, string why);
contract Grand {
    address who;
    constructor(address w) { who = w; }
    function whose() external view returns (address) { return who; }
}
contract Child {
    address owner;
    bytes32 note;
    Grand grand;
    event Born(address indexed parent, uint256 value, uint256 size);
    constructor(address o, string memory text, uint256 how) payable {
        owner = o;
        note = keccak256(bytes(text));
        emit Born(msg.sender, msg.value, bytes(text).length);
        require(how != 1, "no child");
        require(how != 2, Refused(7, text));
        if (how == 3) { bytes memory d = bytes(text); assembly { revert(add(d, 32), mload(d)) } }
        if (how == 4) revert();
        assert(how != 5);
        grand = new Grand(o);
    }
    receive() external payable { }
    function info() external view returns (address, bytes32, uint256, address, uint256) {
        return (owner, note, address(this).balance, grand.whose(), address(grand).code.length > 0 ? 1 : 0);
    }
}
contract Once {
    uint256 a;
    bytes32 b;
    constructor(string memory text, uint8 x) payable { a = msg.value * 1000 + x; b = keccak256(bytes(text)); require(x < 200, text); }
    function held() external view returns (uint256, bytes32) { return (a, b); }
}
contract Parent {
    Child made;
    uint256 count;
    Once once;
    constructor(string memory text, uint8 x, bytes memory more) payable {
        once = new Once{value: msg.value / 2}(text, x);
        count = more.length;
    }
    receive() external payable { }
    function state() external view returns (uint256, uint256, bytes32) { (uint256 a, bytes32 b) = once.held(); return (count, a, b); }
    function make(string calldata text, uint256 how, uint256 v) external payable returns (Child) {
        count += 1;
        made = new Child{value: v}(msg.sender, text, how);
        count += 10;
        return made;
    }
    function info() external view returns (address, bytes32, uint256, address, uint256) { return made.info(); }
    function attempt(string calldata text, uint256 how, uint256 v) external returns (uint256, bytes memory) {
        count += 1;
        try new Child{value: v}(msg.sender, text, how) returns (Child c) { made = c; count += 100; return (1, abi.encode(c)); }
        catch Error(string memory why) { return (2, bytes(why)); }
        catch Panic(uint256 code) { return (3, abi.encode(code)); }
        catch (bytes memory data) { return (4, data); }
    }
    function attempt_twice(uint256 how) external returns (bool) {
        try new Child(msg.sender, "", 0) { count += 1; } catch { count += 1000; }
        try new Child(msg.sender, "", how) { return true; } catch { return false; }
    }
}
