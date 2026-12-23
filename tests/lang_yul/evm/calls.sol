pragma solidity 0.8.30;
interface IPeer {
    function word(uint256 how, bytes calldata raw) external payable returns (uint8);
    function wide(uint256 how, bytes calldata raw) external returns (uint256);
    function pair(uint256 how, bytes calldata raw) external payable returns (uint256, bytes memory);
    function three(uint256 how, bytes calldata raw) external returns (bool, address, bytes3);
    function none(uint256 how, bytes calldata raw) external payable;
    function look(uint256 how, bytes calldata raw) external view returns (uint256);
    function look_none(uint256 how, bytes calldata raw) external view;
    function pure_text(uint256 how, bytes calldata raw) external pure returns (string memory);
}
error Wrapped(string why, uint256 code);
error Small(uint8 a);
library At { struct Word { uint256 x; } function far() internal pure returns (Word storage w) { bytes32 s = keccak256("a chosen slot"); assembly { w.slot := s } } }
contract Calls {
    uint256 n;
    mapping(address => uint256) m;
    event Step(uint256 indexed at, uint256 seen);
    constructor() payable { }
    receive() external payable { }
    function value() external view returns (uint256) { return n; }
    function chosen(uint256 x) external returns (uint256) { At.far().x += x; m[msg.sender] = At.far().x; return At.far().x; }
    function bump() external returns (uint256) { n = n * 2 + 1; return n; }

    function word(IPeer p, uint256 how, bytes calldata raw) external returns (uint8) { return p.word(how, raw); }
    function pair(IPeer p, uint256 how, bytes calldata raw) external payable returns (uint256, bytes memory) { return p.pair{value: msg.value}(how, raw); }
    function pair_length(IPeer p, uint256 how, bytes calldata raw) external returns (uint256) { (, bytes memory b) = p.pair(how, raw); return b.length; }
    function three(IPeer p, uint256 how, bytes calldata raw) external returns (bool, address, bytes3) { return p.three(how, raw); }
    function none(IPeer p, uint256 how, bytes calldata raw) external payable { p.none{value: msg.value}(how, raw); }
    function look(IPeer p, uint256 how, bytes calldata raw) external view returns (uint256) { return p.look{gas: 50000}(how, raw); }
    function look_none(IPeer p, uint256 how, bytes calldata raw) external view { p.look_none{gas: 50000}(how, raw); }
    function text(IPeer p, uint256 how, bytes calldata raw) external pure returns (string memory) { return p.pure_text(how, raw); }
    function ignored(IPeer p, uint256 how, bytes calldata raw) external { p.pair(how, raw); }
    function sends(IPeer p, uint256 how, uint256 v, uint256 g) external returns (uint256) {
        (uint256 a, bytes memory b) = p.pair{gas: g, value: v}(how, "xyz");
        (, bytes memory w) = p.pair{value: v, gas: g}(how, "xyz");
        return a + b.length * 1000000 + w.length * 100000000;
    }
    function low(address to, bytes calldata data, uint256 v) external returns (bool, bytes memory) { return to.call{value: v}(data); }
    function low_static(address to, bytes calldata data) external view returns (bool, bytes memory) { return to.staticcall{gas: 60000}(data); }
    function low_delegate(address to, bytes calldata data) external payable returns (bool, bytes memory, uint256) {
        (bool ok, bytes memory out) = to.delegatecall(data);
        return (ok, out, n);
    }
    function low_all(address to, bytes calldata data) external returns (bool, bool, bool, uint256) {
        (bool a, bytes memory x) = to.call(data);
        (bool b, ) = to.staticcall{gas: 60000}(data);
        (bool c, bytes memory z) = to.delegatecall{gas: 60000}(data);
        n = x.length + z.length;
        return (a, b, c, n);
    }

    function attempt(IPeer p, uint256 how, bytes calldata raw) external payable returns (uint256, bytes memory) {
        n += 1;
        emit Step(1, n);
        try p.word{value: msg.value}(how, raw) returns (uint8 x) { n += 10; return (1, abi.encode(x)); }
        catch Error(string memory reason) { n += 100; return (2, bytes(reason)); }
        catch Panic(uint256 code) { n += 1000; return (3, abi.encode(code)); }
        catch (bytes memory data) { emit Step(2, data.length); return (4, data); }
    }
    function attempt_error(IPeer p, uint256 how, bytes calldata raw) external returns (uint256, bytes memory) {
        try p.pair(how, raw) returns (uint256 a, bytes memory b) { return (a, b); } catch Error(string memory reason) { return (2, bytes(reason)); }
    }
    function attempt_panic(IPeer p, uint256 how, bytes calldata raw) external returns (uint256, bytes memory) {
        try p.pair(how, raw) returns (uint256, bytes memory b) { return (1, b); } catch Panic(uint256 code) { return (3, abi.encode(code)); } catch { return (4, ""); }
    }
    function attempt_any(IPeer p, uint256 how, bytes calldata raw) external returns (uint256 out) {
        try p.pair(how, raw) { out = 1; } catch { out = 2; }
    }
    function attempt_data(IPeer p, uint256 how, bytes calldata raw) external returns (bytes memory) {
        try p.none(how, raw) { } catch (bytes memory data) { return abi.encodePacked("caught", data); }
        return "fine";
    }
    function attempt_view(IPeer p, uint256 how, bytes calldata raw) external view returns (uint256) {
        try p.look{gas: 60000}(how, raw) returns (uint256 x) { return x; } catch Error(string memory) { return 2; } catch { return 3; }
    }
    function attempt_once(IPeer p, uint256 how, bytes calldata raw) external returns (uint256 steps, uint256) {
        (, bytes memory before) = address(p).call(abi.encodeCall(IPeer.none, (4, "")));
        try p.none(how, raw) { steps += 1; }
        catch Error(string memory reason) { steps += 10; (, bytes memory d) = address(p).call(abi.encodeCall(IPeer.none, (4, raw))); steps += d.length + bytes(reason).length; }
        catch Panic(uint256 code) { steps += 1000; (, bytes memory d) = address(p).call(abi.encodeCall(IPeer.none, (5, raw))); steps += d.length + code; }
        catch (bytes memory data) { steps += 100000 + data.length; }
        return (steps, before.length);
    }
    function attempt_loop(IPeer p, bytes calldata raw) external view returns (uint256 sum, uint256) {
        for (uint256 how = 0; how < 9; how++) {
            try p.look{gas: 60000}(how, raw) returns (uint256 x) { if (x > 1000) continue; sum += x; }
            catch Error(string memory) { sum += 100; if (how == 5) break; }
            catch Panic(uint256) { sum += 1000; continue; }
            catch { if (how == 7) return (sum, 7); sum += 10000; }
            sum += 1;
        }
        return (sum, 8);
    }
    function attempt_inside(IPeer p, uint256 how, bytes calldata raw) external returns (uint256 trail) {
        try p.none(0, "") {
            try p.none(how, raw) { trail = trail * 10 + 1; } catch Error(string memory) { trail = trail * 10 + 2; } catch (bytes memory a) { trail = trail * 10 + 3 + a.length; }
        } catch { trail = 9; }
        try p.none(1, raw) { trail = trail * 10 + 4; }
        catch (bytes memory outer) {
            try p.none(how, outer) { trail = trail * 10 + 5; } catch (bytes memory inner) { trail = trail * 1000 + inner.length + outer.length; }
        }
    }
    function self_call(uint256 x) external returns (uint256) {
        n = 5;
        uint256 a = this.chosen(x);
        uint256 b = this.value();
        uint256 c = this.bump();
        return a + b + c + n;
    }
    function self_try() external returns (bool) { try this.refuses(1) { return false; } catch (bytes memory d) { return keccak256(d) == keccak256(abi.encodeWithSelector(0x12345678, uint256(1))); } }
    function refuses(uint256 x) external { n = 1000 + x; bytes memory d = abi.encodeWithSelector(0x12345678, x); assembly { revert(add(d, 32), mload(d)) } }

    // Barchan evaluates operands left to right, so each has its own statement here.
    function caches(IPeer p) external returns (uint256 a, uint256 b, uint256 c, uint256 seen, uint256 last) {
        n = 5;
        a = n;
        a += p.wide(10, "") * 1000;
        a += n;
        uint256 w = p.wide(10, "");
        n += w;
        b = n;
        c = p.wide(10, "");
        c += n;
        m[address(this)] = c;
        (seen, ) = p.pair(12, "abc");
        n = seen + n;
        last = n;
    }
    function caches_key(IPeer p) external returns (uint256, uint256) {
        m[address(p)] = 1;
        uint256 w = p.wide(11, "");
        m[address(p)] += w + m[address(p)];
        n = m[address(p)];
        uint256 a = m[address(p)];
        a += p.wide(10, "");
        m[address(p)] = a + m[address(p)] + n;
        return (m[address(p)], n);
    }
    function balances(address to, uint256 v) external returns (uint256, uint256, uint256, bool) {
        uint256 a = address(this).balance;
        (bool ok, ) = to.call{value: v}("");
        return (a - address(this).balance, a - v, to.balance, ok);
    }
    function back(uint256 how) external { n += how; if (n > 100) revert("back"); }
    function undone(IPeer p, uint256 v, bool fail) external {
        n += 3;
        emit Step(3, n);
        p.none{value: v}(2, "abc");
        (bool ok, ) = address(p).call{value: v}("");
        n += ok ? 5 : 7;
        emit Step(4, n);
        if (fail) revert("undone");
    }
    function wraps(IPeer p, bytes calldata raw) external {
        try p.none(1, raw) { } catch Error(string memory why) { revert Wrapped(why, 1); } catch Panic(uint256 code) { revert Wrapped("", code); }
        catch (bytes memory d) { assembly { revert(add(d, 32), mload(d)) } }
    }
    function errors(uint256 how, string calldata who) external pure returns (uint256) {
        require(how != 0, "how is zero");
        require(how != 1, Wrapped(who, how));
        require(how != 2, Small(uint8(how)));
        if (how == 3) revert(who);
        if (how == 4) revert("");
        if (how == 5) revert Wrapped("a text that needs more than one word to hold it", type(uint256).max);
        if (how == 6) { bytes memory d = abi.encodePacked("raw"); assembly { revert(add(d, 32), mload(d)) } }
        if (how == 7) revert();
        assert(how != 8);
        return how;
    }

    struct Live { uint256 a0; uint256 a1; uint256 a2; uint256 a3; uint256 a4; uint256 a5; bytes b0; bytes b1; bytes b2; uint256[4] xs; uint256 total; bytes trail; bytes32 c0; bytes32 c1; bytes20 c2; bool ok; bytes reply; }
    function large(IPeer p, bytes memory raw, uint256 x) external payable returns (uint256, bytes memory, uint256, bytes32) {
        Live memory l;
        l.a0 = x + 1; l.a1 = l.a0 * 2; l.a2 = l.a1 + l.a0; l.a3 = l.a2 + l.a1; l.a4 = l.a3 + l.a2; l.a5 = l.a4 + l.a3;
        l.b0 = abi.encode(l.a0, raw, l.a1); l.b1 = abi.encodePacked(raw, l.a2, l.b0); l.b2 = abi.encodeCall(IPeer.pair, (l.a3, l.b1));
        l.total = l.a5;
        l.trail = raw;
        l.xs = [l.a0, l.a1, l.a2, l.a3];
        for (uint256 i = 0; i < 4; i++) {
            for (uint256 how = 0; how < 7; how++) {
                try p.pair{gas: 200000, value: l.xs[i] % 2}(how, abi.encode(l.xs[i], raw)) returns (uint256 got, bytes memory more) {
                    l.total += got + more.length;
                    l.trail = abi.encodePacked(l.trail, uint8(how), keccak256(more));
                } catch Error(string memory reason) {
                    l.total += bytes(reason).length;
                    if (l.xs[i] == l.a3) break;
                } catch Panic(uint256 code) {
                    l.total += code * l.a0;
                } catch (bytes memory data) {
                    l.trail = abi.encodePacked(keccak256(l.trail), data.length);
                    if (data.length == 0) continue;
                    l.total += l.xs[data.length % 4];
                }
                l.total += how;
            }
        }
        (l.ok, l.reply) = address(p).call(l.b2);
        l.c0 = sha256(l.b0); l.c1 = keccak256(l.b1); l.c2 = ripemd160(l.b2);
        n = l.total + l.a0 + l.a1 + l.a2 + l.a3 + l.a4 + l.a5 + (l.ok ? 1 : 0);
        return (n, l.trail, l.reply.length + msg.value, keccak256(abi.encode(l.c0, l.c1, l.c2, l.trail, l.b0, l.b1, l.b2, l.a4, l.a5)));
    }
    function walk(IPeer p, bytes memory raw, uint256 depth) internal returns (bytes memory, uint256) {
        if (depth == 0) return (raw, 0);
        uint256 size = raw.length;
        (bytes memory inner, uint256 count) = walk(p, abi.encodePacked(raw, uint8(depth)), depth - 1);
        try p.pair(0, abi.encode(depth, inner)) returns (uint256 d, bytes memory got) {
            (bytes memory more, uint256 c) = walk(p, got, d - 1);
            return (abi.encodePacked(more, size), count + c + depth);
        } catch { return ("", 0); }
    }
    function walks(IPeer p, bytes calldata raw, uint256 depth) external returns (bytes memory, uint256) { return walk(p, raw, depth); }
}
