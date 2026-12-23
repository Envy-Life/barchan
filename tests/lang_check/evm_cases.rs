//! What the checker refuses about value, calls, creation, dynamic values and errors, as (source, exact error).

/// Statements. Each source stands in `in_calls`, on line 13.
pub const STATEMENTS: &[(&str, &str)] = &[
    ("let x = v == v;", "contract.barchan:13:11: `==` does not apply to `string`; compare their `keccak256`"),
    (r#"let x = v != "a";"#, "contract.barchan:13:11: `!=` does not apply to `string`; compare their `keccak256`"),
    ("let x = d < d;", "contract.barchan:13:11: `<` does not apply to `bytes`"),
    ("let x = d + d;", "contract.barchan:13:11: `+` does not apply to `bytes`"),
    ("let x = d[0];", "contract.barchan:13:9: `bytes` cannot be indexed"),
    ("for x in d { }", "contract.barchan:13:10: `for` needs an array or a range, not `bytes`"),
    (r#"let x: bytes32 = "abc";"#, "contract.barchan:13:18: expected `bytes32`, found `string`"),
    ("let x: bytes = s;", "contract.barchan:13:16: expected `bytes`, found `string`; `bytes(…)` converts it"),
    ("let x: string = d;", "contract.barchan:13:17: expected `string`, found `bytes`; `string(…)` converts it"),
    ("let x = bytes32(d);", "contract.barchan:13:9: `bytes` does not convert to `bytes32`"),
    ("let x = bytes(5);", "contract.barchan:13:15: expected `bytes`, found an integer"),
    ("let x = d.size;", "contract.barchan:13:11: `bytes` has no member `size`"),
    ("let x = [s, s];", "contract.barchan:13:9: an array cannot hold `bytes` or `string` values"),
    ("let x: [bytes; 2] = [d, d];", "contract.barchan:13:8: an array cannot hold `bytes` or `string` values"),
    ("let x = [s; 2];", "contract.barchan:13:9: an array cannot hold `bytes` or `string` values"),
    ("let x: IPeer = a;", "contract.barchan:13:16: expected `IPeer`, found `address`; `IPeer(…)` converts it"),
    ("let x: address = p;", "contract.barchan:13:18: expected `address`, found `IPeer`; `address(…)` converts it"),
    ("let x: IPeer = 0;", "contract.barchan:13:16: expected `IPeer`, found an integer"),
    (
        "let x: IOther = p;",
        "contract.barchan:13:17: expected `IOther`, found `IPeer`; `IOther(address(…))` converts it",
    ),
    (
        "let x = IOther(p);",
        "contract.barchan:13:9: `IPeer` does not convert to `IOther`; convert it to an `address` first",
    ),
    ("let x = uint160(p);", "contract.barchan:13:9: `IPeer` does not convert to `uint160`"),
    ("let x = p == o;", "contract.barchan:13:11: `IPeer` and `IOther` have no common type"),
    ("let x = p == a;", "contract.barchan:13:11: `IPeer` and `address` have no common type"),
    ("let x = p < p;", "contract.barchan:13:11: `<` does not apply to `IPeer`"),
    ("let x = p + 1;", "contract.barchan:13:11: `+` does not apply to `IPeer`"),
    ("IPeer(a);", "contract.barchan:13:1: this statement does nothing; only a call can stand alone"),
    ("let x = p.balance;", "contract.barchan:13:11: `IPeer` has no member `balance`; convert it with `address(…)`"),
    ("let x = p.get;", "contract.barchan:13:11: `IPeer` has no member `get`; a function must be called"),
    ("let x = a.get;", "contract.barchan:13:11: `address` has no member `get`; a function must be called"),
    (
        "let x = p.call(d);",
        r#"contract.barchan:13:11: `IPeer` has no function `call`; convert it with `address(…)` for a low-level call
  contract.barchan:2:11: `IPeer` is declared here"#,
    ),
    (
        "p.transfer(1);",
        r#"contract.barchan:13:3: `IPeer` has no function `transfer`; to send value, write `let (ok, _) = address(…).call{value: v}("");`
  contract.barchan:2:11: `IPeer` is declared here"#,
    ),
    (
        "a.transfer(1);",
        r#"contract.barchan:13:3: `address` has no function `transfer`; write `let (ok, _) = to.call{value: v}("");`"#,
    ),
    (
        "a.send(1);",
        r#"contract.barchan:13:3: `address` has no function `send`; write `let (ok, _) = to.call{value: v}("");`"#,
    ),
    (
        "a.get(a);",
        "contract.barchan:13:3: `address` has no function `get`; convert it to an interface first, as in `IToken(token).transfer(to, 1)`",
    ),
    ("w.get(a);", "contract.barchan:13:3: `uint256` has no function `get`"),
    (
        "p.nope();",
        r#"contract.barchan:13:3: `IPeer` has no function `nope`
  contract.barchan:2:11: `IPeer` is declared here"#,
    ),
    (
        "p.Peer(a);",
        r#"contract.barchan:13:3: `IPeer` has no function `Peer`
  contract.barchan:2:11: `IPeer` is declared here"#,
    ),
    ("p.get(1);", "contract.barchan:13:7: `address` takes a hex literal of exactly 40 digits"),
    (
        "p.get();",
        r#"contract.barchan:13:3: `get` takes 1 argument, not 0
  contract.barchan:4:8: declared here"#,
    ),
    ("p.get{value: 1}(a);", "contract.barchan:13:7: `get` is not `payable`, so it takes no value"),
    ("p.ping{value: 1}();", "contract.barchan:13:8: `ping` is not `payable`, so it takes no value"),
    ("p.pay{value: i}(d);", "contract.barchan:13:14: expected `uint256`, found `int8`"),
    ("p.pay{gas: d}(d);", "contract.barchan:13:12: expected `uint256`, found `bytes`"),
    ("p.pay{value: 1, value: 2}(d);", "contract.barchan:13:17: `value` is given twice"),
    ("p.pay{salt: h}(d);", "contract.barchan:13:7: only `new` takes a salt"),
    ("p.pay{cost: 1}(d);", "contract.barchan:13:7: a call's options are `value`, `gas` and `salt`"),
    ("a.call{salt: h}(d);", "contract.barchan:13:8: only `new` takes a salt"),
    ("a.staticcall{value: 1}(d);", "contract.barchan:13:14: a `staticcall` sends no value"),
    ("a.delegatecall{value: 1}(d);", "contract.barchan:13:16: a `delegatecall` sends no value"),
    ("a.delegatecall{gas: 1, value: 1}(d);", "contract.barchan:13:24: a `delegatecall` sends no value"),
    ("a.call();", "contract.barchan:13:3: `call` takes 1 argument, not 0"),
    ("a.call(d, d);", "contract.barchan:13:3: `call` takes 1 argument, not 2"),
    ("a.call(w);", "contract.barchan:13:8: expected `bytes`, found `uint256`"),
    ("let x = a.call(d);", "contract.barchan:13:9: this call returns 2 values; bind them with `let (…)`"),
    ("let (x, y, z) = a.call(d);", "contract.barchan:13:17: expected 3 values, found 2"),
    ("helper{gas: 1}();", "contract.barchan:13:8: only an external call or `new` takes options"),
    ("abi.encode{gas: 1}(d);", "contract.barchan:13:12: only an external call or `new` takes options"),
    ("super.f{gas: 1}();", "contract.barchan:13:9: only an external call or `new` takes options"),
    ("Lib.f{gas: 1}();", "contract.barchan:13:7: only an external call or `new` takes options"),
    ("let x = p.ping();", "contract.barchan:13:9: this call returns nothing"),
    ("let x = p.pay(d);", "contract.barchan:13:9: this call returns 2 values; bind them with `let (…)`"),
    (
        "this.helper();",
        r#"contract.barchan:13:6: `helper` is not `external` or `public`, so no other contract can call it
  contract.barchan:11:8: declared here"#,
    ),
    (
        "this.nope();",
        r#"contract.barchan:13:6: `C` has no function `nope`
  contract.barchan:7:10: `C` is declared here"#,
    ),
    (
        "this.fallback(d);",
        r#"contract.barchan:13:6: `fallback` has no name to call; use a low-level call
  contract.barchan:10:5: declared here"#,
    ),
    (
        "this.receive();",
        r#"contract.barchan:13:6: `receive` has no name to call; use a low-level call
  contract.barchan:9:5: declared here"#,
    ),
    (
        "fallback(d);",
        r#"contract.barchan:13:1: `fallback` is `external`, so the contract cannot call it
  contract.barchan:10:5: `public` would allow the call"#,
    ),
    (
        "receive();",
        r#"contract.barchan:13:1: `receive` is `external`, so the contract cannot call it
  contract.barchan:9:5: `public` would allow the call"#,
    ),
    ("let x = new Child;", "contract.barchan:13:9: create a contract with `new Child(…)`"),
    (
        "new Child();",
        r#"contract.barchan:13:5: `Child` takes 2 arguments, not 0
  child.barchan:1:10: declared here"#,
    ),
    ("new Child(a, 1);", "contract.barchan:13:14: expected `string`, found an integer"),
    (
        "new Child(a, s, s);",
        r#"contract.barchan:13:5: `Child` takes 2 arguments, not 3
  child.barchan:1:10: declared here"#,
    ),
    ("new Child{gas: 1}(a, s);", "contract.barchan:13:11: `new` passes on all the gas it may"),
    ("new Child{salt: 1}(a, s);", "contract.barchan:13:17: `bytes32` takes a hex literal of exactly 64 digits"),
    (
        "new Poor{value: 1}();",
        "contract.barchan:13:10: the constructor of `Poor` is not `payable`, so it takes no value",
    ),
    (
        "new IPeer();",
        r#"contract.barchan:13:5: `IPeer` is an interface, so it has no creation code
  contract.barchan:2:11: declared here"#,
    ),
    (
        "new Base();",
        r#"contract.barchan:13:5: `Base` is abstract, so it has no creation code
  contract.barchan:6:40: declared here"#,
    ),
    (
        "new Lib();",
        r#"contract.barchan:13:5: `Lib` is not a contract
  contract.barchan:6:57: it is a library"#,
    ),
    ("new Nope();", "contract.barchan:13:5: unknown name `Nope`"),
    ("new a();", "contract.barchan:13:5: unknown name `a`"),
    (
        "let x = IPeer.creationCode;",
        r#"contract.barchan:13:15: `IPeer` is an interface, so it has no creation code
  contract.barchan:2:11: declared here"#,
    ),
    (
        "let x = Base.creationCode;",
        r#"contract.barchan:13:14: `Base` is abstract, so it has no creation code
  contract.barchan:6:40: declared here"#,
    ),
    (
        "let x = Lib.creationCode;",
        r#"contract.barchan:13:13: `Lib` has no member `creationCode`
  contract.barchan:6:57: `Lib` is declared here"#,
    ),
    (
        "let x: IPeer = new Child(a, s);",
        "contract.barchan:13:16: expected `IPeer`, found `Child`; `IPeer(address(…))` converts it",
    ),
    ("let x = msg;", "contract.barchan:13:9: unknown name `msg`"),
    ("let x = msg.sender;", "contract.barchan:13:9: write `caller` for `msg.sender`"),
    ("let x = msg.gas;", "contract.barchan:13:13: `msg` has no member `gas`"),
    ("let x = tx.sender;", "contract.barchan:13:12: `tx` has no member `sender`"),
    (
        "let x = block.difficulty;",
        "contract.barchan:13:15: `block` has no member `difficulty`; write `block.prevrandao`",
    ),
    ("let x = block.hash;", "contract.barchan:13:15: `block` has no member `hash`"),
    ("let x = abi;", "contract.barchan:13:9: unknown name `abi`"),
    ("let x = abi.encode;", "contract.barchan:13:9: unknown name `abi`"),
    ("msg.value = 1;", "contract.barchan:13:1: `f` is not `payable`, so `msg.value` is always 0 here"),
    ("a.balance = 1;", "contract.barchan:13:1: only a local, a storage field or a part of a local can be assigned"),
    ("d.length = 1;", "contract.barchan:13:1: only a local, a storage field or a part of a local can be assigned"),
    ("d[0] = b;", "contract.barchan:13:1: `bytes` cannot be indexed"),
    ("gasleft(1);", "contract.barchan:13:1: `gasleft` takes 0 arguments, not 1"),
    ("let x = gasleft;", "contract.barchan:13:9: unknown name `gasleft`"),
    ("let x = blockhash(i);", "contract.barchan:13:19: expected `uint256`, found `int8`"),
    ("let x = keccak256(s);", "contract.barchan:13:19: expected `bytes`, found `string`; `bytes(…)` converts it"),
    ("let x = keccak256(d, d);", "contract.barchan:13:9: `keccak256` takes 1 argument, not 2"),
    ("let x = keccak256();", "contract.barchan:13:9: `keccak256` takes 1 argument, not 0"),
    (
        "let x = ecrecover(h, w, h, h);",
        "contract.barchan:13:22: expected `uint8`, found `uint256`; `uint8(…)` converts it",
    ),
    ("let x = ecrecover(h, 27, h);", "contract.barchan:13:9: `ecrecover` takes 4 arguments, not 3"),
    (
        "let x = abi.encode(1);",
        "contract.barchan:13:20: nothing gives this literal a type; convert it, as in `uint256(1)`",
    ),
    (
        "let x = abi.encodePacked(d, 1);",
        "contract.barchan:13:29: nothing gives this literal a type; convert it, as in `uint256(1)`",
    ),
    ("let x = abi.encode([w, w]);", "contract.barchan:13:20: a `[uint256; 2]` cannot be encoded"),
    ("let x = abi.encode(Pair { a: 1, b: 2 });", "contract.barchan:13:20: a `Pair` cannot be encoded"),
    ("let x = abi.encodeCall();", "contract.barchan:13:13: `encodeCall` needs an argument"),
    (
        "let x = abi.encodeCall(helper);",
        "contract.barchan:13:24: name a function, as in `abi.encodeCall(IToken.transfer, to, 1)`",
    ),
    (
        "let x = abi.encodeCall(p.get, a);",
        "contract.barchan:13:24: name the contract or interface that declares the function",
    ),
    (
        "let x = abi.encodeCall(IPeer.nope, a);",
        r#"contract.barchan:13:30: `IPeer` has no function `nope`
  contract.barchan:2:11: `IPeer` is declared here"#,
    ),
    (
        "let x = abi.encodeCall(IPeer.get);",
        r#"contract.barchan:13:30: `get` takes 1 argument, not 0
  contract.barchan:4:8: declared here"#,
    ),
    (
        "let x = abi.encodeCall(IPeer.get, 1);",
        "contract.barchan:13:35: `address` takes a hex literal of exactly 40 digits",
    ),
    (
        "let x = abi.encodeCall(this.helper);",
        r#"contract.barchan:13:29: `helper` is not `external` or `public`, so no other contract can call it
  contract.barchan:11:8: declared here"#,
    ),
    (
        "let x = abi.encodeCall(this.receive);",
        r#"contract.barchan:13:29: `receive` has no name to call; use a low-level call
  contract.barchan:9:5: declared here"#,
    ),
    ("let x = abi.encodeWithSelector();", "contract.barchan:13:13: `encodeWithSelector` needs an argument"),
    ("let x = abi.encodeWithSelector(w);", "contract.barchan:13:32: expected `bytes4`, found `uint256`"),
    (
        r#"let x = abi.encodeWithSignature("f()");"#,
        "contract.barchan:13:13: `abi` has no function `encodeWithSignature`; write `abi.encodeCall(I.f, …)`",
    ),
    ("let x = abi.decode();", "contract.barchan:13:13: `decode` needs an argument"),
    ("let x = abi.decode(d);", "contract.barchan:13:9: name the types, as in `abi.decode(data, uint256, address)`"),
    ("let x = abi.decode(w, bool);", "contract.barchan:13:20: expected `bytes`, found `uint256`"),
    ("let x = abi.decode(d, w);", "contract.barchan:13:23: expected a word type, `bytes` or `string`"),
    ("let x = abi.decode(d, Pair);", "contract.barchan:13:23: expected a word type, `bytes` or `string`"),
    ("let x = abi.decode(d, Lib);", "contract.barchan:13:23: expected a word type, `bytes` or `string`"),
    (
        "let x = abi.decode(d, uint256, bool);",
        "contract.barchan:13:9: this call returns 2 values; bind them with `let (…)`",
    ),
    (
        "let (x, y) = abi.decode(d, (uint256, bool));",
        "contract.barchan:13:28: list the types without parentheses, as in `abi.decode(data, uint256, address)`",
    ),
    ("let (x, y) = abi.decode(d, uint256);", "contract.barchan:13:14: expected 2 values, found 1"),
    (
        "let x = IPeer.nope.selector;",
        r#"contract.barchan:13:15: `IPeer` has no function `nope`
  contract.barchan:2:11: `IPeer` is declared here"#,
    ),
    (
        "let x = IPeer.Peer.selector;",
        r#"contract.barchan:13:15: `Peer` is an error, not a value
  contract.barchan:3:11: declared here"#,
    ),
    (
        "let x = this.helper.selector;",
        r#"contract.barchan:13:14: `helper` is not `external` or `public`, so no other contract can call it
  contract.barchan:11:8: declared here"#,
    ),
    (
        "let x = this.receive.selector;",
        r#"contract.barchan:13:14: `receive` has no name to call; use a low-level call
  contract.barchan:9:5: declared here"#,
    ),
    ("let x = p.get.selector;", "contract.barchan:13:11: `IPeer` has no member `get`; a function must be called"),
    (
        "let x = Own.selector;",
        r#"contract.barchan:13:9: `Own` is an error, not a value
  contract.barchan:8:11: declared here"#,
    ),
    (
        "let x = Own(1);",
        r#"contract.barchan:13:9: revert with an error with `revert Own(…)`
  contract.barchan:8:11: declared here"#,
    ),
    (
        "Own(1);",
        r#"contract.barchan:13:1: revert with an error with `revert Own(…)`
  contract.barchan:8:11: declared here"#,
    ),
    ("revert Own;", "contract.barchan:13:8: `revert` takes a custom error, as in `revert Refused(who)`"),
    (
        "revert Own();",
        r#"contract.barchan:13:8: `Own` takes 1 argument, not 0
  contract.barchan:8:11: declared here"#,
    ),
    ("revert Own(d);", "contract.barchan:13:12: expected `uint256`, found `bytes`"),
    ("revert Nope(1);", "contract.barchan:13:8: unknown name `Nope`"),
    ("revert helper();", "contract.barchan:13:8: `revert` takes a custom error, as in `revert Refused(who)`"),
    ("revert a(1);", "contract.barchan:13:8: `revert` takes a custom error, as in `revert Refused(who)`"),
    ("revert(Own(1));", "contract.barchan:13:8: write `revert Own(…)`, without parentheses"),
    ("revert(IPeer.Peer(a));", "contract.barchan:13:8: write `revert Peer(…)`, without parentheses"),
    ("revert(1);", "contract.barchan:13:8: nothing gives this literal a type; convert it, as in `uint256(1)`"),
    ("revert(w);", "contract.barchan:13:8: a revert carries an error, a `string` or `bytes`, not `uint256`"),
    ("revert(p.get(a));", "contract.barchan:13:8: a revert carries an error, a `string` or `bytes`, not `uint256`"),
    ("revert(p.ping());", "contract.barchan:13:8: this call returns nothing"),
    (
        "revert Own(1); w += 1;",
        r#"contract.barchan:13:16: this code never runs
  contract.barchan:13:1: control leaves the block here"#,
    ),
    (
        "revert(d); w += 1;",
        r#"contract.barchan:13:12: this code never runs
  contract.barchan:13:1: control leaves the block here"#,
    ),
    (
        r#"revert("no"); w += 1;"#,
        r#"contract.barchan:13:15: this code never runs
  contract.barchan:13:1: control leaves the block here"#,
    ),
    (r#"require(w, "no");"#, "contract.barchan:13:9: expected `bool`, found `uint256`"),
    ("require(true, 1);", "contract.barchan:13:15: nothing gives this literal a type; convert it, as in `uint256(1)`"),
    ("require(true, w);", "contract.barchan:13:15: a revert carries an error, a `string` or `bytes`, not `uint256`"),
    (
        "require(true, Own());",
        r#"contract.barchan:13:15: `Own` takes 1 argument, not 0
  contract.barchan:8:11: declared here"#,
    ),
    (
        "require(true, Own);",
        r#"contract.barchan:13:15: `Own` is an error, not a value
  contract.barchan:8:11: declared here"#,
    ),
    (
        "require(true, IPeer.Nope(a));",
        r#"contract.barchan:13:21: `IPeer` has no member `Nope`
  contract.barchan:2:11: `IPeer` is declared here"#,
    ),
    (
        "emit Own(1);",
        r#"contract.barchan:13:6: `Own` is an error, not an event
  contract.barchan:8:11: declared here"#,
    ),
    (
        "let s2 = selfdestruct(a);",
        "contract.barchan:13:10: unknown name `selfdestruct`; a contract cannot destroy itself",
    ),
    (
        "let x = type(uint256);",
        "contract.barchan:13:9: unknown name `type`; write `uint8.max`, `C.creationCode` or a function's `.selector`",
    ),
    (
        "try helper() { } catch { }",
        "contract.barchan:13:5: `try` needs one external call or `new`; it catches no other failure",
    ),
    (
        "try a.call(d) { } catch { }",
        "contract.barchan:13:5: a low-level call returns whether it succeeded, so `try` has no use",
    ),
    (
        "try abi.decode(d, uint256) { } catch { }",
        "contract.barchan:13:5: `try` needs one external call or `new`; it catches no other failure",
    ),
    (
        "try d { } catch { }",
        "contract.barchan:13:5: `try` needs one external call or `new`; it catches no other failure",
    ),
    (
        "try uint256(p.get(a)) -> (x) { } catch { }",
        "contract.barchan:13:5: `try` needs one external call or `new`; it catches no other failure",
    ),
    (
        "try IPeer(a) { } catch { }",
        "contract.barchan:13:5: `try` needs one external call or `new`; it catches no other failure",
    ),
    (
        "try new Child { } catch { }",
        "contract.barchan:13:5: `try` needs one external call or `new`; it catches no other failure",
    ),
    ("try p.ping() -> (x) { } catch { }", "contract.barchan:13:14: this call returns 0 values, not 1"),
    ("try p.get(a) -> (x, y) { } catch { }", "contract.barchan:13:14: this call returns 1 value, not 2"),
    ("try p.pay(d) -> (x) { } catch { }", "contract.barchan:13:14: this call returns 2 values, not 1"),
    (
        "try p.get(a) -> (x) { x = 1; } catch { }",
        r#"contract.barchan:13:23: `x` is immutable
  contract.barchan:13:18: declared without `mut` here"#,
    ),
    ("try p.get(a) -> (x) { } catch { let y = x; }", "contract.barchan:13:41: unknown name `x`"),
    ("try p.get(a) -> (x) { } catch { } let y = x;", "contract.barchan:13:43: unknown name `x`"),
    (
        "try p.get(a) -> (w) { } catch { }",
        r#"contract.barchan:13:18: `w` is already declared
  contract.barchan:12:64: the other declaration"#,
    ),
    (
        "try p.pay(d) -> (x, x) { } catch { }",
        r#"contract.barchan:13:21: `x` is already declared
  contract.barchan:13:18: the other declaration"#,
    ),
    (
        "try p.ping() { } catch Error(d) { }",
        r#"contract.barchan:13:30: `d` is already declared
  contract.barchan:12:43: the other declaration"#,
    ),
    (
        "try p.ping() { } catch (r) { } catch { }",
        "contract.barchan:13:32: an earlier `catch` already takes this failure",
    ),
    (
        "try p.ping() { } catch Error(r) { } catch Error(q) { }",
        "contract.barchan:13:37: an earlier `catch` already takes this failure",
    ),
    (
        "try p.ping() { } catch Panic(r) { let x: string = r; } catch { }",
        "contract.barchan:13:51: expected `string`, found `uint256`",
    ),
    ("try p.ping() { } catch { break; }", "contract.barchan:13:26: `break` is outside a loop"),
    (r#"let x = t ? "a" : d;"#, "contract.barchan:13:9: `string` and `bytes` have no common type"),
    ("let msg = w; let y = msg.value;", "contract.barchan:13:26: `uint256` has no member `value`"),
    ("let keccak256 = w; let y = keccak256(d);", "contract.barchan:13:28: `keccak256` is a local, not a function"),
];

/// Members. Each source stands in `in_contract`, on line 2.
pub const MEMBERS: &[(&str, &str)] = &[
    ("storage s: bytes;", "contract.barchan:2:12: a stored value must be a word type"),
    ("storage s: string;", "contract.barchan:2:12: a stored value must be a word type"),
    ("storage s: bytes => bool;", "contract.barchan:2:12: a mapping key must be a word type"),
    ("event E(a: bytes);", "contract.barchan:2:12: an event field must be a word type"),
    ("event E(a: string indexed);", "contract.barchan:2:12: an event field must be a word type"),
    ("struct S { a: uint8, b: bytes }", "contract.barchan:2:25: a struct cannot hold `bytes`"),
    ("struct S { a: string }", "contract.barchan:2:15: a struct cannot hold `string`"),
    ("struct S { a: [string; 2] }", "contract.barchan:2:15: an array cannot hold `bytes` or `string` values"),
    (r#"const S: string = "a";"#, "contract.barchan:2:10: a constant holds one word, so it cannot be a `string`"),
    (r#"const S: bytes = "a";"#, "contract.barchan:2:10: a constant holds one word, so it cannot be a `bytes`"),
    (r#"const S: bytes32 = keccak256("a", "b");"#, "contract.barchan:2:20: this is not a constant expression"),
    (r#"const S: bytes32 = sha256("a");"#, "contract.barchan:2:20: this is not a constant expression"),
    (
        r#"const S: bool = keccak256(bytes("a")) == keccak256("a");"#,
        "contract.barchan:2:17: this is not a constant expression",
    ),
    (
        "const S: uint256 = block.number;",
        "contract.barchan:2:20: a constant expression cannot depend on a call or on state",
    ),
    (
        "const S: uint256 = msg.value;",
        "contract.barchan:2:20: a constant expression cannot depend on a call or on state",
    ),
    (r#"const S: uint256 = "abc".length;"#, "contract.barchan:2:20: this is not a constant expression"),
    ("error E(a: [uint8; 2]);", "contract.barchan:2:12: an error field must be a word type, `bytes` or `string`"),
    (
        "error E(a: uint8, a: uint8);",
        r#"contract.barchan:2:19: `a` is already declared
  contract.barchan:2:9: the other declaration"#,
    ),
    (
        "error E(); error E(a: uint8);",
        r#"contract.barchan:2:18: `E` is already declared
  contract.barchan:2:7: the other declaration"#,
    ),
    (
        "error E(); event E();",
        r#"contract.barchan:2:18: `E` is already declared
  contract.barchan:2:7: the other declaration"#,
    ),
    ("fn f(a: [bytes; 1]) external { }", "contract.barchan:2:9: an array cannot hold `bytes` or `string` values"),
    (
        "fn f() external -> [uint8; 2] { return [1, 2]; }",
        "contract.barchan:2:20: a result of an entry point must be a word type, `bytes` or `string`",
    ),
    (
        "fn f() external view -> uint256 { return msg.value; }",
        "contract.barchan:2:42: `f` is not `payable`, so `msg.value` is always 0 here",
    ),
    (
        "fn f() external -> uint256 { return msg.value; }",
        "contract.barchan:2:37: `f` is not `payable`, so `msg.value` is always 0 here",
    ),
    (
        "fn f() public -> uint256 { return msg.value; }",
        "contract.barchan:2:35: `f` is not `payable`, so `msg.value` is always 0 here",
    ),
    (
        "fn f() internal pure -> uint256 { return msg.value; }",
        "contract.barchan:2:42: `f` is `pure` but reads `msg.value`",
    ),
    (
        "constructor() { let v = msg.value; }",
        "contract.barchan:2:25: this constructor is not `payable`, so `msg.value` is always 0 here",
    ),
    (
        "fallback() external { let v = msg.value; }",
        "contract.barchan:2:31: `fallback` is not `payable`, so `msg.value` is always 0 here",
    ),
    (
        "fn f() external pure -> uint256 { return block.timestamp; }",
        "contract.barchan:2:42: `f` is `pure` but reads `block.timestamp`",
    ),
    (
        "fn f() external pure -> address { return tx.origin; }",
        "contract.barchan:2:42: `f` is `pure` but reads `tx.origin`",
    ),
    (
        "fn f() external pure -> uint256 { return gasleft(); }",
        "contract.barchan:2:42: `f` is `pure` but calls `gasleft`",
    ),
    (
        "fn f() external pure -> bytes32 { return blockhash(1); }",
        "contract.barchan:2:42: `f` is `pure` but calls `blockhash`",
    ),
    (
        "fn f() external pure -> bytes32 { return blobhash(0); }",
        "contract.barchan:2:42: `f` is `pure` but calls `blobhash`",
    ),
    (
        "fn f(a: address) external pure -> uint256 { return a.balance; }",
        "contract.barchan:2:54: `f` is `pure` but reads `.balance`",
    ),
    (
        "fn f(a: address) external pure -> bytes { return a.code; }",
        "contract.barchan:2:52: `f` is `pure` but reads `.code`",
    ),
    (
        "fn f(a: address) external pure -> uint256 { return a.code.length; }",
        "contract.barchan:2:54: `f` is `pure` but reads `.code`",
    ),
    (
        "fn f(a: address) external pure -> bytes32 { return a.codehash; }",
        "contract.barchan:2:54: `f` is `pure` but reads `.codehash`",
    ),
    (r#"fn f(a: address) external view { a.call(""); }"#, "contract.barchan:2:36: `f` is `view` but makes a `call`"),
    (
        r#"fn f(a: address) external view { a.delegatecall(""); }"#,
        "contract.barchan:2:36: `f` is `view` but makes a `delegatecall`",
    ),
    (
        r#"fn f(a: address) external pure { a.staticcall(""); }"#,
        "contract.barchan:2:36: `f` is `pure` but makes a `staticcall`",
    ),
    (
        "fn f() public view { } fn g() external pure { this.f(); }",
        "contract.barchan:2:47: `g` is `pure` but reads `this`",
    ),
    (
        "fn f() public { } fn g() external view { this.f(); }",
        r#"contract.barchan:2:47: `g` is `view` but calls `f` of another contract, which is neither `view` nor `pure`
  contract.barchan:2:4: declared here"#,
    ),
    (
        "fn f() public { } fn g() external view { C(caller).f(); }",
        r#"contract.barchan:2:52: `g` is `view` but calls `f` of another contract, which is neither `view` nor `pure`
  contract.barchan:2:4: declared here"#,
    ),
    (
        "fn f() public payable { } fn g() external view { f(); }",
        r#"contract.barchan:2:50: `g` is `view` but calls `f`, which is neither `view` nor `pure`
  contract.barchan:2:4: declared here"#,
    ),
    (
        "fn f() public pure { } fn g() external pure { C(address(1)).f(); }",
        r#"contract.barchan:2:61: `g` is `pure` but calls `f` of another contract
  contract.barchan:2:4: declared here"#,
    ),
    (
        "receive() external { }",
        "contract.barchan:2:1: write `receive() external payable { … }`: it has no parameter and no result",
    ),
    (
        "receive() public payable { }",
        "contract.barchan:2:1: write `receive() external payable { … }`: it has no parameter and no result",
    ),
    (
        "receive() payable { }",
        "contract.barchan:2:1: write `receive() external payable { … }`: it has no parameter and no result",
    ),
    (
        "receive() internal payable { }",
        "contract.barchan:2:1: write `receive() external payable { … }`: it has no parameter and no result",
    ),
    (
        "receive(a: bytes) external payable { }",
        "contract.barchan:2:1: write `receive() external payable { … }`: it has no parameter and no result",
    ),
    (
        r#"receive() external payable -> bytes { return ""; }"#,
        "contract.barchan:2:1: write `receive() external payable { … }`: it has no parameter and no result",
    ),
    (
        "receive() external payable;",
        "contract.barchan:2:1: `receive` needs a body, because its contract is not abstract",
    ),
    (
        "receive() external payable { let data = msg.data; }",
        "contract.barchan:2:41: `receive` runs only for empty calldata, so it has no `msg.data`",
    ),
    (
        "receive() external payable { } receive() external payable { }",
        r#"contract.barchan:2:32: `receive` is already declared, and functions cannot be overloaded
  contract.barchan:2:1: the other declaration"#,
    ),
    (
        "receive() external payable { } fn receive() external { }",
        r#"contract.barchan:2:35: `receive` is already declared, and functions cannot be overloaded
  contract.barchan:2:1: the other declaration"#,
    ),
    ("fallback() { }", "contract.barchan:2:1: `fallback` must be `external`"),
    ("fallback() internal payable { }", "contract.barchan:2:1: `fallback` must be `external`"),
    ("fallback() public { }", "contract.barchan:2:1: `fallback` must be `external`"),
    (
        "fallback() external view { }",
        "contract.barchan:2:1: `fallback` can be `payable`, and no other mutability applies to it",
    ),
    (
        "fallback(a: bytes) external { }",
        "contract.barchan:2:1: `fallback` takes and returns nothing, or takes one `bytes` and returns one `bytes`",
    ),
    (
        r#"fallback() external -> bytes { return ""; }"#,
        "contract.barchan:2:1: `fallback` takes and returns nothing, or takes one `bytes` and returns one `bytes`",
    ),
    (
        "fallback(a: string) external -> string { return a; }",
        "contract.barchan:2:1: `fallback` takes and returns nothing, or takes one `bytes` and returns one `bytes`",
    ),
    (
        "fallback(a: bytes, b: bytes) external -> bytes { return a; }",
        "contract.barchan:2:1: `fallback` takes and returns nothing, or takes one `bytes` and returns one `bytes`",
    ),
    ("fallback(a: bytes) external -> bytes { }", "contract.barchan:2:1: `fallback` must return a value on every path"),
    (
        "storage a: uint8; storage b: uint8 at 0;",
        r#"contract.barchan:2:19: `b` and `a` have the same slot, 0
  contract.barchan:2:1: the other field"#,
    ),
    (
        "storage b: uint8 at 1; storage a: uint8; storage c: uint8;",
        r#"contract.barchan:2:42: `c` and `b` have the same slot, 1
  contract.barchan:2:1: the other field"#,
    ),
    (
        "storage a: uint8 at 5; storage b: address => bool at 0x0000000000000000000000000000000000000000000000000000000000000005;",
        r#"contract.barchan:2:24: `b` and `a` have the same slot, 5
  contract.barchan:2:1: the other field"#,
    ),
    ("storage a: uint8 at -1;", "contract.barchan:2:21: `-1` does not fit `uint256`, whose least is 0"),
    (
        "storage a: uint8 at 1 << 256;",
        "contract.barchan:2:21: `115792089237316195423570985008687907853269984665640564039457584007913129639936` does not fit `uint256`, whose greatest is 115792089237316195423570985008687907853269984665640564039457584007913129639935",
    ),
    ("storage a: uint8 at uint8(1);", "contract.barchan:2:21: a slot is a `uint256` or `bytes32`, not `uint8`"),
    ("storage a: uint8 at true;", "contract.barchan:2:21: a slot is a `uint256` or `bytes32`, not `bool`"),
    (r#"storage a: uint8 at "slot";"#, "contract.barchan:2:21: this is not a constant expression"),
    (
        "storage a: uint8; storage b: uint8 at a;",
        "contract.barchan:2:39: a constant expression cannot depend on a call or on state",
    ),
    (
        "storage a: uint8 at bytes4(0x12345678);",
        "contract.barchan:2:21: a slot is a `uint256` or `bytes32`, not `bytes4`",
    ),
    (
        "fn f(t: bool) external -> uint8 { try this.g() { return 1; } catch { } } fn g() external { }",
        "contract.barchan:2:4: `f` must return a value on every path",
    ),
    (
        "fn f(t: bool) external -> uint8 { try this.g() { } catch { return 1; } } fn g() external { }",
        "contract.barchan:2:4: `f` must return a value on every path",
    ),
    (
        "fn f(t: bool) external -> uint8 { try this.g() { return 1; } catch Error(r) { } catch { return 2; } } fn g() external { }",
        "contract.barchan:2:4: `f` must return a value on every path",
    ),
    (
        "fn f(a: C) external { } fn f(a: address) external { }",
        r#"contract.barchan:2:28: `f` is already declared, and functions cannot be overloaded
  contract.barchan:2:4: the other declaration"#,
    ),
    (
        "fn f(x: uint8) external { let caller_: address payable = caller; }",
        "contract.barchan:2:48: expected `=`, found the keyword `payable`; any `address` can be sent value",
    ),
];

/// Whole programs. A line `--- path` starts another file.
pub const FILES: &[(&str, &str)] = &[
    (
        "abstract contract A { fn f() external payable virtual { } } contract C is A { fn f() external override { } }",
        r#"contract.barchan:1:82: `f` overrides a function that is `payable`
  contract.barchan:1:26: `A` defines it here"#,
    ),
    (
        "abstract contract A { fn f() external payable virtual { } } contract C is A { fn f() external view override { } }",
        r#"contract.barchan:1:82: `f` overrides a function that is `payable`
  contract.barchan:1:26: `A` defines it here"#,
    ),
    (
        "abstract contract A { fn f() external virtual { } } contract C is A { fn f() external payable override { } }",
        r#"contract.barchan:1:74: `f` overrides a function that is `nonpayable`
  contract.barchan:1:26: `A` defines it here"#,
    ),
    (
        "interface I { fn f() external view; } contract C is I { fn f() external payable { } }",
        r#"contract.barchan:1:60: `f` overrides a function that is `view`
  contract.barchan:1:18: `I` defines it here"#,
    ),
    (
        "interface I { fn f() external payable; } contract C is I { fn f() external { } }",
        r#"contract.barchan:1:63: `f` overrides a function that is `payable`
  contract.barchan:1:18: `I` defines it here"#,
    ),
    (
        "interface I { receive() external payable; } contract C { }",
        "contract.barchan:1:15: `receive` is not part of an interface",
    ),
    (
        "interface I { fallback() external; } contract C { }",
        "contract.barchan:1:15: `fallback` is not part of an interface",
    ),
    (
        "abstract contract A { receive() external payable virtual { } } contract C is A { receive() external payable { } }",
        r#"contract.barchan:1:82: `receive` needs `override`
  contract.barchan:1:23: `A` defines it here"#,
    ),
    (
        "abstract contract A { receive() external payable { } } contract C is A { receive() external payable override { } }",
        r#"contract.barchan:1:74: `receive` overrides a function that is not `virtual`
  contract.barchan:1:23: `A` defines it here"#,
    ),
    (
        "abstract contract A { receive() external payable virtual; } contract C is A { }",
        r#"contract.barchan:1:70: `C` must implement `receive`
  contract.barchan:1:23: `A` declares it here"#,
    ),
    (
        "abstract contract A { receive() external payable; } contract C { }",
        "contract.barchan:1:23: `receive` has no body, so it must be `virtual`",
    ),
    (
        "abstract contract A { fallback() external virtual { } } contract C is A { fallback(a: bytes) external override -> bytes { return a; } }",
        r#"contract.barchan:1:75: `fallback` must repeat the signature that it overrides
  contract.barchan:1:23: `A` defines it here"#,
    ),
    (
        "abstract contract A { fallback() external virtual { } } contract C is A { fallback() external payable override { } }",
        r#"contract.barchan:1:75: `fallback` overrides a function that is `nonpayable`
  contract.barchan:1:23: `A` defines it here"#,
    ),
    (
        "abstract contract A { fallback() external virtual { } } abstract contract B { fallback() external virtual { } } contract C is A, B { }",
        r#"contract.barchan:1:122: `C` inherits `fallback` from `A` and `B`; it must override it with `override(A, B)`
  contract.barchan:1:23: `A` defines it here
  contract.barchan:1:79: `B` defines it here"#,
    ),
    (
        "contract C is D { } contract D { }",
        r#"contract.barchan:1:30: a program deploys one contract; one that it creates goes in a file of its own
  contract.barchan:1:10: the first contract"#,
    ),
    (
        r#"import { D } from "d.barchan"; contract C is D { }
--- d.barchan
contract D { }"#,
        r#"contract.barchan:1:46: `D` is not abstract, so nothing can inherit from it
  d.barchan:1:10: declared here"#,
    ),
    (
        r#"import { D } from "d.barchan"; contract C { }
--- d.barchan
contract D { fn f() external { nope(); } }"#,
        "d.barchan:1:32: unknown name `nope`",
    ),
    (
        r#"import { D } from "d.barchan"; contract C { fn f() external { new D{value: 1}(); } }
--- d.barchan
abstract contract B { constructor() payable { } } contract D is B { }"#,
        "contract.barchan:1:69: the constructor of `D` is not `payable`, so it takes no value",
    ),
    (
        r#"import { D } from "d.barchan"; contract C { fn f() external { new D(); } }
--- d.barchan
contract D { storage a: bool; storage b: bool at 0; }"#,
        r#"d.barchan:1:31: `b` and `a` have the same slot, 0
  d.barchan:1:14: the other field"#,
    ),
    (
        "interface I { error E(); } interface J { error E(); } contract C is I, J { }",
        r#"contract.barchan:1:64: `C` inherits two declarations of `E`
  contract.barchan:1:21: an error here
  contract.barchan:1:48: an error here"#,
    ),
    (
        "interface I { error E(); } contract C is I { error E(); }",
        r#"contract.barchan:1:52: `E` is already declared
  contract.barchan:1:21: the other declaration"#,
    ),
    (
        "error E(); contract C { error E(); }",
        r#"contract.barchan:1:31: `E` is already declared
  contract.barchan:1:7: the other declaration"#,
    ),
    (
        "library L { error E(a: uint8); } contract C { fn f() external { revert E(1); } }",
        "contract.barchan:1:72: unknown name `E`",
    ),
    (
        "library L { error E(a: uint8); } contract C { fn f() external { revert L.F(1); } }",
        r#"contract.barchan:1:74: `L` has no member `F`
  contract.barchan:1:9: `L` is declared here"#,
    ),
    (
        "fn f() { this.g(); } contract C { fn g() external { } }",
        "contract.barchan:1:15: `address` has no function `g`; convert it to an interface first, as in `IToken(token).transfer(to, 1)`",
    ),
    (
        r#"library L { fn f(a: address) view { a.call(""); } } contract C { }"#,
        "contract.barchan:1:39: `f` is `view` but makes a `call`",
    ),
    (
        "library L { receive() external payable { } } contract C { }",
        "contract.barchan:1:13: expected `const`, `struct`, `enum`, `error`, `fn` or `}` in a library, found `receive`",
    ),
    (
        "abstract contract A { storage a: uint8; } contract C is A { storage b: uint8 at 0; }",
        r#"contract.barchan:1:61: `b` and `a` have the same slot, 0
  contract.barchan:1:23: the other field"#,
    ),
    (
        "abstract contract A { constructor(s: string) { } } contract C is A { constructor() A(5) { } }",
        "contract.barchan:1:86: expected `string`, found an integer",
    ),
    (
        "interface I { fn collate_propagate_storage(a: bytes16) external; fn burn(x: uint256) external; } abstract contract A is I { fn collate_propagate_storage(a: bytes16) external { } } contract C is A { fn burn(x: uint256) external { } }",
        r#"contract.barchan:1:128: `collate_propagate_storage` and `burn` have the same selector
  contract.barchan:1:202: both are 0x42966c68"#,
    ),
    (
        "interface I { fn f(a: I) external; } contract C is I { fn f(a: address) external { } }",
        r#"contract.barchan:1:59: `f` must repeat the signature that it overrides
  contract.barchan:1:18: `I` defines it here"#,
    ),
];
