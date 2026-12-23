//! Immutables, compared with Solidity: in every value type, through inheritance, in created contracts and behind a
//! proxy. The two programs also show that nothing but the immutables differs in the deployed code.

use std::fmt::Write;

use num_bigint::BigUint;

use barchan::lang::publish::blank;
use barchan::tools::solc::{Compiled, Profile};
use barchan::word::to_word;

use crate::big;
use crate::evm::{A, World, at, barchan_text, compare, number, sides, solidity_text, w};

const LEAF: &str = "contract Leaf {
    immutable public x: uint256;
    immutable maker: address;
    storage public writes: uint256;
    constructor(v: uint256) payable { require(v != 13); x = v; maker = caller; }
    fn get() external view -> (uint256, address, uint256) { return (x, maker, writes); }
    fn bump() external { writes += x; }
}";

const TREE: &str = "import { Leaf } from \"leaf.barchan\";
enum Mode { Off, On, Auto }
interface IOwned { fn owner() external view -> address; }
abstract contract Owned is IOwned {
    immutable public override owner: address;
    immutable private x: uint8;
    immutable late: int64;
    constructor(start: uint8) { owner = caller; x = start; }
    fn base() internal view -> (address, uint8, int64) { return (owner, x, late); }
}
contract Tree is Owned layout packed {
    immutable x: uint256;
    immutable mode: Mode;
    immutable mark: bytes3;
    immutable flag: bool;
    immutable first: Leaf;
    immutable unset: int16;
    immutable public total: uint128;
    storage public seen: uint256;
    storage public before: uint256;
    constructor(n: uint256, m: Mode, k: bytes3) payable Owned(uint8(n % 256)) {
        before = sum();
        x = n;
        mode = m;
        mark = k;
        flag = n > 5;
        for i in 0..n % 8 { total += uint128(i); }
        if n % 2 == 0 { late = -7; } else { (late, total) = (int64(5), total * 2); }
        if n == 9 { delete x; }
        first = new Leaf{value: 1}(n);
        seen = sum();
    }
    fn sum() internal view -> uint256 { return x + uint256(total) + uint256(uint8(mode)); }
    fn all() external view -> (uint256, Mode, bytes3, bool, address, int16, uint128) {
        return (x, mode, mark, flag, address(first), unset, total);
    }
    fn bases() external view -> (address, uint8, int64) { return base(); }
    fn grow(v: uint256) external -> (uint256, address, bool) {
        let leaf = new Leaf(v);
        leaf.bump();
        return (first.x() * 100 + leaf.x() + leaf.writes(), address(leaf), address(leaf).codehash == address(first).codehash);
    }
}";

const REFERENCE: &str = "contract Leaf {
    uint256 immutable public x;
    address immutable maker;
    uint256 public writes;
    constructor(uint256 v) payable { require(v != 13); x = v; maker = msg.sender; }
    function get() external view returns (uint256, address, uint256) { return (x, maker, writes); }
    function bump() external { writes += x; }
}
enum Mode { Off, On, Auto }
interface IOwned { function owner() external view returns (address); }
abstract contract Owned is IOwned {
    address immutable public override owner;
    uint8 immutable private x;
    int64 immutable late;
    constructor(uint8 start) { owner = msg.sender; x = start; }
    function base() internal view returns (address, uint8, int64) { return (owner, x, late); }
}
contract Tree is Owned {
    uint256 immutable x;
    Mode immutable mode;
    bytes3 immutable mark;
    bool immutable flag;
    Leaf immutable first;
    int16 immutable unset;
    uint128 immutable public total;
    uint256 public seen;
    uint256 public before;
    constructor(uint256 n, Mode m, bytes3 k) payable Owned(uint8(n % 256)) {
        before = sum();
        x = n;
        mode = m;
        mark = k;
        flag = n > 5;
        for (uint256 i = 0; i < n % 8; i++) { total += uint128(i); }
        if (n % 2 == 0) { late = -7; } else { (late, total) = (int64(5), total * 2); }
        if (n == 9) { delete x; }
        first = new Leaf{value: 1}(n);
        seen = sum();
    }
    function sum() internal view returns (uint256) { return x + uint256(total) + uint256(uint8(mode)); }
    function all() external view returns (uint256, Mode, bytes3, bool, address, int16, uint128) {
        return (x, mode, mark, flag, address(first), unset, total);
    }
    function bases() external view returns (address, uint8, int64) { return base(); }
    function grow(uint256 v) external returns (uint256, address, bool) {
        Leaf leaf = new Leaf(v);
        leaf.bump();
        return (first.x() * 100 + leaf.x() + leaf.writes(), address(leaf), address(leaf).codehash == address(first).codehash);
    }
}";

fn mark() -> A {
    A::W(BigUint::from(0x00ab_cdefu32) << 232u32)
}

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn immutables_of_every_type_match() {
    let sides = sides(
        |p| barchan_text(&[("contract.barchan", TREE), ("leaf.barchan", LEAF)], p),
        |p| solidity_text(REFERENCE, "Tree", p),
    );
    compare(&sides, |world, code: &Compiled| {
        for n in [0, 1, 6, 7, 9, 255, 300] {
            let tree = world.create(&code.creation, &[w(n), w(n % 3), mark()], 5).unwrap();
            let installed = world.code(&tree);
            assert_ne!(installed, code.runtime, "{}: the owner is never zero", world.name);
            assert_eq!(blank(&code.immutables, &installed), code.runtime, "{}", world.name);
            for getter in ["all()", "bases()", "owner()", "total()", "seen()", "before()"] {
                world.good(&tree, getter, &[], 0);
            }
            for v in [n, n + 1] {
                world.good(&tree, "grow(uint256)", &[w(v)], 0);
            }
            world.bad(&tree, "grow(uint256)", &[w(13)], 0);
            world.state(&tree, &[]);
        }
        // The constructor of the created contract refuses, an argument is no `Mode`, and nothing pays for the leaf.
        for (n, mode, value) in [(13, 0, 5), (1, 3, 5), (1, 1, 0)] {
            assert!(world.create(&code.creation, &[w(n), w(mode), mark()], value).is_none(), "{}", world.name);
        }
    });
}

/// A delegated call runs the code of the implementation, and so sees its immutables and not those of the proxy.
#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn a_proxy_reads_the_immutables_of_its_implementation() {
    let implementation = (
        "contract Logic { storage kept: uint256; immutable fee: uint256; immutable self: address;
            constructor(f: uint256) { fee = f; self = address(this); }
            fn run(v: uint256) external -> (uint256, address, bool) { kept += v * fee; return (kept, self, self == address(this)); } }",
        "contract Logic { uint256 kept; uint256 immutable fee; address immutable self;
            constructor(uint256 f) { fee = f; self = address(this); }
            function run(uint256 v) external returns (uint256, address, bool) { kept += v * fee; return (kept, self, self == address(this)); } }",
    );
    let proxy = (
        "contract Proxy { storage kept: uint256; immutable logic: address; immutable fee: uint256;
            constructor(l: address) { logic = l; fee = 1000; }
            fn own() external view -> uint256 { return fee; }
            fallback(input: bytes) external -> bytes { let (ok, out) = logic.delegatecall(input); require(ok); return out; } }",
        "contract Proxy { uint256 kept; address immutable logic; uint256 immutable fee;
            constructor(address l) { logic = l; fee = 1000; }
            function own() external view returns (uint256) { return fee; }
            fallback(bytes calldata input) external returns (bytes memory) { (bool ok, bytes memory out) = logic.delegatecall(input); require(ok); return out; } }",
    );
    let build = |p: Profile| [implementation.0, proxy.0].map(|s| barchan_text(&[("contract.barchan", s)], p));
    let reference =
        |p: Profile| [("Logic", implementation.1), ("Proxy", proxy.1)].map(|(name, s)| solidity_text(s, name, p));
    let sides = sides(build, reference);
    compare(&sides, |world, [logic, proxy]| {
        let logics = [3, 11].map(|fee| world.create(&logic.creation, &[w(fee)], 0).unwrap());
        for logic in &logics {
            let front = world.create(&proxy.creation, &[at(logic)], 0).unwrap();
            for v in [1, 2] {
                world.good(&front, "run(uint256)", &[w(v)], 0);
                world.good(logic, "run(uint256)", &[w(v + 5)], 0);
            }
            assert_eq!(world.read(&front, "run(uint256)", &[w(0)])[32..64], to_word(&number(logic)), "{}", world.name);
            world.good(&front, "own()", &[], 0);
            world.state(&front, &[]);
        }
    });
}

/// solc says where the immutables are only for a runtime that is alone in its creation code, so `solc::compile` finds
/// them in another way when the constructor creates a contract. Both ways have to agree with the deployed code.
#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn the_places_are_known_whatever_the_constructor_creates() {
    let source = |creates: &str| {
        let mut fields = String::new();
        for i in 0..5 {
            write!(fields, "immutable public i{i}: uint256; ").unwrap();
        }
        format!(
            "import {{ Leaf }} from \"leaf.barchan\";
            contract Root {{
                {fields}
                constructor() payable {{ {creates} i0 = 1; i1 = 2; i2 = 3; i3 = 4; }}
                fn sum() external view -> uint256 {{ return i0 + i1 * i1 + i2; }}
                fn grow() external -> address {{ return address(new Leaf(i3)); }}
            }}"
        )
    };
    for profile in Profile::ALL {
        for creates in ["", "let _leaf = new Leaf(1);"] {
            let files = [("contract.barchan", &*source(creates)), ("leaf.barchan", LEAF)];
            let code = barchan_text(&files, profile);
            let names: Vec<&String> = code.immutables.keys().collect();
            assert_eq!(names, ["Root.i0", "Root.i1", "Root.i2", "Root.i3", "Root.i4"], "{profile} {creates}");
            let mut world = World::new(profile.to_string());
            let root = world.create(&code.creation, &[], 0).unwrap();
            let installed = world.code(&root);
            for ((name, places), value) in code.immutables.iter().zip([1usize, 2, 3, 4, 0]) {
                assert!(!places.is_empty(), "{name}");
                for &at in places {
                    assert_eq!(installed[at..at + 32], to_word(&big(value)), "{profile} {creates}: {name} at {at}");
                }
            }
            assert_eq!(blank(&code.immutables, &installed), code.runtime, "{profile} {creates}");
        }
    }
}
