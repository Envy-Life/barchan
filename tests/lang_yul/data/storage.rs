//! Storage at Solidity's locations.

use super::*;

const CALLS: &[&str] = &[
    "set_a(uint128)",
    "set_b(uint64)",
    "set_c(int8)",
    "set_d(bool)",
    "set_e(bytes2)",
    "set_f(address)",
    "set_kind(k)",
    "set_g(int72)",
    "set_lone(uint8)",
    "add_b(uint64)",
    "sub_c(int8)",
    "swap(uint128,uint64)",
    "delete_words()",
    "set_small(SMALL)",
    "set_small_e(bytes3)",
    "set_small_b(int16)",
    "get_small()",
    "delete_small()",
    "set_row(ROW)",
    "get_row()",
    "delete_row()",
    "set_pair(i,int128)",
    "get_pair()",
    "set_words(uint16[])",
    "get_words()",
    "push_words(uint16)",
    "grow_words()",
    "pop_words()",
    "set_word(i,uint16)",
    "add_word(i,uint16)",
    "delete_word(i)",
    "delete_all_words()",
    "count_words()",
    "set_fixed(int24[11])",
    "get_fixed()",
    "set_fixed_at(i,int24)",
    "delete_fixed()",
    "set_ends(bytes5[7])",
    "get_ends()",
    "set_hosts(address[])",
    "get_hosts()",
    "push_host(address)",
    "pop_host()",
    "set_rows(ROW[])",
    "get_rows()",
    "push_row(ROW)",
    "push_row(ROW)",
    "grow_rows()",
    "pop_row()",
    "delete_rows()",
    "delete_row_at(i)",
    "set_row_tag(i,i,uint16)",
    "push_row_tag(i,uint16)",
    "set_row_name(i,string)",
    "copy_row(i,i)",
    "set_bag(w,SMALL)",
    "set_bag_a(w,uint8)",
    "delete_bag(w)",
    "set_note(string,bytes)",
    "get_note(string)",
    "delete_note(string)",
    "set_grid(uint8[][])",
    "get_grid()",
    "push_grid(uint8[])",
    "pop_grid()",
    "set_grid_at(i,i,uint8)",
    "set_grid_row(i,uint8[])",
    "set_pairs(uint256[2][])",
    "get_pairs()",
    "set_pairs_at(i,i,uint256)",
    "pop_pairs()",
    "set_text(string)",
    "set_text(string)",
    "get_text()",
    "text_length()",
    "delete_text()",
    "set_names(string[])",
    "get_names()",
    "push_name(string)",
    "pop_name()",
    "delete_names()",
    "fill_book(w,uint256,ROW)",
    "delete_book()",
    "seen(w)",
    "fill_books(i,w,ROW)",
    "delete_books(i)",
    "seen_in(i,w)",
    "set_flags(bool[40][2])",
    "set_flag(i,i,bool)",
    "get_flags()",
    "delete_flag_row(i)",
    "set_deep(bytes4,uint8,int16)",
    "passing(uint64,address,int32)",
    "a()",
    "b()",
    "c()",
    "d()",
    "e()",
    "f()",
    "kind()",
    "g()",
    "whole()",
    "small()",
    "row()",
    "words(i)",
    "table(i)",
    "rows(i)",
    "bag(w)",
    "notes(string)",
    "grid(i,i)",
    "pairs(i,i)",
    "text()",
    "book()",
    "books(i)",
    "lone()",
    "names(i)",
    "flags(i,i)",
    "deep(bytes4,uint8)",
    "hosts(i)",
    "ends(i)",
];

fn spelled(call: &str) -> String {
    call.replace("ROW", "(uint64,SMALL,string,uint16[],w,int128[3])").replace("SMALL", "(uint8,int16,w,bool,bytes3,k)")
}

fn store() -> Twins {
    Twins::new(&file("store.barchan"), &file("store.sol"), "Store", &[])
}

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn random_calls_leave_the_same_storage() {
    let ended = seeded("random_calls_leave_the_same_storage", 6, |seed| {
        let (twins, mut rng) = (store(), Rng::seeded(seed));
        let mut returned = 0;
        for _ in 0..200 {
            let call = spelled(rng.pick::<&str>(CALLS));
            let data = random_call(&call, &mut rng);
            let what = format!("script {seed}: {call} 0x{}", hex::encode(&data));
            returned += usize::from(matches!(twins.send(&what, &data).0, Outcome::Returned(_)));
        }
        returned
    });
    println!("{} calls, {} returned", 200 * ended.len(), ended.iter().sum::<usize>());
}

fn small(a: usize, bb: i64, who: usize) -> V {
    V::T(vec![n(a), i(bb), n(who), n(1), left(&[0xaa, 0xbb, 0xcc]), n(2)])
}

fn row(id: usize, name: &[u8], tags: &[usize]) -> V {
    let tags = if tags.is_empty() { V::Empty } else { V::L(tags.iter().map(|t| n(*t)).collect()) };
    V::T(vec![n(id), small(1, -2, 3), b(name), tags, n(0x77), V::T(vec![i(-1), n(5), n(6)])])
}

/// A word from its bytes, most significant first, with zeros before them.
fn low(hex_text: &str) -> [u8; 32] {
    to_word(&BigUint::parse_bytes(hex_text.replace('_', "").as_bytes(), 16).unwrap())
}

const SMALL: &str = "(uint8,int16,w,bool,bytes3,k)";
const ROW: &str = "(uint64,(uint8,int16,w,bool,bytes3,k),string,uint16[],w,int128[3])";

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn values_are_at_hand_derived_slots() {
    let twins = store();
    let zero = [0; 32];
    // Slot 0 holds, from the least significant byte: a (16), b (8), c, d, e (2). Slot 1: f (20), kind, g (9).
    twins.good("set_a(uint128)", &[n(0xa1)]);
    twins.good("set_b(uint64)", &[n(0xb2)]);
    twins.good("set_c(int8)", &[i(-2)]);
    twins.good("set_d(bool)", &[n(1)]);
    twins.good("set_e(bytes2)", &[left(&[0xe1, 0xe2])]);
    let first = "e1e2_01_fe_00000000000000b2_000000000000000000000000000000a1";
    assert_eq!(twins.slot(&big(0)), low(first));
    twins.good("set_c(int8)", &[i(3)]);
    assert_eq!(twins.slot(&big(0)), low(&first.replace("_fe_", "_03_")));
    twins.good("set_f(address)", &[n(0xf0f0)]);
    twins.good("set_g(int72)", &[i(-1)]);
    twins.good("set_kind(k)", &[n(2)]);
    assert_eq!(twins.slot(&big(1)), low("ffffffffffffffffff_02_000000000000000000000000000000000000f0f0"));

    // A mapping's entry is at keccak256(key . slot), and a string key is hashed as it is.
    let bag = hash(&[&to_word(&big(0x1001)), &to_word(&big(15))]);
    twins.good(&format!("set_bag(w,{SMALL})"), &[n(0x1001), small(9, -1, 0x55)]);
    let word = "02_aabbcc_01_0000000000000000000000000000000000000055_ffff_09";
    assert_eq!(twins.slot(&bag), low(word));
    let note = hash(&[b"key", &to_word(&big(16))]);
    twins.good("set_note(string,bytes)", &[b("key"), b([7; 40])]);
    assert_eq!(twins.slot(&note), to_word(&big(81)));
    assert_eq!(twins.slot(&(data(&note) + 1u8))[..9], [7, 7, 7, 7, 7, 7, 7, 7, 0]);

    // A row takes seven slots, so the third field of the second row is at 7 + 2.
    twins.good(&format!("push_row({ROW})"), &[row(1, b"one", &[])]);
    twins.good(&format!("push_row({ROW})"), &[row(2, b"a name that takes more than 31 bytes", &[1, 2, 3])]);
    let name = data(&big(14)) + 9u8;
    assert_eq!(twins.slot(&name), to_word(&big(2 * 36 + 1)));
    assert_eq!(&twins.slot(&(data(&name) + 1u8))[..5], b"ytes\0");
    assert_eq!(twins.slot(&data(&(&name + 1u8))), low("0003_0002_0001"));
    twins.good("pop_row()", &[]);
    for slot in [name.clone(), data(&name), data(&name) + 1u8, &name + 1u8, data(&(&name + 1u8))] {
        assert_eq!(twins.slot(&slot), zero);
    }

    // `[[uint8]]`: the length of row 1 is at data + 1, and its elements at keccak256 of that.
    twins.good("set_grid(uint8[][])", &[V::L(vec![V::L(vec![n(1)]), V::L((0..33).map(n).collect())])]);
    let inner = data(&big(17)) + 1u8;
    assert_eq!(twins.slot(&inner), to_word(&big(33)));
    assert_eq!(twins.slot(&(data(&inner) + 1u8)), to_word(&big(32)));
    twins.good("set_grid_row(i,uint8[])", &[n(1), V::L(vec![n(4)])]);
    assert_eq!(twins.slot(&(data(&inner) + 1u8)), zero);
    assert_eq!(twins.slot(&data(&inner)), to_word(&big(4)));
}

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn a_string_that_shrinks_leaves_no_data() {
    let twins = store();
    let text = data(&big(19));
    let long = b"thirty-four bytes, so two slots ..";
    twins.good("set_text(string)", &[b("short")]);
    twins.good("set_text(string)", &[b(long)]);
    assert_eq!(twins.slot(&big(19)), to_word(&big(69)));
    assert_eq!(twins.slot(&text), long[..32]);
    assert_eq!(twins.slot(&(&text + 1u8))[..3], [b'.', b'.', 0]);
    twins.good("set_text(string)", &[b("short")]);
    assert_eq!(twins.slot(&text), [0; 32]);
    assert_eq!(twins.slot(&(&text + 1u8)), [0; 32]);
    assert_eq!(&twins.slot(&big(19))[..6], b"short\0");
    assert_eq!(twins.slot(&big(19))[31], 10);
    for len in [0, 1, 31, 32, 33, 64, 65, 95, 31, 96, 64, 33, 32, 0] {
        twins.good("set_text(string)", &[b(vec![b'x'; len])]);
        assert_eq!(twins.good("text_length()", &[]), to_word(&big(len)));
        for k in 0..4usize {
            let used = len > 31 && 32 * k < len;
            assert_eq!(twins.slot(&(&text + k)) != [0; 32], used, "{len} bytes, slot {k}");
        }
    }
}

/// The slot after the last one is slot 0, so the end of each array here is less than its start. solc refuses a contract
/// that reaches the last slot, so there is no twin.
#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn arrays_that_end_at_the_last_slot_are_cleared() {
    let source = "struct P { a: uint256, small: [uint8; 33] }
        contract Last layout packed at 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff3 {
            storage x: uint256;
            storage rows: [[P; 2]; 2];
            fn fill(p: P) external { x = 1; rows = [[p, p], [p, p]]; }
            fn wipe_row(i: uint256) external { delete rows[i]; }
            fn wipe() external { delete rows; }
        }";
    let node = Node::start(&tools().1).unwrap();
    for profile in Profile::ALL {
        let (object, yul) = yul_for(source, profile);
        let code = solc::compile(&tools().0, "program.yul", &object, &yul, profile).unwrap();
        let (at, _) = node.deploy(&code.creation).unwrap();
        let send = |signature: &str, args: &[V]| {
            assert!(node.transact(&at, &calldata(signature, args), 0).unwrap().success, "{profile}: {signature}");
        };
        // The slots that are not 0, counted back from the end of storage.
        let left = || -> Vec<usize> {
            let slot = |back: usize| to_word(&((BigUint::from(1u8) << 256u32) - back));
            (1..=13).filter(|back| node.storage_word(&at, &slot(*back)).unwrap() != [0; 32]).collect()
        };
        let p = V::T(vec![n(2), V::T((1..34).map(n).collect())]);
        send("fill((uint256,uint8[33]))", std::slice::from_ref(&p));
        assert_eq!(left(), (1..=13).collect::<Vec<_>>(), "{profile}");
        send("wipe_row(uint256)", &[n(1)]);
        assert_eq!(left(), (7..=13).collect::<Vec<_>>(), "{profile}");
        send("fill((uint256,uint8[33]))", &[p]);
        send("wipe()", &[]);
        assert_eq!(left(), [13], "{profile}");
    }
}

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn wrong_indexes_and_stored_words_fail_as_solidity_does() {
    let twins = store();
    twins.panics("pop_words()", &[], 0x31);
    twins.panics("pop_row()", &[], 0x31);
    twins.panics("set_word(i,uint16)", &[n(0), n(1)], 0x32);
    twins.panics("set_fixed_at(i,int24)", &[n(11), n(1)], 0x32);
    twins.panics("set_pair(i,int128)", &[n(3), n(1)], 0x32);
    twins.good("grow_words()", &[]);
    twins.panics("delete_word(i)", &[n(1)], 0x32);
    twins.bad("words(i)", &[n(1)], &[]);
    twins.bad("table(i)", &[n(11)], &[]);
    // A long form with a short length, and a short form with a long one.
    for word in [1, 2 * 31 + 1, 2 * 32, 0xfe] {
        twins.poke(&big(19), to_word(&big(word)));
        for call in ["get_text()", "text()", "text_length()", "delete_text()"] {
            twins.panics(call, &[], 0x22);
        }
        twins.panics("set_text(string)", &[b("new")], 0x22);
    }
    // Too long to load.
    twins.poke(&big(19), [0xff; 32]);
    // Solidity copies the bytes until it has no gas left.
    assert_eq!(twins.ours("get_text()", &[]), Outcome::Reverted(panic_data(0x41)));
    twins.poke(&big(11), [0xff; 32]);
    // Solidity's size of the copy wraps, so it returns a list of whatever is in memory.
    assert_eq!(twins.ours("get_words()", &[]), Outcome::Reverted(panic_data(0x41)));
    // Solidity's length wraps to zero.
    assert_eq!(twins.ours("push_words(uint16)", &[n(1)]), Outcome::Reverted(panic_data(0x41)));
    assert_eq!(twins.ours("grow_words()", &[]), Outcome::Reverted(panic_data(0x41)));
}

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn a_field_checks_and_changes_only_its_own_bytes() {
    let twins = store();
    let call = |name: &str| twins.ours(name, &[]);
    // `kind` is byte 20 of slot 1 and has three variants; `d` is byte 25 of slot 0. Solidity reads 7 as true.
    let mut word = [0; 32];
    word[31 - 20] = 3;
    twins.poke(&big(1), word);
    assert_eq!(call("kind()"), Outcome::Reverted(vec![]));
    assert_eq!(call("g()"), Outcome::Returned(vec![0; 32]));
    let mut word = [0; 32];
    word[31 - 25] = 7;
    twins.poke(&big(0), word);
    assert_eq!(call("d()"), Outcome::Reverted(vec![]));
    assert_eq!(call("a()"), Outcome::Returned(vec![0; 32]));
    // `lone` has slot 25 to itself, and what is above it is not part of it.
    twins.poke(&big(25), [0xee; 32]);
    assert_eq!(twins.good("lone()", &[]), to_word(&big(0xee)));
    twins.good("set_lone(uint8)", &[n(1)]);
    let mut left = [0xee; 32];
    left[31] = 1;
    assert_eq!(twins.slot(&big(25)), left);
}

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn deleting_a_struct_keeps_its_mapping() {
    let twins = store();
    twins.good(&format!("fill_book(w,uint256,{ROW})"), &[n(0x1000), n(5), row(1, &[b'n'; 50], &[1; 20])]);
    twins.good("delete_book()", &[]);
    assert_eq!(twins.good("seen(w)", &[n(0x1000)]), to_word(&big(1)));
    // Of all that was written, only the mapping's entry is left.
    let entry = hash(&[&to_word(&big(0x1000)), &to_word(&big(21))]);
    let written = twins.written.borrow().clone();
    let left: Vec<BigUint> =
        written.iter().map(|s| BigUint::from_bytes_be(s)).filter(|s| twins.slot(s) != [0; 32]).collect();
    assert_eq!(left, [entry]);
}

/// Each edit of the Yul breaks one rule, and the comparison must notice.
#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn mutants_differ_from_solidity() {
    let yul = yul_of(&file("store.barchan")).1;
    let edit = |from: &str, to: &str| edited(&yul, from, to);
    let set = "function set_uint64(slot, offset, value) {\n";
    let line = |yul: &str, start: &str| yul.lines().find(|l| l.contains(start)).unwrap().to_owned();
    let others = line(&yul[yul.find(set).unwrap_or_else(|| panic!("no set_uint64"))..], "let others");
    let mutants: Vec<Mutant> = vec![
        (
            "a wrong offset",
            edit("set_uint64(0, 16,", "set_uint64(0, 15,"),
            Box::new(|t| {
                t.good("set_b(uint64)", &[n(0x1234)]);
            }),
        ),
        (
            "a clobbered neighbour",
            edit(&others, "let others := 0"),
            Box::new(|t| {
                t.good("set_a(uint128)", &[n(1)]);
                t.good("set_b(uint64)", &[n(2)]);
            }),
        ),
        (
            "a missed clear",
            edit("clear_slots(add(to, kept)", "clear_slots(add(to, add(kept, 1))"),
            Box::new(|t| {
                t.good("set_text(string)", &[b([b'x'; 34])]);
                t.good("set_text(string)", &[b("short")]);
            }),
        ),
        (
            "a missed clear of an array",
            edit("if gt(old, count) {", "if gt(old, add(count, 32)) {"),
            Box::new(|t| {
                t.good("set_words(uint16[])", &[V::L((1..33).map(n).collect())]);
                t.good("set_words(uint16[])", &[V::L(vec![n(1)])]);
            }),
        ),
        (
            "a wrong element",
            edit("mul(index, size))\n", "mul(index, add(size, 1)))\n"),
            Box::new(|t| {
                t.good("set_pairs(uint256[2][])", &[V::L(vec![V::T(vec![n(1), n(2)]), V::T(vec![n(3), n(4)])])]);
                t.good("set_pairs_at(i,i,uint256)", &[n(1), n(1), n(9)]);
            }),
        ),
    ];
    all_caught("store", "Store", mutants);
}
