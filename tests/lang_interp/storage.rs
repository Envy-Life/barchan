//! RFC 0034: raw slots of packed, whole and transient storage, and every way to change a stored value.
//!
//! The slots come from Solidity's layout rules by hand, or from the frozen COMPAT cases.

use barchan::lang::interp::{Storage, World};

use super::*;

/// `keccak256` of the words 0, 1 and 2, as the frozen layout cases and the Solidity documentation have them.
const DATA_0: &str = "290decd9548b62a8d60345a988386fc84ba6bc95484008f6362f93160ef3e563";
const DATA_1: &str = "b10e2d527612073b26eecdfd717e6a320cf44b4afac2b0732d9fcbe2b7fa0cf6";
const DATA_2: &str = "405787fa12a823e0f2b7631cc41b3ba8828b3321ca811111fa75cd3aa3bb5ace";

/// The machine's nonzero slots, against `(slot, word)` pairs.
fn check_slots(m: &Machine, expected: &[(BigUint, BigUint)], what: &str) {
    let expected: Storage = expected.iter().map(|(slot, v)| (word(slot), word(v))).collect();
    let show = |s: &Storage| {
        s.iter().map(|(k, v)| format!("{} {}", hex::encode(k), hex::encode(v))).collect::<Vec<_>>().join("\n")
    };
    assert_eq!(show(m.storage()), show(&expected), "{what}");
}

fn ok(m: &mut Machine, name: &str, args: &[BigUint]) -> Vec<BigUint> {
    run(m, name, args).unwrap_or_else(|data| panic!("{name} reverted with 0x{}", hex::encode(data)))
}

/// Compares the storage that a frozen case expects after one of its steps.
fn check_case(m: &Machine, id: &str, step: usize) {
    let steps = compat_steps(id);
    let expected = steps[step]["expect"]["storage"]["C"].as_object().unwrap();
    assert!(!expected.is_empty());
    for (slot, expected) in expected {
        let slot: [u8; 32] = bytes_of(&slot.as_str().into()).try_into().unwrap();
        let got = m.storage().get(&slot).copied().unwrap_or_default();
        assert_eq!(hex::encode(got), hex::encode(bytes_of(expected)), "{id} step {step} slot {}", hex::encode(slot));
    }
}

const PACKED: &str = "enum Mode { Off, On, Auto }
contract T layout packed {
    storage a: uint128;
    storage b: int16;
    storage tag: bytes3;
    storage flag: bool;
    storage mode: Mode;
    storage owner: address;
    storage lone: int16;
    storage big: uint256;
    storage last: bytes3;
    fn set() external { a = 1; b = -2; tag = 0x112233; flag = true; mode = Mode.Auto; owner = address(uint160(5));
        lone = -3; last = 0x445566; }
    fn get() external view -> (uint128, int16, bytes3, bool, Mode, int16, bytes3) {
        return (a, b, tag, flag, mode, lone, last); }
    fn touch() external { b += 3; }
    fn drop_tag() external { delete tag; }
    fn read_flag() external view -> bool { return flag; }
    fn read_mode() external view -> Mode { return mode; }
    fn read_lone() external view -> int16 { return lone; }
}";

#[test]
fn packed_fields_share_slots_from_the_low_end() {
    let p = program(PACKED);
    let mut m = machine(&p);
    ok(&mut m, "T.set", &[]);
    // From the right: a, b, tag, flag, mode. `owner` needs 20 bytes, so it starts slot 1, which `lone` shares.
    let zeros = "0".repeat(31);
    let slot0 = |b: &str, tag: &str| hex(&format!("0201{tag}{b}{zeros}1"));
    let slot1 = hex(&format!("fffd{}5", "0".repeat(39)));
    let rest = [(n(1), slot1), (n(3), hex("445566"))];
    let slots = |first: BigUint| [vec![(n(0), first)], rest.to_vec()].concat();
    check_slots(&m, &slots(slot0("fffe", "112233")), "set");
    assert_eq!(ok(&mut m, "T.get", &[]), [n(1), int(-2), left("112233"), n(1), n(2), int(-3), left("445566")]);
    ok(&mut m, "T.touch", &[]);
    check_slots(&m, &slots(slot0("0001", "112233")), "a compound assignment keeps the neighbours");
    ok(&mut m, "T.drop_tag", &[]);
    check_slots(&m, &slots(slot0("0001", "000000")), "delete keeps the neighbours");
}

#[test]
fn a_noncanonical_packed_word_reverts_with_empty_data() {
    let p = program(PACKED);
    let mut m = machine(&p);
    // Byte 21 is `flag` and byte 22 `mode`. Everything else is dirty.
    let all = pow2(256) - 1u8;
    let slot = |mode: u32, flag: u32| {
        (all.clone() >> 184 << 184) + (n(mode.into()) << 176) + (n(flag.into()) << 168) + (pow2(168) - 1u8)
    };
    for (mode, flag, reads) in [(2, 1, [true, true]), (2, 2, [false, true]), (3, 0, [true, false])] {
        m.set_storage([0; 32], word(&slot(mode, flag)));
        assert_eq!(run(&mut m, "T.read_flag", &[]), if reads[0] { Ok(vec![n(flag.into())]) } else { Err(vec![]) });
        assert_eq!(run(&mut m, "T.read_mode", &[]), if reads[1] { Ok(vec![n(mode.into())]) } else { Err(vec![]) });
    }
    // `lone` ignores bytes that are not its own.
    m.set_storage(word(&n(1)), word(&all));
    assert_eq!(run(&mut m, "T.read_lone", &[]), Ok(vec![int(-1)]));
}

#[test]
fn whole_words_only_change_the_field_itself() {
    let p = program(
        "struct S { a: uint8, b: bytes2, c: int8 }
         contract T layout whole {
             storage x: int8;
             storage s: S;
             storage m: uint256 => bytes2;
             fn set() external { x = -1; s = S { a: 1, b: 0x0203, c: -4 }; m[0] = 0x0506; }
         }",
    );
    let mut m = machine(&p);
    ok(&mut m, "T.set", &[]);
    let entry = BigUint::from_bytes_be(&keccak256(&words(&[n(0), n(2)])));
    check_slots(&m, &[(n(0), int(-1)), (n(1), hex("fc020301")), (entry, left("0506"))], "set");
}

#[test]
fn strings_clear_what_they_no_longer_use() {
    let p = contract(
        "storage text: string;
         fn short() external { text = \"abc\"; }
         fn long() external { text = \"0123456789abcdef0123456789abcdefXY\"; }
         fn edge(k: uint256) external { text = string(b32(k)); }
         fn b32(k: uint256) internal pure -> bytes { let b: bytes = \"0123456789abcdef0123456789abcdef\"; return b[..k]; }
         fn get() external view -> string { return text; }
         fn len() external view -> uint256 { return text.length; }
         fn clear() external { delete text; }",
    );
    let mut m = machine(&p);
    let case = "contracts/storage-layout-string";
    for (step, name) in ["T.short", "T.long", "T.short"].iter().enumerate() {
        ok(&mut m, name, &[]);
        check_case(&m, case, step + 1);
        assert_eq!(m.storage().len(), if step == 1 { 3 } else { 1 });
    }
    let text = "3031323334353637383961626364656630313233343536373839616263646566";
    ok(&mut m, "T.edge", &[n(31)]);
    check_slots(&m, &[(n(0), hex(&format!("{}3e", &text[..62])))], "31 bytes stay in the slot");
    ok(&mut m, "T.edge", &[n(32)]);
    check_slots(&m, &[(n(0), n(65)), (hex(DATA_0), hex(text))], "32 bytes do not");
    assert_eq!(ok(&mut m, "T.get", &[]), [n(0x20), n(32), hex(text)]);
    ok(&mut m, "T.long", &[]);
    ok(&mut m, "T.clear", &[]);
    check_slots(&m, &[], "delete");
}

/// A long form with at most 31 bytes, and a short form with 32.
#[test]
fn a_corrupt_string_panics() {
    let p = contract(
        "storage text: string;
         fn get() external view -> string { return text; }
         fn len() external view -> uint256 { return text.length; }
         fn put() external { text = \"a\"; }
         fn clear() external { delete text; }",
    );
    let mut m = machine(&p);
    for corrupt in [1, 63, 64, 254] {
        m.set_storage([0; 32], word(&n(corrupt)));
        for name in ["T.get", "T.len", "T.put", "T.clear"] {
            assert_eq!(run(&mut m, name, &[]), Err(panics(0x22)), "{name} of {corrupt}");
        }
        assert_eq!(m.storage()[&[0; 32]], word(&n(corrupt)));
    }
    // The length needs no data. Memory cannot hold it.
    m.set_storage([0; 32], word(&(pow2(65) + 1u8)));
    assert_eq!(run(&mut m, "T.len", &[]), Ok(vec![pow2(64)]));
    assert_eq!(run(&mut m, "T.get", &[]), Err(panics(0x41)));
}

#[test]
fn dynamic_arrays_grow_shrink_and_clear() {
    let p = program(
        "contract T layout packed {
             storage wide: [uint256];
             storage narrow: [uint128];
             storage nested: [[uint24]];
             fn fill() external { wide.push(11); wide.push(12); narrow.push(1); narrow.push(2); narrow.push(3);
                 nested.push(); nested.push([0, 0, 0, 0, 0, 0, 0xabcdef]); }
             fn drop() external { wide.pop(); }
             fn pop_narrow() external { narrow.pop(); }
             fn set(k: uint256) external { narrow = [uint128(9); k]; }
             fn bare() external { narrow.push(); }
             fn bump(i: uint256) external { narrow[i] += 1; }
             fn at(i: uint256, j: uint256) external view -> uint24 { return nested[i][j]; }
             fn lens() external view -> (uint256, uint256, uint256) { return (wide.length, narrow.length, nested[1].length); }
             fn all() external view -> [[uint24]] { return nested; }
             fn wipe() external { delete nested; delete wide; delete narrow; }
         }",
    );
    let mut m = machine(&p);
    let case = "contracts/storage-layout-dynamic-array";
    ok(&mut m, "T.fill", &[]);
    check_case(&m, case, 1);
    assert_eq!(ok(&mut m, "T.lens", &[]), [n(2), n(3), n(7)]);
    assert_eq!(ok(&mut m, "T.at", &[n(1), n(6)]), [n(0xab_cdef)]);
    let head = [n(0x20), n(2), n(0x40), n(0x60), n(0), n(7)];
    assert_eq!(ok(&mut m, "T.all", &[]), [head.to_vec(), vec![n(0); 6], vec![n(0xab_cdef)]].concat());
    for (i, j) in [(n(0), n(0)), (n(1), n(7)), (n(2), n(0)), (pow2(255), n(0))] {
        assert_eq!(run(&mut m, "T.at", &[i, j]), Err(panics(INDEX)));
    }
    ok(&mut m, "T.drop", &[]);
    check_case(&m, case, 2);

    // Only the first data slot is left, and its upper half goes next.
    let narrow = |m: &Machine| {
        let at = |slot: BigUint| BigUint::from_bytes_be(&m.storage().get(&word(&slot)).copied().unwrap_or_default());
        [at(n(1)), at(hex(DATA_1)), at(hex(DATA_1) + 1u8), at(hex(DATA_1) + 2u8)]
    };
    let pair = |high: u8, low: u8| (n(high.into()) << 128) + low;
    ok(&mut m, "T.pop_narrow", &[]);
    assert_eq!(narrow(&m), [n(2), pair(2, 1), n(0), n(0)]);
    ok(&mut m, "T.pop_narrow", &[]);
    assert_eq!(narrow(&m), [n(1), n(1), n(0), n(0)]);
    ok(&mut m, "T.set", &[n(5)]);
    assert_eq!(narrow(&m), [n(5), pair(9, 9), pair(9, 9), n(9)]);
    ok(&mut m, "T.bump", &[n(3)]);
    assert_eq!(narrow(&m), [n(5), pair(9, 9), pair(10, 9), n(9)]);
    assert_eq!(run(&mut m, "T.bump", &[n(5)]), Err(panics(INDEX)));
    ok(&mut m, "T.set", &[n(1)]);
    assert_eq!(narrow(&m), [n(1), n(9), n(0), n(0)], "a shorter array clears its old elements");
    ok(&mut m, "T.bare", &[]);
    assert_eq!(narrow(&m), [n(2), n(9), n(0), n(0)]);
    ok(&mut m, "T.wipe", &[]);
    check_slots(&m, &[], "delete reaches the inner arrays");
    assert_eq!(run(&mut m, "T.drop", &[]), Err(panics(0x31)));

    // No list has 2^64 elements or more, so a word that says so is corrupt.
    m.set_storage(word(&n(1)), word(&pow2(64)));
    assert_eq!(run(&mut m, "T.bare", &[]), Err(panics(0x41)));
    assert!(matches!(m.call_function(ALICE, "T.wipe", &[]), Err(RunError::TooLong { .. })));
    // Shared constants of the hashes, so that a wrong one cannot hide.
    assert_eq!(hex(DATA_2), BigUint::from_bytes_be(&keccak256(&words(&[n(2)]))));
}

#[test]
fn structs_and_mappings_have_the_manual_s_slots() {
    let p = program(
        "struct S { a: uint16, b: uint16, c: uint256 }
         contract T layout packed {
             storage x: uint256;
             storage data: uint256 => uint256 => S;
             storage named: string => uint256;
             fn fill() external { data[4][9] = S { a: 1, b: 2, c: 3 }; named[\"key\"] = 4; }
             fn edit() external { data[4][9].b += 5; }
             fn get() external view -> S { return data[4][9]; }
         }",
    );
    let mut m = machine(&p);
    let case = "contracts/storage-layout-mapping-struct";
    ok(&mut m, "T.fill", &[]);
    check_case(&m, case, 1);
    assert_eq!(m.storage().len(), 3);
    ok(&mut m, "T.edit", &[]);
    assert_eq!(ok(&mut m, "T.get", &[]), [n(1), n(7), n(3)]);
}

const ROWS: &str =
    "struct Row { id: uint8, tags: [uint8; 2], note: string, xs: [uint16], seen: address => bool, end: bool }
contract T layout packed {
    storage public rows: [Row];
    storage public pair: [uint16; 2];
    storage public names: string => [uint8];
    fn fill() external {
        rows.push();
        rows[0].id = 7; rows[0].tags = [1, 2]; rows[0].note = \"0123456789abcdef0123456789abcdefXY\";
        rows[0].xs = [3, 4]; rows[0].seen[caller] = true; rows[0].end = true;
        pair[1] = 6; names[\"k\"].push(8);
    }
    fn wipe() external { delete rows[0]; }
    fn pop() external { rows.pop(); }
    fn seen() external view -> bool { return rows[0].seen[caller]; }
    fn again() external { rows.push(); }
}";

#[test]
fn delete_clears_everything_but_mappings() {
    let p = program(ROWS);
    let mut m = machine(&p);
    ok(&mut m, "T.fill", &[]);
    // The row at `DATA_0`: id, tags, note, xs, seen, end. An array starts a slot and so does what follows it.
    let row = hex(DATA_0);
    let hashed = |slot: &BigUint| BigUint::from_bytes_be(&keccak256(&word(slot)));
    let entry = |key: &[u8], slot: &BigUint| BigUint::from_bytes_be(&keccak256(&[key, &word(slot)].concat()));
    let note = hashed(&(row.clone() + 2u8));
    let seen = (entry(&word(&who(ALICE)), &(row.clone() + 4u8)), n(1));
    let others = [(n(1), n(6) << 16), (entry(b"k", &n(2)), n(1)), (hashed(&entry(b"k", &n(2))), n(8))];
    let filled = [
        (n(0), n(1)),
        (row.clone(), n(7)),
        (row.clone() + 1u8, n(0x0201)),
        (row.clone() + 2u8, n(69)),
        (note.clone(), hex("3031323334353637383961626364656630313233343536373839616263646566")),
        (note + 1u8, left("5859")),
        (row.clone() + 3u8, n(2)),
        (hashed(&(row.clone() + 3u8)), n(0x0004_0003)),
        seen.clone(),
        (row + 5u8, n(1)),
    ];
    check_slots(&m, &[filled.as_slice(), &others].concat(), "fill");
    let mut popped = m.clone();
    ok(&mut m, "T.wipe", &[]);
    check_slots(&m, &[&[(n(0), n(1)), seen.clone()], others.as_slice()].concat(), "delete");
    assert_eq!(ok(&mut m, "T.seen", &[]), [n(1)]);
    ok(&mut popped, "T.pop", &[]);
    check_slots(&popped, &[&[seen], others.as_slice()].concat(), "pop");
    ok(&mut popped, "T.again", &[]);
    assert_eq!(ok(&mut popped, "T.seen", &[]), [n(1)], "the entry shows again, as in Solidity");
}

/// A getter leaves out arrays and mappings, and an index out of range reverts with empty data.
#[test]
fn getters_run_as_entry_points() {
    let p = program(ROWS);
    let mut m = machine(&p);
    ok(&mut m, "T.fill", &[]);
    let mut get = |signature: &str, args: &[BigUint]| answer(m.call(ALICE, &encoded_call(signature, args)).unwrap());
    let note = [hex("3031323334353637383961626364656630313233343536373839616263646566"), left("5859")];
    assert_eq!(
        get("rows(uint256)", &[n(0)]),
        Ok([vec![n(7), n(0x60), n(1), n(34)], note.to_vec()].concat()),
        "id, note and end"
    );
    assert_eq!(get("rows(uint256)", &[n(1)]), Err(vec![]));
    assert_eq!(get("pair(uint256)", &[n(1)]), Ok(vec![n(6)]));
    assert_eq!(get("pair(uint256)", &[n(2)]), Err(vec![]));
    assert_eq!(get("names(string,uint256)", &[n(0x40), n(0), n(1), left("6b")]), Ok(vec![n(8)]));
    assert_eq!(get("names(string,uint256)", &[n(0x40), n(1), n(1), left("6b")]), Err(vec![]));
}

const TRANSIENT: &str = "contract T layout packed {
    storage persistent: uint256;
    storage transient lock: bool;
    storage transient signed: int16;
    storage transient value: uint256;
    fn peek() public view -> uint256 { return value; }
    fn write(v: uint256) external -> uint256 { value = v; persistent = 1; return this.peek(); }
    fn copy() external -> uint256 { persistent = value + 5; return value; }
    fn spoil() external { value = 7; persistent = 9; revert(); }
    fn nested() external -> uint256 { value = 42; try this.spoil() { } catch { } return value; }
    fn both() external -> (bool, int16) { signed = -2; lock = true; signed += 1; return (lock, signed); }
    fn read() external view -> (bool, int16) { return (lock, signed); }
    fn quiet() external view -> bool { let (ok, d) = this.staticcall(abi.encodeWithSelector(BOTH)); return ok; }
}";

/// `BOTH` stands for the selector of `both()`.
fn transient() -> Program {
    program(&TRANSIENT.replace("BOTH", &format!("0x{}", hex::encode(&keccak256(b"both()")[..4]))))
}

#[test]
fn transient_storage_lasts_for_one_transaction() {
    let p = transient();
    let mut m = machine(&p);
    let call = |m: &mut Machine, s: &str, args: &[BigUint]| answer(m.call(ALICE, &encoded_call(s, args)).unwrap());
    let case = "contracts/transient-lifetime";
    assert_eq!(call(&mut m, "write(uint256)", &[n(42)]), Ok(vec![n(42)]), "a self-call sees it");
    check_case(&m, case, 1);
    assert_eq!(call(&mut m, "peek()", &[]), Ok(vec![n(0)]));
    assert_eq!(call(&mut m, "copy()", &[]), Ok(vec![n(0)]));
    check_case(&m, case, 3);
    assert_eq!(call(&mut m, "nested()", &[]), Ok(vec![n(42)]), "a revert undoes only its own frame");
    check_slots(&m, &[(n(0), n(5))], "transient slots are not persistent ones");
    assert_eq!(call(&mut m, "both()", &[]), Ok(vec![n(1), int(-1)]));
    assert_eq!(call(&mut m, "read()", &[]), Ok(vec![n(0), n(0)]));
}

#[test]
fn transient_words_are_raw_and_packed() {
    use barchan::lang::ir::Region;
    let p = transient();
    let mut world = World::new();
    world.install(THIS, &p, None).unwrap();
    let call = |world: &mut World, s: &str| world.transact(ALICE, THIS, &BigUint::ZERO, &encoded_call(s, &[])).unwrap();
    let writes = call(&mut world, "both()").writes;
    let writes: Vec<_> = writes.iter().map(|w| (w.region, w.slot, BigUint::from_bytes_be(&w.word))).collect();
    let at = |v: u128| (Region::Transient, [0; 32], n(v));
    assert_eq!(writes, [at(0xff_fe00), at(0xff_fe01), at(0xff_ff01)]);
    assert!(world.storage(THIS).is_empty());

    world.set_transient(THIS, [0; 32], word(&n(2)));
    assert_eq!(call(&mut world, "read()").result, Err(vec![]), "a `bool` of 2");
    assert_eq!(call(&mut world, "read()").result, Ok(vec![0; 64]), "the seed is gone");
}

/// A static call may not change transient storage either (EIP-1153).
#[test]
fn a_static_call_cannot_write_transient_storage() {
    let p = transient();
    let mut m = machine(&p);
    assert_eq!(answer(m.call(ALICE, &encoded_call("quiet()", &[])).unwrap()), Ok(vec![n(0)]));
}

/// The value runs first, then each index with its check, then the store. The length is the one at that moment.
#[test]
fn storage_places_run_in_order() {
    let p = contract(
        "storage xs: [[uint256]];
         event At(k: uint256);
         fn at(k: uint256) internal -> uint256 { emit At(k); return k; }
         fn grow(k: uint256) internal -> uint256 { emit At(k); xs.push(); return k; }
         fn assign() external { xs.push([1, 2]); xs[at(0)][at(1)] = at(5); }
         fn push() external { xs.push(); xs[at(0)].push(at(5)); }
         fn grown() external { xs[grow(0)].push(at(5)); require(xs[0][0] == 5); }
         fn late() external -> uint256 { xs.push(); return xs[at(0)][at(1)]; }
         fn early() external -> uint256 { return xs[0][at(1) / at(0)]; }",
    );
    for (name, expected) in [("assign", vec![5u128, 0, 1]), ("push", vec![5, 0]), ("grown", vec![5, 0])] {
        let outcome = machine(&p).call_function(ALICE, &format!("T.{name}"), &[]).unwrap();
        let Outcome::Returned { logs, .. } = outcome else { panic!("{name}: {outcome:?}") };
        let got: Vec<BigUint> = logs.iter().map(|l| BigUint::from_bytes_be(&l.data)).collect();
        assert_eq!(got, expected.into_iter().map(n).collect::<Vec<_>>(), "{name}");
    }
    assert_eq!(run(&mut machine(&p), "T.late", &[]), Err(panics(INDEX)));
    assert_eq!(run(&mut machine(&p), "T.early", &[]), Err(panics(INDEX)), "the first index fails before the second");
}
