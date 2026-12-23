//! Arrays and strings in memory, and events.

use super::*;

const P: &str = "(int16,bytes3)";
const D: &str = "(uint64,string,uint16[],(int16,bytes3))";

fn spelled(call: &str) -> String {
    call.replace("BOX", "(uint256[],uint256[][2])").replace('D', D).replace('P', P)
}

const CALLS: [&str; 38] = [
    "texts(string,bytes,k)",
    "lists(uint8[],int16[2][],bytes3[2],D)",
    "structs(D,P,string[])",
    "nested(string[][2],D[])",
    "four(uint8[],string,P,int16,D[])",
    "silent(uint256[])",
    "byte_at(bytes,i)",
    "slices(bytes,i,i)",
    "tail(bytes,i)",
    "joined(bytes,bytes3,bytes)",
    "text_joined(string,string)",
    "narrow(bytes)",
    "new_list(i,int72)",
    "new_points(i,P)",
    "new_lists(i)",
    "literal(uint8,string)",
    "total(uint256[])",
    "total_nested(P[][])",
    "skips(i[])",
    "iterates_a_copy(uint256[])",
    "at(uint8[3][],i,i)",
    "copies(uint256[])",
    "boxes(BOX)",
    "boxes(BOX)",
    "bound(uint256[])",
    "kept(uint256[])",
    "kept(uint256[])",
    "kept_box(BOX)",
    "kept_box(BOX)",
    "rows(uint256[][])",
    "rows(uint256[][])",
    "swapped(uint256[][])",
    "stored(D)",
    "stored(D)",
    "picks(bool,uint256[],uint256[])",
    "picks(bool,uint256[],uint256[])",
    "order(uint256[])",
    "order(uint256[])",
];

fn values() -> Twins {
    Twins::new(&file("values.barchan"), &file("values.sol"), "Values", &[])
}

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn random_calls_agree() {
    let returned = seeded("random_calls_agree", 6, |seed| {
        let (twins, mut rng) = (values(), Rng::seeded(seed));
        let mut returned = std::collections::BTreeSet::new();
        for call in CALLS.iter().cycle().take(6 * CALLS.len()) {
            let data = random_call(&spelled(call), &mut rng);
            if let Outcome::Returned(_) = twins.send(&format!("{call} 0x{}", hex::encode(&data)), &data).0 {
                returned.insert(*call);
            }
        }
        returned
    });
    // Every function returned at least once.
    let returned: std::collections::BTreeSet<_> = returned.into_iter().flatten().collect();
    assert_eq!(returned, CALLS.into_iter().collect());
}

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn lists_and_bytes_have_their_limits() {
    let twins = values();
    let two_to_64 = V::W(to_word(&(BigUint::from(1u8) << 64u32)));
    for (call, value) in [("new_list(uint256,int72)", n(1)), ("new_points(uint256,P)", V::T(vec![n(1), left(b"a")]))] {
        twins.panics(&spelled(call), &[two_to_64.clone(), value.clone()], 0x41);
        // The count fits 64 bits, and the bytes do not. Solidity fills them until it has no gas left.
        let args = [V::W(to_word(&(BigUint::from(1u8) << 60u32))), value];
        assert_eq!(twins.ours(&spelled(call), &args), Outcome::Reverted(panic_data(0x41)));
    }
    twins.panics("byte_at(bytes,uint256)", &[b("abc"), n(3)], 0x32);
    twins.panics("byte_at(bytes,uint256)", &[b("abc"), V::W([0xff; 32])], 0x32);
    twins.panics("at(uint8[3][],uint256,uint256)", &[V::L(vec![V::T(vec![n(1), n(2), n(3)])]), n(1), n(0)], 0x32);
    twins.panics("at(uint8[3][],uint256,uint256)", &[V::L(vec![V::T(vec![n(1), n(2), n(3)])]), n(0), n(3)], 0x32);
    twins.bad("slices(bytes,uint256,uint256)", &[b("abc"), n(2), n(1)], &[]);
    twins.bad("slices(bytes,uint256,uint256)", &[b("abc"), n(0), n(4)], &[]);
    twins.bad("tail(bytes,uint256)", &[b("abc"), n(4)], &[]);
    twins.good("tail(bytes,uint256)", &[b("abc"), n(3)]);
}

/// Topics worked out by hand from the ABI specification: parts in place, padded to words, without lengths.
#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn topics_hash_the_parts_in_place() {
    let twins = values();
    let topic = |parts: &[&[u8]]| keccak256(&parts.concat());
    let one = |call: &str, args: &[V]| {
        let call = spelled(call);
        let mut logs = twins.send(&call, &calldata(&call, args)).1;
        assert_eq!(logs.len(), 1);
        logs.pop().unwrap()
    };
    let word = |v: usize| to_word(&big(v));
    let p = V::T(vec![i(-1), left(b"abc")]);
    let p_words = [V::encoded(&i(-1)), V::encoded(&left(b"abc"))].concat();

    let (topics, _) = one("texts(string,bytes,k)", &[b("hello"), b([7; 33]), n(2)]);
    assert_eq!(topics[1..], [topic(&[b"hello"]), topic(&[&[7; 33]]), word(2)]);

    let d = V::T(vec![n(5), b("hello"), V::L(vec![n(8), n(9)]), p.clone()]);
    let args = [d, p.clone(), V::L(vec![b("a"), b([1; 32])])];
    let (topics, data) = one("structs(D,P,string[])", &args);
    let padded = |text: &[u8]| left(text).encoded();
    let hashed = topic(&[&word(5), &padded(b"hello"), &word(8), &word(9), &p_words]);
    assert_eq!(topics[1..], [hashed, topic(&[&p_words]), topic(&[&padded(b"a"), &[1; 32]])]);
    assert!(data.is_empty());

    // Four topics and no signature.
    let args = [V::L(vec![n(1), n(2)]), b("x"), p, i(-3), V::Empty];
    let (topics, data) = one("four(uint8[],string,P,int16,D[])", &args);
    assert_eq!(topics, [topic(&[&word(1), &word(2)]), topic(&[b"x"]), topic(&[&p_words]), to_word(&int(-3))]);
    assert_eq!(data, [word(32), word(0)].concat());
}

/// Each edit of the Yul breaks one rule, and the comparison must notice.
#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn mutants_differ_from_solidity() {
    let yul = yul_of(&file("values.barchan")).1;
    let edit = |from: &str, to: &str| edited(&yul, from, to);
    let list = |values: [usize; 3]| V::L(values.map(n).to_vec());
    let mutants: Vec<Mutant> = vec![
        (
            "a list that is not copied",
            edit("let total := mul(mload(list), 32)\n", "let total := mul(mload(list), 32) r := list\n"),
            Box::new(move |t| drop(t.good("copies(uint256[])", &[list([1, 2, 3])]))),
        ),
        (
            "a stored list that an earlier target of its tuple changes",
            edit("let total := mul(mload(list), 32)\n", "let total := mul(mload(list), 32) r := list\n"),
            Box::new(move |t| drop(t.good("kept(uint256[])", &[list([1, 2, 3])]))),
        ),
        (
            "a topic with the length",
            edit("(to, add(data, 32), mload(data))", "(to, data, add(mload(data), 1))"),
            Box::new(|t| {
                let strings = V::T(vec![V::L(vec![b("a")]), V::Empty]);
                let call = calldata(&spelled("nested(string[][2],D[])"), &[strings, V::Empty]);
                t.send("nested", &call);
            }),
        ),
        (
            "an index of the length itself",
            edit("if iszero(lt(index, mload(list))) { panic(0x32) }", "if gt(index, mload(list)) { panic(0x32) }"),
            Box::new(|t| {
                t.panics("at(uint8[3][],uint256,uint256)", &[V::L(vec![V::T(vec![n(1); 3])]), n(1), n(0)], 0x32)
            }),
        ),
        (
            "padding that is not zero",
            edit("mstore(add(to, size), 0)", ""),
            // The data is written where the parts of the topics were.
            Box::new(|t| {
                let ones = V::L(vec![V::T(vec![i(-1), i(-1)]); 20]);
                let d = V::T(vec![n(1), b("name"), V::L(vec![n(4)]), V::T(vec![i(-1), left(b"abc")])]);
                let args = [V::Empty, ones, V::T(vec![left(b"abc"), left(b"def")]), d];
                t.good(&spelled("lists(uint8[],int16[2][],bytes3[2],D)"), &args);
            }),
        ),
    ];
    all_caught("values", "Values", mutants);
}
