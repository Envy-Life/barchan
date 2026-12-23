//! One encoder and one decoder for calldata, results, constructor arguments, errors, `abi.*` and calls.

use super::*;

const P: &str = "(int16,bytes3)";
const D: &str = "(uint64,string,uint16[],P)";
const N: &str = "(D[],bytes[],uint8[][2],P[],k)";
const WIDE: &str = "(P[2][3],w,bool)";

/// `call` with the names above written out.
fn spelled(call: &str) -> String {
    call.replace("WIDE", WIDE).replace('N', N).replace('D', D).replace('P', P)
}

/// Each decodes its arguments and gives them back in another order, or passes them on.
const CALLS: [&str; 17] = [
    "bar(bytes3[2])",
    "words(uint8,int72,bool,address,k)",
    "echo_n(N)",
    "echo_d(D,P[],string)",
    "echo_w(WIDE,uint8[])",
    "deep(string[][2],uint8[3][][],k[])",
    "ignored(N,bytes3[2])",
    "encode(N,WIDE,string)",
    "encode_one(D)",
    "encode_with(D,bytes4)",
    "encode_call(D,WIDE,string)",
    "packed(uint8[],bytes3[2],string,int16,k[],bool)",
    "call_n(N)",
    "call_put(D,WIDE,string)",
    "refuse(D)",
    "refuse_many(string[2][],WIDE)",
    "require_text(string)",
];

fn codec() -> Twins {
    Twins::new(&file("codec.barchan"), &file("codec.sol"), "Codec", &[])
}

fn random(types: &str, rng: &mut Rng) -> Vec<V> {
    T::list(&spelled(types)).iter().map(|t| t.random(rng)).collect()
}

/// Whether two replies are the same, or differ in the one way that is allowed: data that asks Solidity for more than
/// 2^64 bytes of memory panics there, and is refused as any other bad data here.
fn alike([solidity, barchan]: &[Outcome; 2]) -> Option<bool> {
    if solidity == barchan {
        return Some(true);
    }
    let refused = *solidity == Outcome::Reverted(panic_data(0x41)) && *barchan == Outcome::Reverted(vec![]);
    refused.then_some(false)
}

/// Damages encoded words from byte `from` on: other offsets, lengths and values, and a cut or an addition at the end.
fn damage(data: &mut Vec<u8>, from: usize, rng: &mut Rng) {
    let words = (data.len() - from) / 32;
    for _ in 0..rng.below(3) {
        let at = from + 32 * rng.below(words);
        let old = BigUint::from_bytes_be(&data[at..at + 32]);
        let all = (BigUint::from(1u8) << 256u32) - 1u8;
        let word = match rng.below(12) {
            0..4 => big(32 * rng.below(words + 2)),
            4 => old + 32u8,
            5 => old + 1u8,
            6 => big(rng.below(70)),
            7 => (BigUint::from(1u8) << 64u32) - rng.below(66),
            8 => (BigUint::from(1u8) << rng.below(256)) + rng.below(2),
            9 => all - rng.below(200),
            10 => BigUint::from(1u8) << 251u32,
            _ => rng.bits(256),
        };
        data[at..at + 32].copy_from_slice(&to_word(&(word % (BigUint::from(1u8) << 256u32))));
    }
    match rng.below(6) {
        0 => data.truncate(from + rng.below(data.len() - from + 1)),
        1 => data.truncate(data.len() - 1),
        2 => data.extend([0xff; 7]),
        _ => {}
    }
}

/// Runs `script` on six nodes with seeds of their own, and adds up what it counts.
fn on_six(test: &str, script: impl Fn(&Twins, &mut Rng) -> [usize; 3] + Sync) -> [usize; 3] {
    let counts = seeded(test, 6, |seed| script(&codec(), &mut Rng::seeded(seed)));
    counts.into_iter().fold([0; 3], |acc, c| std::array::from_fn(|i| acc[i] + c[i]))
}

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn random_values_pass_every_boundary() {
    let calls = on_six("random_values_pass_every_boundary", |twins, rng| {
        let mut returned = 0;
        for call in CALLS.iter().cycle().take(6 * CALLS.len()) {
            let data = random_call(&spelled(call), rng);
            let what = format!("{call} 0x{}", hex::encode(&data));
            let replies = twins.both(&what, &data);
            assert_eq!(alike(&replies), Some(true), "{what}\n{}\n{}", show(&replies[0]), show(&replies[1]));
            returned += usize::from(matches!(replies[0], Outcome::Returned(_)));
        }
        [6 * CALLS.len(), returned, 0]
    });
    println!("{} calls, {} returned", calls[0], calls[1]);
}

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn damaged_calldata_is_read_as_solidity_reads_it() {
    let counts = on_six("damaged_calldata_is_read_as_solidity_reads_it", |twins, rng| {
        let (mut returned, mut panics) = (0, 0);
        let read: Vec<&str> = CALLS[..7].to_vec();
        for i in 0..350 {
            let mut data = random_call(&spelled(read[i % read.len()]), rng);
            damage(&mut data, 4, rng);
            let what = format!("{} 0x{}", read[i % read.len()], hex::encode(&data));
            let replies = twins.both(&what, &data);
            let same = alike(&replies);
            assert!(same.is_some(), "{what}\n{}\n{}", show(&replies[0]), show(&replies[1]));
            returned += usize::from(matches!(replies[1], Outcome::Returned(_)));
            panics += usize::from(same == Some(false));
        }
        [350, returned, panics]
    });
    println!("{} calls: {} returned, {} panic only in Solidity", counts[0], counts[1], counts[2]);
}

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn damaged_bytes_and_replies_are_read_as_solidity_reads_them() {
    let counts = on_six("damaged_bytes_and_replies_are_read_as_solidity_reads_them", |twins, rng| {
        let (mut returned, mut panics) = (0, 0);
        let read =
            [("decode_n", "fetch()", "N,uint64"), ("decode_w", "fetch_w()", "WIDE"), ("decode_d", "", "D,string")];
        for i in 0..120 {
            let (decode, fetch, types) = read[i % 3];
            let mut data = tuple(&random(types, rng));
            damage(&mut data, 0, rng);
            let mut calls = vec![calldata(&format!("{decode}(bytes)"), &[V::B(data.clone())])];
            if !fetch.is_empty() {
                twins.good("set_answer(bytes)", &[V::B(data.clone())]);
                calls.push(calldata(fetch, &[]));
            }
            for call in calls {
                let what = format!("{decode} {fetch} 0x{}", hex::encode(&data));
                let replies = twins.both(&what, &call);
                let same = alike(&replies);
                assert!(same.is_some(), "{what}\n{}\n{}", show(&replies[0]), show(&replies[1]));
                returned += usize::from(matches!(replies[1], Outcome::Returned(_)));
                panics += usize::from(same == Some(false));
            }
        }
        [200, returned, panics]
    });
    println!("{} calls: {} returned, {} panic only in Solidity", counts[0], counts[1], counts[2]);
}

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn a_static_array_takes_exactly_its_words() {
    let twins = codec();
    let selector = selector("bar(bytes3[2])");
    let words = [*b"abc", *b"def"].map(|s| [s.as_slice(), &[0; 29]].concat()).concat();
    let call = |words: &[u8]| {
        let [solidity, barchan] = twins.both("bar", &[selector.as_slice(), words].concat());
        assert_eq!(solidity, barchan);
        barchan
    };
    assert_eq!(selector.len() + words.len(), 68);
    assert_eq!(call(&words), Outcome::Returned(words.clone()));
    assert_eq!(call(&words[..63]), Outcome::Reverted(vec![]));
    assert_eq!(call(&[words.as_slice(), &[1]].concat()), Outcome::Returned(words.clone()));
    // One set bit after the three bytes.
    for at in [3, 31, 63] {
        let mut dirty = words.clone();
        dirty[at] = 1;
        assert_eq!(call(&dirty), Outcome::Reverted(vec![]));
    }
}

/// The encoding of `string[]` in tails that share, overlap and leave gaps, each by hand.
#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn offsets_may_lead_anywhere_in_the_data() {
    let twins = codec();
    let word = |v: usize| to_word(&big(v)).to_vec();
    let text = |s: &str| V::B(s.into());
    // deep(string[][2] x, …) is long, so this reads (D, string) from `bytes`: the head of a D is id, name, tags, p.
    let read = |words: &[Vec<u8>]| {
        let call = calldata("decode_d(bytes)", &[V::B(words.concat())]);
        let [solidity, barchan] = twins.both("decode_d", &call);
        assert_eq!(solidity, barchan);
        barchan
    };
    let p = [i(-5), left(b"xyz")];
    let words_of_p = p.iter().map(V::encoded).collect::<Vec<_>>();
    let d = |name: &str, tags: V| V::T(vec![n(7), text(name), tags, V::T(p.to_vec())]);
    let abc = left(b"abc").encoded();
    // The name is after the tags with a gap between, and the second value of the tuple is the same string.
    // D starts at 64. Its head has five words, to 224. The tags are at 224, a gap at 288 and the string at 320.
    let mut data = vec![word(64), word(320), word(7), word(256), word(160)];
    data.extend(words_of_p.clone());
    data.extend([word(1), word(9), vec![0xee; 32], word(3), abc.clone()]);
    let want = Outcome::Returned(tuple(&[text("abc"), d("abc", V::L(vec![n(9)]))]));
    assert_eq!(read(&data), want);
    // One byte of the string's padding is missing.
    let mut short = data.clone();
    short[11].truncate(31);
    assert_eq!(read(&short), want);
    short[11].truncate(2);
    assert_eq!(read(&short), Outcome::Reverted(vec![]));
    // The tags are the string: length 3, then `abc` and what follows it, which is no uint16.
    data[4] = word(256);
    assert_eq!(read(&data), Outcome::Reverted(vec![]));
}

#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn constructor_arguments_are_decoded_and_stored() {
    seeded("constructor_arguments_are_decoded_and_stored", 4, |seed| {
        let mut rng = Rng::seeded(seed);
        let args = random("D,uint8[][2],P[2],string", &mut rng);
        let twins = Twins::new(&file("made.barchan"), &file("made.sol"), "Made", &args);
        for call in ["d()", "tags()", "hash()"] {
            twins.good(call, &[]);
        }
        for i in 0..2 {
            twins.good("ps(uint256)", &[n(i)]);
        }
        // d: 0 to 3, grid: 4 and 5, ps: 6 and 7, hash: 8.
        for slot in 0..9 {
            twins.slot(&big(slot));
        }
        let V::T(d) = &args[0] else { unreachable!() };
        assert_eq!(V::W(twins.slot(&big(0))), d[0]);
    });
}

/// Each edit of the Yul breaks one rule of the codec, and the comparison must notice.
#[test]
#[ignore = "needs the pinned solc and Anvil"]
fn mutants_differ_from_solidity() {
    let yul = yul_of(&file("codec.barchan")).1;
    let edit = |from: &str, to: &str| edited(&yul, from, to);
    let deep = |x: &str| {
        calldata(
            "deep(string[][2],uint8[3][][],k[])",
            &[V::T(vec![V::L(vec![b(x), b("b")]), V::Empty]), V::Empty, V::L(vec![n(1)])],
        )
    };
    let same = |t: &Twins, data: &[u8]| {
        let [solidity, barchan] = t.both("", data);
        assert_eq!(solidity, barchan);
    };
    let valid = deep("a");
    let mut dirty = calldata("bar(bytes3[2])", &[V::T(vec![left(b"abc"), left(b"def")])]);
    dirty[4 + 31] = 1;
    // The last byte of the last string's only word.
    let cut = calldata("require_text(string)", &[b([b'x'; 32])]);
    let mutants: Vec<Mutant> = vec![
        ("a dirty word", edit("if shl(24, a) { revert(0, 0) }", ""), Box::new(move |t| same(t, &dirty))),
        (
            "an offset from the wrong place",
            edit("mstore(head, sub(end, to))", "mstore(head, sub(end, head))"),
            Box::new(move |t| same(t, &valid)),
        ),
        (
            "a length past the end",
            edit("if gt(size, div(sub(end, add(at, 32)), unit)) { revert(0, 0) }", ""),
            Box::new(move |t| same(t, &cut[..cut.len() - 1])),
        ),
    ];
    all_caught("codec", "Codec", mutants);
}
