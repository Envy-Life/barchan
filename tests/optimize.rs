//! RFC 0032: the optimized profile's lowering does what the default profile's does.
//!
//! Both lowerings of every plan here run in a small Yul interpreter (`optimize/yul.rs`) on the same calls, storage and
//! answers of other contracts, and must return, revert, write, log and call alike. The values lie around the borders
//! of limbs, words and the contracts' own bounds. A second test changes the optimized code in every way a wrong
//! rewrite could and requires a difference. The ignored tests need the pinned solc and Anvil (`BARCHAN_SOLC`,
//! `BARCHAN_ANVIL`) and compare the compiled contracts.

mod common;
#[path = "common/lang.rs"]
mod lang_common;
#[path = "optimize/yul.rs"]
mod yul;

use std::cell::RefCell;
use std::collections::BTreeMap;

use barchan::codegen::{
    self,
    abi::{Abi, AbiType},
    yul::object_name,
};
use barchan::diff::{self, emit::emit_mir, exec::SYNTHETIC_COMPILER_HASH, r#gen::generate_program};
use barchan::mir::export;
use barchan::tools::anvil::Node;
use barchan::tools::solc::{self, Profile};
use barchan::wrapper::Wrapper;
use num_bigint::BigUint;
use serde_json::{Value, json};

use common::{example_dir, load, tools};
use lang_common::{Rng, parallel};
use yul::{Code, Effect, Run, World, parse};

/// Every example that calls proved items from a plan, with its export.
const EXAMPLES: [(&str, &str); 16] = [
    ("balance_math", "contract/real-balance_math"),
    ("balance_math_alt", "contract/real-balance_math_alt"),
    ("ledger", "contract/real-balance_math"),
    ("ledger_alt", "contract/real-balance_math"),
    ("managed_token", "managed/real-managed_token"),
    ("managed_token_alt", "managed/real-managed_token"),
    ("pool", "pool/real-pool"),
    ("pool_alt", "pool/real-pool"),
    ("token", "token/real-token"),
    ("token_alt", "token/real-token"),
    ("vault", "vault/real-vault"),
    ("vault_alt", "vault/real-vault"),
    ("word_div", "word_div/real-word_div"),
    ("word_div_alt", "word_div/real-word_div_alt"),
    ("word_math", "word_math/real-word_math"),
    ("word_math_alt", "word_math/real-word_math_alt"),
];

/// The contract's own address, and the ones that take part, among them the caller's.
const THIS: u32 = 0x9009;
const ACCOUNTS: [u32; 4] = [0, 0x7007, THIS, 0xb00b];

fn lower(name: &str, profile: Profile) -> (Abi, String) {
    let (_, export) = EXAMPLES.iter().find(|(n, _)| *n == name).unwrap();
    let plan = Wrapper::load(&example_dir(name)).unwrap().expect("a plan").wrapper;
    codegen::contract(&load(export), Some(&plan), profile).unwrap()
}

/// What is called: an endpoint by its index, or the constructor.
type Target = Option<usize>;

fn targets(abi: &Abi) -> Vec<Target> {
    (0..abi.functions.len()).map(Some).chain(abi.constructor.iter().map(|_| None)).collect()
}

/// The numbers of one case. They share a scale and are often close to each other, so that a call gets past its checks
/// often and stops at each of them now and then.
struct Case {
    seed: u64,
    scale: usize,
    pool: Vec<BigUint>,
}

impl Case {
    fn new(seed: u64) -> Case {
        let mut rng = Rng::seeded(seed);
        let scale = *rng.pick(&[2, 8, 32, 64, 96, 111, 112, 112, 113, 128, 136, 160, 192, 240, 256]);
        let pool = (0..3).map(|_| Case::fresh(&mut rng, scale)).collect();
        Case { seed, scale, pool }
    }

    /// A number of at most `scale` bits, or one next to a border.
    fn fresh(rng: &mut Rng, scale: usize) -> BigUint {
        let bits =
            if rng.below(4) == 0 { *rng.pick(&[0, 1, 64, 112, 128, 160, 255, 256]) } else { 1 + rng.below(scale) };
        let top = BigUint::from(1u8) << bits;
        let n = match rng.below(4) {
            0 => &top + rng.below(3),
            1 => &top - 1u8 - (rng.below(2) % bits.max(1)),
            _ => rng.bits(256) % &top,
        };
        n % (BigUint::from(1u8) << 256)
    }

    /// The number that belongs to `key` in this case.
    fn number(&self, key: &[u8]) -> BigUint {
        let mix = key.iter().fold(self.seed, |h, b| (h ^ u64::from(*b)).wrapping_mul(0x100_0000_01b3).rotate_left(17));
        let mut rng = Rng::seeded(mix);
        let near = rng.pick(&self.pool).clone();
        match rng.below(8) {
            0..4 => near,
            4 => (near + 1u8) % (BigUint::from(1u8) << 256),
            5 if near != BigUint::ZERO => near - 1u8,
            6 => BigUint::ZERO,
            _ => Case::fresh(&mut rng, self.scale),
        }
    }

    fn argument(&self, index: usize, ty: AbiType) -> BigUint {
        let n = self.number(&[1, index as u8]);
        let mut rng = Rng::seeded(self.seed ^ index as u64);
        match ty {
            AbiType::Bool if rng.below(16) != 0 => n % 2u8,
            AbiType::Address if rng.below(16) != 0 => rng.pick(&ACCOUNTS).to_owned().into(),
            _ => n,
        }
    }
}

/// Calldata, or the constructor's arguments alone, and the caller.
fn inputs(abi: &Abi, target: Target, case: &Case) -> (Vec<u8>, BigUint) {
    let (selector, params) = match target {
        Some(i) => (abi.functions[i].selector().to_vec(), &abi.functions[i].params),
        None => (vec![], abi.constructor.as_ref().unwrap()),
    };
    let args = params.iter().enumerate().flat_map(|(i, ty)| word(&case.argument(i, *ty)));
    let caller = Rng::seeded(!case.seed).pick(&[ACCOUNTS[1], ACCOUNTS[1], ACCOUNTS[1], 0]).to_owned();
    (selector.into_iter().chain(args).collect(), caller.into())
}

/// Runs `target` of a contract's code in the world of this seed.
fn run(abi: &Abi, code: &(Code, Code), target: Target, seed: u64) -> Run {
    let case = Case::new(seed);
    let (input, caller) = inputs(abi, target, &case);
    let world = World {
        calldata: &input,
        arguments: &input,
        caller,
        this: THIS.into(),
        storage: &|slot| case.number(&slot.to_bytes_be()),
        answer: &|n| {
            let mut rng = Rng::seeded(seed ^ (n as u64 + 77));
            match rng.below(16) {
                0 => (false, vec![]),
                1 => (true, vec![]),
                2 => (true, word(&0u8.into())),
                3 => (true, word(&case.number(&[2, n as u8]))),
                _ => (true, word(&1u8.into())),
            }
        },
        has_code: &|_| !seed.is_multiple_of(31),
    };
    if target.is_some() { code.1.run(&world) } else { code.0.run(&world) }
}

fn word(n: &BigUint) -> Vec<u8> {
    let raw = n.to_bytes_be();
    [vec![0; 32 - raw.len()], raw].concat()
}

/// The first seed below `count` on which the two codes differ.
fn difference(abi: &Abi, a: &(Code, Code), b: &(Code, Code), target: Target, count: u64) -> Option<u64> {
    (0..count).find(|seed| run(abi, a, target, *seed) != run(abi, b, target, *seed))
}

#[test]
fn both_lowerings_of_every_example_behave_alike() {
    let done = parallel(EXAMPLES.len(), |i| {
        let name = EXAMPLES[i].0;
        let (abi, default) = lower(name, Profile::Default);
        let (_, optimized) = lower(name, Profile::Optimized);
        let (a, b) = (parse(&default), parse(&optimized));
        let mut ended = BTreeMap::new();
        for target in targets(&abi) {
            let label = target.map_or("constructor", |i| abi.functions[i].name.as_str()).to_owned();
            let mut counts = [0; 2];
            for seed in 0..20_000 {
                let (x, y) = (run(&abi, &a, target, seed), run(&abi, &b, target, seed));
                assert_eq!(x, y, "{name}.{label} with seed {seed}");
                counts[usize::from(x.returned)] += 1;
            }
            ended.insert(label, counts);
        }
        (name, ended)
    });
    // Enough calls of each endpoint must get to the end, or the test says little about it.
    for (name, ended) in done {
        println!("{name}: {ended:?} [reverted, returned]");
        for (label, [_, returned]) in ended {
            assert!(returned >= 40, "{name}.{label} returned only {returned} times");
        }
    }
}

/// The lowerings of a random program of RFC 0022's campaign, or `None` if it is not a contract plan.
fn random_program(seed: u64) -> Option<(Abi, [String; 2])> {
    let program = generate_program(&mut diff::r#gen::Rng::new(seed), seed as usize);
    let emitted = emit_mir(&program, "random", SYNTHETIC_COMPILER_HASH).unwrap();
    let plan = Wrapper::parse(emitted.plan_json?.as_bytes()).unwrap();
    let export = export::parse(&emitted.mir_text).unwrap();
    let [default, optimized] = Profile::ALL.map(|p| codegen::contract(&export, Some(&plan), p).unwrap());
    Some((default.0, [default.1, optimized.1]))
}

#[test]
fn both_lowerings_of_random_programs_behave_alike() {
    let ends = parallel(4000, |i| {
        let (abi, yul) = random_program(i as u64)?;
        let [a, b] = [&yul[0], &yul[1]].map(|y| parse(y));
        let mut returned = 0;
        for seed in 0..300 {
            let (x, y) = (run(&abi, &a, Some(0), seed), run(&abi, &b, Some(0), seed));
            assert_eq!(x, y, "program {i} with seed {seed}:\n{}", yul[1]);
            returned += usize::from(x.returned);
        }
        Some((!yul[1].contains("fn_"), returned))
    });
    let ends: Vec<_> = ends.into_iter().flatten().collect();
    let (followed, returned) = (ends.iter().filter(|e| e.0).count(), ends.iter().map(|e| e.1).sum::<usize>());
    println!("{} programs, {followed} without a literal item, {returned} calls returned", ends.len());
    assert!(followed > 700 && returned > 100_000);
}

/// `line` with one rewrite of the kind an unsound optimizer could make: a dropped check or part of one, a comparison
/// or a constant that is off by one, or a wrong operation. Each comes with what it replaces.
fn wrong_rewrites(line: &str) -> Vec<(String, String)> {
    let mut out = vec![];
    // What a failed check does is not the optimizer's to write.
    let (line, end) = line.split_at(line.find(" { revert").unwrap_or(line.len()));
    if !end.is_empty() {
        out.push((format!("drop {}", line.trim()), String::new()));
    }
    let mut swap = |at: usize, from: usize, to: &str| {
        let what = format!("{} -> {to} in {}", &line[at..at + from], line.trim());
        out.push((what, format!("{}{to}{}{end}", &line[..at], &line[at + from..])));
    };
    for (at, _) in line.match_indices("or(") {
        // Both operands of this `or`.
        let start = at + 3;
        let comma = start + expression(&line[start..]);
        swap(start, comma - start, "0");
        let second = comma + 2;
        swap(second, expression(&line[second..]), "0");
    }
    for (from, to) in [("sub(", "add("), ("add(", "sub("), ("mul(", "add("), ("mod(", "div("), ("div(", "mod(")] {
        line.match_indices(from).for_each(|(at, _)| swap(at, from.len(), to));
    }
    for (from, to) in [("lt(", "iszero(gt("), ("gt(", "iszero(lt(")] {
        for (at, _) in line.match_indices(from) {
            let n = expression(&line[at..]);
            swap(at, n, &format!("{to}{})", &line[at + from.len()..at + n]));
        }
    }
    let boundary = |c: Option<char>| !c.is_some_and(|c| c.is_ascii_alphanumeric() || c == '_');
    for (at, _) in line.match_indices(|c: char| c.is_ascii_digit()) {
        let digits = line[at..].find(|c: char| !c.is_ascii_digit()).unwrap_or(line.len() - at);
        if boundary(line[..at].chars().next_back()) && boundary(line[at + digits..].chars().next()) {
            let n: BigUint = line[at..at + digits].parse().unwrap();
            swap(at, digits, &(&n + 1u8).to_string());
            if n != BigUint::ZERO {
                swap(at, digits, &(n - 1u8).to_string());
            }
        }
    }
    out
}

/// The length of the expression that `text` starts with.
fn expression(text: &str) -> usize {
    let mut depth = 0;
    let end = text.find(|c| {
        depth += i32::from(c == '(') - i32::from(c == ')');
        depth < 0 || depth == 0 && (c == ',' || c == ')')
    });
    end.map_or(text.len(), |n| n + usize::from(text[n..].starts_with(')') && text[..n].contains('(')))
}

/// Parts of the pool's checks that a later check of the same call repeats before any write, so that a call without
/// them reverts all the same: no input or no reserve gives no output, which is rejected, and a reserve above the cap
/// stays above it with the deposit added.
const HARMLESS: [&str; 6] = [
    "pool: iszero(a_0) -> 0 in",
    "pool: iszero(r1) -> 0 in",
    "pool: shr(112, r3) -> 0 in",
    "pool: 112 -> 113 in if or(or(or(or(shr(112, a_0), lt(sub(5192296858534827628530496329220095, a_0), r2))",
    "pool: drop if shr(112, r4)",
    "pool: 112 -> 113 in if shr(112, r4)",
];

#[test]
fn a_wrong_rewrite_of_any_optimized_line_is_caught() {
    let mut mutants = vec![];
    for name in ["token", "pool", "managed_token", "balance_math"] {
        let (abi, default) = lower(name, Profile::Default);
        let (_, optimized) = lower(name, Profile::Optimized);
        let lines: Vec<&str> = optimized.lines().collect();
        let mut target = None;
        for (i, line) in lines.iter().enumerate() {
            if let Some(selector) = line.trim().strip_prefix("case 0x") {
                target = abi.functions.iter().position(|f| selector.starts_with(&hex::encode(f.selector())));
            }
            // solc removes a variable that nothing uses.
            let rest = lines[i + 1..].iter().take_while(|l| !l.trim().starts_with("case 0x"));
            let variable = line.trim().strip_prefix("let ").and_then(|l| l.split(' ').next());
            let unused = variable.is_some_and(|n| !rest.into_iter().any(|l| l.contains(n)));
            if default.contains(line) || unused {
                continue;
            }
            for (what, wrong) in wrong_rewrites(line) {
                let mut lines = lines.clone();
                lines[i] = &wrong;
                mutants.push((target, abi.clone(), default.clone(), lines.join("\n"), format!("{name}: {what}")));
            }
        }
    }
    let survivors = parallel(mutants.len(), |i| {
        let (target, abi, default, wrong, what) = &mutants[i];
        let (a, b) = (parse(default), parse(wrong));
        let caught = difference(abi, &a, &b, *target, 60_000).is_some();
        (!caught).then(|| what.clone())
    });
    let survivors: Vec<String> = survivors.into_iter().flatten().collect();
    println!("{} wrong rewrites, {} harmless", mutants.len(), survivors.len());
    assert!(mutants.len() > 250);
    let unexpected: Vec<&String> = survivors.iter().filter(|s| !HARMLESS.iter().any(|h| s.contains(h))).collect();
    assert!(unexpected.is_empty(), "{unexpected:#?}");
}

/// Whether a call returned, and its data.
type End = (bool, Vec<u8>);

/// The answers of `eth_call` of `data` to each runtime at `THIS`, over this storage. Every address in `tokens` runs
/// code that answers 1.
fn eth_calls(node: &Node, runtimes: &[&[u8]], cases: &[OnChain]) -> Vec<Vec<End>> {
    let address = |n: &BigUint| format!("0x{}", hex::encode(&word(n)[12..]));
    let hex_word = |n: &BigUint| format!("0x{}", hex::encode(word(n)));
    let this = address(&THIS.into());
    let mut requests = vec![];
    for case in cases {
        for runtime in runtimes {
            let storage: serde_json::Map<_, _> =
                case.storage.iter().map(|(k, v)| (hex_word(k), json!(hex_word(v)))).collect();
            let mut state = serde_json::Map::new();
            for token in &case.tokens {
                state.insert(address(token), json!({"code": "0x600160005260206000f3"}));
            }
            state.insert(this.clone(), json!({"code": format!("0x{}", hex::encode(runtime)), "stateDiff": storage}));
            let call =
                json!({"from": address(&case.caller), "to": this, "data": format!("0x{}", hex::encode(&case.data))});
            let params = json!([call, "latest", state]);
            requests.push(json!({"jsonrpc": "2.0", "id": requests.len(), "method": "eth_call", "params": params}));
        }
    }
    let post = ureq::post(node.url()).set("Content-Type", "application/json");
    let reply = post.send_string(&json!(requests).to_string()).unwrap().into_string().unwrap();
    let mut replies: Vec<Value> = serde_json::from_str(&reply).unwrap();
    replies.sort_by_key(|r| r["id"].as_u64());
    let bytes = |v: &Value| hex::decode(v.as_str().unwrap_or("0x").trim_start_matches("0x")).unwrap();
    let ends: Vec<End> = replies
        .iter()
        .map(|r| match r.get("error") {
            None => (true, bytes(&r["result"])),
            Some(e) => {
                assert!(e["message"].as_str().unwrap().contains("revert"), "{e}");
                (false, bytes(&e["data"]))
            }
        })
        .collect();
    ends.chunks(runtimes.len()).map(<[_]>::to_vec).collect()
}

/// One call with everything it reads from the chain, and how the interpreter says that it ends.
struct OnChain {
    data: Vec<u8>,
    caller: BigUint,
    storage: Vec<(BigUint, BigUint)>,
    tokens: Vec<BigUint>,
    expected: End,
}

/// The call of `target` with this seed, where every other contract answers 1. `None` if it calls an address that
/// cannot hold that contract: a precompile, or one that takes part itself.
fn on_chain(abi: &Abi, code: &Code, target: usize, seed: u64) -> Option<OnChain> {
    let case = Case::new(seed);
    let (data, caller) = inputs(abi, Some(target), &case);
    let read = RefCell::new(vec![]);
    let world = World {
        calldata: &data,
        arguments: &[],
        caller: caller.clone(),
        this: THIS.into(),
        storage: &|slot| {
            let value = case.number(&slot.to_bytes_be());
            read.borrow_mut().push((slot.clone(), value.clone()));
            value
        },
        answer: &|_| (true, word(&1u8.into())),
        has_code: &|_| true,
    };
    let run = code.run(&world);
    let expected = (run.returned, run.data);
    let called = run.effects.into_iter().filter_map(|e| match e {
        Effect::Call { to, .. } => Some(to),
        _ => None,
    });
    let tokens: Vec<BigUint> = called.collect();
    let usable = |t: &BigUint| *t > 0x1000u32.into() && ACCOUNTS.iter().all(|a| *t != (*a).into());
    tokens.iter().all(usable).then(|| OnChain { data, caller, storage: read.take(), tokens, expected })
}

#[test]
#[ignore = "needs the pinned solc and Anvil in BARCHAN_SOLC and BARCHAN_ANVIL"]
fn compiled_contracts_of_both_profiles_agree_with_the_interpreter() {
    let (solc, anvil) = tools();
    let node = Node::start_without_tracing(&anvil).unwrap();
    let mut returned = 0;
    for (name, export) in EXAMPLES {
        let object = object_name(&load(export).crate_name);
        let (abi, default) = lower(name, Profile::Default);
        let runtimes = Profile::ALL
            .map(|p| solc::compile(&solc, &format!("{name}.yul"), &object, &lower(name, p).1, p).unwrap().runtime);
        let (_, code) = parse(&default);
        for target in 0..abi.functions.len() {
            // Half of the calls return, if the first 40000 seeds have that many.
            let (mut cases, mut rest) = (vec![], vec![]);
            for case in (0..40_000).filter_map(|seed| on_chain(&abi, &code, target, seed)) {
                let end = if case.expected.0 { &mut cases } else { &mut rest };
                if end.len() < 100 {
                    end.push(case);
                }
                if cases.len() + rest.len() == 200 {
                    break;
                }
            }
            returned += cases.len();
            cases.extend(rest);
            for cases in cases.chunks(50) {
                let answers = eth_calls(&node, &[&runtimes[0], &runtimes[1]], cases);
                for (case, got) in cases.iter().zip(answers) {
                    let call = format!("{name}.{} 0x{}", abi.functions[target].name, hex::encode(&case.data));
                    assert_eq!(got, [case.expected.clone(), case.expected.clone()], "{call} with {:?}", case.storage);
                }
            }
        }
    }
    println!("{returned} calls returned");
    assert!(returned > 5000);
}

#[test]
fn no_item_call_of_the_exchange_stays_literal() {
    for name in ["token", "token_alt", "pool", "pool_alt"] {
        let (_, yul) = lower(name, Profile::Optimized);
        assert!(!yul.contains("fn_"), "{name} calls a literal item");
        assert!(lower(name, Profile::Default).1.contains("fn_"), "{name}'s default lowering is literal");
    }
}
