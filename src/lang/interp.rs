//! Runs a checked program on the host, for tests and for comparison with the compiled bytecode.
//!
//! It follows `docs/language.md` on exact values (`value`) and turns them into words only for calldata, results,
//! storage and logs. It shares no lowering or arithmetic with `yul`.
//!
//! A `World` holds accounts that call and create each other. A `Machine` is one contract in a world of its own, for
//! tests that need no other account.
//!
//! An `Outcome` or a `Receipt` is what a node would report: the call returned or reverted. Reaching one of the
//! interpreter's own limits is a `RunError` instead, so a test can't mistake a call that was cut short for one that
//! finished. So is a question that the interpreter can't answer: how much gas is left, or bytes of compiled code that
//! nobody gave it.

mod abi;
mod builtin;
mod message;
mod run;
mod storage;
#[cfg(test)]
mod tests;
mod value;
mod world;

use std::fmt;
use std::sync::Arc;

use anyhow::{Result, bail};
use num_bigint::BigUint;

use super::ir::{Program, Region, Ty};
use crate::address::Address;
use crate::mir::export::Export;
use message::Reply;
use run::{Run, Stop};
use value::{Value, decode, word_of};
use world::Contract;

pub use message::Host;
pub use run::Halt;
pub use value::Word;
pub use world::{
    AMPLE_GAS, Bytecode, Emitted, Env, Native, Precompile, Receipt, Storage, World, Write, create_address,
    create2_address,
};

/// Whether `word` is the ABI word of a value of the type `ty`, which has one word.
pub fn is_value(program: &Program, ty: &Ty, word: &Word) -> bool {
    decode(program, ty, word).is_some()
}

/// The default `Machine::fuel`.
pub const FUEL: u64 = 10_000_000;
/// The default `Machine::call_depth`. The EVM stack has 1,024 slots and every active call keeps a return address on
/// it, so deployed code fails before it gets this deep.
pub const CALL_DEPTH: usize = 1024;

/// Nested calls, blocks and expressions that a run may use on the caller's own stack. A deeper run starts again on a
/// thread.
const SHALLOW: usize = 32;
/// The most nested calls, blocks and expressions, whatever the call depth.
const NESTING: usize = 1 << 14;
/// Stack for one nesting level. An unoptimized build takes several KiB. The system commits pages only when used.
const LEVEL_STACK: usize = 32 << 10;
/// The stack of a deep run's thread.
const DEEP_STACK: usize = NESTING * LEVEL_STACK;
/// The most bytes that one value or encoding may take. The memory for them costs more gas than a block has.
const MAX_BYTES: usize = 1 << 24;

/// The bytes that one value may still take. It stops a length that nobody could pay for before the loop over it.
struct Budget(usize);

impl Budget {
    fn new() -> Budget {
        Budget(MAX_BYTES)
    }

    fn take(&mut self, bytes: usize) -> Result<(), Stop> {
        self.0 = self.0.checked_sub(bytes).ok_or(RunError::TooLong { limit: MAX_BYTES })?;
        Ok(())
    }

    /// Takes `size` bytes for each of `count` parts.
    fn take_each(&mut self, count: usize, size: usize) -> Result<(), Stop> {
        self.take(count.saturating_mul(size))
    }
}

/// A log without its address.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Log {
    /// The event's signature hash unless it is anonymous, then its indexed fields.
    pub topics: Vec<Word>,
    /// The other fields.
    pub data: Vec<u8>,
}

/// What a transaction would do.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Outcome {
    Returned {
        data: Vec<u8>,
        logs: Vec<Log>,
        /// Every persistent store in order, including those that change nothing.
        writes: Vec<(Word, Word)>,
    },
    /// Storage is as before the call.
    Reverted { data: Vec<u8> },
}

/// The interpreter could not finish, so the program has no result here.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RunError {
    /// The run needs more than `limit` steps (`Machine::fuel`).
    OutOfSteps { limit: u64 },
    /// The run needs more than `limit` active calls (`Machine::call_depth`).
    CallDepth { limit: usize },
    /// The run nests more than `limit` calls, blocks and expressions.
    Nesting { limit: usize },
    /// The run needs a deeper stack than its caller's, and the system refused the thread for it.
    NoThread { reason: String },
    /// The program has no such function. The checker keeps only reachable ones.
    UnknownFunction(String),
    /// The arguments given to `call_function` or `construct` are not values of the parameters' types.
    Arguments(String),
    /// The program cannot run as given, e.g. because it declares items that the export lacks.
    Program(String),
    /// The sender has less wei than the transaction sends, so no block can hold it.
    Funds { from: Address },
    /// The run asks how much gas is left.
    GasLeft,
    /// A call passes on at most `gas`, which may not be enough for the callee (`World::ample_gas`).
    GasCap { gas: BigUint },
    /// The run needs the compiled bytes of this program (`World::set_bytecode`).
    NoBytecode(String),
    /// The run calls a precompiled contract that the world lacks (`World::set_precompile`).
    Precompile(u8),
    /// The run needs the hash of this block (`Env::block_hashes`).
    BlockHash(u64),
    /// The run makes, reads, clears or encodes a value of more than `limit` bytes.
    TooLong { limit: usize },
}

impl fmt::Display for RunError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RunError::OutOfSteps { limit } => write!(f, "the interpreter reached its limit of {limit} steps"),
            RunError::CallDepth { limit } => write!(f, "the interpreter reached its limit of {limit} active calls"),
            RunError::Nesting { limit } => write!(f, "the interpreter reached its limit of {limit} nested evaluations"),
            RunError::NoThread { reason } => write!(f, "the interpreter could not start a thread: {reason}"),
            RunError::UnknownFunction(name) => write!(f, "the program has no function `{name}`"),
            RunError::Arguments(what) | RunError::Program(what) => f.write_str(what),
            RunError::Funds { from } => write!(f, "{from} has less wei than it sends"),
            RunError::GasLeft => write!(f, "the interpreter does not count gas, so `gasleft()` has no value"),
            RunError::GasCap { gas } => {
                write!(f, "the interpreter does not count gas, and cannot tell whether {gas} is enough for a call")
            }
            RunError::NoBytecode(name) => write!(f, "the interpreter was given no bytecode of `{name}`"),
            RunError::Precompile(number) => write!(f, "the interpreter has no precompiled contract {number}"),
            RunError::BlockHash(number) => write!(f, "the interpreter was given no hash of block {number}"),
            RunError::TooLong { limit } => write!(f, "the interpreter reached its limit of {limit} bytes in a value"),
        }
    }
}

impl std::error::Error for RunError {}

/// One deployed contract and its storage.
///
/// It reports its own logs and writes only. A contract that makes others log or store needs a `World`.
#[derive(Debug, Clone)]
pub struct Machine<'p> {
    contract: Arc<Contract<'p>>,
    world: World<'p>,
    /// The contract's own address, which `this` reads.
    address: Address,
    /// The most steps one call may take, as `World::fuel` counts them.
    pub fuel: u64,
    /// The most calls that may be active at once, the entry point included.
    pub call_depth: usize,
}

impl<'p> Machine<'p> {
    /// A machine with empty storage. `items` holds the Rattle functions behind `program.items`, and may be `None`
    /// when the program declares none.
    pub fn new(program: &'p Program, items: Option<&'p Export>, address: Address) -> Result<Machine<'p>> {
        let mut world = World::new();
        let contract = world.install_contract(address, program, items)?;
        Ok(Machine { contract, world, address, fuel: FUEL, call_depth: CALL_DEPTH })
    }

    /// The contract's storage.
    pub fn storage(&self) -> &Storage {
        self.world.storage(self.address)
    }

    /// Overwrites one slot from outside the program, e.g. with a word that no program would store.
    pub fn set_storage(&mut self, slot: Word, word: Word) {
        self.world.set_storage(self.address, slot, word);
    }

    /// Puts a word into the transient storage of the next call only (`World::set_transient`).
    pub fn set_transient(&mut self, slot: Word, word: Word) {
        self.world.set_transient(self.address, slot, word);
    }

    /// Runs the creation code. `args` are the words of the arguments' ABI encoding, canonical or not.
    pub fn construct(&mut self, caller: Address, args: &[BigUint]) -> Result<Outcome, RunError> {
        let mut words = vec![];
        for arg in args {
            words.extend(argument_word(arg)?);
        }
        let (contract, at) = (self.contract.clone(), self.address);
        self.run(caller, |run| run.reconstruct(caller, at, &contract, &words))
    }

    /// Calls the deployed contract with raw calldata and no value.
    pub fn call(&mut self, caller: Address, calldata: &[u8]) -> Result<Outcome, RunError> {
        let at = self.address;
        self.run(caller, |run| run.top_call(caller, at, &BigUint::ZERO, calldata))
    }

    /// Runs one function by its qualified name, whatever its visibility. A compound parameter takes its words in
    /// order, and so does the result. Unlike calldata, the words must be exactly the parameters'. No parameter may
    /// have a dynamic part. If the result has one, the ABI encodes it.
    pub fn call_function(&mut self, caller: Address, name: &str, args: &[BigUint]) -> Result<Outcome, RunError> {
        let contract = self.contract.clone();
        let program = contract.program;
        let functions = &program.functions;
        let id =
            functions.iter().position(|f| f.name == name).ok_or_else(|| RunError::UnknownFunction(name.to_owned()))?;
        let f = &functions[id];
        if f.param_types().any(|ty| abi::is_dynamic(program, ty)) {
            return Err(RunError::Arguments(format!("`{name}` takes values without a plain word layout")));
        }
        let expected: usize = f.param_types().map(|ty| program.words(ty)).sum();
        if args.len() != expected {
            return Err(RunError::Arguments(format!("`{name}` takes {expected} words, not {}", args.len())));
        }
        let words = args.iter().map(argument_word).collect::<Result<Vec<_>, _>>()?;
        let mut words = words.into_iter();
        let mut values = vec![];
        for ty in f.param_types() {
            let value = assemble(program, ty, &mut words);
            values.push(value.ok_or_else(|| RunError::Arguments(format!("noncanonical argument of `{name}`")))?);
        }
        let at = self.address;
        self.run(caller, |run| run.top_function(caller, at, &contract, id, values.clone()))
    }

    /// Runs `job` and reports what it did to this contract.
    fn run(
        &mut self,
        caller: Address,
        job: impl Fn(&mut Run<'_, 'p>) -> Result<Reply, Stop> + Sync,
    ) -> Result<Outcome, RunError> {
        (self.world.fuel, self.world.call_depth) = (self.fuel, self.call_depth);
        let done = self.world.run(caller, job).map_err(Stop::into_error);
        let done = done.map_err(|e| e.expect("a message turns a revert into its result"))?;
        Ok(match done.value {
            Ok(data) => {
                let logs = done.logs.into_iter().filter(|l| l.address == self.address).map(|l| l.log).collect();
                let writes =
                    done.writes.into_iter().filter(|w| w.address == self.address && w.region == Region::Persistent);
                Outcome::Returned { data, logs, writes: writes.map(|w| (w.slot, w.word)).collect() }
            }
            Err(data) => Outcome::Reverted { data },
        })
    }
}

/// Fails unless every item that the program or a child declares is a function of the export with the declared layout.
fn check_items(program: &Program, items: Option<&Export>) -> Result<()> {
    for item in &program.items {
        let Some(f) = items.and_then(|export| export.function(&item.name)) else {
            bail!("the export has no function `{}`", item.name);
        };
        let scalars = |types: &[Ty]| types.iter().map(limb_count).sum::<usize>();
        if f.params.len() != scalars(&item.params) || f.result.scalars() != scalars(&item.results) {
            bail!("the exported `{}` does not have the declared parameters and results", item.name);
        }
    }
    program.children.iter().try_for_each(|child| check_items(child, items))
}

/// A `uint256` is two `u128` limbs, and a `uint64` or `bool` one scalar.
fn limb_count(ty: &Ty) -> usize {
    if *ty == Ty::Uint(256) { 2 } else { 1 }
}

fn argument_word(arg: &BigUint) -> Result<Word, RunError> {
    word_of(arg).ok_or_else(|| RunError::Arguments(format!("argument {arg} is not below 2^256")))
}

/// Reads a value from its words in order. `None` when one is not canonical.
fn assemble(program: &Program, ty: &Ty, words: &mut std::vec::IntoIter<Word>) -> Option<Value> {
    let parts: Vec<&Ty> = match ty {
        Ty::Struct(i) => program.structs[*i].fields.iter().map(|(_, ty)| ty).collect(),
        Ty::Array(ty, n) => vec![&**ty; *n],
        _ => return decode(program, ty, &words.next().expect("the caller counted the words")),
    };
    parts.into_iter().map(|ty| assemble(program, ty, words)).collect::<Option<_>>().map(Value::Parts)
}

/// Appends the value's words in order.
fn flatten(value: &Value, out: &mut Vec<u8>) {
    match value {
        Value::Parts(parts) => parts.iter().for_each(|part| flatten(part, out)),
        word => out.extend(word.encode()),
    }
}
