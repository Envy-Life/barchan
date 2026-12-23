//! The accounts that a transaction runs on, and what it reports.
//!
//! A run changes the accounts at once, so a callback sees every earlier write. An undo log takes back what a failed
//! call, creation or transaction did.

use std::collections::BTreeMap;
use std::fmt;
use std::sync::Arc;

use anyhow::{Result, bail};
use num_bigint::BigUint;
use sha2::{Digest, Sha256};

use crate::address::Address;
use crate::codegen::abi::{keccak256, selector};
use crate::lang::ir::{Entry, Program, Region};
use crate::mir::export::Export;
use crate::mir::validate::validate_export;

use super::message::{Host, Reply};
use super::run::{Finished, Halt, Run, Stop};
use super::value::{Value, Word, initial};
use super::{CALL_DEPTH, DEEP_STACK, FUEL, Log, NESTING, RunError, SHALLOW, check_items};

/// Storage by slot. A slot that is absent holds zero, and no entry is zero.
pub type Storage = BTreeMap<Word, Word>;

static EMPTY: Storage = Storage::new();

/// The default `World::ample_gas`.
pub const AMPLE_GAS: u64 = 100_000;

/// What a peer written in Rust does when it is called: it returns its reply, or `Halt::revert(data)`.
///
/// A run that needs a deeper stack starts again, so a peer may run twice for one transaction. It must keep its state
/// in the storage that `Host` gives it.
pub type Native = dyn Fn(&mut Host) -> Result<Vec<u8>, Halt> + Send + Sync;

/// A precompiled contract: its output, or `None` when it fails.
pub type Precompile = fn(&[u8]) -> Option<Vec<u8>>;

/// A program's bytes, as some compiler made them.
#[derive(Debug, Clone)]
pub struct Bytecode {
    /// Without constructor arguments.
    pub creation: Vec<u8>,
    /// With zeros for the immutables.
    pub runtime: Vec<u8>,
    /// Where `runtime` holds each immutable, by `Immutable::qualified_name`.
    pub immutables: BTreeMap<String, Vec<usize>>,
}

type BytecodeOf<'p> = dyn Fn(&Program) -> Option<Bytecode> + Send + Sync + 'p;

/// The transaction and block that a program can ask about. The interpreter charges no fees.
#[derive(Debug, Clone)]
pub struct Env {
    pub gas_price: u128,
    pub blob_hashes: Vec<Word>,
    pub number: u64,
    pub timestamp: u64,
    pub chain_id: u64,
    pub base_fee: u128,
    pub blob_base_fee: u128,
    pub prev_randao: Word,
    pub gas_limit: u64,
    pub coinbase: Address,
    /// By block number. A program that asks for a missing one of the last 256 has no result.
    pub block_hashes: BTreeMap<u64, Word>,
}

impl Default for Env {
    /// Zeros.
    fn default() -> Env {
        Env {
            gas_price: 0,
            blob_hashes: vec![],
            number: 0,
            timestamp: 0,
            chain_id: 0,
            base_fee: 0,
            blob_base_fee: 0,
            prev_randao: [0; 32],
            gas_limit: 0,
            coinbase: Address::ZERO,
            block_hashes: BTreeMap::new(),
        }
    }
}

/// A program that an account runs.
#[derive(Debug)]
pub(super) struct Contract<'p> {
    pub program: &'p Program,
    pub items: Option<&'p Export>,
    pub selectors: BTreeMap<[u8; 4], &'p Entry>,
}

impl<'p> Contract<'p> {
    pub fn new(program: &'p Program, items: Option<&'p Export>) -> Result<Arc<Contract<'p>>> {
        if let Some(export) = items {
            validate_export(export)?;
        }
        check_items(program, items)?;
        Self::of_checked(program, items)
    }

    /// For a program whose items `new` has checked, itself or as a child of another.
    pub fn of_checked(program: &'p Program, items: Option<&'p Export>) -> Result<Arc<Contract<'p>>> {
        let mut selectors = BTreeMap::new();
        for entry in &program.entries {
            let selector = selector(&program.signature(entry));
            if selectors.insert(selector, entry).is_some() {
                bail!("two entry points have the selector 0x{}", hex::encode(selector));
            }
        }
        Ok(Arc::new(Contract { program, items, selectors }))
    }

    /// The program's immutables before the constructor assigns any.
    pub fn blank_immutables(&self) -> Vec<Value> {
        self.program.immutables.iter().map(|i| initial(self.program, &i.ty)).collect()
    }
}

/// What an account runs when it is called.
#[derive(Clone, Default)]
pub(super) enum Code<'p> {
    /// Nothing, as for a wallet or a contract whose constructor still runs.
    #[default]
    None,
    /// A program and its immutables.
    Contract(Arc<Contract<'p>>, Vec<Value>),
    /// A peer written in Rust.
    Native { bytes: Vec<u8>, run: Arc<Native> },
}

impl fmt::Debug for Code<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Code::None => f.write_str("None"),
            Code::Contract(contract, _) => write!(f, "Contract({})", contract.program.name),
            Code::Native { bytes, .. } => write!(f, "Native(0x{})", hex::encode(bytes)),
        }
    }
}

#[derive(Debug, Clone, Default)]
pub(super) struct Account<'p> {
    pub balance: BigUint,
    pub nonce: u64,
    pub storage: Storage,
    pub code: Code<'p>,
}

/// A log and the account that emitted it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Emitted {
    pub address: Address,
    pub log: Log,
}

/// A store to one account's persistent or transient storage.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Write {
    pub address: Address,
    pub region: Region,
    pub slot: Word,
    pub word: Word,
}

/// What a transaction did.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Receipt {
    /// The returned data, or the data of the revert that undid everything but the sender's nonce.
    pub result: Result<Vec<u8>, Vec<u8>>,
    /// The new contract, if a creation succeeded.
    pub created: Option<Address>,
    /// In order, without those of failed calls.
    pub logs: Vec<Emitted>,
    /// Every store in order, including those that change nothing, without those of failed calls.
    pub writes: Vec<Write>,
}

/// How to take back one change.
#[derive(Debug, Clone)]
enum Undo<'p> {
    Balance(Address, BigUint),
    Nonce(Address, u64),
    Code(Address, Code<'p>),
    Slot(Region, Address, Word, Word),
}

/// A point to go back to.
#[derive(Debug, Clone, Copy)]
pub(super) struct Mark {
    undo: usize,
    logs: usize,
    writes: usize,
}

/// Accounts, with the block and transaction they run in.
///
/// Gas is not modelled: a call never runs out of it, and a failure that would burn all of it is an empty revert.
#[derive(Clone)]
pub struct World<'p> {
    pub env: Env,
    /// The most steps one transaction may take. Each statement that starts is a step, and so is each loop iteration
    /// whose body starts and each message to another account. So that a step takes a bounded time, each word that a
    /// value has beyond its first is one too, whenever an expression gives the value. So is each element that is
    /// cleared in storage and each slot of data that a `bytes` or `string` there gets or loses.
    pub fuel: u64,
    /// The most functions and peers that may be active at once, over all accounts.
    pub call_depth: usize,
    /// A `gas` option of at least this much counts as enough for the callee. Less has no result here, except that a
    /// call with none at all fails.
    pub ample_gas: u64,
    /// The stack of a deep run's thread, in bytes. Only tests change it.
    pub(super) deep_stack: usize,
    /// The threads started so far.
    #[cfg(test)]
    pub(super) threads: usize,
    accounts: BTreeMap<Address, Account<'p>>,
    /// Transient storage by account and slot, without zeros. Empty between transactions, but for what a test puts there.
    transient: BTreeMap<(Address, Word), Word>,
    precompiles: BTreeMap<u8, Precompile>,
    bytecode: Option<Arc<BytecodeOf<'p>>>,
    undo: Vec<Undo<'p>>,
    logs: Vec<Emitted>,
    writes: Vec<Write>,
}

impl fmt::Debug for World<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("World").field("env", &self.env).field("accounts", &self.accounts).finish_non_exhaustive()
    }
}

impl Default for World<'_> {
    fn default() -> Self {
        World::new()
    }
}

/// What the caller of a `World` sets up and reads.
impl<'p> World<'p> {
    /// No accounts, and the precompiled contracts `sha256` (2) and identity (4).
    pub fn new() -> World<'p> {
        World {
            env: Env::default(),
            fuel: FUEL,
            call_depth: CALL_DEPTH,
            ample_gas: AMPLE_GAS,
            deep_stack: DEEP_STACK,
            #[cfg(test)]
            threads: 0,
            accounts: BTreeMap::new(),
            transient: BTreeMap::new(),
            precompiles: BTreeMap::from([
                (2, (|input| Some(Sha256::digest(input).to_vec())) as Precompile),
                (4, |input| Some(input.to_vec())),
            ]),
            bytecode: None,
            undo: vec![],
            logs: vec![],
            writes: vec![],
        }
    }

    /// Makes `address` a contract that runs `program`, without running its constructor, so its immutables are zero. `items` holds the Rattle
    /// functions of the program and its children, and may be `None` when they declare none.
    pub fn install(&mut self, address: Address, program: &'p Program, items: Option<&'p Export>) -> Result<()> {
        self.install_contract(address, program, items).map(drop)
    }

    pub(super) fn install_contract(
        &mut self,
        address: Address,
        program: &'p Program,
        items: Option<&'p Export>,
    ) -> Result<Arc<Contract<'p>>> {
        let contract = Contract::new(program, items)?;
        self.install_code(address, Code::Contract(contract.clone(), contract.blank_immutables()));
        Ok(contract)
    }

    /// Makes `address` a contract that runs `peer`. `bytes` is the code that others see there.
    pub fn install_native(
        &mut self,
        address: Address,
        bytes: &[u8],
        peer: impl Fn(&mut Host) -> Result<Vec<u8>, Halt> + Send + Sync + 'static,
    ) {
        assert!(!bytes.is_empty(), "an account without code is no contract");
        self.install_code(address, Code::Native { bytes: bytes.to_vec(), run: Arc::new(peer) });
    }

    fn install_code(&mut self, address: Address, code: Code<'p>) {
        let account = self.accounts.entry(address).or_default();
        account.code = code;
        account.nonce = account.nonce.max(1);
    }

    /// Sets what the precompiled contract at address `number` does. Without this, `ripemd160`, `ecrecover` and calls
    /// of the others have no result.
    pub fn set_precompile(&mut self, number: u8, run: Precompile) {
        self.precompiles.insert(number, run);
    }

    /// Sets where the bytes of programs come from. Without this, a `CREATE2` and reading a program's code have no
    /// result.
    pub fn set_bytecode(&mut self, of: impl Fn(&Program) -> Option<Bytecode> + Send + Sync + 'p) {
        self.bytecode = Some(Arc::new(of));
    }

    /// The account's wei.
    pub fn balance(&self, address: Address) -> BigUint {
        self.accounts.get(&address).map_or(BigUint::ZERO, |a| a.balance.clone())
    }

    /// Gives the account this much wei, whatever it held.
    pub fn set_balance(&mut self, address: Address, wei: impl Into<BigUint>) {
        self.accounts.entry(address).or_default().balance = wei.into();
    }

    /// The transactions that a wallet has sent, or one more than the contracts that a contract has created.
    pub fn nonce(&self, address: Address) -> u64 {
        self.accounts.get(&address).map_or(0, |a| a.nonce)
    }

    /// Overwrites what `nonce` gives.
    pub fn set_nonce(&mut self, address: Address, nonce: u64) {
        self.accounts.entry(address).or_default().nonce = nonce;
    }

    /// The account's storage, which is empty for one that was never used.
    pub fn storage(&self, address: Address) -> &Storage {
        self.accounts.get(&address).map_or(&EMPTY, |a| &a.storage)
    }

    /// Overwrites one slot from outside any program, e.g. with a word that no program would store.
    pub fn set_storage(&mut self, address: Address, slot: Word, word: Word) {
        put(&mut self.accounts.entry(address).or_default().storage, slot, word);
    }

    /// Puts a word into the transient storage with which the next transaction starts, and only that one. No node can do
    /// this; it shows how a program reads a word that it would not store.
    pub fn set_transient(&mut self, address: Address, slot: Word, word: Word) {
        if word == [0; 32] {
            self.transient.remove(&(address, slot));
        } else {
            self.transient.insert((address, slot), word);
        }
    }

    /// Whether a contract is installed at `address`.
    pub fn has_code(&self, address: Address) -> bool {
        self.accounts.get(&address).is_some_and(|a| !matches!(a.code, Code::None))
    }

    /// Sends `data` and `value` wei from the wallet `from`, which becomes `tx.origin`.
    pub fn transact(&mut self, from: Address, to: Address, value: &BigUint, data: &[u8]) -> Result<Receipt, RunError> {
        self.send(from, value, |run| Ok((run.top_call(from, to, value, data)?, None)))
    }

    /// Creates a contract from the wallet `from`. `args` is the encoding of the constructor's arguments.
    pub fn create(
        &mut self,
        from: Address,
        program: &'p Program,
        items: Option<&'p Export>,
        value: &BigUint,
        args: &[u8],
    ) -> Result<Receipt, RunError> {
        let contract = Contract::new(program, items).map_err(|e| RunError::Program(format!("{e:#}")))?;
        let at = create_address(from, self.nonce(from));
        self.send(from, value, |run| {
            let result = run.build(from, at, &contract, value, args)?;
            Ok((result, Some(at)))
        })
    }

    /// Counts the transaction, runs it and collects its receipt.
    fn send(
        &mut self,
        from: Address,
        value: &BigUint,
        job: impl Fn(&mut Run<'_, 'p>) -> Result<(Reply, Option<Address>), Stop> + Sync,
    ) -> Result<Receipt, RunError> {
        if self.balance(from) < *value {
            return Err(RunError::Funds { from });
        }
        // `job` finds the sender with this nonce. An error takes it back.
        let nonce = self.nonce(from);
        self.set_nonce(from, nonce + 1);
        match self.run(from, job) {
            Ok(Finished { value: (result, at), logs, writes }) => {
                let created = at.filter(|_| result.is_ok());
                Ok(Receipt { result, created, logs, writes })
            }
            Err(stop) => {
                self.set_nonce(from, nonce);
                Err(stop.into_error().expect("`job` turns a revert into its result"))
            }
        }
    }

    /// Runs `job` and keeps what it changed only if it succeeds.
    ///
    /// The first attempt uses the caller's stack. If the run nests too deeply for that, everything the attempt did is
    /// undone and the run starts again on one thread whose stack holds every level that `NESTING` admits.
    pub(super) fn run<T: Send>(
        &mut self,
        origin: Address,
        job: impl Fn(&mut Run<'_, 'p>) -> Result<T, Stop> + Sync,
    ) -> Result<Finished<T>, Stop> {
        let result = match self.attempt(origin, &job, SHALLOW) {
            Err(Stop::NeedsDeepStack) => {
                let stack = self.deep_stack;
                let result = std::thread::scope(|scope| {
                    let deep = || self.attempt(origin, &job, NESTING);
                    let thread = std::thread::Builder::new().stack_size(stack).spawn_scoped(scope, deep);
                    let thread = thread.map_err(|e| RunError::NoThread { reason: e.to_string() })?;
                    Ok::<_, RunError>(thread.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic)))
                })?;
                #[cfg(test)]
                {
                    self.threads += 1;
                }
                result
            }
            result => result,
        };
        if matches!(result, Err(Stop::NeedsDeepStack)) {
            unreachable!("the thread's stack holds every admitted level");
        }
        self.transient.clear();
        result
    }

    fn attempt<T>(
        &mut self,
        origin: Address,
        job: &impl Fn(&mut Run<'_, 'p>) -> Result<T, Stop>,
        levels: usize,
    ) -> Result<Finished<T>, Stop> {
        let start = self.mark();
        let result = job(&mut Run::new(self, origin, levels));
        if result.is_err() {
            self.rollback(start);
        }
        self.undo.clear();
        let (logs, writes) = (std::mem::take(&mut self.logs), std::mem::take(&mut self.writes));
        Ok(Finished { value: result?, logs, writes })
    }
}

/// What a run reads and changes.
impl<'p> World<'p> {
    pub(super) fn mark(&self) -> Mark {
        Mark { undo: self.undo.len(), logs: self.logs.len(), writes: self.writes.len() }
    }

    pub(super) fn rollback(&mut self, to: Mark) {
        for undo in self.undo.split_off(to.undo).into_iter().rev() {
            match undo {
                Undo::Balance(at, wei) => self.set_balance(at, wei),
                Undo::Nonce(at, nonce) => self.set_nonce(at, nonce),
                Undo::Code(at, code) => self.accounts.entry(at).or_default().code = code,
                Undo::Slot(region, at, slot, word) => self.put(region, at, slot, word),
            }
        }
        self.logs.truncate(to.logs);
        self.writes.truncate(to.writes);
    }

    pub(super) fn code(&self, address: Address) -> Code<'p> {
        self.accounts.get(&address).map_or(Code::None, |a| a.code.clone())
    }

    pub(super) fn load(&self, region: Region, address: Address, slot: &Word) -> Word {
        let word = match region {
            Region::Persistent => self.storage(address).get(slot),
            Region::Transient => self.transient.get(&(address, *slot)),
        };
        word.copied().unwrap_or_default()
    }

    pub(super) fn store(&mut self, region: Region, address: Address, slot: Word, word: Word) {
        self.undo.push(Undo::Slot(region, address, slot, self.load(region, address, &slot)));
        self.put(region, address, slot, word);
        self.writes.push(Write { address, region, slot, word });
    }

    fn put(&mut self, region: Region, address: Address, slot: Word, word: Word) {
        match region {
            Region::Persistent => self.set_storage(address, slot, word),
            Region::Transient => self.set_transient(address, slot, word),
        }
    }

    pub(super) fn log(&mut self, address: Address, log: Log) {
        self.logs.push(Emitted { address, log });
    }

    /// The caller has checked that `from` has enough.
    pub(super) fn transfer(&mut self, from: Address, to: Address, value: &BigUint) {
        let left = self.balance(from) - value;
        self.change_balance(from, left);
        // Read after the change, since both may be one account.
        let sum = self.balance(to) + value;
        self.change_balance(to, sum);
    }

    fn change_balance(&mut self, address: Address, wei: BigUint) {
        self.undo.push(Undo::Balance(address, self.balance(address)));
        self.set_balance(address, wei);
    }

    pub(super) fn change_nonce(&mut self, address: Address, nonce: u64) {
        self.undo.push(Undo::Nonce(address, self.nonce(address)));
        self.set_nonce(address, nonce);
    }

    pub(super) fn change_code(&mut self, address: Address, code: Code<'p>) {
        self.undo.push(Undo::Code(address, self.code(address)));
        self.accounts.entry(address).or_default().code = code;
    }

    /// Whether the account is as if it had never been used. Its storage does not count.
    pub(super) fn is_empty(&self, address: Address) -> bool {
        !self.has_code(address) && self.nonce(address) == 0 && self.balance(address) == BigUint::ZERO
    }

    pub(super) fn bytecode(&self, program: &Program) -> Result<Bytecode, RunError> {
        let of = self.bytecode.as_ref().and_then(|of| of(program));
        of.ok_or_else(|| RunError::NoBytecode(program.name.clone()))
    }

    /// The bytes at `address`.
    pub(super) fn code_bytes(&self, address: Address) -> Result<Vec<u8>, RunError> {
        Ok(match self.code(address) {
            Code::None => vec![],
            Code::Contract(contract, immutables) => {
                let mut code = self.bytecode(contract.program)?;
                for (immutable, value) in contract.program.immutables.iter().zip(&immutables) {
                    for &start in code.immutables.get(&immutable.qualified_name()).into_iter().flatten() {
                        code.runtime[start..start + 32].copy_from_slice(&value.encode());
                    }
                }
                code.runtime
            }
            Code::Native { bytes, .. } => bytes,
        })
    }

    /// Runs the precompiled contract `number`.
    pub(super) fn precompile(&self, number: u8, input: &[u8]) -> Result<Option<Vec<u8>>, RunError> {
        let run = self.precompiles.get(&number).ok_or(RunError::Precompile(number))?;
        Ok(run(input))
    }
}

/// Sets a slot, and keeps `Storage` free of zeros.
pub(super) fn put(storage: &mut Storage, slot: Word, word: Word) {
    if word == [0; 32] {
        storage.remove(&slot);
    } else {
        storage.insert(slot, word);
    }
}

/// The address of the contract that `creator` creates with `CREATE` when its nonce is `nonce`: the last 20 bytes of the
/// hash of the RLP list of both.
pub fn create_address(creator: Address, nonce: u64) -> Address {
    let digits = nonce.to_be_bytes();
    let digits = &digits[digits.iter().take_while(|b| **b == 0).count()..];
    let mut list = vec![0x80 + 20];
    list.extend(creator.0);
    match digits {
        [one] if *one < 0x80 => list.push(*one),
        _ => {
            list.push(0x80 + digits.len() as u8);
            list.extend(digits);
        }
    }
    list.insert(0, 0xc0 + list.len() as u8);
    last_20(&keccak256(&list))
}

/// The address of the contract that `creator` creates with `CREATE2` (EIP-1014). `init` is the creation code with the
/// constructor's arguments.
pub fn create2_address(creator: Address, salt: &Word, init: &[u8]) -> Address {
    last_20(&keccak256(&[&[0xff], &creator.0[..], salt, &keccak256(init)].concat()))
}

fn last_20(hash: &Word) -> Address {
    Address(hash[12..].try_into().expect("20 bytes"))
}
