//! Messages between accounts: calls, creations and what they undo when they fail.

use std::cell::RefCell;
use std::sync::Arc;

use num_bigint::BigUint;

use crate::address::Address;
use crate::lang::ir::{CallKind, FnId, Function, Mutability, Region, Ty};

use super::run::{EMPTY_REVERT, Halt, Run, Stop};
use super::value::{Value, Word};
use super::world::{Code, Contract, create_address, create2_address};
use super::{Env, Log, RunError, abi, flatten};

/// What a message returned, or the data of the failure that undid it.
pub(super) type Reply = Result<Vec<u8>, Vec<u8>>;

/// The highest precompiled contract that a node may have at an address of one byte (EIP-2537).
const LAST_PRECOMPILE: u8 = 0x11;

/// What code can ask about the message that runs it.
#[derive(Debug, Clone)]
pub(super) struct Context {
    /// The account whose storage and balance the code uses.
    pub this: Address,
    pub caller: Address,
    pub value: BigUint,
    pub data: Vec<u8>,
    pub is_static: bool,
    /// The immutables of the code that runs, which a delegated call takes from the callee. Only the constructor changes
    /// them.
    pub immutables: RefCell<Vec<Value>>,
}

impl Context {
    /// For a message whose code is not known yet.
    fn new(this: Address, caller: Address, value: BigUint, data: Vec<u8>, is_static: bool) -> Context {
        Context { this, caller, value, data, is_static, immutables: RefCell::default() }
    }
}

/// A low-level call that a contract or a peer makes.
pub(super) struct Outgoing {
    pub kind: CallKind,
    pub to: Address,
    pub value: BigUint,
    /// The most gas to pass on.
    pub gas: Option<BigUint>,
    pub data: Vec<u8>,
}

impl<'p> Run<'_, 'p> {
    /// The transaction's own message.
    pub fn top_call(&mut self, from: Address, to: Address, value: &BigUint, data: &[u8]) -> Result<Reply, Stop> {
        let cx = Context::new(to, from, value.clone(), data.to_vec(), false);
        self.deliver(to, cx, true)
    }

    /// Runs the constructor again on a contract that exists. Its code is absent meanwhile, as during a creation.
    pub fn reconstruct(
        &mut self,
        from: Address,
        at: Address,
        contract: &Arc<Contract<'p>>,
        args: &[u8],
    ) -> Result<Reply, Stop> {
        self.guarded(|run| {
            run.world.change_code(at, Code::None);
            run.constructor(from, at, contract, &BigUint::ZERO, args)
        })
    }

    /// Runs one function of `contract`, and gives its result's words, or its encoding if a part of it is dynamic.
    pub fn top_function(
        &mut self,
        from: Address,
        at: Address,
        contract: &Contract<'p>,
        id: FnId,
        args: Vec<Value>,
    ) -> Result<Reply, Stop> {
        let cx = Context::new(at, from, BigUint::ZERO, vec![], false);
        cx.immutables.replace(match self.world.code(at) {
            Code::Contract(_, immutables) => immutables,
            _ => contract.blank_immutables(),
        });
        self.guarded(|run| {
            let result = run.call(contract, &cx, id, args)?;
            let ty = &contract.program.functions[id].result;
            if ty.components().iter().any(|ty| abi::is_dynamic(contract.program, ty)) {
                return Ok(abi::encode(contract.program, ty.components(), &result.components(ty)));
            }
            let mut data = vec![];
            flatten(&result, &mut data);
            Ok(data)
        })
    }

    /// A call from the code that runs in `from`.
    pub fn send(&mut self, from: &Context, out: Outgoing) -> Result<Reply, Stop> {
        let Outgoing { kind, to, value, gas, data } = out;
        let pays = value != BigUint::ZERO;
        if pays && from.is_static {
            return Err(EMPTY_REVERT);
        }
        self.step()?;
        if let Some(gas) = gas
            && self.runs(to)
            && gas < BigUint::from(self.world.ample_gas)
        {
            // The callee's first instruction already costs gas. With value it would have a stipend.
            return if gas == BigUint::ZERO && !pays { Ok(Err(vec![])) } else { Err(RunError::GasCap { gas }.into()) };
        }
        let cx = match kind {
            CallKind::Call => Context::new(to, from.this, value, data, from.is_static),
            CallKind::Static => Context::new(to, from.this, value, data, true),
            CallKind::Delegate => Context::new(from.this, from.caller, from.value.clone(), data, from.is_static),
        };
        self.nested(|run| run.deliver(to, cx, kind == CallKind::Call))
    }

    /// Creates a contract from the code that runs in `from`. `args` is the encoding of the constructor's arguments.
    pub fn create(
        &mut self,
        from: &Context,
        contract: &Arc<Contract<'p>>,
        value: &BigUint,
        salt: Option<Word>,
        args: &[u8],
    ) -> Result<Result<Address, Vec<u8>>, Stop> {
        if from.is_static {
            return Err(EMPTY_REVERT);
        }
        self.step()?;
        if self.world.balance(from.this) < *value {
            return Ok(Err(vec![]));
        }
        // The nonce counts the attempt, even when the constructor reverts.
        let nonce = self.world.nonce(from.this);
        self.world.change_nonce(from.this, nonce + 1);
        let at = match salt {
            Some(salt) => {
                let mut init = self.world.bytecode(contract.program)?.creation;
                init.extend(args);
                create2_address(from.this, &salt, &init)
            }
            None => create_address(from.this, nonce),
        };
        let built = self.nested(|run| run.build(from.this, at, contract, value, args))?;
        Ok(built.map(|_| at))
    }

    /// Whether a call of `address` runs anything.
    fn runs(&self, address: Address) -> bool {
        self.world.has_code(address) || precompile_number(address).is_some()
    }

    /// Runs `job`, and undoes what it did if it reverts.
    fn guarded(&mut self, job: impl FnOnce(&mut Self) -> Result<Vec<u8>, Stop>) -> Result<Reply, Stop> {
        let (mark, calls) = (self.world.mark(), self.calls);
        match job(self) {
            Ok(data) => Ok(Ok(data)),
            Err(Stop::Revert(data)) => {
                self.world.rollback(mark);
                self.calls = calls;
                Ok(Err(data))
            }
            Err(stop) => Err(stop),
        }
    }

    /// Runs the code at `code` in `cx`. `pays` says that the caller sends the value, and not only shows it.
    fn deliver(&mut self, code: Address, cx: Context, pays: bool) -> Result<Reply, Stop> {
        if pays && self.world.balance(cx.caller) < cx.value {
            return Ok(Err(vec![]));
        }
        self.guarded(|run| {
            if pays && cx.value != BigUint::ZERO {
                run.world.transfer(cx.caller, cx.this, &cx.value);
            }
            match run.world.code(code) {
                Code::Contract(contract, immutables) => {
                    cx.immutables.replace(immutables);
                    run.dispatch(&contract, &cx)
                }
                Code::Native { run: peer, .. } => {
                    run.enter()?;
                    let reply = peer(&mut Host { run, cx: &cx }).map_err(|Halt(stop)| stop)?;
                    run.calls -= 1;
                    Ok(reply)
                }
                Code::None => match precompile_number(code) {
                    Some(number) => run.world.precompile(number, &cx.data)?.ok_or(EMPTY_REVERT),
                    None => Ok(vec![]),
                },
            }
        })
    }

    /// Decodes the arguments of `f` as the ABI does.
    fn arguments(&mut self, contract: &Contract, f: &Function, data: &[u8]) -> Result<Vec<Value>, Stop> {
        let args = abi::decode_all(contract.program, f.param_types(), data)?;
        args.iter().try_for_each(|arg| self.charge(arg))?;
        Ok(args)
    }

    /// Finds the entry point that the calldata names, and runs it.
    fn dispatch(&mut self, contract: &Contract<'p>, cx: &Context) -> Result<Vec<u8>, Stop> {
        let program = contract.program;
        let named = cx.data.split_first_chunk().and_then(|(selector, args)| {
            let entry = contract.selectors.get(selector)?;
            Some((*entry, args))
        });
        if let Some((entry, args)) = named {
            accepts(entry.mutability == Mutability::Payable, &cx.value)?;
            let f = &program.functions[entry.function];
            let args = self.arguments(contract, f, args)?;
            let result = self.call(contract, cx, entry.function, args)?;
            return Ok(abi::encode(program, f.result.components(), &result.components(&f.result)));
        }
        if let (Some(receive), true) = (program.receive, cx.data.is_empty()) {
            self.call(contract, cx, receive, vec![])?;
            return Ok(vec![]);
        }
        let Some((fallback, mutability)) = program.fallback else { return Err(EMPTY_REVERT) };
        accepts(mutability == Mutability::Payable, &cx.value)?;
        let f = &program.functions[fallback];
        let args = f.params.iter().map(|_| Value::Data(cx.data.clone())).collect();
        let result = self.call(contract, cx, fallback, args)?;
        // The output is raw.
        Ok(if f.result == Ty::Unit { vec![] } else { result.data() })
    }

    /// Creates `contract` at `at`, for a transaction or for the code of `creator`.
    pub fn build(
        &mut self,
        creator: Address,
        at: Address,
        contract: &Arc<Contract<'p>>,
        value: &BigUint,
        args: &[u8],
    ) -> Result<Reply, Stop> {
        if self.world.has_code(at) || self.world.nonce(at) != 0 || !self.world.storage(at).is_empty() {
            return Ok(Err(vec![]));
        }
        self.guarded(|run| {
            run.world.change_nonce(at, 1);
            run.world.transfer(creator, at, value);
            run.constructor(creator, at, contract, value, args)
        })
    }

    /// Runs the constructor and installs the code.
    fn constructor(
        &mut self,
        creator: Address,
        at: Address,
        contract: &Arc<Contract<'p>>,
        value: &BigUint,
        args: &[u8],
    ) -> Result<Vec<u8>, Stop> {
        let program = contract.program;
        accepts(program.payable_constructor, value)?;
        // The arguments follow the creation code, so there is no calldata.
        let cx = Context::new(at, creator, value.clone(), vec![], false);
        cx.immutables.replace(contract.blank_immutables());
        if let Some(id) = program.constructor {
            let args = self.arguments(contract, &program.functions[id], args)?;
            self.call(contract, &cx, id, args)?;
        }
        self.world.change_code(at, Code::Contract(contract.clone(), cx.immutables.into_inner()));
        Ok(vec![])
    }
}

/// Whether the message succeeded, and what it gave back.
pub(super) fn flag(reply: Reply) -> (bool, Vec<u8>) {
    match reply {
        Ok(data) => (true, data),
        Err(data) => (false, data),
    }
}

/// Reverts unless `value` is zero or the code is `payable`.
fn accepts(payable: bool, value: &BigUint) -> Result<(), Stop> {
    if payable || *value == BigUint::ZERO { Ok(()) } else { Err(EMPTY_REVERT) }
}

fn precompile_number(address: Address) -> Option<u8> {
    let (zeros, number) = address.0.split_at(19);
    (zeros.iter().all(|b| *b == 0) && (1..=LAST_PRECOMPILE).contains(&number[0])).then_some(number[0])
}

/// What a peer written in Rust can see and do while it is called.
pub struct Host<'h, 'w, 'p> {
    run: &'h mut Run<'w, 'p>,
    cx: &'h Context,
}

impl Host<'_, '_, '_> {
    /// The account whose storage and balance the peer uses: its own, unless the call is delegated.
    pub fn this(&self) -> Address {
        self.cx.this
    }

    /// `msg.sender`
    pub fn caller(&self) -> Address {
        self.cx.caller
    }

    /// The wallet that sent the transaction.
    pub fn origin(&self) -> Address {
        self.run.origin
    }

    /// The wei sent with this call. A delegated call shows its caller's.
    pub fn value(&self) -> &BigUint {
        &self.cx.value
    }

    /// The calldata.
    pub fn data(&self) -> &[u8] {
        &self.cx.data
    }

    /// The transaction and block.
    pub fn env(&self) -> &Env {
        &self.run.world.env
    }

    /// The wei that `address` holds now.
    pub fn balance(&self, address: Address) -> BigUint {
        self.run.world.balance(address)
    }

    /// The word at `slot` of the storage of `this`.
    pub fn load(&self, slot: Word) -> Word {
        self.run.world.load(Region::Persistent, self.cx.this, &slot)
    }

    /// Fails in a static call.
    pub fn store(&mut self, slot: Word, word: Word) -> Result<(), Halt> {
        Ok(self.run.store(self.cx, Region::Persistent, slot, word)?)
    }

    /// Fails in a static call.
    pub fn log(&mut self, topics: Vec<Word>, data: Vec<u8>) -> Result<(), Halt> {
        Ok(self.run.log(self.cx, Log { topics, data })?)
    }

    /// Calls `to`, and says whether the call succeeded and what it gave back. A delegated or static call has no
    /// `value` of its own.
    pub fn call(
        &mut self,
        kind: CallKind,
        to: Address,
        value: impl Into<BigUint>,
        data: &[u8],
    ) -> Result<(bool, Vec<u8>), Halt> {
        let value = if kind == CallKind::Call { value.into() } else { BigUint::ZERO };
        let reply = self.run.send(self.cx, Outgoing { kind, to, value, gas: None, data: data.to_vec() })?;
        Ok(flag(reply))
    }
}
