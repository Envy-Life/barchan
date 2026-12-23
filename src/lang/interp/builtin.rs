//! What the language provides beyond a contract's own state: the environment, other accounts, hashes and encodings.

use num_bigint::{BigInt, BigUint};

use crate::address::Address;
use crate::codegen::abi::keccak256;
use crate::lang::ir::{Builtin, Call, CallOption, Expr, ExprKind, Ty, panic};

use super::message::{Outgoing, flag};
use super::run::{EMPTY_REVERT, Frame, Run, Stop};
use super::value::{Panic, Value, Word};
use super::world::Contract;
use super::{Budget, RunError, abi};

/// The precompiled contracts behind the hash functions.
const ECRECOVER: u8 = 1;
const SHA256: u8 = 2;
const RIPEMD160: u8 = 3;

/// How far back `blockhash` reaches.
const BLOCK_HASHES: u64 = 256;

/// The values of a call's or creation's options.
#[derive(Default)]
struct Options {
    value: BigUint,
    gas: Option<BigUint>,
    salt: Option<Word>,
}

impl Options {
    /// Takes the options' values from the front of `args`.
    fn take(kinds: &[CallOption], args: &mut impl Iterator<Item = Value>) -> Options {
        let mut options = Options::default();
        for (kind, value) in kinds.iter().zip(args) {
            match kind {
                CallOption::Value => options.value = value.amount(),
                CallOption::Gas => options.gas = Some(value.amount()),
                CallOption::Salt => options.salt = Some(value.encode()),
            }
        }
        options
    }
}

fn number(n: impl Into<BigInt>) -> Value {
    Value::Num(n.into())
}

fn hash(word: Word) -> Value {
    Value::Bytes(word.to_vec())
}

/// The types of the last `count` of `args`: what a call or a creation passes on, after the callee and the options.
fn last_types(args: &[Expr], count: usize) -> impl Iterator<Item = &Ty> {
    args[args.len() - count..].iter().map(|arg| &arg.ty)
}

impl<'p> Run<'_, 'p> {
    /// `op` on the values of `args`. `e` is the whole expression.
    pub fn builtin(
        &mut self,
        e: &'p Expr,
        op: &'p Builtin,
        args: &'p [Expr],
        frame: &mut Frame<'_, 'p>,
    ) -> Result<Value, Stop> {
        if let Builtin::Call(Call { method: Some(_), .. }) | Builtin::Create { .. } = op {
            return self.outward(e, frame)?.map_err(Stop::Revert);
        }
        let values = self.eval_all(args, frame)?;
        if let Builtin::Call(call) = op {
            let out = outgoing(call, &mut values.into_iter());
            let (ok, data) = flag(self.send(frame.cx, out)?);
            return Ok(Value::Parts(vec![Value::Bool(ok), Value::Data(data)]));
        }
        if values.is_empty()
            && let Some(value) = self.environment(op, frame)?
        {
            return Ok(value);
        }
        self.compute(e, op, args, values, frame)
    }

    /// Runs a typed call or a creation. The inner error is a failure of the callee, which `try` can catch.
    pub fn outward(&mut self, e: &'p Expr, frame: &mut Frame<'_, 'p>) -> Result<Result<Value, Vec<u8>>, Stop> {
        let ExprKind::Builtin { op, args } = &e.kind else { unreachable!("checked: a call or a creation") };
        let mut values = self.eval_all(args, frame)?.into_iter();
        let program = frame.contract.program;
        match op {
            Builtin::Call(call) => {
                let mut out = outgoing(call, &mut values);
                if e.ty == Ty::Unit && !self.world.has_code(out.to) {
                    return Err(EMPTY_REVERT);
                }
                let method = call.method.as_ref().expect("checked: a typed call");
                let types = last_types(args, values.len());
                out.data = self.sized(abi::encode_call(program, &method.selector(), types, values.as_slice()))?;
                let reply = match self.send(frame.cx, out)? {
                    Ok(reply) => reply,
                    Err(data) => return Ok(Err(data)),
                };
                abi::decode_result(program, &e.ty, &reply).map(Ok)
            }
            Builtin::Create { child, options } => {
                let options = Options::take(options, &mut values);
                let child = Contract::of_checked(&program.children[*child], frame.contract.items);
                let child = child.map_err(|e| RunError::Program(format!("{e:#}")))?;
                let types = last_types(args, values.len());
                let args = self.sized(abi::encode(program, types, values.as_slice()))?;
                Ok(self.create(frame.cx, &child, &options.value, options.salt, &args)?.map(Value::Address))
            }
            _ => unreachable!("checked: a call or a creation"),
        }
    }

    /// What `op` reads of the message, the transaction or the block. `None` when it is something else.
    fn environment(&self, op: &Builtin, frame: &Frame) -> Result<Option<Value>, Stop> {
        let (env, cx) = (&self.world.env, frame.cx);
        Ok(Some(match op {
            Builtin::Value => number(cx.value.clone()),
            Builtin::Data => Value::Data(cx.data.clone()),
            Builtin::Sig => {
                let mut first = cx.data.iter().copied().take(4).collect::<Vec<u8>>();
                first.resize(4, 0);
                Value::Bytes(first)
            }
            Builtin::Origin => Value::Address(self.origin),
            Builtin::GasPrice => number(env.gas_price),
            Builtin::Number => number(env.number),
            Builtin::Timestamp => number(env.timestamp),
            Builtin::ChainId => number(env.chain_id),
            Builtin::BaseFee => number(env.base_fee),
            Builtin::BlobBaseFee => number(env.blob_base_fee),
            Builtin::PrevRandao => number(BigUint::from_bytes_be(&env.prev_randao)),
            Builtin::GasLimit => number(env.gas_limit),
            Builtin::Coinbase => Value::Address(env.coinbase),
            Builtin::GasLeft => return Err(RunError::GasLeft.into()),
            _ => return Ok(None),
        }))
    }

    /// Everything that is neither a message nor part of the environment.
    fn compute(
        &self,
        e: &Expr,
        op: &Builtin,
        args: &[Expr],
        values: Vec<Value>,
        frame: &Frame<'_, 'p>,
    ) -> Result<Value, Stop> {
        let program = frame.contract.program;
        // The only argument of most of them. `EncodeWithSelector` starts with the selector.
        let first = || values[0].clone();
        let types = args.iter().map(|arg| &arg.ty);
        Ok(match op {
            Builtin::ByteAt => {
                let index = usize::try_from(values[1].clone().amount()).ok();
                let bytes = first().data();
                let byte = index.and_then(|i| bytes.get(i)).ok_or(Panic(panic::INDEX))?;
                Value::Bytes(vec![*byte])
            }
            Builtin::Slice { open } => {
                let bytes = first().data();
                let bound = |value: &Value| usize::try_from(value.clone().amount()).ok();
                let end = if *open { Some(bytes.len()) } else { bound(&values[2]) };
                let range = bound(&values[1]).zip(end).and_then(|(start, end)| bytes.get(start..end));
                Value::Data(range.ok_or(EMPTY_REVERT)?.to_vec())
            }
            Builtin::Concat => {
                let part = |value| match value {
                    Value::Data(bytes) | Value::Bytes(bytes) => bytes,
                    other => unreachable!("checked: {other:?} is not made of bytes"),
                };
                Value::Data(self.sized(values.into_iter().flat_map(part).collect())?)
            }
            Builtin::BlockHash => hash(self.block_hash(&first().amount())?),
            Builtin::BlobHash => {
                let index = usize::try_from(first().amount()).ok();
                hash(index.and_then(|i| self.world.env.blob_hashes.get(i)).copied().unwrap_or_default())
            }
            Builtin::Balance => number(self.world.balance(first().address())),
            Builtin::Code => Value::Data(self.world.code_bytes(first().address())?),
            Builtin::CodeSize => number(self.world.code_bytes(first().address())?.len()),
            Builtin::CodeHash => {
                let address = first().address();
                let empty = self.world.is_empty(address);
                hash(if empty { [0; 32] } else { keccak256(&self.world.code_bytes(address)?) })
            }
            Builtin::Keccak256 => hash(keccak256(&first().data())),
            Builtin::Sha256 => Value::Bytes(self.precompiled(SHA256, &first().data())?),
            Builtin::Ripemd160 => Value::Bytes(self.precompiled(RIPEMD160, &first().data())?.split_off(12)),
            Builtin::Ecrecover => {
                let input: Vec<u8> = values.iter().flat_map(Value::encode).collect();
                // The precompiled contract gives nothing for an invalid signature.
                let output = self.world.precompile(ECRECOVER, &input)?.unwrap_or_default();
                let signer = output.get(12..32).map_or(Address::ZERO, |a| Address(a.try_into().expect("20 bytes")));
                Value::Address(signer)
            }
            Builtin::Text(bytes) => Value::Data(bytes.clone()),
            Builtin::Length => match &values[0] {
                Value::Parts(elements) => number(elements.len()),
                bytes => number(bytes.clone().data().len()),
            },
            Builtin::Encode => Value::Data(self.sized(abi::encode(program, types, &values))?),
            Builtin::EncodePacked => {
                let values: Vec<(Value, &Ty)> = values.into_iter().zip(types).collect();
                Value::Data(self.sized(abi::encode_packed(&values))?)
            }
            Builtin::EncodeCall(method) => {
                Value::Data(self.sized(abi::encode_call(program, &method.selector(), types, &values))?)
            }
            Builtin::EncodeWithSelector => {
                let Value::Bytes(selector) = &values[0] else { unreachable!("checked: a `bytes4`") };
                Value::Data(self.sized(abi::encode_call(program, selector, types.skip(1), &values[1..]))?)
            }
            Builtin::Decode => abi::decode_result(program, &e.ty, &first().data())?,
            Builtin::CreationCode(child) => Value::Data(self.world.bytecode(&program.children[*child])?.creation),
            Builtin::Call(_) | Builtin::Create { .. } => unreachable!("handled by `builtin`"),
            Builtin::Value
            | Builtin::Data
            | Builtin::Sig
            | Builtin::Origin
            | Builtin::GasPrice
            | Builtin::Number
            | Builtin::Timestamp
            | Builtin::ChainId
            | Builtin::BaseFee
            | Builtin::BlobBaseFee
            | Builtin::PrevRandao
            | Builtin::GasLimit
            | Builtin::Coinbase
            | Builtin::GasLeft => unreachable!("handled by `environment`"),
        })
    }

    /// The output of a precompiled hash function, which is one word and never fails.
    fn precompiled(&self, number: u8, input: &[u8]) -> Result<Vec<u8>, Stop> {
        let output = self.world.precompile(number, input)?.filter(|output| output.len() == 32);
        Ok(output.ok_or(RunError::Precompile(number))?)
    }

    /// The hash of block `number`, or zero if that block is not among the last `BLOCK_HASHES`.
    fn block_hash(&self, number: &BigUint) -> Result<Word, Stop> {
        let env = &self.world.env;
        let past = u64::try_from(number).ok().filter(|n| *n < env.number && env.number - n <= BLOCK_HASHES);
        let Some(number) = past else { return Ok([0; 32]) };
        Ok(*env.block_hashes.get(&number).ok_or(RunError::BlockHash(number))?)
    }

    /// `bytes`, unless there are more than `MAX_BYTES`.
    fn sized(&self, bytes: Vec<u8>) -> Result<Vec<u8>, Stop> {
        Budget::new().take(bytes.len()).map(|()| bytes)
    }
}

/// Reads the callee and the options, and the calldata if the call has no method.
fn outgoing(call: &Call, args: &mut impl Iterator<Item = Value>) -> Outgoing {
    let to = args.next().expect("checked: a call has a callee").address();
    let options = Options::take(&call.options, args);
    let data = if call.method.is_some() { vec![] } else { args.next().expect("checked: the calldata").data() };
    Outgoing { kind: call.kind, to, value: options.value, gas: options.gas, data }
}
