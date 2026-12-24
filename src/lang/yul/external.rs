//! Lowers what reaches beyond the function: the transaction, other accounts, encodings, calls and creations.
//!
//! Every operand has its value before anything is written to free memory, where the encoders work. A call or creation
//! ends as statements, so its reply is read at once, before another call replaces it.

use super::abi;
use super::codec::{self, Encoded};
use super::effects;
use super::func::Lower;
use super::memory::has_pointer;
use super::ops;
use super::tree::{self, At, S, Y, free_memory, revert_empty, run};
use crate::lang::ir::{Builtin, Call, CallKind, CallOption, Catch, Expr, ExprKind, Method, Try, Ty};
use crate::sourcemap::origin::Role;

/// A call of a method that has ended.
struct Ended {
    /// Zero if it failed.
    success: Y,
    /// Where the words of the reply are, when all have a fixed place.
    reply: Y,
}

/// The values of a call's or creation's options.
struct Options {
    value: Y,
    gas: Y,
    salt: Option<Y>,
}

impl Options {
    /// Takes the options' values off the front of `values`.
    fn take(options: &[CallOption], values: &mut Vec<Y>) -> Options {
        let mut out = Options { value: Y::num(0), gas: Y::call("gas", []), salt: None };
        for (option, y) in options.iter().zip(values.drain(..options.len())) {
            match option {
                CallOption::Value => out.value = y,
                CallOption::Gas => out.gas = y,
                CallOption::Salt => out.salt = Some(y),
            }
        }
        out
    }
}

impl Lower<'_> {
    /// The results of `op`, whose type is `ty`: one value for each component, usable together in any order.
    pub(super) fn builtin(&mut self, op: &Builtin, args: &[Expr], ty: &Ty) -> Vec<Y> {
        let name = match op {
            Builtin::Value => "callvalue",
            Builtin::Data => "whole_calldata",
            Builtin::Origin => "origin",
            Builtin::GasPrice => "gasprice",
            Builtin::Number => "number",
            Builtin::Timestamp => "timestamp",
            Builtin::ChainId => "chainid",
            Builtin::BaseFee => "basefee",
            Builtin::BlobBaseFee => "blobbasefee",
            Builtin::PrevRandao => "prevrandao",
            Builtin::GasLimit => "gaslimit",
            Builtin::Coinbase => "coinbase",
            Builtin::GasLeft => "gas",
            Builtin::BlockHash => "blockhash",
            Builtin::BlobHash => "blobhash",
            Builtin::Balance if matches!(args[0].kind, ExprKind::This) => return vec![Y::call("selfbalance", [])],
            Builtin::Balance => "balance",
            Builtin::Code => "code_of",
            Builtin::CodeSize => "extcodesize",
            Builtin::CodeHash => "extcodehash",
            Builtin::Keccak256 => "hash_bytes",
            Builtin::Sha256 => "sha256_bytes",
            Builtin::Ripemd160 => "ripemd160_bytes",
            Builtin::Ecrecover => "recover_signer",
            Builtin::Length => "mload",
            Builtin::Sig => {
                // Reading past the end of calldata gives zeros.
                let first = Y::call("calldataload", [Y::num(0)]);
                return vec![Y::call("shl", [Y::num(224), Y::call("shr", [Y::num(224), first])])];
            }
            Builtin::Text(bytes) => return vec![abi::text(self.helpers, bytes)],
            Builtin::CreationCode(child) => {
                return vec![abi::creation_code(self.helpers, *child, &self.objects[*child])];
            }
            Builtin::ByteAt => "byte_at",
            Builtin::Slice { open: false } => "slice",
            Builtin::Slice { open: true } => {
                let args = self.operands(args);
                let [data, start] = args.try_into().expect("checked: two arguments");
                let data = self.bind(data);
                return vec![Y::call("slice", [data.clone(), start, Y::load(data)])];
            }
            Builtin::Encode
            | Builtin::EncodePacked
            | Builtin::Concat
            | Builtin::EncodeCall(_)
            | Builtin::EncodeWithSelector => {
                return vec![self.encoding(op, args)];
            }
            Builtin::Decode => {
                let data = self.word(&args[0]);
                let data = self.bind(data);
                return self.decoded(&data, ty.components());
            }
            Builtin::Call(Call { kind, options, method: Some(method) }) => {
                let ended = self.method_call(*kind, options, method, args, ty);
                self.forward_failure(&ended.success);
                return self.reply(&ended, ty);
            }
            Builtin::Call(Call { kind, options, method: None }) => return self.plain_call(*kind, options, args),
            Builtin::Create { child, options } => {
                let contract = self.creation(*child, options, args);
                self.forward_failure(&contract);
                return vec![contract];
            }
        };
        vec![Y::call(name, self.operands(args))]
    }

    /// Reverts with the callee's revert data if `success` is zero.
    fn forward_failure(&mut self, success: &Y) {
        let failed = success.clone().negated();
        self.out.push(S::when(failed, [run("revert_forward", [])]));
    }

    /// The values of `es`, in memory or on the stack unless evaluating them has no effect at all.
    fn settled(&mut self, es: &[Expr]) -> Vec<Y> {
        let values = self.operands(es);
        let settle = |(y, e)| if effects::of(self.p, e).is_none() { y } else { self.bind(y) };
        values.into_iter().zip(es).map(settle).collect()
    }

    /// The encoding of `args` that `op` asks for, as a `bytes` value.
    fn encoding(&mut self, op: &Builtin, args: &[Expr]) -> Y {
        let mut values = self.settled(args);
        let data = self.snapshot(free_memory());
        let mut at = data.clone().offset(1);
        let mut types = args;
        let selector = match op {
            Builtin::EncodeCall(method) => Some(abi::selector_word(method.selector())),
            Builtin::EncodeWithSelector => {
                types = &args[1..];
                Some(values.remove(0))
            }
            _ => None,
        };
        if let Some(selector) = selector {
            self.out.push(run("mstore", [at.clone(), selector]));
            at = at.plus(4);
        }
        let end = self.encode(&at, values, types, matches!(op, Builtin::EncodePacked | Builtin::Concat));
        self.out.push(run("finish_bytes", [data.clone(), end]));
        data
    }

    /// Writes the encoding of `values`, which are those of `es`, from `at`. Returns its end.
    fn encode(&mut self, at: &Y, values: Vec<Y>, es: &[Expr], packed: bool) -> Y {
        let word = self.temporary_if(es.iter().any(|e| has_pointer(self.p, &e.ty)));
        let values = values.into_iter().zip(es.iter().map(|e| &e.ty)).collect();
        let place = || word.expect("some value has no fixed size");
        if packed {
            codec::encode_packed(self.p, self.helpers, &mut self.out, at, values, place)
        } else {
            codec::encode(self.p, self.helpers, &mut self.out, at, values, place)
        }
    }

    /// The values of `types` whose encoding is in the `bytes` at `data`. Checks them all now.
    fn decoded(&mut self, data: &Y, types: &[Ty]) -> Vec<Y> {
        let head = Y::num(codec::head_size(self.p, types));
        self.out.push(S::when(Y::call("lt", [Y::load(data.clone()), head]), [revert_empty()]));
        let values = Encoded::contents(data).values(self.p, self.helpers, types);
        values.into_iter().map(|y| self.snapshot(y)).collect()
    }

    /// Calls `method` and leaves its failure to the caller of this function.
    fn method_call(
        &mut self,
        kind: CallKind,
        options: &[CallOption],
        method: &Method,
        args: &[Expr],
        result: &Ty,
    ) -> Ended {
        let mut values = self.settled(args);
        let to = values.remove(0);
        let to = self.bind(to);
        let taken = Options::take(options, &mut values);
        let at = self.snapshot(free_memory());
        self.out.push(run("mstore", [at.clone(), abi::selector_word(method.selector())]));
        let end = self.encode(&at.clone().plus(4), values, &args[1 + options.len()..], false);
        if *result == Ty::Unit {
            // Nothing else would tell an account without code from a success.
            let mut check = run("require_code", [to.clone()]);
            check.stamp(At::role(Role::ExternalCode));
            self.out.push(check);
        }
        let input = [at.clone(), codec::distance(&at, &end)];
        let fixed = if !has_fixed_place(result) { 0 } else { 32 * result.components().len() };
        let success = self.call_out(kind, to, taken, input, [at.clone(), Y::num(fixed)]);
        Ended { success, reply: at }
    }

    /// The low-level call: whether it succeeded, and all that it returned.
    fn plain_call(&mut self, kind: CallKind, options: &[CallOption], args: &[Expr]) -> Vec<Y> {
        let mut values = self.settled(args);
        let to = values.remove(0);
        let taken = Options::take(options, &mut values);
        let data = values.pop().expect("checked: the calldata");
        let data = self.bind(data);
        let input = [data.clone().offset(1), Y::load(data)];
        let success = self.call_out(kind, to, taken, input, [Y::num(0), Y::num(0)]);
        vec![success, self.snapshot(Y::call("return_data", []))]
    }

    /// Whether the call that this makes succeeds. `input` and `output` are pointers with sizes in bytes.
    fn call_out(&mut self, kind: CallKind, to: Y, options: Options, input: [Y; 2], output: [Y; 2]) -> Y {
        let mut args = vec![options.gas, to];
        let name = match kind {
            CallKind::Call => {
                args.push(options.value);
                "call"
            }
            CallKind::Static => "staticcall",
            CallKind::Delegate => "delegatecall",
        };
        args.extend(input);
        args.extend(output);
        self.snapshot(Y::call(name, args))
    }

    /// The results of a call that succeeded. An empty revert if the reply does not hold them.
    fn reply(&mut self, ended: &Ended, ty: &Ty) -> Vec<Y> {
        let types = ty.components();
        if types.is_empty() {
            return vec![];
        }
        if !has_fixed_place(ty) {
            let data = self.snapshot(Y::call("return_data", []));
            let start = self.out.len();
            let values = self.decoded(&data, types);
            tree::stamp(&mut self.out[start..], At::role(Role::ExternalResult));
            return values;
        }
        let short = Y::call("lt", [Y::call("returndatasize", []), Y::num(32 * types.len())]);
        self.out.push(S::reject(Role::ExternalResult, short, revert_empty()));
        let decode = |(i, ty)| {
            let mut y = ops::canonical(self.p, self.helpers, ty, Y::load(ended.reply.clone().offset(i)));
            y.stamp(At::role(Role::ExternalResult));
            self.snapshot(y)
        };
        types.iter().enumerate().map(decode).collect()
    }

    /// Creates child `child`: the new contract, or zero for a failure, which this leaves to its caller.
    fn creation(&mut self, child: usize, options: &[CallOption], args: &[Expr]) -> Y {
        let mut values = self.settled(args);
        let taken = Options::take(options, &mut values);
        let object = Y::num(format!("\"{}\"", self.objects[child]));
        let size = Y::call("datasize", [object.clone()]);
        let at = self.snapshot(free_memory());
        self.out.push(run("datacopy", [at.clone(), Y::call("dataoffset", [object]), size.clone()]));
        let size = if values.is_empty() {
            size
        } else {
            let start = self.snapshot(Y::call("add", [at.clone(), size]));
            let end = self.encode(&start, values, &args[options.len()..], false);
            Y::call("sub", [end, at.clone()])
        };
        let mut args = vec![taken.value, at, size];
        let name = if taken.salt.is_some() { "create2" } else { "create" };
        args.extend(taken.salt);
        self.snapshot(Y::call(name, args))
    }

    /// `try`: the clauses run after a failure of the callee only.
    pub(super) fn attempt(&mut self, t: &Try) {
        let ExprKind::Builtin { op, args } = &t.call.kind else { unreachable!("checked: a call or creation") };
        // `call` is absent for a creation, whose one result is `success` itself.
        let (success, call) = match op {
            Builtin::Call(Call { kind, options, method: Some(method) }) => {
                let ended = self.method_call(*kind, options, method, args, &t.call.ty);
                (ended.success.clone(), Some(ended))
            }
            Builtin::Create { child, options } => (self.creation(*child, options, args), None),
            _ => unreachable!("checked: a call of a method or a creation"),
        };
        let (failed, ()) = self.collect(|l| l.clauses(t));
        let (done, ()) = self.collect(|l| {
            let values = match &call {
                Some(ended) => l.reply(ended, &t.call.ty),
                None => vec![success.clone()],
            };
            for (local, y) in t.results.iter().zip(values) {
                if let Some(id) = local {
                    l.bind_new(*id, y);
                }
            }
            l.body(&t.body);
        });
        // Neither arm changes the condition, and an `if` keeps nothing on the stack below its arm.
        self.out.push(S::when(success.clone().negated(), failed));
        self.out.push(S::when(success, done));
    }

    /// The first clause that takes the revert data of the last call, or a revert with it.
    fn clauses(&mut self, t: &Try) {
        if t.error.is_none() && t.panic.is_none() {
            return self.last_clause(t);
        }
        let open = self.temporary();
        self.out.push(open.declare(Y::num(1)));
        if let Some(clause) = &t.error {
            let reason = self.snapshot(Y::call("error_reason", []));
            let (body, ()) = self.collect(|l| {
                l.out.push(open.set(Y::num(0)));
                l.clause(clause, reason.clone());
            });
            self.out.push(S::when(reason, body));
        }
        if let Some(clause) = &t.panic {
            // A clause that ran may have made calls of its own. Then this reads their data, but `open` is zero.
            let (body, ()) = self.collect(|l| {
                l.out.push(open.set(Y::num(0)));
                l.clause(clause, Y::call("panic_code", []));
            });
            self.out.push(S::when(Y::call("and", [open.read(), Y::call("is_panic", [])]), body));
        }
        let (body, ()) = self.collect(|l| l.last_clause(t));
        self.out.push(S::when(open.read(), body));
    }

    /// The clause without a condition, or a revert with the callee's data.
    fn last_clause(&mut self, t: &Try) {
        match &t.any {
            Some(clause) => self.clause(clause, Y::call("return_data", [])),
            None => {
                let mut pass_on = run("revert_forward", []);
                pass_on.stamp(At::role(Role::ExternalCall));
                self.out.push(pass_on);
            }
        }
    }

    /// Runs `clause`, whose local holds `value`.
    fn clause(&mut self, clause: &Catch, value: Y) {
        if let Some(id) = clause.local {
            let word = self.local_word(id);
            self.out.push(word.declare(value));
        }
        self.body(&clause.body);
    }
}

/// Whether every result is a word, so that the reply has a fixed size and can go where the calldata was.
fn has_fixed_place(ty: &Ty) -> bool {
    ty.components().iter().all(Ty::is_word)
}
