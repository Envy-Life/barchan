//! Statements and expressions of the random programs that use bytes, other contracts and the environment.
//!
//! Every program ends: an entry point calls only earlier entry points of its own contract, directly or back through the
//! peer, and `receive`, `fallback` and the functions in between call none. Data that could name an entry point, such as
//! `msg.data`, never goes to `this`, to `caller` or back through the peer.

use barchan::lang::ir::Ty;

use super::{Entry, Gen, any_type, entry_type, peer, spell, word_type};

/// What the programs know of the other contracts. `CHILD` is their own second file.
pub fn prelude() -> String {
    format!(
        "import {{ Child, Bad }} from \"child.barchan\";
interface IPeer {{
    fn echo(b: bytes) external payable -> bytes;
    fn odd(mode: uint8, x: uint256) external -> uint8;
    fn peek(x: uint256) external view -> (uint256, address);
    fn poke(x: uint256) external;
    fn back(v: uint256, data: bytes) external payable -> (bool, bytes);
    fn relay(data: bytes) external -> (bool, bytes);
}}
const PEER: address = {};
",
        peer::ADDRESS
    )
}

pub const CHILD: &str = "error Bad(a: uint8, why: string, b: bytes);
contract Child layout whole {
    storage k: uint8;
    immutable by: address;
    event Born(k: uint8, size: uint256, own: uint256, v: uint256);
    constructor(first: uint8, note: bytes) payable {
        k = first;
        by = caller;
        emit Born(first, note.length, address(this).code.length + msg.data.length, msg.value);
        if first % 5 == 0 { revert Bad(first, \"born\", note); }
    }
    receive() external payable { }
    fn get() external view -> (uint8, address) { return (k, by); }
    fn bump() external { k +%= 1; }
}
";

/// The programs' own errors, declared in the contract.
pub const ERRORS: &str = "    error Own();
    error Sized(a: int16, b: bytes, c: bytes4);
    event Got(hash: bytes32);
";

impl Gen<'_> {
    /// Whether code here may call other contracts. Loops hold no calls, or a transaction would cost too much.
    fn may_call(&self) -> bool {
        self.calls_out && !self.pure_fn && self.loops == 0
    }

    fn text(&mut self) -> String {
        let len = *self.rng.pick(&[0, 1, 3, 4, 31, 32, 33, 40]);
        let letters: String = (0..len).map(|_| char::from(b'a' + self.rng.below(26) as u8)).collect();
        format!("\"{letters}\"")
    }

    pub(super) fn dynamic_leaf(&mut self, ty: &Ty) -> String {
        let text = self.text();
        if *ty == Ty::String { text } else { format!("bytes({text})") }
    }

    /// Up to four values of any ABI types, as arguments.
    fn some_values(&mut self, depth: usize) -> String {
        let count = self.rng.below(5);
        let values: Vec<String> = (0..count)
            .map(|_| {
                let ty = entry_type(self.rng);
                self.expr(&ty, depth)
            })
            .collect();
        values.join(", ")
    }

    pub(super) fn dynamic_expr(&mut self, ty: &Ty, depth: usize) -> String {
        if *ty == Ty::String {
            return if self.chance(40) {
                format!("string({})", self.expr(&Ty::DynBytes, depth))
            } else {
                self.dynamic_leaf(ty)
            };
        }
        match self.rng.below(12) {
            0 | 1 => {
                self.count("an encoding");
                format!("abi.encode({})", self.some_values(depth))
            }
            2..5 => {
                self.count("a packed encoding");
                format!("abi.encodePacked({})", self.some_values(depth))
            }
            5 => {
                let selector = self.expr(&Ty::Bytes(4), depth);
                let values = self.some_values(depth);
                let comma = if values.is_empty() { "" } else { ", " };
                format!("abi.encodeWithSelector({selector}{comma}{values})")
            }
            6 => {
                let (mode, x) = (self.expr(&Ty::Uint(8), depth), self.expr(&Ty::Uint(256), depth));
                format!("abi.encodeCall(IPeer.odd, {mode}, {x})")
            }
            7 | 8 => format!("bytes({})", self.expr(&Ty::String, depth)),
            9 if !self.pure_fn && !self.in_receive => "msg.data".to_owned(),
            _ => self.dynamic_leaf(ty),
        }
    }

    /// A word that comes from bytes, from the environment or from another account. `None` when `ty` has none here.
    pub(super) fn outside_word(&mut self, ty: &Ty, depth: usize) -> Option<String> {
        if self.chance(20) {
            // The other type often fits, and sometimes makes a word that is not canonical.
            let from = if self.chance(70) { ty.clone() } else { word_type(self.rng) };
            self.count("a decoding");
            return Some(format!("abi.decode(abi.encode({}), {})", self.expr(&from, depth), spell(ty)));
        }
        let which = self.rng.below(8);
        let word = Ty::Uint(256);
        Some(match ty {
            Ty::Uint(256) if which < 2 => {
                let of = self.rng.pick(&[Ty::DynBytes, Ty::String]).clone();
                format!("({}).length", self.expr(&of, depth))
            }
            Ty::Uint(256) if which == 7 => {
                self.count("a hash");
                format!("uint256(keccak256({}))", self.expr(&Ty::DynBytes, depth))
            }
            Ty::Uint(256) if self.pure_fn => return None,
            Ty::Uint(256) if which < 5 && self.reads_value => {
                self.count("a read of the sent value");
                "msg.value".to_owned()
            }
            Ty::Uint(256) if which == 5 && self.reads_this => {
                self.rng.pick(&["this.balance", "PEER.balance", "PEER.code.length"]).to_string()
            }
            Ty::Uint(256) => {
                self.count("a read of the block");
                let all = ["number", "timestamp", "chainid", "basefee", "prevrandao", "gaslimit"];
                if which == 6 { "tx.gasprice".to_owned() } else { format!("block.{}", self.rng.pick(&all)) }
            }
            Ty::Bytes(32) => {
                self.count("a hash");
                match which {
                    0..5 => format!("keccak256({})", self.expr(&Ty::DynBytes, depth)),
                    5 if !self.pure_fn => "PEER.codehash".to_owned(),
                    6 if !self.pure_fn => format!("blockhash(block.number - ({} % 2))", self.expr(&word, depth)),
                    _ => format!("sha256({})", self.expr(&Ty::DynBytes, depth)),
                }
            }
            Ty::Bytes(20) => format!("ripemd160({})", self.expr(&Ty::DynBytes, depth)),
            Ty::Bytes(4) if !self.pure_fn && which < 4 => "msg.sig".to_owned(),
            Ty::Bytes(4) => format!("IPeer.{}.selector", self.rng.pick(&["echo", "odd", "back"])),
            Ty::Address if which < 4 && self.loops == 0 => {
                self.count("a recovered signer");
                let [h, r, s] = [(); 3].map(|()| self.expr(&Ty::Bytes(32), 0));
                format!("ecrecover({h}, 27 + {} % 3, {r}, {s} >> 2)", self.expr(&Ty::Uint(8), 0))
            }
            Ty::Address if !self.pure_fn => self.rng.pick(&["tx.origin", "block.coinbase"]).to_string(),
            _ => return None,
        })
    }

    /// What a failure carries, as the argument of a `require`.
    fn failure(&mut self) -> String {
        match self.rng.below(5) {
            0 => self.expr(&Ty::String, 1),
            1 => self.expr(&Ty::DynBytes, 1),
            2 if self.in_contract => "Own()".to_owned(),
            3 if self.in_contract => {
                let [a, b, c] = [Ty::Int(16), Ty::DynBytes, Ty::Bytes(4)].map(|ty| self.expr(&ty, 1));
                format!("Sized({a}, {b}, {c})")
            }
            _ => {
                let [a, b, c] = [Ty::Uint(8), Ty::String, Ty::DynBytes].map(|ty| self.expr(&ty, 1));
                format!("Bad({a}, {b}, {c})")
            }
        }
    }

    /// Ends the call with a failure that carries data.
    pub(super) fn fail(&mut self) {
        self.count("a revert with data");
        let failure = self.failure();
        let error = ["Own(", "Sized(", "Bad("].iter().any(|name| failure.starts_with(name));
        self.line(&if error { format!("revert {failure};") } else { format!("revert({failure});") });
    }

    pub(super) fn require_with_data(&mut self, cond: &str) {
        self.count("a condition whose failure has data");
        let failure = self.failure();
        self.line(&format!("require({cond}, {failure});"));
    }

    /// At most a few wei, mostly none, so that the contract can often pay.
    fn wei(&mut self) -> String {
        if self.chance(50) { "0".to_owned() } else { format!("{} % 4", self.expr(&Ty::Uint(256), 1)) }
    }

    /// Calldata for this contract that names an earlier entry point or none at all.
    fn data_for_this(&mut self) -> String {
        let earlier = if self.calls_this { self.entries.len() } else { 0 };
        if earlier > 0 && self.chance(70) {
            let i = self.rng.below(earlier);
            let (name, params) = (self.entries[i].name.clone(), self.entries[i].params.clone());
            let args: String = params.iter().map(|ty| format!(", {}", self.expr(ty, 1))).collect();
            return format!("abi.encodeCall(this.{name}{args})");
        }
        // No entry point has this selector: it is the start of a short text or of zeros.
        self.rng.pick(&["\"\"", "\"xyz\"", "\"no such function\"", "abi.encode(uint256(7), caller)"]).to_string()
    }

    /// An external call, with the types of its results. `safe` ones rarely fail.
    fn typed_call(&mut self, safe: bool) -> (String, Vec<Ty>) {
        let word = Ty::Uint(256);
        if !safe && self.chance(15) {
            // This fails the caller, inside a `try` too.
            self.count("a call of an address without code");
            return (format!("IPeer(address(0xbeef)).poke({})", self.expr(&word, 1)), vec![]);
        }
        if self.calls_this && !self.entries.is_empty() && self.chance(45) {
            self.count("a call of the contract itself");
            let i = self.rng.below(self.entries.len());
            let Entry { name, params, results, payable } = self.entries[i].clone();
            let value = if payable && self.chance(60) { format!("{{value: {}}}", self.wei()) } else { String::new() };
            let args: Vec<String> = params.iter().map(|ty| self.expr(ty, 1)).collect();
            return (format!("this.{name}{value}({})", args.join(", ")), results);
        }
        self.count("a call of the peer");
        match self.rng.below(8) {
            0 | 1 => {
                let (value, data) = (self.wei(), self.expr(&Ty::DynBytes, 2));
                (format!("IPeer(PEER).echo{{value: {value}}}({data})"), vec![Ty::DynBytes])
            }
            2 | 3 => {
                let mode = if safe && self.chance(85) {
                    self.rng.pick(&["0", "4"]).to_string()
                } else {
                    self.rng.below(8).to_string()
                };
                let x = self.expr(&word, 1);
                if !safe && self.chance(30) {
                    // A panic whose code needs the whole word.
                    return (format!("IPeer(PEER).odd(6, ~({x} >> 8))"), vec![Ty::Uint(8)]);
                }
                (format!("IPeer(PEER).odd({mode}, {x})"), vec![Ty::Uint(8)])
            }
            4 => (format!("IPeer(PEER).peek({})", self.expr(&word, 1)), vec![word, Ty::Address]),
            5 => {
                let x = self.expr(&word, 1);
                (format!("IPeer(PEER).poke({})", if safe { format!("{x} | 1") } else { x }), vec![])
            }
            _ => {
                self.count("a callback through the peer");
                let (value, back, data) = (self.wei(), self.wei(), self.data_for_this());
                (format!("IPeer(PEER).back{{value: {value}}}({back}, {data})"), vec![Ty::Bool, Ty::DynBytes])
            }
        }
    }

    /// New names for the results, some of them dropped, and the variables to declare.
    fn fresh_results(&mut self, types: &[Ty]) -> Vec<String> {
        types
            .iter()
            .map(|ty| {
                if types.len() > 1 && self.chance(20) {
                    return "_".to_owned();
                }
                let name = self.fresh();
                self.declare(&name, ty);
                name
            })
            .collect()
    }

    /// Logs a hash of the named values. Without this, few programs would show a wrong reply.
    fn show(&mut self, names: &[String]) {
        let shown: Vec<&str> = names.iter().map(String::as_str).filter(|name| *name != "_").collect();
        self.line(&format!("emit Got(keccak256(abi.encode({})));", shown.join(", ")));
    }

    fn attempt(&mut self, call: &str, results: &[Ty]) {
        self.count("a try statement");
        let outer = self.scope.len();
        let names = self.fresh_results(results);
        if names.is_empty() || self.chance(20) {
            self.scope.truncate(outer);
            self.line(&format!("try {call} {{"));
        } else {
            self.line(&format!("try {call} -> ({}) {{", names.join(", ")));
            self.indent += 1;
            self.show(&names);
            self.indent -= 1;
        }
        self.scoped(1);
        self.leave();
        self.scope.truncate(outer);
        let last = self.rng.below(3);
        let clauses = [
            ("Error", Ty::String, self.chance(50)),
            ("Panic", Ty::Uint(256), self.chance(70)),
            ("", Ty::DynBytes, last > 0),
        ];
        let none = !clauses.iter().any(|c| c.2);
        for (kind, ty, wanted) in clauses {
            if !wanted && !(none && kind.is_empty()) {
                continue;
            }
            if kind.is_empty() && last == 1 {
                self.line("} catch {");
            } else {
                let name = self.fresh();
                self.declare(&name, &ty);
                self.line(&format!("}} catch {kind}({name}) {{"));
                self.indent += 1;
                self.show(&[name]);
                self.indent -= 1;
            }
            self.scoped(1);
            self.scope.truncate(outer);
        }
        self.line("}");
    }

    /// Does something with another contract, if code here may.
    pub(super) fn external(&mut self) {
        if !self.may_call() {
            return;
        }
        match self.rng.below(10) {
            0..3 => {
                let (call, results) = self.typed_call(true);
                let names = self.fresh_results(&results);
                match names.as_slice() {
                    [] => self.line(&format!("{call};")),
                    [one] => self.line(&format!("let {one} = {call};")),
                    many => self.line(&format!("let ({}) = {call};", many.join(", "))),
                }
                self.show(&names);
            }
            3..6 => {
                let (call, results) = self.typed_call(false);
                self.attempt(&call, &results);
            }
            6..8 => self.low_level(),
            _ => self.create(),
        }
    }

    fn low_level(&mut self) {
        let any = |g: &mut Self| {
            let (mode, x) = (g.expr(&Ty::Uint(8), 1), g.expr(&Ty::Uint(256), 1));
            match g.rng.below(4) {
                0 => format!("abi.encodeCall(IPeer.odd, {mode}, {x})"),
                1 => format!("abi.encodeCall(IPeer.poke, {x})"),
                2 => format!("abi.encodeCall(IPeer.echo, {})", g.expr(&Ty::DynBytes, 1)),
                _ => g.rng.pick(&["\"\"", "\"abc\"", "\"unknown\""]).to_string(),
            }
        };
        let call = match self.rng.below(8) {
            0 | 7 => {
                self.count("a delegated call");
                format!("PEER.delegatecall({})", any(self))
            }
            1 => {
                self.count("a static call that may write");
                // The relay itself writes nothing, so only the call it makes can fail.
                let data = if self.chance(60) {
                    format!("abi.encodeCall(IPeer.relay, {})", self.data_for_this())
                } else {
                    any(self)
                };
                format!("PEER.staticcall{{gas: 1_000_000}}({data})")
            }
            2 => {
                self.count("a static call that may write");
                format!("this.staticcall{{gas: 1_000_000}}({})", self.data_for_this())
            }
            3 => format!("this.call{{value: {}}}({})", self.wei(), self.data_for_this()),
            // No code, or a precompiled contract.
            4 => {
                let to = self.rng.pick(&["address(0xbeef)", "address(2)", "address(4)"]).to_string();
                format!("{to}.call{{value: {}}}({})", self.wei(), self.expr(&Ty::DynBytes, 1))
            }
            5 => format!("caller.call{{value: {}}}(\"\")", self.wei()),
            _ => format!("PEER.call{{value: {}}}({})", self.wei(), any(self)),
        };
        self.count("a low-level call");
        let (done, out) = (self.fresh(), self.fresh());
        self.line(&format!("let ({done}, {out}) = {call};"));
        self.declare(&done, &Ty::Bool);
        self.declare(&out, &Ty::DynBytes);
        self.show(&[done.clone(), out.clone()]);
        if self.chance(15) {
            self.line(&format!("if !{done} {{ revert({out}); }}"));
        }
    }

    fn create(&mut self) {
        self.count("a creation");
        let mut options = vec![];
        if self.chance(50) {
            options.push(format!("value: {}", self.wei()));
        }
        if self.chance(50) {
            // Few salts, so that some repeat.
            self.count("a creation with a salt");
            options.push(format!("salt: bytes32({} % 3)", self.expr(&Ty::Uint(256), 1)));
        }
        let options = if options.is_empty() { String::new() } else { format!("{{{}}}", options.join(", ")) };
        let (first, note) = (self.expr(&Ty::Uint(8), 1), self.expr(&Ty::DynBytes, 1));
        let child = self.fresh();
        let (k, by) = (self.fresh(), self.fresh());
        let check = format!("{child}.bump(); let ({k}, {by}) = {child}.get(); assert({by} == this);");
        if self.chance(50) {
            self.line(&format!("let {child} = new Child{options}({first} | 1, {note});"));
            self.line(&check);
            self.declare(&k, &Ty::Uint(8));
            self.declare(&by, &Ty::Address);
        } else {
            let data = self.fresh();
            self.line(&format!("try new Child{options}({first}, {note}) -> ({child}) {{"));
            self.indent += 1;
            self.line(&check);
            self.indent -= 1;
            self.line(&format!("}} catch ({data}) {{"));
            let outer = self.scope.len();
            self.declare(&data, &Ty::DynBytes);
            self.indent += 1;
            self.show(&[data]);
            self.indent -= 1;
            self.scoped(1);
            self.scope.truncate(outer);
            self.line("}");
        }
    }

    /// `receive` and `fallback`, each now and then. They log, and call nobody.
    pub(super) fn special_functions(&mut self) {
        (self.pure_fn, self.calls_out, self.calls_this) = (false, false, false);
        self.results.clear();
        self.wide = false;
        if self.chance(60) {
            self.count("a receive function");
            self.scope.clear();
            self.reads_value = true;
            self.line("receive() external payable {");
            self.in_receive = true;
            self.statements(1);
            self.in_receive = false;
            self.line("}");
        }
        if !self.chance(65) {
            return;
        }
        self.count("a fallback function");
        self.scope.clear();
        let payable = self.chance(50);
        self.reads_value = payable;
        let payable = if payable { " payable" } else { "" };
        if self.chance(50) {
            self.scope.clear();
            let input = self.fresh();
            self.declare(&input, &Ty::DynBytes);
            self.results = vec![Ty::DynBytes];
            self.line(&format!("fallback({input}: bytes) external{payable} -> bytes {{"));
            self.statements(1);
            self.indent += 1;
            self.return_values();
            self.indent -= 1;
        } else {
            self.line(&format!("fallback() external{payable} {{"));
            self.statements(1);
        }
        self.line("}");
        self.results.clear();
    }

    fn declare(&mut self, name: &str, ty: &Ty) {
        self.scope.push(super::Var { name: name.to_owned(), ty: ty.clone(), mutable: false });
    }

    /// An element type: no array holds `bytes` or `string`.
    pub(super) fn element_type(&mut self) -> Ty {
        loop {
            let ty = any_type(self.rng);
            if !ty.is_dynamic() {
                return ty;
            }
        }
    }
}
