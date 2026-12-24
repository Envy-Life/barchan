//! Places and expressions of the random programs.

use barchan::lang::ir::Ty;

use super::{Gen, VARIANTS, number, spell, struct_fields, word_type};

/// How deep expressions nest before only constants follow. The parser allows more.
const NESTING: usize = 16;

impl Gen<'_> {
    pub(super) fn field(&mut self, name: &str, keys: &[Ty]) -> String {
        let keys: Vec<String> = keys.iter().map(|ty| format!("[{}]", self.expr(ty, 1))).collect();
        format!("{name}{}", keys.concat())
    }

    /// A place of type `ty`: a variable or a part of one, or a storage field.
    pub(super) fn place(&mut self, ty: &Ty, assign: bool) -> Option<String> {
        // Bytes that a loop changes could double each time.
        if assign && ty.is_dynamic() && self.loops > 0 {
            return None;
        }
        let mut found: Vec<(String, Ty)> = vec![];
        for var in &self.scope {
            if var.mutable || !assign {
                parts(&var.name, &var.ty, &mut found);
            }
        }
        found.retain(|(_, t)| t == ty);
        let mut fields = self.state(assign);
        fields.retain(|(_, _, t)| t == ty && !self.pure_fn);
        let n = found.len() + fields.len();
        if n == 0 {
            return None;
        }
        let i = self.rng.below(n);
        if let Some((path, _)) = found.get(i) {
            let path = path.clone();
            return Some(self.with_indexes(&path));
        }
        let (name, keys, _) = fields[i - found.len()].clone();
        Some(self.field(name, &keys))
    }

    /// Replaces each `#N` in a path by an index into `N` elements, which is rarely out of range.
    fn with_indexes(&mut self, path: &str) -> String {
        let mut out = String::new();
        let mut rest = path;
        while let Some(at) = rest.find('#') {
            out.push_str(&rest[..at]);
            let digits = rest[at + 1..].find(']').expect("an index is closed");
            let len: usize = rest[at + 1..at + 1 + digits].parse().expect("a length");
            let ty = Ty::Uint(*self.rng.pick(&[8, 64, 256]));
            // A constant index out of range does not compile, so only a place may be one.
            let anything = if self.chance(5) { self.place(&ty, false) } else { None };
            out.push_str(&match anything {
                Some(index) => index,
                None if !self.pure_fn && self.chance(30) => format!("tick({}) % {len}", self.expr(&Ty::Uint(8), 1)),
                None if self.chance(60) => self.rng.below(len).to_string(),
                None => format!("{} % {len}", self.expr(&ty, 1)),
            });
            rest = &rest[at + 1 + digits..];
        }
        out + rest
    }

    pub(super) fn integer(&mut self) -> Ty {
        loop {
            let ty = word_type(self.rng);
            if matches!(ty, Ty::Uint(_) | Ty::Int(_)) {
                return ty;
            }
        }
    }

    /// A divisor, usually odd so that a zero does not end most calls.
    pub(super) fn divisor(&mut self, ty: &Ty, depth: usize) -> String {
        let value = self.expr(ty, depth);
        if self.chance(85) { format!("({value} | 1)") } else { value }
    }

    /// A shift amount, usually at most a little past the largest width.
    pub(super) fn amount(&mut self, depth: usize) -> String {
        let ty = Ty::Uint(*self.rng.pick(&[8, 16, 256]));
        if self.chance(60) {
            self.rng.pick(&["0", "1", "7", "8", "9", "127", "128", "255", "256", "300"]).to_string()
        } else {
            self.expr(&ty, depth)
        }
    }

    /// A call of function `i`, one of `callable`. Along a cycle it takes the next lower guard.
    pub(super) fn call(&mut self, i: usize, depth: usize) -> String {
        let params = self.callables[i].params.clone();
        let mut args: Vec<String> = vec![];
        if self.cycle.contains(&i) {
            self.cycle_calls = self.cycle_calls.saturating_sub(1);
            self.count(if i == self.current { "a function calls itself" } else { "two functions call each other" });
            args.push(format!("{} % 3 - 1", self.scope[0].name));
        }
        // Many arguments are simple ones, or the program grows out of hand.
        let depth = if params.len() > 4 { 0 } else { depth.saturating_sub(1) };
        for ty in &params[args.len()..] {
            args.push(self.expr(ty, depth));
        }
        if params.len() > 8 {
            self.count("arguments in memory");
        }
        format!("{}({})", self.callables[i].name, args.join(", "))
    }

    /// The functions that may be called here and whose results `fits` accepts.
    pub(super) fn callable(&self, fits: impl Fn(&[Ty]) -> bool) -> Vec<usize> {
        let may =
            |i: usize| if self.cycle.contains(&i) { self.cycle_calls > 0 && self.loops == 0 } else { i < self.current };
        let ids = (0..self.callables.len()).filter(|i| may(*i) && (self.callables[*i].pure_fn || !self.pure_fn));
        ids.filter(|i| fits(&self.callables[*i].results)).collect()
    }

    /// A part of type `ty` of a value that is in no place, such as `f(x).a`.
    fn part_of_value(&mut self, ty: &Ty, depth: usize) -> Option<String> {
        let mut wholes = vec![Ty::Struct(0), Ty::Struct(1), Ty::Array(Box::new(Ty::Struct(1)), 2)];
        let called = self.callable(|results| results.len() == 1 && !results[0].is_word());
        wholes.extend(called.into_iter().map(|i| self.callables[i].results[0].clone()));
        let mut found = vec![];
        for whole in wholes {
            let mut inside = vec![];
            parts("", &whole, &mut inside);
            found.extend(inside.into_iter().filter(|(p, t)| !p.is_empty() && t == ty).map(|(p, _)| (p, whole.clone())));
        }
        if found.is_empty() {
            return None;
        }
        let (path, whole) = self.rng.pick(&found).clone();
        self.count("a part of a value in no place");
        let value = self.expr(&whole, depth);
        Some(format!("({value}){}", self.with_indexes(&path)))
    }

    /// An expression of type `ty`. Every operator is parenthesized.
    pub(super) fn expr(&mut self, ty: &Ty, depth: usize) -> String {
        self.nesting += 1;
        let text = if self.nesting > NESTING { self.leaf(ty) } else { self.free_expr(ty, depth) };
        self.nesting -= 1;
        text
    }

    fn free_expr(&mut self, ty: &Ty, depth: usize) -> String {
        // `tick` logs its argument, so the logs show the order in which operands, indexes and keys ran.
        if *ty == Ty::Uint(8) && !self.pure_fn && self.chance(25) {
            return format!("tick({})", self.expr(ty, depth.saturating_sub(1)));
        }
        if self.chance(if depth == 0 { 80 } else { 30 })
            && let Some(place) = self.place(ty, false)
        {
            return place;
        }
        if depth == 0 {
            return self.leaf(ty);
        }
        if ty.is_word()
            && self.chance(20)
            && let Some(word) = self.outside_word(ty, depth - 1)
        {
            return word;
        }
        match self.rng.below(14) {
            0 => {
                let c = self.expr(&Ty::Bool, depth - 1);
                let (a, b) = (self.expr(ty, depth - 1), self.expr(ty, depth - 1));
                return format!("({c} ? {a} : {b})");
            }
            1 => {
                let same = self.callable(|results| results == std::slice::from_ref(ty));
                if !same.is_empty() {
                    let i = *self.rng.pick(&same);
                    return self.call(i, depth);
                }
            }
            2 | 3 => {
                if let Some(part) = self.part_of_value(ty, depth - 1) {
                    return part;
                }
            }
            _ => {}
        }
        match ty {
            Ty::Uint(_) | Ty::Int(_) => self.integer_expr(ty, depth - 1),
            Ty::Bool => self.bool_expr(depth - 1),
            Ty::Bytes(n) => self.bytes_expr(*n, depth - 1),
            Ty::DynBytes | Ty::String => self.dynamic_expr(ty, depth - 1),
            Ty::Address if self.chance(40) => format!("address({})", self.expr(&Ty::Uint(160), depth - 1)),
            Ty::Address if self.chance(40) => format!("address({})", self.expr(&Ty::Bytes(20), depth - 1)),
            Ty::Enum(_) if self.chance(50) => format!("Mode({} % 3)", self.expr(&Ty::Uint(256), depth - 1)),
            Ty::Enum(_) if self.chance(10) => format!("Mode({})", self.expr(&Ty::Uint(8), depth - 1)),
            _ => self.leaf_of(ty, depth - 1),
        }
    }

    fn integer_expr(&mut self, ty: &Ty, depth: usize) -> String {
        let signed = matches!(ty, Ty::Int(_));
        match self.rng.below(14) {
            0..6 => {
                // Wrapping forms are commoner, since a checked one often ends the call.
                let op =
                    *self.rng.pick(&["+", "-", "*", "/", "%", "+%", "-%", "*%", "/%", "+%", "-%", "*%", "&", "|", "^"]);
                let other = self.narrower(ty);
                if matches!(op, "/" | "%" | "/%") {
                    let (a, b) = (self.expr(ty, depth), self.divisor(&other, depth));
                    return format!("({a} {op} {b})");
                }
                let (a, b) = (self.expr(ty, depth), self.expr(&other, depth));
                let (a, b) = if self.chance(50) { (a, b) } else { (b, a) };
                format!("({a} {op} {b})")
            }
            6 | 7 => {
                let op = *self.rng.pick(&["<<", ">>"]);
                let low = signed && self.chance(40);
                let a = if low { format!("{}.min", spell(ty)) } else { self.expr(ty, depth) };
                format!("({a} {op} {})", self.amount(depth))
            }
            12 => {
                let op = *self.rng.pick(if signed { &["-", "-%", "~"] } else { &["~"] });
                format!("({op}{})", self.expr(ty, depth))
            }
            8 if signed => {
                // The one quotient that does not fit.
                let op = *self.rng.pick(&["/", "/%", "/%", "%", "*", "*%"]);
                let low = if self.chance(70) { format!("{}.min", spell(ty)) } else { self.expr(ty, depth) };
                format!("({low} {op} (-{}(1)))", spell(ty))
            }
            9..12 => {
                // Another width, or the other signedness.
                let from = match (ty, self.rng.below(4)) {
                    (Ty::Uint(n), 0) => Ty::Int(*n),
                    (Ty::Int(n), 0) => Ty::Uint(*n),
                    (Ty::Uint(n), 1) => Ty::Bytes(u8::try_from(n / 8).expect("at most 32")),
                    (Ty::Uint(160), 2) => Ty::Address,
                    (Ty::Uint(_), 3) => Ty::Enum(0),
                    (Ty::Uint(_), _) => Ty::Uint(*self.rng.pick(&[8, 16, 64, 128, 136, 256])),
                    _ => Ty::Int(*self.rng.pick(&[8, 16, 64, 128, 136, 256])),
                };
                format!("{}({})", spell(ty), self.expr(&from, depth))
            }
            _ => self.leaf(ty),
        }
    }

    /// The type itself, or one that converts to it implicitly.
    fn narrower(&mut self, ty: &Ty) -> Ty {
        let narrow = self.chance(30);
        match ty {
            Ty::Uint(n) if narrow && *n > 8 => Ty::Uint(8),
            Ty::Int(n) if narrow && *n > 16 => Ty::Int(16),
            _ => ty.clone(),
        }
    }

    fn bool_expr(&mut self, depth: usize) -> String {
        match self.rng.below(8) {
            0..5 => {
                let ty = word_type(self.rng);
                let ops: &[&str] = if ty == Ty::Bool { &["==", "!="] } else { &["==", "!=", "<", "<=", ">", ">="] };
                let op = *self.rng.pick(ops);
                let (a, b) = (self.expr(&ty, depth), self.expr(&ty, depth));
                format!("({a} {op} {b})")
            }
            5 => format!("(!{})", self.expr(&Ty::Bool, depth)),
            _ => {
                let op = *self.rng.pick(&["&&", "||"]);
                let (a, b) = (self.expr(&Ty::Bool, depth), self.expr(&Ty::Bool, depth));
                format!("({a} {op} {b})")
            }
        }
    }

    fn bytes_expr(&mut self, n: u8, depth: usize) -> String {
        let ty = Ty::Bytes(n);
        match self.rng.below(7) {
            0 | 1 => {
                let op = *self.rng.pick(&["&", "|", "^"]);
                let (a, b) = (self.expr(&ty, depth), self.expr(&ty, depth));
                format!("({a} {op} {b})")
            }
            2 | 3 => {
                let op = *self.rng.pick(&["<<", ">>"]);
                let (a, k) = (self.expr(&ty, depth), self.amount(depth));
                format!("({a} {op} {k})")
            }
            4 => format!("(~{})", self.expr(&ty, depth)),
            5 => format!("{}({})", spell(&ty), self.expr(&Ty::Uint(u16::from(n) * 8), depth)),
            _ => {
                let from = Ty::Bytes(*self.rng.pick(&[1, 2, 4, 16, 20, 32]));
                format!("{}({})", spell(&ty), self.expr(&from, depth))
            }
        }
    }

    fn leaf(&mut self, ty: &Ty) -> String {
        self.leaf_of(ty, 0)
    }

    /// A constant or literal of the type. Its fields and elements are expressions of `depth`.
    fn leaf_of(&mut self, ty: &Ty, depth: usize) -> String {
        match ty {
            Ty::Uint(_) | Ty::Int(_) if self.chance(10) => {
                format!("{}.{}", spell(ty), self.rng.pick(&["max", "min"]))
            }
            Ty::Uint(_) | Ty::Int(_) => format!("{}({})", spell(ty), number(self.rng, ty)),
            Ty::Bool => self.rng.pick(&["true", "false"]).to_string(),
            Ty::Address if !self.pure_fn && self.chance(60) => {
                if self.reads_this && self.chance(50) { "this" } else { "caller" }.to_owned()
            }
            Ty::Address => format!("address(0x{:040x})", self.rng.bits(160)),
            Ty::Bytes(n) => {
                let len = usize::from(*n);
                format!("bytes{n}(0x{:0width$x})", self.rng.bits(len * 8), width = 2 * len)
            }
            Ty::Enum(_) => format!("Mode.{}", self.rng.pick(&VARIANTS)),
            Ty::Struct(i) => {
                let mut fields = struct_fields(*i);
                let first = self.rng.below(fields.len());
                fields.rotate_left(first);
                let fields: Vec<String> =
                    fields.iter().map(|(name, ty)| format!("{name}: {}", self.expr(ty, depth))).collect();
                format!("{} {{ {} }}", spell(ty), fields.join(", "))
            }
            Ty::Array(element, n) if self.chance(30) => format!("[{}; {n}]", self.expr(element, depth)),
            Ty::Array(element, n) => {
                let elements: Vec<String> = (0..*n).map(|_| self.expr(element, depth)).collect();
                format!("[{}]", elements.join(", "))
            }
            Ty::DynBytes | Ty::String => self.dynamic_leaf(ty),
            Ty::Contract(_) | Ty::List(_) => unreachable!("not generated"),
            Ty::Unit | Ty::Tuple(_) | Ty::Map(..) => unreachable!("not a value type"),
        }
    }
}

/// Every part of the value at `path`, itself included. `[#N]` stands for an index into `N` elements.
fn parts(path: &str, ty: &Ty, out: &mut Vec<(String, Ty)>) {
    out.push((path.to_owned(), ty.clone()));
    match ty {
        Ty::Struct(i) => struct_fields(*i).iter().for_each(|(name, ty)| parts(&format!("{path}.{name}"), ty, out)),
        Ty::Array(element, n) => parts(&format!("{path}[#{n}]"), element, out),
        _ => {}
    }
}
