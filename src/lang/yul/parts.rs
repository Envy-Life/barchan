//! Splits a function into parts, so that solc can lay out the stack of each.
//!
//! solc's optimizer names every value that a function computes twice, and it inlines functions called once. When the
//! names do not fit the stack, it moves some to memory, but with two limits:
//!
//! - It moves nothing at all if a function on a call cycle does not fit. So such a function keeps only its control
//!   flow and its calls along the cycle. Every other statement and condition goes to a part, which is on no cycle.
//! - It moves too few if a function shares many values. Here those are pointers into the frame, so a function that
//!   shares more than `MAX_SHARED` becomes several parts, each within the limit.
//!
//! Every word of a split function is in memory (`Home::Parts`), so parts need only its pointers.

use std::collections::BTreeSet;

use super::tree::{Func, S, Y, shared_pointers, visit};
use crate::sourcemap::origin::Origin;

/// The most pointers that a function may compute more than once. Chosen by trial: at 16 solc rejected 2 of 3,000
/// random programs, and at 12 none.
const MAX_SHARED: usize = 10;

/// `f` and its parts. `cyclic` names the functions on call cycles; `f` keeps every word in memory. No part gets a name
/// in `taken`. `never` is a condition that never holds in the contract's functions, which solc cannot tell.
pub fn split(f: Func, cyclic: &BTreeSet<String>, taken: &BTreeSet<String>, never: Y) -> Vec<Func> {
    let pointers = f.params.iter().cloned().chain(["frame".to_owned()]).collect();
    // The checker names a second `help`, from another file, `help$2`.
    let whole = f.name.clone();
    let names = (1..).map(move |n| format!("{whole}${n}")).filter(|name| !taken.contains(name));
    let mut parts = Parts {
        names: Box::new(names),
        comment: f.comment.clone(),
        owner: f.owner,
        pointers,
        cyclic,
        never,
        made: vec![],
    };
    let body = parts.block(f.body);
    let mut out = vec![Func { body, ..f }];
    out.extend(parts.made);
    out
}

/// Whether `body` shares too many pointers for one function.
pub fn is_large(body: &[S]) -> bool {
    shared_pointers(body) > MAX_SHARED
}

struct Parts<'a> {
    /// The names for the parts to come.
    names: Box<dyn Iterator<Item = String> + 'a>,
    comment: String,
    owner: Origin,
    /// The variables that a statement may use without declaring them.
    pointers: Vec<String>,
    cyclic: &'a BTreeSet<String>,
    never: Y,
    made: Vec<Func>,
}

impl Parts<'_> {
    fn block(&mut self, body: Vec<S>) -> Vec<S> {
        let (mut out, mut moving) = (vec![], vec![]);
        for s in body {
            if !matches!(s, S::Let(..)) && self.moves(&s, false) && !is_large(std::slice::from_ref(&s)) {
                moving.push(s);
                if is_large(&moving) {
                    let last = moving.pop().expect("just added");
                    self.flush(&mut moving, &mut out);
                    moving.push(last);
                }
            } else {
                self.flush(&mut moving, &mut out);
                let s = self.keep(s);
                out.push(s);
            }
        }
        self.flush(&mut moving, &mut out);
        out
    }

    fn flush(&mut self, moving: &mut Vec<S>, out: &mut Vec<S>) {
        if !moving.is_empty() {
            let part = self.part(std::mem::take(moving), vec![]);
            out.push(S::Do(part));
        }
    }

    /// Whether `s` can run in another function: it has no call along the cycle and ends nothing around it.
    fn moves(&self, s: &S, in_loop: bool) -> bool {
        let all = |body: &[S], in_loop| body.iter().all(|s| self.moves(s, in_loop));
        match s {
            S::Release | S::Leave => false,
            S::Break | S::Continue => in_loop,
            S::Comment(_) | S::Let(_, None) => true,
            S::Let(_, Some(y)) | S::Set(_, y) | S::Do(y) => self.is_free(y),
            S::If(y, a, _) => self.is_free(y) && all(a, in_loop),
            S::Switch(y, cases, default) => {
                self.is_free(y) && cases.iter().all(|(_, b)| all(b, in_loop)) && all(default, in_loop)
            }
            S::For { init, cond, post, body } => {
                self.is_free(cond) && all(init, false) && all(post, false) && all(body, true)
            }
            S::Block(b) => all(b, in_loop),
        }
    }

    fn is_free(&self, y: &Y) -> bool {
        !y.calls(&|name| self.cyclic.contains(name))
    }

    /// A statement that stays, with its conditions and the statements inside it moved where they can be.
    fn keep(&mut self, s: S) -> S {
        match s {
            S::If(y, a, at) => S::If(self.value(y), self.block(a), at),
            S::Switch(y, cases, default) => {
                let y = self.value(y);
                let cases = cases.into_iter().map(|(label, b)| (label, self.block(b))).collect();
                S::Switch(y, cases, self.block(default))
            }
            S::For { init, cond, post, body } => S::For {
                init: self.block(init),
                cond: self.value(cond),
                post: self.block(post),
                body: self.block(body),
            },
            S::Block(b) => S::Block(self.block(b)),
            other => other,
        }
    }

    fn value(&mut self, y: Y) -> Y {
        if matches!(y, Y::Num(_)) { y } else { self.part(vec![S::Set(vec!["r".to_owned()], y)], vec!["r".to_owned()]) }
    }

    /// A call of a new part.
    fn part(&mut self, mut body: Vec<S>, results: Vec<String>) -> Y {
        // solc inlines no function that may `leave`. This one never does.
        body.insert(0, S::when(self.never.clone(), [S::Leave]));
        let mut used = BTreeSet::new();
        visit(&body, &mut |y| {
            if let Y::Var(v) = y {
                used.insert(v.clone());
            }
        });
        let params: Vec<String> = self.pointers.iter().filter(|p| used.contains(*p)).cloned().collect();
        let name = self.names.next().expect("there is always a next number");
        let call = Y::call(name.clone(), params.iter().map(Y::var).collect::<Vec<_>>());
        self.made.push(Func {
            name,
            comment: format!("part of {}", self.comment),
            params,
            results,
            body,
            owner: self.owner,
        });
        call
    }
}
