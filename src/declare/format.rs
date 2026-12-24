//! RFC 0031: the layout of a `CONTRACT` file, one declaration or statement per line and four spaces per block.
//!
//! The result is a function of the tokens, the comments and which of them follow a blank line, so formatting
//! twice changes nothing. Comments stay where they are: after a token on its line, or on their own line.

use anyhow::{Result, ensure};

use super::syntax::{Comment, Layout, layout};
use super::{Pos, parse};
use crate::format::LayoutChanged;

/// A header longer than this puts each entry of its parenthesized list on its own line.
const WIDTH: usize = 100;
const INDENT: &str = "    ";

/// Lays out a valid file. Fails if `text` is not a valid contract, or if the result would not declare the same
/// plan with the same comments, so a caller may replace the file with whatever this returns.
pub(crate) fn format(text: &str) -> Result<String> {
    let plan = parse(text)?;
    let before = layout(text)?;
    let out = render(&before);
    check(&before, &out)?;
    ensure!(parse(&out)? == plan, LayoutChanged("formatting would change the contract's plan".to_owned()));
    Ok(out)
}

/// The words and comments must survive in order. This also covers what a plan drops, such as local names.
fn check(before: &Layout, out: &str) -> Result<()> {
    let after = layout(out)?;
    let words = |l: &Layout| l.words.iter().map(|(w, _)| w.clone()).collect::<Vec<_>>();
    let comments = |l: &Layout| l.comments.iter().map(|c| c.text.clone()).collect::<Vec<_>>();
    ensure!(
        words(before) == words(&after) && comments(before) == comments(&after),
        LayoutChanged("formatting would change the contract's words or comments".to_owned())
    );
    Ok(())
}

#[derive(Clone, Copy)]
enum Piece<'l> {
    Word { text: &'l str, starts: bool },
    Comment(&'l str),
}

/// Words and comments in file order, each with its line.
fn pieces(layout: &Layout) -> Vec<(Piece<'_>, usize)> {
    let word = |i: usize| {
        let (text, pos) = &layout.words[i];
        (Piece::Word { text, starts: layout.starts.binary_search(&i).is_ok() }, *pos)
    };
    let comment = |c: &'_ Comment| c.pos;
    let mut out = vec![];
    let mut comments = layout.comments.iter().peekable();
    let before = |a: Pos, b: Pos| (a.line, a.col) < (b.line, b.col);
    for i in 0..layout.words.len() {
        let (piece, pos) = word(i);
        while let Some(c) = comments.next_if(|c| before(comment(c), pos)) {
            out.push((Piece::Comment(&c.text), c.pos.line));
        }
        out.push((piece, pos.line));
    }
    out.extend(comments.map(|c| (Piece::Comment(c.text.as_str()), c.pos.line)));
    out
}

struct Printer {
    out: String,
    /// The words of the line being built, and its indentation in blocks.
    line: Vec<String>,
    depth: usize,
}

impl Printer {
    fn flush(&mut self) {
        if self.line.is_empty() {
            return;
        }
        let pad = INDENT.repeat(self.depth);
        let text = join(&self.line);
        let list = if pad.len() + text.chars().count() > WIDTH { entries(&self.line) } else { None };
        match list {
            None => self.out.push_str(&format!("{pad}{text}\n")),
            Some((open, close)) => {
                self.out.push_str(&format!("{pad}{}\n", join(&self.line[..=open])));
                for entry in self.line[open + 1..close].split_inclusive(|w| w == ",") {
                    self.out.push_str(&format!("{pad}{INDENT}{}\n", join(entry)));
                }
                self.out.push_str(&format!("{pad}{}\n", join(&self.line[close..])));
            }
        }
        self.line.clear();
    }
}

fn render(layout: &Layout) -> String {
    let mut p = Printer { out: String::new(), line: vec![], depth: 0 };
    let mut blocks = 0;
    // The last piece's line in the source, and whether it opened a block.
    let mut last: Option<(usize, bool)> = None;
    // After a comment inside a statement, its remaining words continue one level deeper.
    let mut resumed = false;
    for (piece, line) in pieces(layout) {
        let blank = last.is_some_and(|(before, opened)| line > before + 1 && !opened);
        match piece {
            Piece::Comment(text) => {
                let trailing = last.is_some_and(|(before, _)| before == line);
                if trailing && !p.line.is_empty() {
                    p.flush();
                    p.out.pop();
                    p.out.push_str(&format!(" {text}\n"));
                } else if trailing {
                    p.out.pop();
                    p.out.push_str(&format!(" {text}\n"));
                } else {
                    p.flush();
                    if blank {
                        p.out.push('\n');
                    }
                    p.out.push_str(&format!("{}{text}\n", INDENT.repeat(blocks)));
                }
                resumed = true;
                last = Some((line, false));
            }
            Piece::Word { text, starts } => {
                let closes = text == "}";
                if closes {
                    blocks -= 1;
                }
                let empty_block = closes && p.line.last().is_some_and(|w| w == "{");
                let after_block = p.line.last().is_some_and(|w| w == "}" || w == "{");
                if starts || (closes && !empty_block) || (after_block && !empty_block && text != "else") {
                    p.flush();
                    if blank && !closes {
                        p.out.push('\n');
                    }
                    resumed = false;
                }
                if p.line.is_empty() {
                    p.depth = blocks + usize::from(resumed && !closes && text != "else");
                }
                p.line.push(text.to_owned());
                if text == "{" {
                    blocks += 1;
                }
                last = Some((line, text == "{"));
            }
        }
    }
    p.flush();
    p.out
}

/// The words of a line with the canonical space between each pair.
fn join(words: &[String]) -> String {
    let mut out = String::new();
    for (i, word) in words.iter().enumerate() {
        if i > 0 && spaced(&words[i - 1], word) {
            out.push(' ');
        }
        out.push_str(word);
    }
    out
}

fn spaced(before: &str, word: &str) -> bool {
    match (before, word) {
        ("(" | "[" | ".", _) | ("{", "}") | (_, "," | ")" | "[" | "]" | ":" | ".") => false,
        // `f(` is a list of `f`; `let (`, `-> (` and `= (` start a tuple.
        (_, "(") => before == "let" || !before.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_'),
        _ => true,
    }
}

/// The outermost list with entries that a too-long line breaks: the indices of its parentheses.
fn entries(words: &[String]) -> Option<(usize, usize)> {
    let open = words.iter().position(|w| w == "(")?;
    // Lists don't nest in this grammar.
    let close = open + words[open..].iter().position(|w| w == ")")?;
    (close > open + 1).then_some((open, close))
}

#[cfg(test)]
mod tests {
    use super::*;

    const UGLY: &str = "\
# head


item   spend( uint256,uint256 )->(uint256)   # proved
storage supply:uint256@0
storage balances :address=>uint256 @ 1
event E(from:address indexed,value:uint256)
constructor( ){}


view f(a:address,  # who
   b: uint256) -> (uint256){

  # first
  let x=balances [ a ] let y = supply
  if x==y{ require a!=0 }else{ # odd
  }


  let (z)=spend(x,
     y)
  return z # last

  # end
}
nonpayable g(aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa: address, bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb: address) { emit E(caller , 0) return }
";

    /// Written by hand from the rules in the module documentation.
    const NEAT: &str = "\
# head

item spend(uint256, uint256) -> (uint256) # proved
storage supply: uint256 @ 0
storage balances: address => uint256 @ 1
event E(from: address indexed, value: uint256)
constructor() {}

view f(a: address, # who
    b: uint256) -> (uint256) {
    # first
    let x = balances[a]
    let y = supply
    if x == y {
        require a != 0
    } else { # odd
    }

    let (z) = spend(x, y)
    return z # last

    # end
}
nonpayable g(
    aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa: address,
    bbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbbb: address
) {
    emit E(caller, 0)
    return
}
";

    #[test]
    fn layout_is_canonical_and_stable() {
        let once = format(UGLY).unwrap();
        assert_eq!(once, NEAT);
        assert_eq!(format(&once).unwrap(), once);
    }

    #[test]
    fn an_invalid_contract_is_refused_with_its_position() {
        for (text, needle) in [("item f(", "expected a type"), ("view f() { let x = nothing }", "1:20")] {
            let e = format(text).unwrap_err().to_string();
            assert!(e.contains(needle), "{e}");
        }
    }

    /// The run-time check must reject a layout that loses or changes text, even where the plan is the same.
    #[test]
    fn a_changed_word_or_comment_is_rejected() {
        let text = "pure f(a: uint256) -> (uint256) {\n    return a # a\n}\n";
        let before = layout(text).unwrap();
        assert!(check(&before, text).is_ok());
        for wrong in [text.replace('a', "b"), text.replace(" # a", ""), text.replace("# a", "# c")] {
            assert!(check(&before, &wrong).is_err(), "{wrong}");
        }
    }
}
