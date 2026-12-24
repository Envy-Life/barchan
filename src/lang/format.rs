//! RFC 0031: the layout of a `.barchan` file.
//!
//! The author decides where a long statement breaks and whether a block of at most one statement stays on its line.
//! The rest is fixed: one statement or declaration per line, four spaces per level, one space where any belongs and
//! at most one blank line in a row. The result is a function of the tokens, the comments and the line breaks between
//! them, and laying it out again changes nothing.

use anyhow::{Result, anyhow, ensure};

use super::syntax::{self, Layout, Role};
use super::{on_deep_stack, source};
use crate::format::LayoutChanged;

/// A block that would end past this column is opened over several lines.
const WIDTH: usize = 120;
const LEVEL: usize = 4;

/// Lays out a file that parses. Fails if the result would not hold the same tokens and comments, so a caller may
/// replace the file with whatever this returns.
pub fn format(text: &str) -> Result<String> {
    let read = |text: &str| {
        let layout = on_deep_stack(|| syntax::layout(text)).map_err(|e| anyhow!(e))?;
        layout.map_err(|diag| {
            let file = source::SourceFile { path: String::new(), text: text.to_owned() };
            let at = source::Sources { files: vec![file], aliases: vec![] }.error(diag);
            anyhow!("{}:{}: {}", at.at.line, at.at.column, at.message)
        })
    };
    let before = read(text)?;
    let pieces = pieces(text, &before);
    let out = Printer::new(&pieces).print();
    let after = read(&out).map_err(|e| LayoutChanged(format!("the result would not parse: {e:#}")))?;
    same(&pieces, &self::pieces(&out, &after))?;
    Ok(out)
}

/// A token or comment, in file order.
#[derive(Debug, Clone, Copy)]
struct Piece<'t> {
    text: &'t str,
    kind: Kind,
    /// The line breaks between it and the piece before.
    breaks: usize,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Kind {
    Token(Role),
    /// `// …`, which ends its line.
    LineComment,
    /// `/* … */`
    BlockComment,
}

/// The file's tokens, and the comments that stand between them.
fn pieces<'t>(text: &'t str, layout: &Layout) -> Vec<Piece<'t>> {
    let mut out = vec![];
    let mut at = 0;
    let end = (text.len()..text.len(), Role::Inner);
    for (range, role) in layout.tokens.iter().chain([&end]) {
        let mut breaks = 0;
        // Between two tokens there are only blanks and comments.
        while at < range.start {
            let rest = &text[at..range.start];
            let len = if rest.starts_with("//") {
                rest.find('\n').unwrap_or(rest.len())
            } else if rest.starts_with("/*") {
                rest.find("*/").map_or(rest.len(), |i| i + 2)
            } else {
                breaks += usize::from(rest.starts_with('\n'));
                at += 1;
                continue;
            };
            let kind = if rest.starts_with("//") { Kind::LineComment } else { Kind::BlockComment };
            out.push(Piece { text: rest[..len].trim_end(), kind, breaks });
            at += len;
            breaks = 0;
        }
        if !range.is_empty() {
            out.push(Piece { text: &text[range.clone()], kind: Kind::Token(*role), breaks });
        }
        at = range.end;
    }
    out
}

/// Fails unless both hold the same tokens and comments in the same order.
fn same(before: &[Piece], after: &[Piece]) -> Result<()> {
    let texts = |pieces: &[Piece]| pieces.iter().map(|p| p.text.to_owned()).collect::<Vec<_>>();
    let (was, is) = (texts(before), texts(after));
    let differs = was.iter().zip(&is).position(|(a, b)| a != b);
    let Some(at) = differs.or_else(|| (was.len() != is.len()).then(|| was.len().min(is.len()))) else {
        return Ok(());
    };
    let show = |texts: &[String]| texts.get(at).map_or("the end of the file".to_owned(), |t| format!("`{t}`"));
    ensure!(false, LayoutChanged(format!("formatting would change {} to {}", show(&was), show(&is))));
    Ok(())
}

/// A `(`, `[` or `{` that is not closed yet, or the file.
struct Open {
    /// Whether statements or declarations stand in it.
    block: bool,
    /// Whether it is a block that stays on its line.
    inline: bool,
    /// The indentation of its line and of the lines in it.
    outside: usize,
    inside: usize,
    /// How many `?` in it wait for their `:`.
    conditions: usize,
}

struct Printer<'p> {
    pieces: &'p [Piece<'p>],
    /// The index of the bracket that belongs to the one at each index.
    partner: Vec<usize>,
    out: String,
    line: String,
    indent: usize,
    /// The indentation of the current statement's first line.
    base: usize,
    /// The file is the first.
    open: Vec<Open>,
}

impl<'p> Printer<'p> {
    fn new(pieces: &'p [Piece<'p>]) -> Self {
        let mut partner = vec![0; pieces.len()];
        let mut open = vec![];
        for (i, piece) in pieces.iter().enumerate() {
            match piece.token() {
                "(" | "[" | "{" => open.push(i),
                ")" | "]" | "}" => {
                    let start = open.pop().expect("the file parses");
                    (partner[start], partner[i]) = (i, start);
                }
                _ => {}
            }
        }
        let file = Open { block: true, inline: false, outside: 0, inside: 0, conditions: 0 };
        Printer { pieces, partner, out: String::new(), line: String::new(), indent: 0, base: 0, open: vec![file] }
    }

    fn print(mut self) -> String {
        for i in 0..self.pieces.len() {
            self.piece(i);
        }
        self.end_line();
        self.out
    }

    fn piece(&mut self, i: usize) {
        let piece = self.pieces[i];
        let closed = matches!(piece.token(), ")" | "]" | "}").then(|| self.open.pop().expect("the file parses"));
        if piece.kind == START {
            self.base = self.innermost().inside;
        }
        if i > 0 && self.breaks(i, closed.as_ref()) {
            let first = self.pieces[i - 1].opens();
            self.end_line();
            if piece.breaks > 1 && !first && closed.is_none() && !piece.continues() {
                self.out.push('\n');
            }
            self.indent = match &closed {
                Some(open) => open.outside,
                None if self.at_boundary(i) => self.innermost().inside,
                None if self.token_from(i).is_some_and(|p| p.continues()) => self.base,
                None if self.innermost().block => self.base + LEVEL,
                None => self.innermost().inside,
            };
        } else if i > 0 && self.spaced(i) {
            self.line.push(' ');
        }
        let inline = piece.kind == BLOCK && self.stays_inline(i);
        self.line.push_str(piece.text);

        match piece.token() {
            "(" | "[" | "{" => {
                let block = piece.kind == BLOCK;
                let outside = if block { self.base } else { self.indent };
                self.open.push(Open { block, inline, outside, inside: outside + LEVEL, conditions: 0 });
            }
            // An `else` or a `catch` may go on with the statement that the block belongs to.
            "}" => self.base = closed.filter(|open| open.block).map_or(self.base, |open| open.outside),
            "?" => self.open.last_mut().expect("the file is open").conditions += 1,
            ":" => {
                let conditions = &mut self.open.last_mut().expect("the file is open").conditions;
                *conditions = conditions.saturating_sub(1);
            }
            _ => {}
        }
    }

    /// Whether piece `i` begins a line. `closed` is the bracket that it closes.
    fn breaks(&self, i: usize, closed: Option<&Open>) -> bool {
        let (before, piece) = (self.pieces[i - 1], self.pieces[i]);
        match piece.kind {
            _ if before.kind == Kind::LineComment => true,
            Kind::LineComment | Kind::BlockComment => piece.breaks > 0,
            START => {
                // A comment that begins a line may stand before a statement on it.
                let after_comment = before.kind == Kind::BlockComment && self.line == before.text && piece.breaks == 0;
                !self.innermost().inline && !after_comment
            }
            BLOCK => self.stands_alone(i),
            Kind::Token(_) => match (piece.text, closed) {
                ("}", Some(open)) if open.block => !open.inline && before.kind != BLOCK,
                (";" | ",", _) => false,
                _ if piece.continues() && before.text == "}" => false,
                _ => piece.breaks > 0,
            },
        }
    }

    /// Whether the block at `i` opens on a line of its own: its statement's lines are indented like what is in it.
    fn stands_alone(&self, i: usize) -> bool {
        self.partner[i] != i + 1 && self.indent > self.base
    }

    /// Whether the block that opens at `i` stays on its line: the author wrote it so, it holds at most one statement,
    /// and there is room.
    fn stays_inline(&self, i: usize) -> bool {
        let inner = i + 1..self.partner[i] + 1;
        let pieces = &self.pieces[inner.clone()];
        let width: usize = pieces.iter().map(|p| p.text.chars().count()).sum();
        let spaces = inner.filter(|j| self.spaced(*j)).count();
        self.innermost().inline
            || pieces.iter().all(|p| p.breaks == 0 && !p.text.contains('\n'))
                && pieces.iter().filter(|p| p.kind == START).count() <= 1
                && !self.stands_alone(i)
                && self.indent + self.line.chars().count() + 1 + width + spaces <= WIDTH
    }

    fn end_line(&mut self) {
        if !self.line.is_empty() {
            self.out.push_str(&" ".repeat(self.indent));
            self.out.push_str(&self.line);
            self.out.push('\n');
            self.line.clear();
        }
    }

    fn innermost(&self) -> &Open {
        self.open.last().expect("the file is open")
    }

    /// Piece `i`, or the first token after it if it is a comment.
    fn token_from(&self, i: usize) -> Option<&Piece<'p>> {
        self.pieces[i..].iter().find(|p| !p.is_comment())
    }

    /// Whether no statement or declaration is unfinished before piece `i`.
    fn at_boundary(&self, i: usize) -> bool {
        self.token_from(i).is_none_or(|p| p.kind == START || (p.text == "}" && self.innermost().block))
    }

    /// Whether a space goes between piece `i` and the one before it, on one line.
    fn spaced(&self, i: usize) -> bool {
        let (before, piece) = (self.pieces[i - 1], self.pieces[i]);
        let joins_next = match before.token() {
            "(" | "[" | "." | ".." | "!" | "~" => true,
            "-" | "-%" => !self.follows_operand(i - 1),
            "{" => self.is_options(i - 1),
            _ => false,
        };
        match piece.token() {
            // Two minus signs that touch are not two negations.
            "-" | "-%" if matches!(before.token(), "-" | "-%") => true,
            _ if joins_next => piece.kind == Kind::LineComment,
            ")" | "]" | "," | ";" | "." | ".." => false,
            ":" => self.innermost().conditions > 0,
            "(" | "[" => !before.ends_operand(),
            "{" => !self.is_options(i),
            "}" => before.text != "{" && !self.is_options(self.partner[i]),
            _ => true,
        }
    }

    /// Whether the token at `i` stands after a value, so that a `-` there subtracts.
    fn follows_operand(&self, i: usize) -> bool {
        self.pieces[..i].iter().rfind(|p| !p.is_comment()).is_some_and(Piece::ends_operand)
    }

    /// Whether the brace at `i` opens a call's options, as in `f{value: v}(x)`. Only then does a `(` go on after it.
    fn is_options(&self, i: usize) -> bool {
        self.pieces[i].kind != BLOCK
            && self.token_from(self.partner[i] + 1).is_some_and(|p| p.text == "(" && p.kind != START)
    }
}

const START: Kind = Kind::Token(Role::Start);
const BLOCK: Kind = Kind::Token(Role::Block);

impl<'t> Piece<'t> {
    fn is_comment(&self) -> bool {
        matches!(self.kind, Kind::LineComment | Kind::BlockComment)
    }

    /// The token's text, or nothing for a comment.
    fn token(&self) -> &'t str {
        if self.is_comment() { "" } else { self.text }
    }

    fn opens(&self) -> bool {
        matches!(self.token(), "(" | "[" | "{")
    }

    /// Whether it goes on with a statement at that statement's own indentation.
    fn continues(&self) -> bool {
        self.kind == BLOCK || matches!(self.token(), "else" | "catch")
    }

    /// Whether a value may end here, or a name that takes arguments.
    fn ends_operand(&self) -> bool {
        let last = |c: char| c.is_ascii_alphanumeric() || matches!(c, '_' | '"' | ')' | ']' | '}');
        let is_word = matches!(self.token(), "catch" | "if" | "in" | "let" | "return" | "try" | "while");
        self.token().ends_with(last) && !is_word
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const UGLY: &str = "\
/* head */ import {A,B as C} from \"a.barchan\" ;


const X:int256=-  1+ -X ;   // trailing\t
struct S{a:uint256,
      m:address=>uint256 }
contract D is A,C{storage s:address=>[uint256;3] at 7;


  // Own line.
  fn f ( a : uint256,b:bool )external view->( uint256,bool ) {let x=b?a:s[ caller ] [0]; return( -x,!b ) ;}
      fn g(a: uint256,
  b: uint256)
  external
  {
    if a==b{return;}
    else if a<b { h (); h(); } // odd
    // before else
    else {} for i in 0 .. a{ emit E(i , [a;2]) ; }
    try p.f { value : 1 }( S { a:1 } )->(_){} catch Error( why ) { } catch { h( // open
a, /* in */ b
) ; }
    let list = [
1, 2,
   3
      ];
    // end
  }

}
";

    /// Written by hand from the rules in the module documentation.
    const NEAT: &str = "\
/* head */ import { A, B as C } from \"a.barchan\";

const X: int256 = -1 + -X; // trailing
struct S { a: uint256,
    m: address => uint256 }
contract D is A, C {
    storage s: address => [uint256; 3] at 7;

    // Own line.
    fn f(a: uint256, b: bool) external view -> (uint256, bool) {
        let x = b ? a : s[caller][0];
        return (-x, !b);
    }
    fn g(a: uint256,
        b: uint256)
        external
    {
        if a == b { return; } else if a < b {
            h();
            h();
        } // odd
        // before else
        else {}
        for i in 0..a { emit E(i, [a; 2]); }
        try p.f{value: 1}(S { a: 1 }) -> (_) {} catch Error(why) {} catch {
            h( // open
                a, /* in */ b
            );
        }
        let list = [
            1, 2,
            3
        ];
        // end
    }
}
";

    #[test]
    fn layout_is_canonical_and_stable() {
        let once = format(UGLY).unwrap();
        assert_eq!(once, NEAT, "\n{once}");
        assert_eq!(format(&once).unwrap(), once);
    }

    #[test]
    fn signs_and_operators_keep_their_meaning() {
        for (from, to) in [
            ("a-b", "a - b"),
            ("a- -b", "a - -b"),
            ("- -a", "- -a"),
            ("-(-a)", "-(-a)"),
            ("-%a -% -%b", "-%a -% -%b"),
            ("!!a", "!!a"),
            ("~a[- b..]", "~a[-b..]"),
            ("a ?b:c?S{x:- 1}:d", "a ? b : c ? S { x: -1 } : d"),
            ("f ( - 1,(a+b)*c)", "f(-1, (a + b) * c)"),
            ("new C{salt:s}( a )", "new C{salt: s}(a)"),
            ("hex\"00  \" ", "hex\"00  \""),
            ("a /*x*/ -b", "a /*x*/ - b"),
            ("uint8 (a) .max", "uint8(a).max"),
        ] {
            let file = |e: &str| format!("fn f() {{\n    let x = {e};\n}}\n");
            // A malformed literal does not parse, whatever its layout.
            if from.starts_with("hex") {
                assert!(super::format(&file(from)).is_err());
                continue;
            }
            assert_eq!(super::format(&file(from)).unwrap(), file(to));
        }
    }

    #[test]
    fn a_long_line_opens_its_block_and_nothing_else() {
        let name = "a".repeat(100);
        let long = format(&format!("fn {name}() external {{ return; }}")).unwrap();
        assert_eq!(long, format!("fn {name}() external {{\n    return;\n}}\n"));
        let fits = format!("fn {}() external {{ return; }}\n", "a".repeat(WIDTH - 26));
        assert_eq!((fits.trim_end().len(), format(&fits).unwrap()), (WIDTH, fits.clone()));
        assert_ne!(format(&fits.replace("fn ", "fn b")).unwrap(), fits.replace("fn ", "fn b"));
    }

    #[test]
    fn an_invalid_file_is_refused_with_its_position() {
        for (text, needle) in [("fn f() {\n  let x 1;\n}", "2:9: expected `=`"), ("/* open", "1:1: this comment")] {
            let e = format(text).unwrap_err().to_string();
            assert!(e.starts_with(needle), "{e}");
        }
        assert_eq!(format("").unwrap(), "");
        assert_eq!(format("\r\n// only a comment\r\n").unwrap(), "// only a comment\n");
    }

    /// The check that guards every result must notice any change to a token or comment.
    #[test]
    fn a_changed_token_or_comment_is_rejected() {
        let pieces = |text: &'static str| pieces(text, &syntax::layout(text).unwrap());
        let text = "fn f(a: uint8) { g(a - 1); } // why";
        assert!(same(&pieces(text), &pieces("fn f(a:uint8){g(a-1);}\n// why")).is_ok());
        for (wrong, needle) in [
            ("fn f(a: uint8) { g(a - 2); } // why", "`1` to `2`"),
            ("fn f(a: uint8) { g(1 - a); } // why", "`a` to `1`"),
            ("fn f(a: uint8) { g(a - 1); }", "`// why` to the end of the file"),
            ("fn f(a: uint8) { g(a - 1); } // Why", "`// why` to `// Why`"),
            ("fn f(a: uint8) { g(a - 1); } // why\nfn h() {}", "the end of the file to `fn`"),
        ] {
            let e = same(&pieces(text), &pieces(wrong)).unwrap_err();
            assert!(e.is::<LayoutChanged>() && e.to_string().contains(needle), "{e}");
        }
    }
}
