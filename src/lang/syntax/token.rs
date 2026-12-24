//! The lexer: source text to tokens.

use num_bigint::BigUint;

use crate::lang::ast::TypeKind;
use crate::lang::source::{Diag, Span};

/// An integer literal may take this many digits, exponent included. It is far past 256 bits, and it bounds the work
/// that a short literal such as `1e999999999` can ask for.
const MAX_DIGITS: usize = 1024;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) enum Tok {
    /// A name with no fixed meaning. The text is the token's span.
    Ident,
    Keyword(Keyword),
    /// A built-in type. `builtin_type` gives its kind.
    Type,
    Int {
        value: BigUint,
        hex_digits: Option<usize>,
    },
    /// A string literal of any form, and the bytes that it stands for. The span includes the prefix and the quotes.
    Str {
        bytes: Vec<u8>,
        hex: bool,
    },
    Punct(Punct),
    /// The end of the text, or the place where the lexer failed.
    End,
}

#[derive(Debug, Clone)]
pub(super) struct Token {
    pub tok: Tok,
    pub span: Span,
}

/// Declares a closed set of tokens with their spellings.
macro_rules! spelled {
    ($name:ident { $($variant:ident = $text:literal,)* }) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        pub(super) enum $name { $($variant,)* }

        impl $name {
            #[allow(dead_code, reason = "only the keywords are listed, for completion")]
            pub const ALL: &'static [$name] = &[$($name::$variant,)*];

            pub fn text(self) -> &'static str {
                match self { $($name::$variant => $text,)* }
            }

            fn from_text(text: &str) -> Option<$name> {
                match text { $($text => Some($name::$variant),)* _ => None }
            }
        }
    };
}

spelled!(Keyword {
    Import = "import",
    As = "as",
    Const = "const",
    Struct = "struct",
    Enum = "enum",
    Fn = "fn",
    Item = "item",
    Library = "library",
    Interface = "interface",
    Abstract = "abstract",
    Contract = "contract",
    Is = "is",
    Storage = "storage",
    Event = "event",
    Indexed = "indexed",
    Constructor = "constructor",
    External = "external",
    Public = "public",
    Internal = "internal",
    Private = "private",
    Pure = "pure",
    View = "view",
    Virtual = "virtual",
    Override = "override",
    Let = "let",
    Mut = "mut",
    If = "if",
    Else = "else",
    While = "while",
    For = "for",
    In = "in",
    Break = "break",
    Continue = "continue",
    Return = "return",
    Require = "require",
    Assert = "assert",
    Revert = "revert",
    Emit = "emit",
    Try = "try",
    Catch = "catch",
    New = "new",
    Payable = "payable",
    True = "true",
    False = "false",
    Caller = "caller",
    This = "this",
    Super = "super",
    Underscore = "_",
});

spelled!(Punct {
    ShlEq = "<<=",
    ShrEq = ">>=",
    PlusPercentEq = "+%=",
    MinusPercentEq = "-%=",
    StarPercentEq = "*%=",
    SlashPercentEq = "/%=",
    Shl = "<<",
    Shr = ">>",
    PlusPercent = "+%",
    MinusPercent = "-%",
    StarPercent = "*%",
    SlashPercent = "/%",
    PlusEq = "+=",
    MinusEq = "-=",
    StarEq = "*=",
    SlashEq = "/=",
    PercentEq = "%=",
    AmpEq = "&=",
    PipeEq = "|=",
    CaretEq = "^=",
    EqEq = "==",
    NotEq = "!=",
    LessEq = "<=",
    GreaterEq = ">=",
    AndAnd = "&&",
    OrOr = "||",
    FatArrow = "=>",
    Arrow = "->",
    DotDot = "..",
    LParen = "(",
    RParen = ")",
    LBrace = "{",
    RBrace = "}",
    LBracket = "[",
    RBracket = "]",
    Comma = ",",
    Semi = ";",
    Colon = ":",
    Dot = ".",
    Question = "?",
    Eq = "=",
    Plus = "+",
    Minus = "-",
    Star = "*",
    Slash = "/",
    Percent = "%",
    Amp = "&",
    Pipe = "|",
    Caret = "^",
    Less = "<",
    Greater = ">",
    Not = "!",
    Tilde = "~",
});

/// The built-in type that `word` names.
pub(super) fn builtin_type(word: &str) -> Option<TypeKind> {
    match word {
        "bool" => return Some(TypeKind::Bool),
        "address" => return Some(TypeKind::Address),
        "bytes" => return Some(TypeKind::DynBytes),
        "string" => return Some(TypeKind::String),
        _ => {}
    }
    let (family, digits) = word.split_at(word.find(|c: char| c.is_ascii_digit())?);
    // The canonical spelling only: `uint08` is not `uint8`.
    let size: u16 = digits.parse().ok().filter(|n: &u16| n.to_string() == digits)?;
    let is_width = size.is_multiple_of(8) && (8..=256).contains(&size);
    match family {
        "uint" if is_width => Some(TypeKind::Uint(size)),
        "int" if is_width => Some(TypeKind::Int(size)),
        "bytes" if (1..=32).contains(&size) => Some(TypeKind::Bytes(size as u8)),
        _ => None,
    }
}

/// Why `word` is reserved, if it looks like a built-in type and is not one.
fn malformed_type(word: &str) -> Option<String> {
    let family = word.trim_end_matches(|c: char| c.is_ascii_digit());
    match family {
        "uint" | "int" if word == family => Some(format!("`{word}` is not a type; write `{word}256`")),
        "uint" | "int" => {
            Some(format!("`{word}` is not a type; a width is a multiple of 8 from 8 to 256, such as `{family}256`"))
        }
        "bytes" if word != family => Some(format!("`{word}` is not a type; the byte types are `bytes1` to `bytes32`")),
        _ => None,
    }
}

/// Splits `text` into tokens that end in `Tok::End`. After a failure, `End` stands where the failure begins, so the
/// parser can report an earlier error first.
pub(super) fn lex(file: u32, text: &str) -> (Vec<Token>, Option<Diag>) {
    if u32::try_from(text.len()).is_err() {
        let span = Span { file, start: 0, end: 0 };
        return (vec![Token { tok: Tok::End, span }], Some(Diag::new(span, "the file is larger than 4 GiB")));
    }
    let mut lexer = Lexer { file, text, at: 0, after_from: false };
    let mut tokens = vec![];
    loop {
        match lexer.next() {
            Ok(token) => {
                let done = token.tok == Tok::End;
                tokens.push(token);
                if done {
                    return (tokens, None);
                }
            }
            Err(diag) => {
                tokens.push(Token { tok: Tok::End, span: Span { end: diag.span.start, ..diag.span } });
                return (tokens, Some(diag));
            }
        }
    }
}

struct Lexer<'a> {
    file: u32,
    text: &'a str,
    /// The next byte, always at a character boundary.
    at: usize,
    /// Whether the last token was `from`, so a string is an import's path.
    after_from: bool,
}

impl Lexer<'_> {
    fn next(&mut self) -> Result<Token, Diag> {
        self.skip_blank()?;
        let rest = &self.text[self.at..];
        let Some(first) = rest.chars().next() else {
            return Ok(Token { tok: Tok::End, span: self.span(0) });
        };
        let word_len = rest.find(|c: char| !(c.is_ascii_alphanumeric() || c == '_')).unwrap_or(rest.len());
        let (tok, len) = if first.is_ascii_digit() {
            (self.number(&rest[..word_len])?, word_len)
        } else if matches!(&rest[..word_len], "hex" | "unicode") && rest[word_len..].starts_with('"') {
            self.string(rest, word_len)?
        } else if word_len > 0 {
            (self.word(&rest[..word_len])?, word_len)
        } else if first == '"' {
            self.string(rest, 0)?
        } else if let Some(punct) = [3, 2, 1].iter().find_map(|len| Punct::from_text(rest.get(..*len)?)) {
            // The longest spelling wins.
            (Tok::Punct(punct), punct.text().len())
        } else {
            return Err(self.unexpected(first));
        };
        let span = self.span(len);
        self.after_from = &rest[..len] == "from";
        self.at += len;
        Ok(Token { tok, span })
    }

    /// The span of the next `len` bytes.
    fn span(&self, len: usize) -> Span {
        self.part(0, len)
    }

    /// `len` bytes from byte `at` after the current one.
    fn part(&self, at: usize, len: usize) -> Span {
        // `lex` checked that the text's length fits.
        Span { file: self.file, start: (self.at + at) as u32, end: (self.at + at + len) as u32 }
    }

    fn skip_blank(&mut self) -> Result<(), Diag> {
        loop {
            let rest = self.text[self.at..].trim_start_matches([' ', '\t', '\r', '\n']);
            self.at = self.text.len() - rest.len();
            let len = if rest.starts_with("//") {
                rest.find('\n').unwrap_or(rest.len())
            } else if let Some(comment) = rest.strip_prefix("/*") {
                match comment.find("*/") {
                    Some(end) => end + 4,
                    None => return Err(Diag::new(self.span(2), "this comment has no closing `*/`")),
                }
            } else {
                return Ok(());
            };
            self.at += len;
        }
    }

    fn word(&self, word: &str) -> Result<Tok, Diag> {
        if let Some(keyword) = Keyword::from_text(word) {
            return Ok(Tok::Keyword(keyword));
        }
        if builtin_type(word).is_some() {
            return Ok(Tok::Type);
        }
        match malformed_type(word) {
            Some(message) => Err(Diag::new(self.span(word.len()), message)),
            None => Ok(Tok::Ident),
        }
    }

    fn number(&self, word: &str) -> Result<Tok, Diag> {
        let fail = |message: String| Err(Diag::new(self.span(word.len()), message));
        let too_long = || fail(format!("this literal has more than {MAX_DIGITS} digits"));
        if let Some(hex) = word.strip_prefix("0x") {
            let Some(digits) = digits(hex, 16) else {
                return fail(format!(
                    "`{word}` is not a number; expected hex digits after `0x`, with `_` only between"
                ));
            };
            if digits.len() > MAX_DIGITS {
                return too_long();
            }
            let value = BigUint::parse_bytes(digits.as_bytes(), 16).expect("only hex digits");
            return Ok(Tok::Int { value, hex_digits: Some(digits.len()) });
        }
        let (mantissa, exponent) = word.split_once('e').unwrap_or((word, "0"));
        let (Some(mantissa), Some(exponent)) = (digits(mantissa, 10), digits(exponent, 10)) else {
            return fail(format!(
                "`{word}` is not a number; expected digits with `_` only between them, such as `1_000` or `10e18`"
            ));
        };
        let Some(exponent) = exponent.parse().ok().filter(|e| mantissa.len().saturating_add(*e) <= MAX_DIGITS) else {
            return too_long();
        };
        let value = BigUint::parse_bytes(mantissa.as_bytes(), 10).expect("only digits");
        Ok(Tok::Int { value: value * BigUint::from(10u8).pow(exponent as u32), hex_digits: None })
    }

    /// The string literal that starts `rest`, with its length. A prefix, `hex` or `unicode`, takes `prefix` bytes.
    fn string(&self, rest: &str, prefix: usize) -> Result<(Tok, usize), Diag> {
        // An import path is plain text, in which a backslash is only a character.
        let path = prefix == 0 && self.after_from;
        let (hex, unicode) = (&rest[..prefix] == "hex", &rest[..prefix] == "unicode");
        let mut bytes = vec![];
        let mut at = prefix + 1;
        while let Some(c) = rest[at..].chars().next() {
            let mut len = c.len_utf8();
            match c {
                '"' => {
                    if hex {
                        let message = "`hex` takes pairs of hex digits, with `_` only between pairs";
                        bytes =
                            hex_bytes(&rest[prefix + 1..at]).ok_or_else(|| Diag::new(self.span(at + 1), message))?;
                    }
                    return Ok((Tok::Str { bytes, hex }, at + 1));
                }
                '\n' | '\r' => break,
                '\\' if !hex && !path => {
                    let kind = rest[at + 1..].chars().next().filter(|c| !matches!(c, '\n' | '\r'));
                    let Some(kind) = kind else { break };
                    let escaped;
                    (escaped, len) = self.escape(rest, at, kind)?;
                    bytes.extend(escaped);
                }
                ' '..='~' => bytes.push(c as u8),
                _ if unicode && !c.is_control() => bytes.extend(c.to_string().into_bytes()),
                _ => {
                    let why = if path {
                        "may appear only in a comment"
                    } else if unicode || hex {
                        "may not appear in this string"
                    } else {
                        "may not appear in this string; write `unicode\"…\"`, or an escape such as `\\x0a`"
                    };
                    return Err(Diag::new(self.part(at, len), format!("{} {why}", describe(c))));
                }
            }
            at += len;
        }
        Err(Diag::new(self.span(prefix + 1), "this string has no closing `\"` on its line"))
    }

    /// The bytes that the escape at byte `at` of `rest` stands for, and its length. `kind` follows its backslash.
    fn escape(&self, rest: &str, at: usize, kind: char) -> Result<(Vec<u8>, usize), Diag> {
        let digits = match kind {
            'n' => return Ok((vec![b'\n'], 2)),
            'r' => return Ok((vec![b'\r'], 2)),
            't' => return Ok((vec![b'\t'], 2)),
            '\\' | '"' | '\'' => return Ok((vec![kind as u8], 2)),
            'x' => 2,
            'u' => 4,
            _ => {
                let known = r#"`\n`, `\r`, `\t`, `\\`, `\"`, `\'`, `\xNN` and `\uNNNN`"#;
                return Err(Diag::new(self.part(at, 1), format!("a string has no such escape; it has {known}")));
            }
        };
        let len = 2 + digits;
        let text = rest.get(at + 2..at + len).filter(|t| t.bytes().all(|b| b.is_ascii_hexdigit()));
        let Some(code) = text.and_then(|t| u32::from_str_radix(t, 16).ok()) else {
            return Err(Diag::new(self.part(at, 2), format!("`\\{kind}` needs {digits} hex digits")));
        };
        if kind == 'x' {
            return Ok((vec![code as u8], len));
        }
        let Some(c) = char::from_u32(code) else {
            return Err(Diag::new(self.part(at, len), "half of a surrogate pair is no character"));
        };
        Ok((c.to_string().into_bytes(), len))
    }

    fn unexpected(&self, c: char) -> Diag {
        let message = match c {
            '\'' => "a string is written with double quotes".to_string(),
            _ if !c.is_ascii() || c.is_ascii_control() => format!("{} may appear only in a comment", describe(c)),
            _ => format!("unexpected character `{c}`"),
        };
        Diag::new(self.span(c.len_utf8()), message)
    }
}

/// Names a character that may be invisible or look like another one.
fn describe(c: char) -> String {
    let code = u32::from(c);
    if c.is_alphanumeric() { format!("`{c}` (U+{code:04X})") } else { format!("the character U+{code:04X}") }
}

/// `text` without its separators, if it is digits with single `_`s only between them.
fn digits(text: &str, radix: u32) -> Option<String> {
    let valid = text.split('_').all(|group| !group.is_empty() && group.chars().all(|c| c.is_digit(radix)));
    valid.then(|| text.replace('_', ""))
}

/// The bytes that `text` spells in hex. A `_` may separate two bytes.
fn hex_bytes(text: &str) -> Option<Vec<u8>> {
    if text.is_empty() {
        return Some(vec![]);
    }
    let group = |group: &str| if group.is_empty() { None } else { hex::decode(group).ok() };
    text.split('_').map(group).collect::<Option<Vec<_>>>().map(|groups| groups.concat())
}
