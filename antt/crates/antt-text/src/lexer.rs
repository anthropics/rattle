// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tokens. The lexer also knows the two whitespace-sensitive rules of the format: a projection
//! `t.f` has no white space around the dot and a binder's dot has some after it, and a
//! declaration starts at a line that begins in column 0 (handled by [`blocks`]).

use crate::ast::Span;
pub use crate::invisible_table::Invisible;
use crate::invisible_table::{INVISIBLE, UNICODE_VERSION};
use crate::{FrontError, FrontErrorKind};

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Tok {
    Ident(String),
    /// `x@k`, written with no white space: the name `x` past `k` nearer bindings of its spelling.
    Marked(String, u32),
    /// `.f` written immediately after the preceding token.
    Proj(String),
    Num(u32),
    /// `\nat 5`, without the backslash: a native extension's name, a space, and a literal as that extension writes it.
    Lit(String),
    LParen,
    RParen,
    LBrace,
    RBrace,
    Colon,
    Semi,
    Comma,
    Eq,
    Arrow,
    Lambda,
    Dot,
    Max,
    Plus,
    Bar,
    Hole,
    // ---- the cubical forms ----
    LBrack,
    RBrack,
    At,
    MapsTo,
    And,
    Or,
    Top,
    Bot,
    LAngle,
    RAngle,
    Star,
    KwI,
    KwCof,
    /// `Υ`, before the name of a definition: its proposition symbol.
    KwSym,
    KwExt,
    KwPathP,
    KwPath,
    KwCoe,
    KwFCoe,
    KwTCoe,
    KwHCom,
    KwV,
    KwVIn,
    KwVProj,
    KwBox,
    KwCap,
    KwInS,
    KwOutS,
    KwSub,
    /// `×` — the positional record type former (the surface language's Σ notation).
    Times,
    /// A word reserved for a later stage's syntax.
    Reserved(String),
    KwLet,
    KwIn,
    KwThe,
    KwType,
    KwRecord,
    KwSealed,
    KwSymbol,
    KwAxiom,
}

impl Tok {
    pub fn describe(&self) -> String {
        match self {
            Tok::Ident(x) => format!("identifier `{x}`"),
            Tok::Marked(x, k) => format!("marked name `{x}@{k}`"),
            Tok::Proj(f) => format!("projection `.{f}`"),
            Tok::Num(n) => format!("number {n}"),
            Tok::Lit(_) => "native literal (as an argument it stands in parentheses)".into(),
            Tok::LParen => "`(`".into(),
            Tok::RParen => "`)`".into(),
            Tok::LBrace => "`{`".into(),
            Tok::RBrace => "`}`".into(),
            Tok::Colon => "`:`".into(),
            Tok::Semi => "`;`".into(),
            Tok::Comma => "`,`".into(),
            Tok::Eq => "`=`".into(),
            Tok::Arrow => "`→`".into(),
            Tok::Lambda => "`λ`".into(),
            Tok::Dot => "`.`".into(),
            Tok::Max => "`⊔`".into(),
            Tok::Plus => "`+`".into(),
            Tok::Hole => "`?`".into(),
            Tok::Bar => "`|`".into(),
            Tok::LBrack => "`[`".into(),
            Tok::RBrack => "`]`".into(),
            Tok::At => "`@`".into(),
            Tok::MapsTo => "`↦`".into(),
            Tok::And => "`∧`".into(),
            Tok::Or => "`∨`".into(),
            Tok::Top => "`⊤`".into(),
            Tok::Bot => "`⊥`".into(),
            Tok::LAngle => "`⟨`".into(),
            Tok::RAngle => "`⟩`".into(),
            Tok::Star => "`*`".into(),
            Tok::KwI => "`𝕀`".into(),
            Tok::KwCof => "`𝔽`".into(),
            Tok::KwSym => "`Υ`".into(),
            Tok::KwExt => "`Ext`".into(),
            Tok::KwPathP => "`PathP`".into(),
            Tok::KwPath => "`Path`".into(),
            Tok::KwCoe => "`coe`".into(),
            Tok::KwFCoe => "`fcoe`".into(),
            Tok::KwTCoe => "`tcoe`".into(),
            Tok::KwHCom => "`hcom`".into(),
            Tok::KwV => "`V`".into(),
            Tok::KwVIn => "`vin`".into(),
            Tok::KwVProj => "`vproj`".into(),
            Tok::KwBox => "`box`".into(),
            Tok::KwCap => "`cap`".into(),
            Tok::KwInS => "`in_s`".into(),
            Tok::KwOutS => "`out_s`".into(),
            Tok::KwSub => "`Sub`".into(),
            Tok::Times => "`×`".into(),
            Tok::Reserved(w) => format!("`{w}` (a word reserved for a later stage)"),
            Tok::KwLet => "`let`".into(),
            Tok::KwIn => "`in`".into(),
            Tok::KwThe => "`the`".into(),
            Tok::KwType => "`Type`".into(),
            Tok::KwRecord => "`record`".into(),
            Tok::KwSealed => "`sealed`".into(),
            Tok::KwSymbol => "`symbol`".into(),
            Tok::KwAxiom => "`axiom`".into(),
        }
    }
}

/// Identifier characters: any character a text may hold that is not white space, one of the
/// reserved punctuation marks or the backslash. So `ℕ`, `is-equiv`, `x'`, `α₁` are all identifiers.
pub(crate) fn is_ident_char(c: char) -> bool {
    c != ' ' && c != '\n' && c != '\\' && !is_forbidden(c) && !PUNCTUATION.contains(c)
}

/// The number that `word` is, if it is made of ASCII digits alone; `None` if it is not. A number has one spelling, wherever it stands: `0`, or digits that do not begin
/// with `0`, and it fits 32 bits (docs/listing.md, "A number has one spelling too"). `Err`: the words of the lexical error for any other such word.
fn number(word: &str) -> Result<Option<u32>, String> {
    if word.is_empty() || !word.bytes().all(|b| b.is_ascii_digit()) {
        return Ok(None);
    }
    let as_a_name = || format!("For a name with these digits, write `\"{word}\"`");
    const LIMIT: &str = "a number is less than 4294967296";
    if word.len() > 1 && word.starts_with('0') {
        let plain = match word.trim_start_matches('0') {
            "" => "0",
            rest => rest,
        };
        // (no number is proposed that is itself too large)
        return Err(match plain.parse::<u32>() {
            Ok(_) => format!(
                "the number {word} begins with a zero: write `{plain}`. {}",
                as_a_name()
            ),
            Err(_) => format!(
                "the number {word} begins with a zero, and is too large: {LIMIT}. {}",
                as_a_name()
            ),
        });
    }
    match word.parse::<u32>() {
        Ok(n) => Ok(Some(n)),
        Err(_) => Err(format!(
            "the number {word} is too large: {LIMIT}. {}",
            as_a_name()
        )),
    }
}

/// The token of a word that is no name and no number.
pub(crate) fn keyword(word: &str) -> Option<Tok> {
    Some(match word {
        "let" => Tok::KwLet,
        "in" => Tok::KwIn,
        "the" => Tok::KwThe,
        "Type" => Tok::KwType,
        "record" => Tok::KwRecord,
        "sealed" => Tok::KwSealed,
        "symbol" => Tok::KwSymbol,
        "axiom" => Tok::KwAxiom,
        // `+` is an identifier character (Agda's `+_comm`); alone it is the level operator
        "+" => Tok::Plus,
        // reserved words: no text may use them as names
        "data" | "where" | "elim" | "com" => Tok::Reserved(word.to_string()),
        // the cubical forms
        "𝕀" => Tok::KwI,
        "𝔽" => Tok::KwCof,
        "Υ" => Tok::KwSym,
        "*" => Tok::Star,
        "Ext" => Tok::KwExt,
        "PathP" => Tok::KwPathP,
        "Path" => Tok::KwPath,
        "coe" => Tok::KwCoe,
        "fcoe" => Tok::KwFCoe,
        "tcoe" => Tok::KwTCoe,
        "hcom" => Tok::KwHCom,
        // the universe
        "V" => Tok::KwV,
        "vin" => Tok::KwVIn,
        "vproj" => Tok::KwVProj,
        "box" => Tok::KwBox,
        "cap" => Tok::KwCap,
        "in_s" => Tok::KwInS,
        "out_s" => Tok::KwOutS,
        "Sub" => Tok::KwSub,
        _ => return None,
    })
}

/// The reserved punctuation marks: each ends a word. What each begins, [`piece`] says.
pub const PUNCTUATION: &str = "(){}:;,.=→λ×⊔?|[]@↦∧∨⊤⊥⟨⟩\"";

/// Why a reader cannot count on seeing `c` where it stands, if they cannot: its class in the
/// generated table (`invisible_table.rs`, which says what each class is).
pub fn invisible(c: char) -> Option<Invisible> {
    if c.is_ascii() {
        return None;
    }
    let c = u32::from(c);
    let at = INVISIBLE.partition_point(|&(_, last, _)| last < c);
    match INVISIBLE.get(at) {
        Some(&(first, _, class)) if first <= c => Some(class),
        _ => None,
    }
}

/// True if `c` may not appear anywhere in antt text, core or surface, code or comment. People review
/// antt text by eye, so a text holds only what a reader sees: the space, the newline, and
/// characters that are neither control characters, nor other white space, nor [`invisible`].
pub fn is_forbidden(c: char) -> bool {
    match c.is_ascii() {
        true => c != '\n' && c.is_ascii_control(),
        false => c.is_control() || c.is_whitespace() || invisible(c).is_some(),
    }
}

/// The error message for `c`, if it [`is_forbidden`]: which character, why it is refused, and what
/// to do.
pub fn forbidden(c: char) -> Option<String> {
    if !is_forbidden(c) {
        return None;
    }
    let code = u32::from(c);
    Some(match (c, invisible(c)) {
        ('\t', _) => "tab character (U+0009): write spaces".into(),
        ('\r', _) => "carriage return (U+000D): use LF line endings".into(),
        ('\u{FEFF}', _) => "byte-order mark (U+FEFF): save the file as UTF-8 without a BOM, or delete it if it is not the file's first character".into(),
        (_, Some(Invisible::Format)) => format!(
            "format control U+{code:04X}: it can change how the text around it is drawn, and may draw nothing itself; delete it"
        ),
        (_, Some(Invisible::Ignorable)) => {
            format!("invisible character U+{code:04X}: displays draw nothing for it; delete it")
        }
        (_, Some(Invisible::Blank)) => format!(
            "blank character U+{code:04X}: it has no glyph of its own but is not white space; write a space, or delete it"
        ),
        (_, Some(Invisible::PrivateUse)) => format!(
            "private-use code point U+{code:04X}: what is drawn for it depends on the font; use an assigned character"
        ),
        (_, Some(Invisible::Unassigned)) => format!(
            "U+{code:04X} is not a character in Unicode {UNICODE_VERSION}, the version antt reads text by; use one that is (for a character of a later version, see tools/invisible-characters/README.md in antt's source)"
        ),
        (_, Some(Invisible::RightToLeft)) => format!(
            "right-to-left character U+{code:04X}: displays lay out such characters, and the numbers and symbols next to them, from right to left, so a line can read in another order than it is written; use a left-to-right character (mathematics' ℵ ℶ ℷ ℸ are U+2135..2138)"
        ),
        (_, None) if c.is_control() => {
            format!("control character U+{code:04X}: it is not drawn; delete it")
        }
        (_, None) => {
            format!("whitespace character U+{code:04X}: only space and newline are allowed")
        }
    })
}

/// Which character `c` is, if it [`is_forbidden`]: the first clause of [`forbidden`]'s message,
/// without the advice, which is about text (for a caller that meets `c` elsewhere: in a file's name).
pub fn forbidden_what(c: char) -> Option<String> {
    let message = forbidden(c)?;
    let clause = message.split([':', ';']).next().unwrap_or(&message);
    Some(clause.to_string())
}

/// Refuses `src` at the first character of it that [`is_forbidden`]. The whole text is read, which
/// the lexer does not do: it passes over what a comment holds.
pub fn check_characters(src: &str) -> Result<(), FrontError> {
    match src.char_indices().find(|&(_, c)| is_forbidden(c)) {
        None => Ok(()),
        Some((at, c)) => Err(FrontError {
            kind: FrontErrorKind::Parse,
            message: forbidden(c).expect("it is forbidden"),
            pos: Some(line_col(src, at)),
            span: Some((at, at + c.len_utf8())),
            definition: None,
            limit: None,
        }),
    }
}

/// Where the block comment that opens at `open` ends: the offset just past the `-}` that closes
/// it, or `None` if `src` ends first. `src[open..]` starts with `{-`. Block comments nest, as in the
/// surface language: a `{-` inside one opens another, which needs its own `-}`. The two characters
/// of an opener are used up by it, so `{-}` opens a comment and does not close it.
pub(crate) fn block_comment_end(src: &str, open: usize) -> Option<usize> {
    assert!(
        src[open..].starts_with("{-"),
        "asked where a block comment ends from a place where none opens"
    );
    // (by bytes: all three characters are ASCII, and no byte of a longer character is)
    let bytes = src.as_bytes();
    let (mut depth, mut i) = (0usize, open);
    while i + 1 < bytes.len() {
        match (bytes[i], bytes[i + 1]) {
            (b'{', b'-') => depth += 1,
            (b'-', b'}') if depth == 1 => return Some(i + 2),
            (b'-', b'}') => depth -= 1,
            _ => {
                i += 1;
                continue;
            }
        }
        i += 2;
    }
    None
}

/// What one piece of a core text is. Most are a token, or the white space or a comment between
/// tokens; a dot and the quoted name that touches it are two pieces and one token, and an unclosed
/// quote or comment, a stray dot and a character that can start nothing are the lexer's errors.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Piece {
    /// one space or newline
    Space,
    /// `-- …` to the end of its line, or `{- … -}`
    Comment,
    /// a `{-` that nothing closes: it runs to the end of the text
    UnclosedComment,
    /// `?`, `?0`
    Hole,
    /// `"…"`, closed on the line it starts on
    Quoted,
    /// a `"` with no second one on its line: it runs to the end of the line
    UnclosedQuote,
    /// `\nat 5`, `\string "…"`: a backslash, a word, one space, and a word that begins with a digit or a quoted text with its escapes
    Literal,
    /// `.f`, the dot touching what stands before it
    Projection,
    /// one of the reserved punctuation marks, a binder's dot and the dot before a quoted field's
    /// name among them
