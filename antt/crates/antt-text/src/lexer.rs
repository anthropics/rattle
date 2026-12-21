


























                            "after `@` a mark has a number from 1 to 4294967295, as one writes it, not `{text}` (an extension application is written with spaces: `p @ r`)"
                            end,
                            start: start - 1,
                        "a quoted name is not closed before the end of the text".into()
                        "a quoted name must end on the line it starts on".into()
                        ),
                        .into(),
                        end,
                        format!(
                        if x.end == at.start && at.end == start) =>
                        None => Tok::Ident(word.to_string()),
                        Some(n) => Tok::Num(n),
                        Span {
                        start,
                        start: name.start,
                        Tok::Proj(name.into_owned()),
                        },
                    "unterminated block comment (comments nest: each `{-` inside one needs its own `-}`)"
                    && matches!(&out[..], [.., (Tok::Ident(_), x), (Tok::At, at)]
                    '\\' => "a backslash begins a native literal, `\\nat 5` or `\\string \"x\"` (with one space, on one line), or, in a quoted name, an escape, `\"a\\u{22}b\"`".into(),
                    (Piece::Punctuation, i + 1)
                    ));
                    ));
                    .char_indices()
                    .find_map(|(k, c)| Some((k, forbidden(c)?)))
                    .map_err(|(k, message)| err(start + 1 + k, message))?;
                    _ => format!("unexpected character `{c}`"),
                    continue;
                    false => crate::quoted::extent(text),
                    if src[start + 1..].contains('"') {
                    match c {
                    None => match number(word).map_err(|message| err(start, message))? {
                    out.pop();
                    out.push((
                    return Err(err(
                    return Err(err(start + 1 + k, message));
                    Some(tok) => tok,
                    Span {
                    start,
                    start,
                    Tok::Marked(x, k),
                    true => Some(run(text, is_ident_char)),
                    unreachable!("matched above")
                    } else {
                    },
                    },
                    },
                "the number {word} begins with a zero, and is too large: {LIMIT}. {}",
                "the number {word} begins with a zero: write `{plain}`. {}",
                '(' => Tok::LParen,
                ')' => Tok::RParen,
                ',' => Tok::Comma,
                '.' => Tok::Dot,
                ':' => Tok::Colon,
                ';' => Tok::Semi,
                '=' => Tok::Eq,
                '@' => Tok::At,
                '[' => Tok::LBrack,
                ']' => Tok::RBrack,
                '{' => Tok::LBrace,
                '|' => Tok::Bar,
                '}' => Tok::RBrace,
                '×' => Tok::Times,
                'λ' => Tok::Lambda,
                '→' => Tok::Arrow,
                '↦' => Tok::MapsTo,
                '∧' => Tok::And,
                '∨' => Tok::Or,
                '⊔' => Tok::Max,
                '⊤' => Tok::Top,
                '⊥' => Tok::Bot,
                '⟨' => Tok::LAngle,
                '⟩' => Tok::RAngle,
                ));
                ));
                ));
                .char_indices()
                .enumerate()
                .filter_map(|(i, b)| (b == b'\n').then_some(i + 1)),
                .map_or(end, |(i, _)| start + i),
                .nth(col - 1)
                // (`""` is the empty name; `\u{H}` a character that cannot stand for itself)
                _ => (Piece::StrayDot, i + 1),
                _ if after.is_empty() || after.starts_with([' ', '\n']) => {
                _ if after.starts_with("{-") => (Piece::Punctuation, i + 1),
                _ if touching && after.starts_with('"') => (Piece::Punctuation, i + 1),
                as_a_name()
                as_a_name()
                c => unreachable!("`{c}` is no punctuation"),
                comments.push(span);
                continue;
                continue;
                continue;
                i += 1;
                if let Some((k, message)) = name
                if matches!(out.last(), Some((Tok::Dot, dot)) if dot.end == start) {
                if text.starts_with(|c: char| c.is_ascii_digit())
                len if touching && len > 0 => (Piece::Projection, i + 1 + len),
                let c = text.chars().next().expect("a piece is not empty");
                let name = &text[1..text.len() - 1];
                let name = crate::names::of_pieces(name)
                let Some((Tok::Ident(x), name)) = out.pop() else {
                let Some(k) = text.parse::<u32>().ok().filter(|_| written) else {
                let unexpected = || {
                let word = text;
                let words = "a dot must be followed by white space (it ends a binder's names: `λ x. t`) or, with no white space on either side, by a field's name (a projection: `t.f`)".to_string();
                let written = !text.starts_with('0') && text.bytes().all(|b| b.is_ascii_digit());
                match keyword(word) {
                None => (Piece::Other, i + 1),
                number(&text[1..]).map_err(|message| err(start + 1, message))?;
                out.pop();
                out.push((
                return Err(err(
                return Err(err(
                return Err(err(start, forbidden(c).unwrap_or_else(unexpected)));
                return Err(err(start, words));
                Some(len) => (Piece::Literal, i + 2 + ext + len),
                Tok::Ident(name.into_owned())
                Tok::Proj(text[1..].to_string())
                {
                |text| match text.starts_with(|c: char| c.is_ascii_digit()) {
                }
                }
                }
                }
                }
                },
                };
                };
                };
            "" => "0",
            "blank character U+{code:04X}: it has no glyph of its own but is not white space; write a space, or delete it"
            "format control U+{code:04X}: it can change how the text around it is drawn, and may draw nothing itself; delete it"
            "private-use code point U+{code:04X}: what is drawn for it depends on the font; use an assigned character"
            "right-to-left character U+{code:04X}: displays lay out such characters, and the numbers and symbols next to them, from right to left, so a line can read in another order than it is written; use a left-to-right character (mathematics' ℵ ℶ ℷ ℸ are U+2135..2138)"
            "the number {word} is too large: {LIMIT}. {}",
            "U+{code:04X} is not a character in Unicode {UNICODE_VERSION}, the version antt reads text by; use one that is (for a character of a later version, see tools/invisible-characters/README.md in antt's source)"
            (b'-', b'}') => depth -= 1,
            (b'-', b'}') if depth == 1 => return Some(i + 2),
            (b'{', b'-') => depth += 1,
            ),
            ),
            );
            .map(char::len_utf8)
            .sum()
            // (a word after a dot is kept as it is written, `r.in`. A word of digits alone is held to the one spelling that a number has)
            // (docs/listing.md, "What a name means in core text"). Everywhere else `@` is the
            // a hole, optionally numbered as the printer writes metas: ?, ?0, ?17
            // a MARK: `@` with a name's last character (or closing quote) right before it and a digit right
            // a QUOTED name: what stands up to the next double quote spells one identifier, whatever
            // after it. `x@k` is one token, the name `x` past `k` nearer bindings of its spelling
            // delimiters or keyword it would otherwise be ([`crate::names`]: how a surface module's
            // extension application's.
            // format). Touching a preceding dot it is a projection, `x."f"`.
            // qualified and operator names — `"Core.Path.refl"`, `"◌×'◌"` — travel through this
            _ => {
            as_a_name()
            definition: None,
            Err(_) => format!(
            Err(i) => i,
            format!("control character U+{code:04X}: it is not drawn; delete it")
            format!("invisible character U+{code:04X}: displays draw nothing for it; delete it")
            format!("whitespace character U+{code:04X}: only space and newline are allowed")
            kind: FrontErrorKind::Parse,
            let after = &rest[1..];
            let ext = run(&rest[1..], is_ident_char);
            let len = text.and_then(
            let text = rest[1 + ext..].strip_prefix(' ').filter(|_| ext > 0);
            let touching = (src[..i].chars().next_back()).is_some_and(|p| !p.is_whitespace());
            limit: None,
            match len {
            match run(after, is_ident_char) {
            message: forbidden(c).expect("it is forbidden"),
            None => (Piece::UnclosedComment, src.len()),
            None => (Piece::UnclosedQuote, src.len()),
            None => self.src.len(),
            off -= 1;
            Ok(_) => format!(
            Ok(i) => i + 1,
            piece,
            Piece::Comment => {
            Piece::Hole => Tok::Hole,
            Piece::Literal => Tok::Lit(text[1..].into()),
            Piece::Other => {
            Piece::Projection => {
            Piece::Punctuation => match text.chars().next().expect("a piece is not empty") {
            Piece::Quoted => {
            Piece::Space => continue,
            Piece::Space | Piece::Comment | Piece::UnclosedComment
            Piece::StrayDot => {
            Piece::UnclosedComment => {
            Piece::UnclosedQuote => {
            Piece::Word
            Piece::Word => {
            pos: Some(line_col(src, at)),
            rest => rest,
            return None;
            self.src[start..end]
            Some(end) => (Piece::Comment, end),
            Some(len) => (Piece::UnclosedQuote, i + 1 + len),
            Some(len) if rest.as_bytes()[1 + len] == b'"' => (Piece::Quoted, i + 2 + len),
            Some(next) => next - 1, // the line's own '\n'
            span: Some((at, at + c.len_utf8())),
            src.bytes()
            starts.push(i);
            Tok::And => "`∧`".into(),
            Tok::Arrow => "`→`".into(),
            Tok::At => "`@`".into(),
            Tok::Bar => "`|`".into(),
            Tok::Bot => "`⊥`".into(),
            Tok::Colon => "`:`".into(),
            Tok::Comma => "`,`".into(),
            Tok::Dot => "`.`".into(),
            Tok::Eq => "`=`".into(),
            Tok::Hole => "`?`".into(),
            Tok::Ident(x) => format!("identifier `{x}`"),
            Tok::KwAxiom => "`axiom`".into(),
            Tok::KwBox => "`box`".into(),
            Tok::KwCap => "`cap`".into(),
            Tok::KwCoe => "`coe`".into(),
            Tok::KwCof => "`𝔽`".into(),
            Tok::KwExt => "`Ext`".into(),
            Tok::KwFCoe => "`fcoe`".into(),
            Tok::KwHCom => "`hcom`".into(),
            Tok::KwI => "`𝕀`".into(),
            Tok::KwIn => "`in`".into(),
            Tok::KwInS => "`in_s`".into(),
            Tok::KwLet => "`let`".into(),
            Tok::KwOutS => "`out_s`".into(),
            Tok::KwPath => "`Path`".into(),
            Tok::KwPathP => "`PathP`".into(),
            Tok::KwRecord => "`record`".into(),
            Tok::KwSealed => "`sealed`".into(),
            Tok::KwSub => "`Sub`".into(),
            Tok::KwSym => "`Υ`".into(),
            Tok::KwSymbol => "`symbol`".into(),
            Tok::KwTCoe => "`tcoe`".into(),
            Tok::KwThe => "`the`".into(),
            Tok::KwType => "`Type`".into(),
            Tok::KwV => "`V`".into(),
            Tok::KwVIn => "`vin`".into(),
            Tok::KwVProj => "`vproj`".into(),
            Tok::Lambda => "`λ`".into(),
            Tok::LAngle => "`⟨`".into(),
            Tok::LBrace => "`{`".into(),
            Tok::LBrack => "`[`".into(),
            Tok::Lit(_) => "native literal (as an argument it stands in parentheses)".into(),
            Tok::LParen => "`(`".into(),
            Tok::MapsTo => "`↦`".into(),
            Tok::Marked(x, k) => format!("marked name `{x}@{k}`"),
            Tok::Max => "`⊔`".into(),
            Tok::Num(n) => format!("number {n}"),
            Tok::Or => "`∨`".into(),
            Tok::Plus => "`+`".into(),
            Tok::Proj(f) => format!("projection `.{f}`"),
            Tok::RAngle => "`⟩`".into(),
            Tok::RBrace => "`}`".into(),
            Tok::RBrack => "`]`".into(),
            Tok::Reserved(w) => format!("`{w}` (a word reserved for a later stage)"),
            Tok::RParen => "`)`".into(),
            Tok::Semi => "`;`".into(),
            Tok::Star => "`*`".into(),
            Tok::Times => "`×`".into(),
            Tok::Top => "`⊤`".into(),
            {
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            },
        "*" => Tok::Star,
        "+" => Tok::Plus,
        "asked where a block comment ends from a place where none opens"
        "axiom" => Tok::KwAxiom,
        "box" => Tok::KwBox,
        "cap" => Tok::KwCap,
        "coe" => Tok::KwCoe,
        "data" | "where" | "elim" | "com" => Tok::Reserved(word.to_string()),
        "Ext" => Tok::KwExt,
        "fcoe" => Tok::KwFCoe,
        "hcom" => Tok::KwHCom,
        "in" => Tok::KwIn,
        "in_s" => Tok::KwInS,
        "let" => Tok::KwLet,
        "out_s" => Tok::KwOutS,
        "Path" => Tok::KwPath,
        "PathP" => Tok::KwPathP,
        "record" => Tok::KwRecord,
        "sealed" => Tok::KwSealed,
        "Sub" => Tok::KwSub,
        "symbol" => Tok::KwSymbol,
        "tcoe" => Tok::KwTCoe,
        "the" => Tok::KwThe,
        "Type" => Tok::KwType,
        "V" => Tok::KwV,
        "vin" => Tok::KwVIn,
        "vproj" => Tok::KwVProj,
        "Υ" => Tok::KwSym,
        "𝔽" => Tok::KwCof,
        "𝕀" => Tok::KwI,
        ' ' | '\n' => (Piece::Space, i + 1),
        '"' => match rest[1..].find(['"', '\n']) {
        '.' => {
        '?' => (Piece::Hole, i + 1 + run(&rest[1..], |c| c.is_ascii_digit())),
        '\\' => {
        ('\r', _) => "carriage return (U+000D): use LF line endings".into(),
        ('\t', _) => "tab character (U+0009): write spaces".into(),
        ('\u{FEFF}', _) => "byte-order mark (U+FEFF): save the file as UTF-8 without a BOM, or delete it if it is not the file's first character".into(),
        (_, None) => {
        (_, None) if c.is_control() => {
        (_, Some(Invisible::Blank)) => format!(
        (_, Some(Invisible::Format)) => format!(
        (_, Some(Invisible::Ignorable)) => {
        (_, Some(Invisible::PrivateUse)) => format!(
        (_, Some(Invisible::RightToLeft)) => format!(
        (_, Some(Invisible::Unassigned)) => format!(
        (from.chars().take_while(|&c| keep(c)))
        (line, col)
        )
        )),
        ),
        ),
        ),
        ),
        ),
        );
        );
        // (no number is proposed that is itself too large)
        // (one scan, which stops at the closing quote: a printed body is one long line of quoted
        // (the previous CHARACTER, not byte: a name's last UTF-8 byte can be 0x85, which read as
        // `+` is an identifier character (Agda's `+_comm`); alone it is the level operator
        // `t.f`: the dot touches what stands before it and an identifier follows immediately (a
        // a char of its own is a Unicode space)
        // A dot that ends a binder's names has white space after it: a space, the line's or the
        // names, and looking for the line's end at each of them would be quadratic in it)
        // quoted one is a piece of its own, which the lexer joins to the dot).
        // reserved words: no text may use them as names
        // text's end, a block comment. A dot that is neither is stray.
        // the cubical forms
        // the universe
        _ => (Piece::Other, i + c.len_utf8()),
        _ => None,
        _ => return None,
        _ if is_ident_char(c) => (Piece::Word, i + run(rest, is_ident_char)),
        _ if PUNCTUATION.contains(c) => (Piece::Punctuation, i + c.len_utf8()),
        _ if rest.starts_with("--") => (Piece::Comment, i + line()),
        _ if rest.starts_with("{-") => match block_comment_end(src, i) {
        comments,
        definition: None,
        Err(_) => Err(format!(
        false => c.is_control() || c.is_whitespace() || invisible(c).is_some(),
        i += 2;
        i = end;
        i = end;
        if !trivia && (i == 0 || src.as_bytes()[i - 1] == b'\n') {
        if line == 0 || col == 0 || line > self.starts.len() {
        kind: FrontErrorKind::Parse,
        let (piece, end) = piece(src, i);
        let (piece, end) = piece(src, i);
        let (start, text) = (i, &src[i..end]);
        let col = self.src[self.starts[line - 1]..off].chars().count() + 1;
        let e = starts.get(k + 1).copied().unwrap_or(src.len());
        let end = match self.starts.get(line) {
        let line = self.line(off);
        let mut off = off.min(self.src.len());
        let mut starts = vec![0];
        let off = off.min(self.src.len());
        let plain = match word.trim_start_matches('0') {
        let span = Span { start, end };
        let start = self.starts[line - 1];
        let tok = match piece {
        let trivia = matches!(
        limit: None,
        LineMap { src, starts }
        match (bytes[i], bytes[i + 1]) {
        match self {
        match self.starts.binary_search(&off) {
        message: msg,
        None => Ok(()),
        Ok(n) => Ok(Some(n)),
        out.push((s, &src[s..e]));
        out.push((tok, span));
        pos: Some(line_col(full, at)),
        return Err(match plain.parse::<u32>() {
        return None;
        return None;
        return Ok(None);
        Some(
        Some(&(first, _, class)) if first <= c => Some(class),
        Some((at, c)) => Err(FrontError {
        span: Some((at, at + full[at..].chars().next().map_or(1, char::len_utf8))),
        src[open..].starts_with("{-"),
        starts.extend(
        tokens: out,
        true => c != '\n' && c.is_ascii_control(),
        while !self.src.is_char_boundary(off) {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }),
        });
        },
        },
        };
        };
        };
    );
    // (by bytes: all three characters are ASCII, and no byte of a longer character is)
    // ---- the cubical forms ----
    /// 1-based line and column (in characters) of a byte offset. Never panics: an offset past
    /// 1-based line of a byte offset (an offset past the end is clamped to it).
    /// `"…"`, closed on the line it starts on
    /// `-- …` to the end of its line, or `{- … -}`
    /// `.f` written immediately after the preceding token.
    /// `.f`, the dot touching what stands before it
    /// `?`, `?0`
    /// `\nat 5`, `\string "…"`: a backslash, a word, one space, and a word that begins with a digit or a quoted text with its escapes
    /// `\nat 5`, without the backslash: a native extension's name, a space, and a literal as that extension writes it.
    /// `x@k`, written with no white space: the name `x` past `k` nearer bindings of its spelling.
    /// `×` — the positional record type former (the surface language's Σ notation).
    /// `Υ`, before the name of a definition: its proposition symbol.
    /// a `"` with no second one on its line: it runs to the end of the line
    /// a `{-` that nothing closes: it runs to the end of the text
    /// a dot that neither ends a binder's names nor begins a projection
    /// a run of identifier characters: a name, a keyword or a number
    /// A word reserved for a later stage's syntax.
    /// Byte offset of the first character of each line; line 1 starts at 0.
    /// byte. (The text is sliced here, and the offset may not belong to this text: its file can
    /// have changed on disk since the span was taken, or the span can come from a cache file
    /// line past the last is `None`.
    /// name among them
    /// one character that can start nothing
    /// one of the reserved punctuation marks, a binder's dot and the dot before a quoted field's
    /// one space or newline
    /// someone rewrote.)
    /// The byte offset of 1-based (line, column); a column past the line's end is its end, a
    /// the end counts as the end, and one inside a multi-byte character as that character's first
    And,
    Arrow,
    assert!(
    At,
    Bar,
    Bot,
    c != ' ' && c != '\n' && c != '\\' && !is_forbidden(c) && !PUNCTUATION.contains(c)
    Colon,
    Comma,
    Comment,
    const LIMIT: &str = "a number is less than 4294967296";
    Dot,
    Eq,
    for (k, &s) in starts.iter().enumerate() {
    Hole,
    Hole,
    Ident(String),
    if !is_forbidden(c) {
    if c.is_ascii() {
    if word.is_empty() || !word.bytes().all(|b| b.is_ascii_digit()) {
    if word.len() > 1 && word.starts_with('0') {
    KwAxiom,
    KwBox,
    KwCap,
    KwCoe,
    KwCof,
    KwExt,
    KwFCoe,
    KwHCom,
    KwI,
    KwIn,
    KwInS,
    KwLet,
    KwOutS,
    KwPath,
    KwPathP,
    KwRecord,
    KwSealed,
    KwSub,
    KwSym,
    KwSymbol,
    KwTCoe,
    KwThe,
    KwType,
    KwV,
    KwVIn,
    KwVProj,
    Lambda,
    LAngle,
    LBrace,
    LBrack,
    let (mut depth, mut i) = (0usize, open);
    let as_a_name = || format!("For a name with these digits, write `\"{word}\"`");
    let at = INVISIBLE.partition_point(|&(_, last, _)| last < c);
    let bytes = src.as_bytes();
    let c = rest.chars().next().expect("a piece starts inside the text");
    let c = u32::from(c);
    let clause = message.split([':', ';']).next().unwrap_or(&message);
    let code = u32::from(c);
    let err = |at: usize, msg: String| FrontError {
    let line = || rest.find('\n').unwrap_or(rest.len());
    let message = forbidden(c)?;
    let mut comments: Vec<Span> = Vec::new();
    let mut i = 0;
    let mut i = base;
    let mut out = Vec::with_capacity(starts.len());
    let mut out: Vec<(Tok, Span)> = Vec::new();
    let mut starts = Vec::new();
    let rest = &src[i..];
    let run = |from: &str, keep: fn(char) -> bool| -> usize {
    let src = &full[..end];
    lex_with_comments(full, base, end).map(|l| l.tokens)
    LineMap::new(src).line_col(off)
    LineMap::new(src).offset_of(line, col)
    Lit(String),
    Literal,
    LParen,
    MapsTo,
    Marked(String, u32),
    match c {
    match c.is_ascii() {
    match INVISIBLE.get(at) {
    match src.char_indices().find(|&(_, c)| is_forbidden(c)) {
    match word.parse::<u32>() {
    Max,
    None
    Num(u32),
    Ok(Lexed {
    Or,
    Other,
    out
    Plus,
    Proj(String),
    Projection,
    pub comments: Vec<Span>,
    pub fn describe(&self) -> String {
    pub fn line(&self, off: usize) -> usize {
    pub fn line_col(&self, off: usize) -> (usize, usize) {
    pub fn new(src: &'a str) -> LineMap<'a> {
    pub fn offset_of(&self, line: usize, col: usize) -> Option<usize> {
    pub tokens: Vec<(Tok, Span)>,
    Punctuation,
    Quoted,
    RAngle,
    RBrace,
    RBrack,
    Reserved(String),
    RParen,
    Semi,
    Some(clause.to_string())
    Some(match (c, invisible(c)) {
    Some(match word {
    Space,
    src: &'a str,
    Star,
    starts: Vec<usize>,
    StrayDot,
    Times,
    Top,
    UnclosedComment,
    UnclosedQuote,
    while i + 1 < bytes.len() {
    while i < src.len() {
    while i < src.len() {
    Word,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    })
    })
    })
    };
    };
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `t.f` has no white space around the dot and a binder's dot has some after it, and a
//! declaration starts at a line that begins in column 0 (handled by [`blocks`]).
//! Tokens. The lexer also knows the two whitespace-sensitive rules of the format: a projection
///
/// 1-based line and column (in characters) of a byte offset, as [`LineMap::line_col`]; for a
/// [`lex`], also returning the spans of the comments it skipped (for the editor: comments are
/// [`offset_of`] below build a map per call, which is right for the one-off position of an
/// `base` is 0 or the start of a line outside any comment, as a block's start is.
/// antt text by eye, so a text holds only what a reader sees: the space, the newline, and
/// but a block comment runs over a line's end.
/// characters that are neither control characters, nor other white space, nor [`invisible`].
/// constructors at line starts, token by token); the free functions [`line_col`] and
/// each query is then a binary search plus a scan of the one line it lands on. Anything that
/// error and quadratic in a loop.
/// generated table (`invisible_table.rs`, which says what each class is).
/// Identifier characters: any character a text may hold that is not white space, one of the
/// it, or `None` if `src` ends first. `src[open..]` starts with `{-`. Block comments nest, as in the
/// it, so they cannot disagree on whether a `--` or a `{-` opens a comment: it does where a piece
/// Lex the block `full[base..end]` of the file `full` (spans are absolute offsets into `full`).
/// not white space or a comment, and runs until the next such piece. The pieces are the lexer's
/// of a file into declarations ([`blocks`]) and the editor's scan for comments all walk a text by
/// of an opener are used up by it, so `{-}` opens a comment and does not close it.
/// of the text, of a line outside any comment, or the end of the piece before.
/// one-off query such as an error's position — in a loop, build one [`LineMap`].
/// own ([`piece`]). Returns `(byte offset, text)` pairs.
/// pairs — columns counted in characters — and back. Building it is one pass over the text;
/// per text it loads and every clause's parser shares it (the parser splits a `data` block's
/// positions many offsets in the same text builds one map and queries it — a session builds one
/// quote or comment, a stray dot and a character that can start nothing are the lexer's errors.
/// Refuses `src` at the first character of it that [`is_forbidden`]. The whole text is read, which
/// reserved punctuation marks or the backslash. So `ℕ`, `is-equiv`, `x'`, `α₁` are all identifiers.
/// Split a file into declaration blocks: a block starts at each piece that begins a line and is
/// starts, and not inside a word (`a--b`), a quoted name (`"{-"`) or a projection (`x.--`). No piece
/// surface language: a `{-` inside one opens another, which needs its own `-}`. The two characters
/// The byte offset of 1-based (line, column), as [`LineMap::offset_of`]; for a one-off query.
/// The error message for `c`, if it [`is_forbidden`]: which character, why it is refused, and what
/// the lexer does not do: it passes over what a comment holds.
/// The line starts of one source text, for converting byte offsets to 1-based (line, column)
/// The number that `word` is, if it is made of ASCII digits alone; `None` if it is not. A number has one spelling, wherever it stands: `0`, or digits that do not begin
/// The piece of `src` that starts at `i`, and where it ends. `i` is where a piece starts: the start
/// The reserved punctuation marks: each ends a word. What each begins, [`piece`] says.
/// The token of a word that is no name and no number.
/// This is the ONE place that says where a token or a comment starts and ends. The lexer, the cut
/// to do.
/// Tokens with their spans, and the spans of the comments between them.
/// tokens; a dot and the quoted name that touches it are two pieces and one token, and an unclosed
/// trivia to the parser but tokens to a highlighter).
/// True if `c` may not appear anywhere in antt text, core or surface, code or comment. People review
/// What one piece of a core text is. Most are a token, or the white space or a comment between
/// Where the block comment that opens at `open` ends: the offset just past the `-}` that closes
/// Which character `c` is, if it [`is_forbidden`]: the first clause of [`forbidden`]'s message,
/// Why a reader cannot count on seeing `c` where it stands, if they cannot: its class in the
/// with `0`, and it fits 32 bits (docs/listing.md, "A number has one spelling too"). `Err`: the words of the lexical error for any other such word.
/// without the advice, which is about text (for a caller that meets `c` elsewhere: in a file's name).
fn number(word: &str) -> Result<Option<u32>, String> {
impl Tok {
impl<'a> LineMap<'a> {
pub const PUNCTUATION: &str = "(){}:;,.=→λ×⊔?|[]@↦∧∨⊤⊥⟨⟩\"";
pub enum Tok {
pub fn blocks(src: &str) -> Vec<(usize, &str)> {
pub fn check_characters(src: &str) -> Result<(), FrontError> {
pub fn forbidden(c: char) -> Option<String> {
pub fn forbidden_what(c: char) -> Option<String> {
pub fn invisible(c: char) -> Option<Invisible> {
pub fn is_forbidden(c: char) -> bool {
pub fn lex(full: &str, base: usize, end: usize) -> Result<Vec<(Tok, Span)>, FrontError> {
pub fn lex_with_comments(full: &str, base: usize, end: usize) -> Result<Lexed, FrontError> {
pub fn line_col(src: &str, off: usize) -> (usize, usize) {
pub fn offset_of(src: &str, line: usize, col: usize) -> Option<usize> {
pub struct Lexed {
pub struct LineMap<'a> {
pub use crate::invisible_table::Invisible;
pub(crate) enum Piece {
pub(crate) fn block_comment_end(src: &str, open: usize) -> Option<usize> {
pub(crate) fn is_ident_char(c: char) -> bool {
pub(crate) fn keyword(word: &str) -> Option<Tok> {
pub(crate) fn piece(src: &str, i: usize) -> (Piece, usize) {
use crate::ast::Span;
use crate::invisible_table::{INVISIBLE, UNICODE_VERSION};
use crate::{FrontError, FrontErrorKind};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
