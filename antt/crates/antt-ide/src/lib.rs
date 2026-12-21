// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a front end tells the language server about one analyzed file — `docs/tooling.md`, "One
//! server, two front doors". The server (`antt-lsp`) speaks LSP; the front ends (`antt-text`
//! for the core format today, the elaborator's `antt-elab` for the surface language) know the
//! file. This crate is the seam between them: plain data, byte offsets and no protocol
//! types, so that a front end implements [`FrontEnd`] without knowing about JSON-RPC
//! and the server renders [`Analysis`] without knowing which language it is showing.
//!
//! Positions are byte offsets into the file's UTF-8 text, half-open; the server converts to the
//! editor's line/UTF-16 positions. Everything a method returns is owned and immutable: the
//! server keeps the latest analysis per open document and queries it until the document is
//! analyzed again (an edit, or a save that reloads it).

#![forbid(unsafe_code)]

/// A byte range `start..end` in the analyzed text.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Span {
    pub start: u32,
    pub end: u32,
}

impl From<antt_bytes::span::Span> for Span {
    fn from(s: antt_bytes::span::Span) -> Span {
        Span {
            start: s.start,
            end: s.end,
        }
    }
}

impl Span {
    pub fn new(start: usize, end: usize) -> Span {
        Span {
            start: u32::try_from(start).expect("file under 4 GiB"),
            end: u32::try_from(end).expect("file under 4 GiB"),
        }
    }
    pub fn contains(self, offset: u32) -> bool {
        self.start <= offset && offset < self.end
    }
    pub fn len(self) -> u32 {
        self.end - self.start
    }
    pub fn is_empty(self) -> bool {
        self.end <= self.start
    }
    /// The range `start..end` of `text` made visible: clamped into the text, at least one
    /// character wide, ends on character boundaries — and when `start` is in the trailing
    /// whitespace at the end of the text (an error "at end of file"), the last non-blank character
    /// instead of a range the editor could not show. For diagnostics, whose spans may be empty or
    /// sit on a virtual token.
    pub fn visible(text: &str, start: usize, end: usize) -> Span {
        let mut s = start.min(text.len());
        let mut e = end;
        // at or past the last non-blank character (an error "at end of file", typically on the
        // final line break): show it on that character rather than on whitespace
        let content = text.trim_end().len();
        if s >= content && content > 0 {
            s = content - 1;
            while !text.is_char_boundary(s) {
                s -= 1;
            }
            e = s + 1;
        }
        let mut e = e.max(s + 1).min(text.len());
        while e < text.len() && !text.is_char_boundary(e) {
            e += 1;
        }
        Span::new(s, e.max(s))
    }
}

/// How a token should be colored: the resolution table's `kind` column plus what only the
/// lexer knows (`docs/elaborator` §3.3; `docs/tooling.md`, "Highlighting"). The server maps each
/// to an LSP semantic-token type; the mapping, not this enum, is where editor vocabulary lives.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum TokenKind {
    Keyword,
    Comment,
    Number,
    String,
    /// A bound variable's use.
    Variable,
    /// A binding occurrence of a local: a λ/Π/let/pattern name. (A declared name at its
    /// declaration is colored by what it declares.)
    Binder,
    Definition,
    Constructor,
    DataType,
    Record,
    /// A record field at its declaration or in a record literal.
    Field,
    /// A projection `.f` / `.0`.
    Projection,
    /// A universe-level parameter or expression head.
    Level,
    /// An interval variable or endpoint.
    Dimension,
    /// A cofibration variable or connective.
    Cofibration,
    /// A hole `?` / `?n`.
    Hole,
    /// One piece of a mixfix name (`[[` or `]]` of `[[ t ]]`); it resolves like the whole name.
    OperatorPart,
    /// A module's name: on a `use` line, on the `mod` line that declares the module, or as the qualifier of `M.f`.
    Module,
    /// The name of a set of lemmas (`ruleset S = (a, b)`), or of definitions to unfold (`unfolding K = (f, g)`).
    Ruleset,
}

impl TokenKind {
    /// Every kind, in a fixed order: the server's token legend is built from this list, so a
    /// kind's position here is its wire index.
    pub const ALL: [TokenKind; 19] = [
        TokenKind::Keyword,
        TokenKind::Comment,
        TokenKind::Number,
        TokenKind::String,
        TokenKind::Variable,
        TokenKind::Binder,
        TokenKind::Definition,
        TokenKind::Constructor,
        TokenKind::DataType,
        TokenKind::Record,
        TokenKind::Field,
        TokenKind::Projection,
        TokenKind::Level,
        TokenKind::Dimension,
        TokenKind::Cofibration,
        TokenKind::Hole,
        TokenKind::OperatorPart,
        TokenKind::Module,
        TokenKind::Ruleset,
    ];
    pub fn index(self) -> u32 {
        TokenKind::ALL
            .iter()
            .position(|k| *k == self)
            .expect("every kind is in ALL") as u32
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Token {
    pub span: Span,
    pub kind: TokenKind,
}

/// Where a name is bound.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum DefSite {
    /// In the analyzed file.
    ThisFile(Span),
    /// In another file (imports; the surface language).
    OtherFile { path: String, span: Span },
    /// In a text compiled into the front end, not a file on disk: the surface language's prelude or `Prim.Axiom`, whose
    /// `name` is its file name (`Prim.antt`), or a native extension's module, whose `name` is the module's
    /// (`Prim.Native.Nat`); the text; and the place in it.
    BuiltIn {
        name: &'static str,
        text: &'static str,
        span: Span,
    },
    /// In a module that a host handed to the front end as data and not as a file, where the host names no place for the site in a file
    /// of its own: the module's name, and the item's whole name, `lib.M.x`. A constructor's stands behind its data type's,
    /// `lib.M.List.[]`, since two data types of a module may share one. `None`: the module as a whole. (The surface front end's print of
    /// such a module says where it declares each whole name.)
    Built {
        module: String,
        name: Option<String>,
    },
}

/// What hovering a position shows (`docs/tooling.md`, "Type of any term"; `docs/elaborator` §7.3).
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Hover {
    /// The node the answer is about (the editor highlights it).
    pub span: Span,
    /// What is known statically about the node, one item per line: its type as declared or
    /// expected, pretty-printed, or the goal for a hole — or, from a front end that has not
    /// elaborated the file, the signature as written of the declaration(s) the name resolves to
    /// (several lines while an overloaded name is not disambiguated) or a binder's annotation.
    pub declared: String,
    /// Its type under the current substitution — instantiated at this use site's level
    /// arguments, parameters and implicits — when the front end has it.
    pub instantiated: Option<String>,
    /// The local context, one binding per line, when worth showing (holes).
    pub context: Option<String>,
    pub doc: Option<String>,
    /// Where `declared` names something that has a binding site, in the text's order. The surface front end
    /// fills it for a type that it printed, and leaves it empty for a signature or an annotation as written and
    /// for a goal. The core front end leaves it empty.
    pub declared_names: Vec<NameInText>,
    /// The same for `instantiated`.
    pub instantiated_names: Vec<NameInText>,
    /// If `declared` is only the beginning of its text: the bound at which the front end stopped printing. The text
    /// itself does not say so ([`Hover::shown`]). It does not speak of a hole's goal, which is a text for a display
    /// and says in words where it is cut.
    pub declared_cut: Option<Cut>,
    /// The same for `instantiated`.
    pub instantiated_cut: Option<Cut>,
}

/// A bound at which a front end stops printing a text.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Cut {
    /// what a display shows of one text
    Display,
    /// the front end's own bound on one text that is given to a program
    Type,
    /// its bound on all such texts of one analysis together
    Answer,
    /// a bound on one text that whoever asked for the analysis set
