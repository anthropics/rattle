






















                s -= 1;
            .expect("every kind is in ALL") as u32
            .iter()
            .position(|k| *k == self)
            e += 1;
            e = s + 1;
            end: s.end,
            end: u32::try_from(end).expect("file under 4 GiB"),
            instantiated.map(|text| marked(text, self.instantiated_cut)),
            kind,
            marked(&self.declared, self.declared_cut),
            name,
            None => text.to_owned(),
            s = content - 1;
            sites,
            Some(_) => format!("{text}{CUT_MARKER}"),
            start: s.start,
            start: u32::try_from(start).expect("file under 4 GiB"),
            unfoldable: false,
            while !text.is_char_boundary(s) {
            }
        (
        )
        // at or past the last non-blank character (an error "at end of file", typically on the
        // final line break): show it on that character rather than on whitespace
        /// another module has no place there, nor has one whose file has come or gone).
        /// cannot tell (it could read the file neither then nor now).
        /// The project file now, or else the one that the analysis read. `None`: the front end
        /// What a message calls it: the module's name.
        /// Where the analyzed text imports it, if it does so itself (a module reached only through
        Brought {
        false
        if s >= content && content > 0 {
        import: Option<Span>,
        let content = text.trim_end().len();
        let instantiated = self.instantiated.as_deref();
        let marked = |text: &str, cut: Option<Cut>| match cut {
        let mut e = e.max(s + 1).min(text.len());
        let mut e = end;
        let mut s = start.min(text.len());
        module: String,
        name: &'static str,
        name: Option<String>,
        name: String,
        None
        None
        None
        None
        None
        Ok(None)
        path: Option<String>,
        path: String,
        self.analyze(path, text)
        self.end - self.start
        self.end <= self.start
        self.start <= offset && offset < self.end
        Span {
        Span {
        span: Span,
        Span::new(s, e.max(s))
        text: &'static str,
        TokenKind::ALL
        TokenKind::Binder,
        TokenKind::Cofibration,
        TokenKind::Comment,
        TokenKind::Constructor,
        TokenKind::DataType,
        TokenKind::Definition,
        TokenKind::Dimension,
        TokenKind::Field,
        TokenKind::Hole,
        TokenKind::Keyword,
        TokenKind::Level,
        TokenKind::Module,
        TokenKind::Number,
        TokenKind::OperatorPart,
        TokenKind::Projection,
        TokenKind::Record,
        TokenKind::Ruleset,
        TokenKind::String,
        TokenKind::Variable,
        true
        Vec::new()
        Vec::new()
        Vec::new()
        while e < text.len() && !text.is_char_boundary(e) {
        }
        }
        }
        }
        }
        };
    /// ([`DefSite::OtherFile`]): a binding site, a module that a `mod` line declares, what a glob brings or joins, or what a declaration was made from. Empty for a front end whose
    /// (`Prim.Native.Nat`); the text; and the place in it.
    /// (several lines while an overloaded name is not disambiguated) or a binder's annotation.
    /// [`Brought::unfoldable`] is the glob's part alone: the entry may have the right by the other line. In the form and the order of [`Analysis::brings`], and
    /// [`Self::analyze`], but hovers and definitions may be missing away from byte `at` ([`Analysis::answers_at`]). With `asked`, they are all there at `at`.
    /// `declared` and `instantiated` for a person to read: a text that is cut ends in [`CUT_MARKER`].
    /// `lib.M.List.[]`, since two data types of a module may share one. `None`: the module as a whole. (The surface front end's print of
    /// `name` is its file name (`Prim.antt`), or a native extension's module, whose `name` is the module's
    /// `None` where that is. One that wraps another's analysis passes it on.
    /// A binding occurrence of a local: a λ/Π/let/pattern name. (A declared name at its
    /// a bound on one text that whoever asked for the analysis set
    /// A bound variable's use.
    /// A cofibration variable or connective.
    /// A hole `?` / `?n`.
    /// A module's name: on a `use` line, on the `mod` line that declares the module, or as the qualifier of `M.f`.
    /// A name with which no right to unfold is passed on. A call of this still compiles when the type gains a field, and a literal does not.
    /// A projection `.f` / `.0`.
    /// A record field at its declaration or in a record literal.
    /// A short name for logs (`"core"`, `"surface"`).
    /// A universe-level parameter or expression head.
    /// An interval variable or endpoint.
    /// analysis is then out of date. Empty for a front end whose files rest on no other file.
    /// analysis passes it on.
    /// Analyze `text` (the editor's current contents of `path`, saved or not).
    /// analyzed text, and when another file is now the project file, or none is.
    /// and says in words where it is cut.
    /// arguments, parameters and implicits — when the front end has it.
    /// at hand at every call site should a front end ever need it. The binary asks its front ends
    /// before elaboration picks one).
    /// character wide, ends on character boundaries — and when `start` is in the trailing
    /// declaration is colored by what it declares.)
    /// elaborated the file, the signature as written of the declaration(s) the name resolves to
    /// entry, the item's first. Empty for a glob that brings nothing. `None` for any other position, for a glob that was refused or
    /// Every kind, in a fixed order: the server's token legend is built from this list, so a
    /// every token of the stretch lies in it (so white space and parentheses around a term may be chosen with it), or else the smallest node
    /// expected, pretty-printed, or the goal for a hole — or, from a front end that has not
    /// files name no other file.
    /// fills it for a type that it printed, and leaves it empty for a signature or an annotation as written and
    /// for a goal. The core front end leaves it empty.
    /// for the most part. A test that analyzes texts can fail on it if it is not empty. Empty for a front end that catches none.
    /// from a cache.
    /// If `declared` is only the beginning of its text: the bound at which the front end stopped printing. The text
    /// import, and what else a check of it goes by. It has changed when it says other things of the
    /// In a module that a host handed to the front end as data and not as a file, where the host names no place for the site in a file
    /// In a text compiled into the front end, not a file on disk: the surface language's prelude or `Prim.Axiom`, whose
    /// in a word of the front end's, which of its runs of that declaration stopped
    /// In another file (imports; the surface language).
    /// in order and takes the first that says yes.
    /// In source order, non-overlapping.
    /// In the analyzed file.
    /// instead of a range the editor could not show. For diagnostics, whose spans may be empty or
    /// Its binding site, as [`Analysis::definition`] gives one for a name in the file.
    /// Its binding sites, as [`Analysis::definition`] gives them for a name in the file.
    /// its bound on all such texts of one analysis together
    /// Its type under the current substitution — instantiated at this use site's level
    /// itself does not say so ([`Hover::shown`]). It does not speak of a hole's goal, which is a text for a display
    /// keeps no nodes. One that wraps another's analysis passes it on.
    /// kind's position here is its wire index.
    /// library) or could not go on (a limit of the session met outside any declaration): the message
    /// line of the file writes the name for the very same thing. The two lines make one entry in what the file passes on, with the marks of both.
    /// of its own: the module's name, and the item's whole name, `lib.M.x`. A constructor's stands behind its data type's,
    /// of the one diagnostic it then holds. `None` for an analysis that ran to its end, whatever it found.
    /// One piece of a mixfix name (`[[` or `]]` of `[[ t ]]`); it resolves like the whole name.
    /// One that wraps another's analysis passes it on. It tells of what this analysis worked out itself: nothing of what it took
    /// Other places in the same file that the message speaks of, each with a few words saying
    /// other position, and everywhere for a front end whose texts are all written by their authors. One that wraps another's
    /// parse, which a diagnostic says. `Err`: why a text that parses is not formatted.
    /// place in what the host's author wrote. It is no binding site, so it is not among [`Analysis::definition`]'s. `None` for any
    /// sit on a virtual token.
    /// such a module says where it declares each whole name.)
    /// surface language, `.core.antt` for the core text format (kernel fixtures included); `text` is
    /// tell: a marked line passes the right on only for a name that comes to it with the right.
    /// that holds the stretch. [`Hover::span`] says which node the answer is about. `None` where there is no such node, and from a front end that
    /// The binding site(s) of the identifier (or operator part) containing `offset`: none when
    /// The bytes of that text at which the name is written.
    /// The canonically formatted text. `None`: this front end has no formatter, or `text` does not
    /// The checks of its own that failed while the front end made this analysis, after which it went on: panics that it caught,
    /// the declaration that was being worked on, as a text writes its name
    /// The files this analysis read from disk, besides the text it was given, that no longer hold
    /// The files, other than the analyzed one, in which a place that this analysis gives may stand
    /// The front end's or the kernel's error kind, as fixtures write it (`TypeMismatch`, `Parse`, …).
    /// the front end's own bound on one text that is given to a program
    /// The kind that a token has where a text writes the name.
    /// The local context, one binding per line, when worth showing (holes).
    /// the module in which it happened: the analyzed file's, or one that it imports
    /// The name of a set of lemmas (`ruleset S = (a, b)`), or of definitions to unfold (`unfolding K = (f, g)`).
    /// The name, as a text writes it.
    /// The node the answer is about (the editor highlights it).
    /// the panic's words
    /// The project file: it says which files are modules, which of them the analyzed text may
    /// The range `start..end` of `text` made visible: clamped into the text, at least one
    /// The same for `instantiated`.
    /// The same for `instantiated`.
    /// The smallest node containing `offset` that has a type to show. `None` in a comment, whatever stands around it.
    /// The source of an imported module, a place where a module's file has come or gone, or an interface file, which is called by its path.
    /// The type of the term in a chosen stretch of the text, for whoever selects a term and asks. The term is the node that the stretch holds whole, if
    /// those names: an entry for each name, in the order of the names' bytes. Where an item and a module share a name, each has an
    /// unknown, several when the name is not yet disambiguated (an overloaded constructor
    /// was never read, and everywhere for a front end whose language has no glob. One that wraps another's analysis passes it on.
    /// what a display shows of one text
    /// What is known statically about the node, one item per line: its type as declared or
    /// what it is (LSP's `relatedInformation`); empty for most diagnostics.
    /// what it read (changed, unreadable or gone), the modules whose file has come or gone, and the project file if that has changed: the
    /// What the declaration whose name contains `offset` was made from, in a text that a host made from something of its own: a
    /// What the glob whose token contains `offset` brings into the file (the surface language's `use a.b.*`), which writes none of
    /// What the glob whose token contains `offset` joins: the names that it does not bring, so that they are not among [`Analysis::brings`]'s, because another
    /// Where `declared` names something that has a binding site, in the text's order. The surface front end
    /// Whether each further analysis would have to repeat long work, so that one whole analysis is better than several near ones. `asked`: as for [`FrontEnd::analyze_near`].
    /// Whether hovers and definitions at `offset` are all there ([`FrontEnd::analyze_near`]).
    /// Whether this front end reads this file. The convention is by path alone: `.antt` for the
    /// Whether this line passes on, with the name, the right to unfold what it means (the surface language's `unfoldable use`). The line's own mark does not
    /// whitespace at the end of the text (an error "at end of file"), the last non-blank character
    /// Why the front end could not begin (its session could not be opened; the file is no module of a
    ];
    Answer,
    Binder,
    Built {
    BuiltIn {
    Caller,
    Cofibration,
    Comment,
    Constructor,
    DataType,
    Definition,
    Dimension,
    Display,
    Error,
    Field,
    fn analyze(&self, path: &str, text: &str) -> Box<dyn Analysis>;
    fn analyze_near(&self, path: &str, text: &str, _at: u32, _asked: bool) -> Box<dyn Analysis> {
    fn answers_at(&self, _offset: u32) -> bool {
    fn brings(&self, _offset: u32) -> Option<Vec<Brought>> {
    fn caught(&self) -> Vec<Caught> {
    fn changed_files(&mut self) -> Vec<ReadFile> {
    fn definition(&self, offset: u32) -> Vec<DefSite>;
    fn diagnostics(&self) -> Vec<Diagnostic>;
    fn format(&self, _path: &str, _text: &str) -> Result<Option<String>, String> {
    fn from(s: antt_bytes::span::Span) -> Span {
    fn handles(&self, path: &str, text: &str) -> bool;
    fn hover(&self, offset: u32) -> Option<Hover>;
    fn is_long_again(&self, _asked: bool) -> bool {
    fn joins(&self, _offset: u32) -> Option<Vec<Brought>> {
    fn made_from(&self, _offset: u32) -> Option<DefSite> {
    fn name(&self) -> &str;
    fn other_files(&self) -> Vec<String> {
    fn refused(&self) -> Option<String> {
    fn tokens(&self) -> Vec<Token>;
    fn type_of(&self, _chosen: Span) -> Option<Hover> {
    Hole,
    Information,
    Keyword,
    Level,
    Module {
    Module,
    Number,
    OperatorPart,
    OtherFile { path: String, span: Span },
    Project {
    Projection,
    pub const ALL: [TokenKind; 19] = [
    pub context: Option<String>,
    pub declaration: String,
    pub declared: String,
    pub declared_cut: Option<Cut>,
    pub declared_names: Vec<NameInText>,
    pub doc: Option<String>,
    pub during: String,
    pub end: u32,
    pub fn contains(self, offset: u32) -> bool {
    pub fn index(self) -> u32 {
    pub fn is_empty(self) -> bool {
    pub fn len(self) -> u32 {
    pub fn new(name: String, kind: TokenKind, sites: Vec<DefSite>) -> Brought {
    pub fn new(start: usize, end: usize) -> Span {
    pub fn shown(&self) -> (String, Option<String>) {
    pub fn visible(text: &str, start: usize, end: usize) -> Span {
    pub instantiated: Option<String>,
    pub instantiated_cut: Option<Cut>,
    pub instantiated_names: Vec<NameInText>,
    pub kind: String,
    pub kind: TokenKind,
    pub kind: TokenKind,
    pub message: String,
    pub message: String,
    pub module: String,
    pub name: String,
    pub related: Vec<RelatedPlace>,
    pub severity: Severity,
    pub site: DefSite,
    pub sites: Vec<DefSite>,
    pub span: Span,
    pub span: Span,
    pub span: Span,
    pub span: Span,
    pub span: Span,
    pub start: u32,
    pub unfoldable: bool,
    pub what: String,
    Record,
    Ruleset,
    String,
    ThisFile(Span),
    Type,
    Variable,
    Warning,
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
    },
    },
    },
    },
#![forbid(unsafe_code)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Clone, PartialEq, Eq, Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! analyzed again (an edit, or a save that reloads it).
//! and the server renders [`Analysis`] without knowing which language it is showing.
//! editor's line/UTF-16 positions. Everything a method returns is owned and immutable: the
//! file. This crate is the seam between them: plain data, byte offsets and no protocol
//! for the core format today, the elaborator's `antt-elab` for the surface language) know the
//! Positions are byte offsets into the file's UTF-8 text, half-open; the server converts to the
//! server keeps the latest analysis per open document and queries it until the document is
//! server, two front doors". The server (`antt-lsp`) speaks LSP; the front ends (`antt-text`
//! types, so that a front end implements [`FrontEnd`] without knowing about JSON-RPC
//! What a front end tells the language server about one analyzed file — `docs/tooling.md`, "One
/// [`Analysis::changed_files`] names when the analysis would no longer find what it found there.
/// [`Analysis::changed_files`], which looks at the disk. Offsets are byte offsets into the text it
/// A bound at which a front end stops printing a text.
/// A byte range `start..end` in the analyzed text.
/// A check of the front end's own failed while it analyzed a file: a panic, which it caught, and went on ([`Analysis::caught`]).
/// A file that an analysis rests on besides the text it was given: what
/// A language front end, as the server sees it.
/// A name inside a text that a hover shows.
/// A name that a line of the file does not write, and either brings in ([`Analysis::brings`]) or shares with a line that does write it ([`Analysis::joins`]).
/// A place a diagnostic's message speaks of ([`Diagnostic::related`]): `message` is a few words
/// How a token should be colored: the resolution table's `kind` column plus what only the
/// lexer knows (`docs/elaborator` §3.3; `docs/tooling.md`, "Highlighting"). The server maps each
/// One analyzed file. Every method returns the same answer each time, except
/// that make sense read alone, since an editor lists each place on its own line.
/// to an LSP semantic-token type; the mapping, not this enum, is where editor vocabulary lives.
/// was built from.
/// What a display puts after a text that is cut.
/// What hovering a position shows (`docs/tooling.md`, "Type of any term"; `docs/elaborator` §7.3).
/// Where a name is bound.
impl Brought {
impl From<antt_bytes::span::Span> for Span {
impl Hover {
impl Span {
impl TokenKind {
pub const CUT_MARKER: &str = "…[cut: the text would exceed the display's cap]";
pub enum Cut {
pub enum DefSite {
pub enum ReadFile {
pub enum Severity {
pub enum TokenKind {
pub struct Brought {
pub struct Caught {
pub struct Diagnostic {
pub struct Hover {
pub struct NameInText {
pub struct RelatedPlace {
pub struct Span {
pub struct Token {
pub trait Analysis {
pub trait FrontEnd {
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
