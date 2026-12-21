// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The names another front end hands antt, with the places in that front end's own source text
//! they stand at.
//!
//! In the scoped tree ([`crate::scope::Scoped`], [`crate::ast`]) a name is a [`TokIx`], an index
//! into one file's token stream, and its text is never stored: it is sliced from the file by the
//! token's span. antt's own scoper gets its tokens from antt's lexer. A front end that reads
//! another language has a file of its own and no such tokens, so it mints them here, each at the
//! name's own place in its file (as a rule one for each occurrence of a name; [`NameRef`] says
//! when more). Every error place and every name
//! in a message then points into that file.
//!
//! A name need not stand in the text ([`Origin`]). It then has an anchor, the place that messages
//! about it point at, and a word on who made it.
//!
//! A GIVEN name ([`NameTable::given`]) is a name like a written one in all but that it stands
//! nowhere: a generated module's export, a generated term's label.
//!
//! A GENERATED name is what a front end makes up as it translates: a variable for a hoisted
//! subterm, the λ of a generated term, a helper declaration. Its spelling is only a hint to show.
//! No text names it, the front end's or antt's, whatever that text spells: the table finds no name
//! by its spelling, and a generated name is mentioned only through the handle that minting it
//! gave ([`crate::build::Var::generated`] for a binder, [`NameTable::generated`] for a declared
//! name). Neither handle is a [`NameRef`], which is what the builder takes for a LABEL, a name that
//! is found by its spelling (a projected field, a named argument, a level parameter). Two kinds
//! of name are a binder and a label in one: a record's field where it is declared, and an implicit binder.
//! There the builder refuses a generated binder as a misuse.
//!
//! The table belongs to the front end. It lends it to the session when it submits a group, as
//! antt's scope checker lends [`crate::scope::Toks`]; nothing here is global.
//!
//! A name is a number in its table, so read in another table it would be another name. The compiler
//! rules that out. A table is made from a [`Brand`], whose lifetime `'t` no other table has. The table, its
//! names and all that is built of them have `'t` in their types, and so has the
//! [`crate::session::entry::Entry`] that reads them. Where things of two tables meet, in one call or in two
//! calls of one entry, the program does not compile. A table may serve several
//! entries.

pub use crate::matter::names::WhyNoName;
use crate::scope::Toks;
use crate::span::{Handle, Placed, Span};
use crate::token::{
    ESCAPE_CLOSE, ESCAPE_OPEN, GeneratedTok, Rw, TokIx, TokKind, Token, Tokens, lex,
};
use antt_text::atoms;
use std::borrow::Cow;
use std::marker::PhantomData;

/// Which table a name is a name of, as a part of its type: an invariant phantom lifetime, as the kernel
/// marks a task's values in `crates/antt-terms/src/store/table.rs`. (The kernel calls this marker `Brand`;
/// here [`Brand`] is what a table is made from.) It takes no room. Every type that holds a name's number
/// has the parameter `'t`, through a field of this type or through a field that has one.
pub(crate) type Mark<'t> = PhantomData<fn(&'t ()) -> &'t ()>;

/// What one [`NameTable`] is made from ([`NameTable::new`] consumes it), and what gives the table, its
/// names and all that is built of them their `'t`. Only [`branded`] makes one. It has no `Clone`,
/// `Copy` or `Default`, so no two tables have one `'t`:
/// ```compile_fail,E0382
/// antt_elab::names::branded(|brand| {
///     let first = antt_elab::names::NameTable::new("x", brand);
///     let second = antt_elab::names::NameTable::new("x", brand);
/// });
/// ```
pub struct Brand<'t>(Mark<'t>);

/// Call `f` with a new [`Brand`]. `f` is written for every `'t`, so inside it `'t` is equal to no other
/// lifetime, another call's `'t` included, and nothing whose type mentions `'t` leaves it (Haskell's
/// `runST`). A front end with several tables nests one call in another.
pub fn branded<R>(f: impl for<'t> FnOnce(Brand<'t>) -> R) -> R {
    f(Brand(PhantomData))
}

/// Whether antt's lexer reads `text` as exactly one name, with nothing around it.
fn is_one_name(text: &str) -> bool {
    match crate::token::is_a_plain_word(text) {
        true => crate::token::Rw::lookup(text).is_none(),
        false => lexes_as_one_name(text),
    }
}

fn lexes_as_one_name(text: &str) -> bool {
    lex(text).is_ok_and(|ts| {
        matches!(ts.toks.as_slice(), [one, eof]
            if one.kind == TokKind::Name
                && eof.kind == TokKind::Eof
                && one.span == Span::new(0, text.len()))
    })
}

/// `name`, qualified or not, as antt's own text writes it, so that it reads back as that one name:
/// a segment that would not is written escaped, `«in»`, `M.«--x»` (§2.1). Every printer
/// that prints into the surface language writes names through this.
///
/// `name` is a name in its canonical spelling ([`antt_text::atoms`]). A name that is one atom needs the escape if bare it would lex as something else (a reserved word, a
/// numeral, the start of a comment), `«in»`, or if it is `←`, which bare is read as a nested action's or a statement's arrow. (`'` has it wherever it stands.) As a segment of a qualified name any other name needs it only if the
/// lexer would refuse it there (`--`) or take it for a numeral (`0x1`; behind a dot `3` is read as the name that it spells), or, as the first segment, would take it for the keyword `package`: a qualified name's segments are
/// held to nothing else. A segment that holds what no escape may hold (white space, a parenthesis, holes that make no operator's name) has no written form, and is written as it is.
pub fn written(name: &str) -> Cow<'_, str> {
    // (no name begins with `?`: so antt writes a hole, a metavariable `?3`, a level metavariable
    // `?ℓ3`, which stand in printed terms where names do. Lean's printer leaves them alone too)
    if name.starts_with('?') {
        return Cow::Borrowed(name);
    }
    // (A proposition symbol is named after the set of definitions that unfold under it, `lib.M.@{double}`, `lib.M.@{even,odd}`.
    // No text can write one. It is shown as the one definition, or as the set: `Υ lib.M.double`,
    // `Υ lib.M.{even, odd}`. A term that is laid out in the surface syntax does not come here for it: it writes each definition as the place can,
    // `Υ double`, `Υ {even, odd}`.)
    if let Some((home, members)) = crate::elab::symbol_members(name) {
        return Cow::Owned(match members[..] {
            [one] => written_plainly(&format!("{home}{one}")).into_owned(),
            _ => {
                let all: Vec<_> = members.iter().map(|m| written_plainly(m)).collect();
                let home = match home.trim_end_matches('.') {
                    "" => String::new(),
                    module => format!("{}.", written_plainly(module)),
                };
                format!("{home}{}", braces(all.join(", ")))
            }
        });
    }
    written_plainly(name)
}

/// Whether `name` looks like a variable's: `x`, `β₁`, `A'`; not `ℕ` or `S¹`.
pub(crate) fn like_a_variable(name: &str) -> bool {
    name.chars().next().is_some_and(|first| {
        first.is_alphabetic()
            && !name[first.len_utf8()..].contains(char::is_alphabetic)
            && (first.is_lowercase() || name.is_ascii())
    })
}

/// [`written`] for a record's label, where a number may stand bare: `record {0 = a}`, `p.0`.
pub fn label(name: &str) -> Cow<'_, str> {
    match atoms::as_a_place(name) {
        Some(_) => Cow::Borrowed(name),
        None => written(name),
    }
}

/// `record { x = p; y = q }`, of labels and parts that are written already; with `rest`, `record { x = p; .. }`.
pub(crate) fn record_pattern(fields: impl Iterator<Item = (String, String)>, rest: bool) -> String {
    let rest = rest.then(|| " ..".to_string());
    let fields: Vec<String> = (fields.map(|(f, p)| format!(" {f} = {p}")).chain(rest)).collect();
    ["record {", &fields.join(";"), " }"].concat()
}

/// [`label`] behind the dot of a projection, where a reserved word is read as a label too.
pub(crate) fn projected(name: &str) -> Cow<'_, str> {
    match name.chars().all(char::is_alphabetic) {
        true => Cow::Borrowed(name),
        false => label(name),
    }
}

/// The projections `labels` from the printed term `head`, as a print has them. `bare`: a dot behind `head` projects from it. If not, it is put in parentheses, unless it has them.
pub(crate) fn chain(head: &str, bare: bool, labels: &[impl AsRef<str>]) -> String {
    use antt_text::show::Chain;
    let mut text = match bare || begins_with_its_parentheses(head) {
        true => head.to_string(),
        false => format!("({head})"),
    };
    // (the labels with which `head` ends count too)
    let own = text[text.rfind(')').unwrap_or(0)..].split('.').skip(1);
    let mut chain = own.fold(Chain::default(), |chain, label| chain.then(label).0);
    for label in labels.iter().map(AsRef::as_ref) {
        let anew;
        (chain, anew) = chain.then(label);
        if anew {
            text = format!("({text})");
        }
        text.push('.');
        text.push_str(&projected(label));
    }
    text
}

/// Whether `text` is a term in parentheses, or projections from one: `(g x)`, `(g x).f`.
fn begins_with_its_parentheses(text: &str) -> bool {
    let mut depth = 0;
    let closed = text.char_indices().find(|(_, c)| {
        depth += i32::from(*c == '(') - i32::from(*c == ')');
        depth == 0
    });
    matches!(closed, Some((at, ')')) if !text[at..].contains([' ', '"']))
}

/// [`written`] for a name that is no proposition symbol's, hole's or metavariable's.
fn written_plainly(name: &str) -> Cow<'_, str> {
    let qualified = name.contains('.');
    let escaped = |text: &str| format!("{ESCAPE_OPEN}{text}{ESCAPE_CLOSE}");
    let escapable = |text: &str| text.chars().all(crate::token::is_name_char);
    // (the segment as it is written, if not as it stands)
    let otherwise = |(place, seg): (usize, &str)| -> Option<String> {
        if seg == "_" || (place > 0 && atoms::as_a_place(seg).is_some()) {
            return None;
        }
        // (behind the name `b'` and a space or a delimiter it would close a byte literal, `b' '`)
        if seg == "'" {
            return Some(escaped(seg));
        }
        if qualified {
            let surprising = seg.starts_with("--")
                || crate::token::Numeral::read(seg).is_some()
                || (place == 0 && Rw::lookup(seg) == Some(Rw::Package));
            return (surprising && escapable(seg)).then(|| escaped(seg));
        }
        // (`←` is a name, but `(← x)` is a nested action and `a ← e` a statement of a `do` block. Escaped it is the name wherever it stands alone; behind a qualifier, `M.←`, it stays bare.)
        let surprising = crate::token::not_a_name(seg).is_some() || seg == "←";
        (surprising && escapable(seg)).then(|| escaped(seg))
    };
    if !name
        .split('.')
        .enumerate()
        .any(|seg| otherwise(seg).is_some())
    {
        return Cow::Borrowed(name);
    }
    let segments: Vec<Cow<'_, str>> = (name.split('.').enumerate())
        .map(|(place, seg)| otherwise((place, seg)).map_or(Cow::Borrowed(seg), Cow::Owned))
        .collect();
    Cow::Owned(segments.join("."))
}

/// The whole name `path` of an item, [`written`] behind the keyword: `package.lib.M.x`, whose `lib` is read among the libraries alone, so that
/// nothing hides it.
pub(crate) fn written_behind_package(path: &str) -> String {
    format!("{}.{}", Rw::Package.spelling(), written(path))
}

/// The byte at which the word ends that says which definition antt derives for a data type under `name`: `ap` in `ap_c`, `tail` in `tail'_c_0`, `below` in `below'`.
fn its_word_ends(name: &str) -> usize {
    let begins = |word: &&str| {
        (name.strip_prefix(word)).is_some_and(|rest| rest.trim_start_matches('\'').starts_with('_'))
    };
    (["ap", "tail"].into_iter().find(begins))
        .map_or(name.trim_end_matches('\'').len(), |word| word.len())
}

/// How a text names, behind a data type, the definition that antt derives for it as `plain`. A constructor has its name first (`taken`), and the definition's word is primed until no
/// constructor has it: `below'`, `ap'_c`. (The word, and not the end: `ap_c'` is the name for a constructor `c'`.)
pub(crate) fn given_way(plain: &str, taken: impl Fn(&str) -> bool) -> String {
    let (mut name, at) = (plain.to_string(), its_word_ends(plain));
    while taken(&name) {
        name.insert(at, '\'');
    }
    name
}

/// `name` without the primes that [`given_way`] puts behind its word.
pub(crate) fn before_it_gave_way(name: &str) -> String {
    let (word, rest) = name.split_at(its_word_ends(name));
    format!("{word}{}", rest.trim_start_matches('\''))
}

/// The operator's name or section that `name` would be with a hole for each `_`, if it looks as if it was meant so: `◌+◌` of `_+_`, but nothing of `max_len` or `_x`.
pub(crate) fn with_holes(name: &str) -> Option<String> {
    let meant = name.replace('_', &atoms::HOLE.to_string());
    let ends = [name.starts_with('_'), name.ends_with('_')];
    let signs = !name.contains(char::is_alphanumeric);
    let looks_so = signs || (ends.contains(&true) && atoms::holes(&meant) > 1);
    (looks_so && meant != name && crate::fixity::is_operator_name(&meant)).then_some(meant)
}

/// Why `name` cannot be a level parameter's, if it cannot: `+`, `⊔` and `≥` are the signs of level
/// expressions, where a parameter so named could not be told from them, written or printed.
pub(crate) fn no_level_name(name: &str) -> Option<crate::message::Message> {
    // (out of line, so that the callers' frames hold no finding)
    #[cold]
    #[inline(never)]
    fn told(name: &str) -> crate::message::Message {
        crate::message::Message::of(
            crate::matter::scope::Finding::SignOfLevelsAsALevelParameter { name: quoted(name) },
        )
    }
    matches!(name, "+" | "⊔" | "≥").then(|| told(name))
}

/// [`written`] of a name held any way a string is held: how a message states a name in its prose,
/// `` format!("`{}` is not in scope", shown(&name)) ``.
pub fn shown<S: AsRef<str> + ?Sized>(name: &S) -> Cow<'_, str> {
    written(name.as_ref())
}

/// `{inside}`, for text that is read back. `{-` opens a comment and `{!` a probe, and `-}` and `!}` close them, so a space separates a brace from a
/// `-` or `!` that would touch it. A slot `▢` or an ellipsis `…` right after the opening brace gets a space on both sides, because the reader may write
/// such a name there: `K { ▢ }`. At the end of a group it gets none, `f {x = ▢}`: there a name is misread only inside a comment or a probe.
pub(crate) fn braces(inside: impl std::fmt::Display) -> String {
    let inside = inside.to_string();
    let (open, close) = brace_pair(&inside);
    format!("{open}{inside}{close}")
}

/// The two braces of [`braces`] around `inside`, for a message that is built of parts.
pub(crate) fn brace_pair(inside: &str) -> (&'static str, &'static str) {
    use antt_text::show::{close_brace_needs_a_space_after, open_brace_needs_a_space_before};
    let to_be_written = inside.starts_with(['▢', '…']);
    let open = if to_be_written || inside.starts_with(open_brace_needs_a_space_before) {
        "{ "
    } else {
        "{"
    };
    let close = if to_be_written || inside.ends_with(close_brace_needs_a_space_after) {
        " }"
    } else {
        "}"
    };
    (open, close)
}

/// [`braces`] around `name` as a message states it ([`shown`]): how a message mentions an implicit binder or field, `{A}`, `{ -A}`.
/// A reader may copy a mention into a file too. (Public for a tactic that is written outside this crate.)
pub fn braced<S: AsRef<str> + ?Sized>(name: &S) -> String {
    braces(shown(name))
}

/// `⦃inside⦄` for an instance argument, else [`braces`].
pub(crate) fn brackets(instance: bool, inside: impl std::fmt::Display) -> String {
    let inside = inside.to_string();
    let (open, close) = bracket_pair(instance, &inside);
    format!("{open}{inside}{close}")
}

/// The two brackets of [`brackets`], as [`brace_pair`] gives braces.
pub(crate) fn bracket_pair(instance: bool, inside: &str) -> (&'static str, &'static str) {
    match instance {
        true => ("⦃", "⦄"),
        false => brace_pair(inside),
    }
}

impl From<&crate::ast::ImplicitBinder> for antt_text::show::ImplicitName {
    fn from(binder: &crate::ast::ImplicitBinder) -> Self {
        antt_text::show::ImplicitName {
            name: binder.name.as_str().into(),
            instance: binder.instance,
        }
    }
}

impl crate::ast::ImplicitBinder {
    /// [`braced`], in the binder's own brackets: `{A}`, `⦃o⦄`.
    pub fn shown(&self) -> String {
        brackets(self.instance, shown(&self.name))
    }

    /// The argument given as `value`: `{A = value}`, `⦃o = value⦄`.
    pub fn given(&self, value: impl std::fmt::Display) -> String {
        brackets(
            self.instance,
            format_args!("{} = {value}", shown(&self.name)),
        )
    }
}

/// `name`, as [`written`] gives it, for the list of a `from` or `open` line: a bare `*` is a glob there, and so it is behind a dot.
pub(crate) fn in_a_list(name: &str) -> Cow<'_, str> {
    match name.strip_suffix('*') {
        Some(path) if path.is_empty() || path.ends_with('.') => {
            format!("{path}{ESCAPE_OPEN}*{ESCAPE_CLOSE}").into()
        }
        _ => name.into(),
    }
}

/// `a.b t` of `(a.b t)`, a module with its arguments ([`crate::message::Import::path_is_text`]); any other path as it is.
pub(crate) fn without_parentheses(path: &str) -> &str {
    let inside = || path.strip_prefix('(')?.strip_suffix(')');
    inside().map_or(path, str::trim)
}

/// `import` as antt writes it, with no newline: `from module use name`, `from module use name as new`, `use module`, `use module as X`, with its marks before it, `unfoldable pub use …`; each name
/// spelled by [`written`].
pub(crate) fn use_line(import: &crate::message::Import) -> String {
    let module = match (import.path_is_text, import.behind_package) {
        (true, _) => Cow::Borrowed(without_parentheses(&import.path)),
        (false, true) => written_behind_package(&import.path).into(),
        (false, false) => written(&import.path),
    };
    let name = |it: &String| in_a_list(&written(it)).into_owned();
    let names = Vec::from_iter(import.names.iter().map(name));
    let names = match &import.name_as {
        Some(new) => format!("{} as {}", names.join(", "), written(new)),
        None => names.join(", "),
    };
    let marks = match (import.unfoldable, import.public) {
        (true, true) => "unfoldable pub ",
        (true, false) => "unfoldable ",
        (false, true) => "pub ",
        (false, false) => "",
    };
    let line = match names {
        names if names.is_empty() => format!("{marks}use {module}"),
        names => format!("{marks}from {module} use {names}"),
    };
    match (&import.renamed, &import.module_as) {
        // (a stand-in, and no name: `X`, `…`)
        (Some(name), _) => format!("{line} as {name}"),
        // (The last name of the path is the name that a line with no `as` gives. The two are held to each other without the marks of an escape, which a path that is text has.)
        (None, Some(name))
            if (import.path.rsplit('.').next())
                .is_some_and(|last| atoms::canonical(last) == atoms::canonical(name)) =>
        {
            line
        }
        (None, Some(name)) => format!("{line} as {}", written(name)),
        (None, None) => line,
    }
}

/// A name of the surface language: a sequence of atoms and holes. It is what a host hands antt wherever antt takes a
/// name. A host makes one from what it knows: [`Name::atom`] from the characters of a name of its own, [`Name::of`] from an operator's pieces,
/// [`Name::read`] from a stretch of text that is written in antt's own notation. A host itself never writes or reads a `«` or a `»`.
///
/// ```
/// use antt_elab::names::{Name, Piece};
/// let max_len = Name::atom("max_len").unwrap();
/// assert_eq!(max_len.characters(), Some("max_len"));
/// assert_eq!(max_len.to_string(), "max_len");
/// assert_eq!(Name::atom("in").unwrap().to_string(), "«in»");
/// let plus = Name::of([Piece::Hole, Piece::Atom("+"), Piece::Hole]).unwrap();
/// assert_eq!(plus, Name::read("◌+◌").unwrap());
/// assert_eq!(max_len, Name::read("max_len").unwrap());
/// ```
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Name {
    /// its canonical spelling ([`antt_text::atoms`])
    canonical: Box<str>,
}

/// One piece of a [`Name`].
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum Piece<'n> {
    /// an argument's place
    Hole,
    /// an atom, by its characters: `max_len`, with no mark around it
    Atom(&'n str),
}

/// Why a [`Name`] was not made. Its `Display` says it in words. (`why` is boxed so that a `Result` which holds this stays small: the makers' callers stand on a text's nest.)
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct NotAName {
    pub why: Box<WhyNoName>,
}

impl std::fmt::Display for NotAName {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&said(&self.why))
    }
}

/// The message of the error that is made of such a refusal: its matter is [`crate::matter::scope::Finding::NameRefused`].
impl From<Box<WhyNoName>> for crate::message::Message {
    fn from(why: Box<WhyNoName>) -> crate::message::Message {
        crate::message::Message::of(crate::matter::scope::Finding::NameRefused { why })
    }
}

/// The refusal `why` as a message that another refusal holds.
pub(crate) fn held(why: Box<WhyNoName>) -> crate::matter::HeldMessage {
    let message = crate::message::Message::from(why);
    let kind = message.matter().expect("it is made of one").kind();
    crate::matter::HeldMessage::of(kind, message)
}

/// What `why` says.
fn said(why: &WhyNoName) -> String {
    crate::message::Message::from(Box::new(why.clone())).to_string()
}

/// A string that was handed over, or a piece of the text, as a sentence quotes it.
fn quoted(text: &str) -> crate::matter::Quoted {
    crate::parse::quoted(text)
}

impl std::error::Error for NotAName {}

impl NotAName {
    /// The same refusal for a door that reports a place.
    pub fn at(self, at: Span) -> NameRefused {
        NameRefused { at, why: self.why }
    }
}

impl Name {
    /// The name that is the one atom of these characters, whatever they spell: `max_len`, `in`, `--x`.
    /// Refused: what no escape can hold (nothing at all, white space, one of `( ) { } ⦃ ⦄ . ; , @ "`, `«`, `»` or `◌`), a lone `_`, what
    /// begins with `?`, and `deriving`.
    pub fn atom(characters: &str) -> Result<Name, NotAName> {
        let nowhere = Span::new(0, 0);
        if characters.contains([ESCAPE_OPEN, ESCAPE_CLOSE, atoms::HOLE]) {
            let why = Box::new(WhyNoName::HoldsAMarkOfTheEscape {
                characters: quoted(characters),
            });
            return Err(NotAName { why });
        }
        spells_a_name(characters, nowhere).map_err(|refused| NotAName { why: refused.why })?;
        Ok(Name {
            canonical: characters.into(),
        })
    }

    /// The name that is made of these pieces: an operator's. Holes and atoms alternate, with at least one of each. Each atom is held to what
    /// [`Name::atom`] asks, and none is a reserved word: `if`, hole, `then`, hole is a name, and hole, `in`, hole is not.
    pub fn of<'p>(pieces: impl IntoIterator<Item = Piece<'p>>) -> Result<Name, NotAName> {
        let mut canonical = String::new();
        for piece in pieces {
            match piece {
                Piece::Hole => canonical.push(antt_text::atoms::HOLE),
                Piece::Atom(characters) => canonical.push_str(&Name::atom(characters)?.canonical),
            }
        }
        if !atoms::alternates(&canonical) {
            let why = Box::new(WhyNoName::PiecesDoNotAlternate {
                spelled: quoted(&canonical),
            });
            return Err(NotAName { why });
        }
        if let Some((_, atom, _)) = crate::token::part_not_a_name(&canonical) {
            let why = Box::new(WhyNoName::AtomOfAnOperatorIsNoName {
                atom: quoted(atom),
                operator: quoted(&canonical),
                read_alone_as: crate::token::read_alone(atom).expect("it is no name"),
            });
            return Err(NotAName { why });
        }
        Ok(Name {
            canonical: canonical.into(),
        })
    }

    /// The name that `text` spells in antt's own notation, as a file writes it and as antt prints it: `◌+◌` is the operator, `max_len` and `«in»` are
    /// atoms. Refused: what antt's lexer does not read as exactly one undotted name.
    pub fn read(text: &str) -> Result<Name, NotAName> {
        match is_one_name(text) {
            // (the lexer takes any word that holds an escape for a name: `?◌«x»`. What it spells is held to what every name is held to)
            true => Name::of_canonical(&crate::token::name_spelled(text)),
            false => {
                // (what is no name either way has its own words; a reserved word is a name only as an atom)
                let why = match spells_a_name(text, Span::new(0, 0)) {
                    Err(refused) => refused.why,
                    Ok(()) => Box::new(WhyNoName::WrittenOtherwiseInAText {
                        text: quoted(text),
                        written: quoted(&written(text)),
                    }),
                };
                Err(NotAName { why })
            }
        }
    }

    /// The name of this canonical spelling: what antt's doors out give for a name ([`crate::token::Tokens::text`], [`NameTable::text`], a report's name, a
    /// row's spelling). It differs from what antt's text writes in this: every atom stands bare in it, also one that a text must
    /// escape, `in` or `--x`. Refused: what is no name's canonical spelling, such as `f.g`, `_` or `copy◌in`.
    pub fn of_canonical(spelling: &str) -> Result<Name, NotAName> {
        // (the caller did not choose this string, so the message does not ask for another name)
        if atoms::has_a_hole(spelling)
            && let Some((_, atom, _)) = crate::token::part_not_a_name(spelling)
        {
            let why = Box::new(WhyNoName::CanonicalSpellingWouldHoldNoName {
                spelling: quoted(spelling),
                atom: quoted(atom),
                read_alone_as: crate::token::read_alone(atom).expect("it is no name"),
            });
            return Err(NotAName { why });
        }
        let pieces = atoms::pieces(spelling).map(|piece| match piece {
            atoms::Piece::Hole => Piece::Hole,
            atoms::Piece::Atom(atom) => Piece::Atom(atom),
        });
        let name = match atoms::has_a_hole(spelling) {
            true => Name::of(pieces),
            false => Name::atom(spelling),
        };
        name.map_err(|e| NotAName {
            why: Box::new(WhyNoName::NoCanonicalSpelling {
                spelling: quoted(spelling),
                why: held(e.why),
            }),
        })
    }

    /// [`Name::read`], for a word of antt's own notation that BINDS or declares the name. A word with a hole that is no operator's name, `count◌0`, is refused in the words that a file gets.
    pub fn read_to_bind(text: &str) -> Result<Name, NotAName> {
        let as_written = atoms::canonical(text);
        if atoms::has_a_hole(&as_written) && as_written.chars().all(crate::token::is_name_char) {
            if let Some((_, part, _)) = crate::token::part_not_a_name(&as_written) {
                let why = Box::new(WhyNoName::PartIsNoName {
                    name: quoted(&as_written),
                    part: quoted(part),
                    read_alone_as: crate::token::read_alone(part).expect("it is no name"),
                });
                return Err(NotAName { why });
            }
            if !crate::fixity::is_operator_name(&as_written) {
                let why = Box::new(WhyNoName::HolesAndPartsDoNotAlternate {
                    name: quoted(&as_written),
                });
                return Err(NotAName { why });
            }
        }
        Name::read(text)
    }

    /// Its pieces, in order, each atom by its characters.
    pub fn pieces(&self) -> impl Iterator<Item = Piece<'_>> + Clone {
        atoms::pieces(&self.canonical).map(|piece| match piece {
            atoms::Piece::Hole => Piece::Hole,
            atoms::Piece::Atom(atom) => Piece::Atom(atom),
        })
    }

    /// The characters of a name that is one atom. `None`: it has a hole.
    pub fn characters(&self) -> Option<&str> {
        (!atoms::has_a_hole(&self.canonical)).then_some(&*self.canonical)
    }

    /// As antt's own text writes it, so that it reads back as this name: `max_len`, `«in»`, `◌+◌`, `x`. [`std::fmt::Display`] gives the same.
    pub fn written(&self) -> Cow<'_, str> {
        written(&self.canonical)
    }

    /// Its canonical spelling: what antt keeps a name as, and what its doors out give ([`crate::token::Tokens::text`], a report's name).
    pub fn canonical(&self) -> &str {
        &self.canonical
    }
}

impl std::fmt::Display for Name {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.written())
    }
}

/// The name that `text` spells, `text` being a name as antt's own text writes it or as antt prints
/// it ([`written`]'s inverse; [`crate::token::name_spelled`]).
pub fn spelled(text: &str) -> Cow<'_, str> {
    crate::token::name_spelled(text)
}

