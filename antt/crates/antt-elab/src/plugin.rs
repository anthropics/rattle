// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Plug-in namespaces and syntax imports.
//!
//! A HOST is a Rust program that links this crate. It registers a [`Plugin`] that owns a ROOT, a
//! first segment of module names ([`Plugin::root`]), and antt asks the plug-in for every module under
//! that root.
//!
//! A PLUG-IN'S ROOT IS A LIBRARY WHOSE MODULES COME FROM CODE AND NOT FROM A FOLDER. The host lists the root in the project
//! like any library, with its dependencies ([`crate::project::Source::Plugin`]). For each module the plug-in states what a
//! file would: its children and whether each is `pub` ([`Plugin::children`]), the modules that it imports, its
//! declarations as data, and a path for messages ([`Plugin::module`]). A module that it does not build is a text that the host's
//! resolver has: a plug-in hands antt no source text. From there antt finds, names and loads the module as
//! it does a file's: one resolver answers for both ([`WithPlugins`]), and who may name what goes by the one tree of modules
//! and the libraries' declared dependencies (docs/packaging.md §1, §2.2).
//!
//! Most of what such a module exports is ordinary: declared in the module's text, or in
//! groups of the surface builder that the plug-in submits ([`Plugin::fill`]), and elaborated and
//! kernel-checked like anything else. Some exports are SYNTAX: a closed name
//! `open◌close`, or a word before one, `quote {◌}` ([`shape`]), whose hole holds raw text, not an antt term.
//!
//! ```text
//! use Rattle.hello.copy_in.{syntax ⟦◌⟧, function, spec}
//! lemma : … ⟦len⟧ … ⟦*src⟧ …
//! ```
//!
//! What is read without the plug-in: that the import brings syntax ([`MARKER`]), and where the first use opens. From an
//! opener on, the text is the plug-in's, comments and quotes included, until the plug-in says stop. What
//! needs it: the module's groups; [`Plugin::extent`], which the lexer calls at each opener and
//! which says where the use ends; [`Plugin::build`], which the scope checker calls for each use and
//! which returns a node of the surface builder ([`crate::build`]); and [`Plugin::format`], which the
//! formatter calls. Whatever it builds is elaborated and kernel-checked where it
//! stands, so the kernel trusts nothing new.
//!
//! `build` is RE-ENTRANT: a body may hold antt again, which the plug-in hands back to antt by its
//! place ([`Scope::term`]), and that term may hold bodies again. So are `extent` ([`LexScope::antt`]) and
//! `format` ([`FmtScope::term`]). Hence `&self` on every method of the trait. All places, at any depth, are
//! offsets into the ONE text that the outermost reader was given.
//!
//! The same door the other way about, antt as the guest of another front end's text, is
//! [`crate::session::entry::Entry::term`].
//!
//! **How a plug-in refuses.** [`Plugin::fill`], [`Plugin::build`], [`Plugin::extent`] and [`Plugin::format`] fail by a [`Refusal`]: a place in the text, and a message. ([`Plugin::module`] gives a
//! sentence alone.) `Refusal::new(at, words)` makes one of the plug-in's own words. antt carries them to the report and reads nothing out of them.
//! - *What the host knows beside the words:* an error's code, the thing that is refused. Do not put it into the words and read it out of the report again: NAME THE REFUSAL.
//!   `Refusal::new(at, words).with(Handle(7))` ([`Refusal::with`], [`crate::span::Handle`]) comes back as `error.hosts() == Some(Handle(7))` on the report's error ([`crate::elab::error::ElabError::hosts`]).
//!   The number is the host's own: a constant for each code will do, or an index into a list that the host keeps. antt stores it and hands it back: no verdict, key or
//!   equality hangs on it, and it means something in one run only, since no cache holds an error.
//! - *Where it comes back:* from [`Plugin::fill`] and [`Plugin::extent`] on `ModuleReport::stopped`; from [`Plugin::build`], [`Filling::submit_refused`] and
//!   [`Filling::submit_refused_group`] on the declaration's error. There is none where antt says something else in the message's place: where it blames the plug-in, where it makes a note of a
//!   refusal that says "not checked", and where it tells of the `<-` of a `do` statement. [`Plugin::format`]'s refusal reaches no report.
//! - *In `build`,* which must change nothing in the plug-in, a number can name only what was known before the call: a constant, an index into a list that was fixed earlier, or a number that is
//!   computed from what `build` is handed.
//! - *A refusal of antt's own* ([`Scope::term`], [`Filling::term`]; a name's, [`NameRefused`], by `?`) is passed on as it is: it holds the places that it names, and what antt found as data
//!   ([`crate::message::Message::matter`]: `None` of a place in antt that still makes words alone). It can be given a number too, and the two lie side by side.
//! - *What antt finds of a front end's own call* is a refusal like those: a place outside the use in hand, bytes that are no range of the text, a group of another entry
//!   ([`crate::matter::scope::Finding::OutsideTheUseInHand`] and its neighbors).
//! - *The kind* is not the plug-in's to say. An error made of its refusal is of the kind `Scope`; of what `extent` returns, of the kind `Parse`. A refusal of antt's own that tells of a limit stays a
//!   limit's on either road.
//! - *The place,* and what antt does with one that will not do. From `build` it is to lie within the use in hand: a refusal at any other place is told as the plug-in's bug, in antt's words, which quote
//!   it. From `extent` it is to be a place of the text, at or after the opener, and from `format` a place of the text: else the same. From `fill` it is to be a place of the module, in its text
//!   or among its tickets: one that is none is moved to the text's start, and the message and its number stay. [`Filling::submit_refused`] moves such an error likewise, and adds a refusal
//!   that tells the front end of its bug.

use crate::ast::{GlobalId, ImplicitBinder};
use crate::build::{Group, Node, Var};
use crate::fmt::FmtScope;
use crate::names::{Name, NameRef, NameRefused, NameTable};
use crate::scope::{GlobalEntry, ModuleExports, ScopeError, Scoper};
use crate::session::Child;
use crate::session::entry::{
    Built, Declared, Entry, GuestBrings, GuestScope, GuestUse, ImportLine, LeafForm, Submitted,
    UseLine,
};
use crate::span::{Handle, Span};
use crate::token::{Comment, ImportPath, Rw, SyntaxImport, TokIx, TokKind, Tokens};
use std::sync::Arc;

pub use crate::scope::term_names::{
    Bound, BoundKind, FileNames, MentionKind, Mentioned, TermNames, names_in_file, names_in_term,
};

// ------------------------------------------------------------------------ what needs no plug-in

/// Where the tree of a `use` line that begins at byte `from` of `src` ends, for a host whose own text holds one behind a word of its own: `ghost use lib.M.{a, b};`. It is the end of
/// the tree's last token. It is read by the grammar of a `use` line, passing over antt's comments, and the first token that cannot go on with the tree ends it.
/// Unless a brace has closed the tree, that token is read too, so it must be one that antt's lexer can read. What comes back is `from` if nothing there can begin a tree, as at `ghost use {}`: a host that has skipped
/// blanks behind `from` then holds a start that lies beyond this end, and is to test for that before it cuts the text. Whether the tree is well formed
/// [`use_tree_at`] says. A comment behind the tree's last token is no part of the tree: it is the host's. ([`term_end`] does not serve: it does not read the name of a syntax, `quote {◌}`.)
pub fn use_tree_end(src: &str, from: usize) -> Result<usize, Refusal> {
    if !Span::at(from.min(u32::MAX as usize)).holds_in(src) {
        return Err(Refusal::no_place(Span::at(from.min(u32::MAX as usize))));
    }
    Ok(crate::token::use_tree_end(src, from)?)
}

/// The tree of a `use` line that stands at `at` of `src`, a text that need not be antt's: what an antt file writes behind the word `use`, and nothing else. It is read by antt's own
/// lexer and parser, and comes leaf by leaf, in written order, as data. Nothing is looked up: which beginning of a path is a module, and what that module has, is found where the
/// leaf is used. A tree has no marks: `pub` and `unfoldable` stand before the word `use`. It has no layout either: a line of it may begin in the first column, where a file's
/// header would take it for a new line of the header. `stack` is the budget of the calling thread: the call is refused if that is spent.
pub fn use_tree_at(
    src: &str,
    at: Span,
    stack: antt_terms::StackBudget,
) -> Result<Vec<crate::session::entry::GuestUse>, Refusal> {
    if !at.holds_in(src) {
        return Err(Refusal::no_place(at));
    }
    // What comes back holds spans and text. A token's line shows only in the words of the parser's refusals. So the tree is lexed with no map of `src`, and a refusal is
    // made again over tokens that carry `src`'s lines.
    if let Ok(toks) = crate::token::lex_use_tree(src, at, None)
        && let Ok(leaves) = use_tree_of(src, at, &toks, stack)
    {
        return Ok(leaves);
    }
    let lines = crate::span::LineMap::new(src);
    let toks = crate::token::lex_use_tree(src, at, Some(&lines))?;
    use_tree_of(src, at, &toks, stack)
}

/// [`use_tree_at`] for a stretch that holds one whole import line with no marks, in either form: `use a.b.{c}`, `from a.b use c`. A module may be given numbers, as levels
/// ([`crate::session::entry::GuestUse::applied`]); any other argument is refused.
pub fn import_line_at(
    src: &str,
    at: Span,
    stack: antt_terms::StackBudget,
) -> Result<Vec<crate::session::entry::GuestUse>, Refusal> {
    if !at.holds_in(src) {
        return Err(Refusal::no_place(at));
    }
    let read = |lines: Option<&crate::span::LineMap>| {
        let toks = crate::token::lex_import_line(src, at, lines)?;
        let cst = crate::parse::parse_import_line(src, &toks, stack)?;
        let [crate::cst::Decl::Use(line)] = &cst.decls[..] else {
            unreachable!("the line is the one declaration")
        };
        let mut leaves = leaves_of(src, at, &toks, line)?;
        if let Some(given) = &line.applied {
            let names = toks.written(src, given.head(&cst)).split('.').count();
            let passes = numbers_given(&toks, &cst, given)?;
            if leaves.is_empty() {
                let found = crate::matter::scope::Finding::LevelsReachNoModule;
                return Err(ScopeError::of(toks.span(given.head(&cst)), found).into());
            }
            (leaves.iter_mut()).for_each(|it| it.applied = Some((names, passes.clone())));
        }
        Ok(leaves)
    };
    // (as in `use_tree_at`: a map of the lines of `src` is made only to word a refusal)
    read(None).or_else(|_: Refusal| read(Some(&crate::span::LineMap::new(src))))
}

/// The levels that `given` gives, if it gives numbers alone.
fn numbers_given(
    toks: &Tokens,
    cst: &crate::cst::Cst,
    given: &crate::cst::Applied,
) -> Result<crate::ast::Passes, Refusal> {
    use crate::cst::Level::{Max, Num, Paren, Plus, Var};
    use crate::matter::scope::Finding;
    let (first, last) = (TokIx(given.head(cst).0 + 1), cst.expr_toks(given.whole).1);
    let at = toks.span(first).join(toks.span(last.max(first)));
    let refused = |finding| Refusal::from(ScopeError::of(at, finding));
    let levels = (given.levels.as_ref()).filter(|_| given.rest.is_none() && given.names_nothing());
    let levels = levels.ok_or_else(|| refused(Finding::MoreThanNumbersOnAHostsLine))?;
    let number = |t: TokIx| match toks.kind(t) {
        TokKind::Numeral(n) => n,
        _ => unreachable!("the parser admits only numerals here"),
    };
    let value = |level: &crate::cst::Level| {
        let (mut todo, mut most) = (vec![(level, 0u32)], 0);
        while let Some((level, up)) = todo.pop() {
            match level {
                Num(t) => most = most.max(up.checked_add(number(*t))?),
                Plus(it, _, n) => todo.push((&**it, up.checked_add(number(*n))?)),
                Paren { inner, .. } => todo.push((&**inner, up)),
                Max(a, _, b) => todo.extend([(&**a, up), (&**b, up)]),
                Var(_) => unreachable!("it names nothing"),
            }
        }
        Some(antt_terms::level::Level::constant(most)).filter(|it| it.is_small())
    };
    let all = levels.iter().map(|it| value(it).map(Some));
    let all = all.collect::<Option<_>>();
    let all = all.ok_or_else(|| refused(Finding::LevelForAModuleIsTooLarge))?;
    Ok(crate::ast::Passes::new(all))
}

/// [`use_tree_at`] of the tree's tokens.
fn use_tree_of(
    src: &str,
    at: Span,
    toks: &Tokens,
    stack: antt_terms::StackBudget,
) -> Result<Vec<crate::session::entry::GuestUse>, Refusal> {
    let line = crate::parse::parse_use_tree(src, toks, stack)?;
    leaves_of(src, at, toks, &line)
}

/// The leaves of `line`, which stands at `at`.
fn leaves_of(
    src: &str,
    at: Span,
    toks: &Tokens,
    line: &crate::cst::UseDecl,
) -> Result<Vec<crate::session::entry::GuestUse>, Refusal> {
    use crate::session::entry::{GuestBrings, GuestUse};
    let rooted = crate::token::rooted_in(src, at, toks.span(line.tree.span_tokens().0));
    // (the rename is bound here, so it is held to what a file's is, as it is written)
    let bound = |t: crate::token::TokIx| {
        Name::read_to_bind(toks.written(src, t)).map_err(|e| Refusal::from(e.at(toks.span(t))))
    };
    (line.leaves(false, false).iter())
        .map(|leaf| {
            let glob = leaf.glob(src, toks);
            let mut places = leaf.places(src, toks);
            // (a syntax's name is one token, and no name of the path)
            let own = (!leaf.syntax).then_some(&leaf.path);
            // (Cut as every dotted name is. Behind a dot a reserved word is the name that it spells, `lib.A.package`: so a segment goes by its canonical spelling.)
            let mut path = (leaf.groups.iter().chain(own))
                .flat_map(|t| crate::token::segments(src, toks.span(*t)))
                .collect::<Vec<_>>();
            if glob {
                places.pop();
                path.truncate(places.len());
            }
            let path = (path.into_iter())
                .map(|name| Name::of_canonical(&name.text).map_err(|e| e.at(name.span).into()))
                .collect::<Result<Vec<Name>, Refusal>>()?;
            Ok(GuestUse {
                path,
                rooted,
                brings: match (leaf.alias, leaf.groups.is_empty()) {
                    (Some(alias), _) if glob => {
                        return Err(ScopeError::of(
                            toks.span(alias),
                            crate::matter::scope::Finding::GlobWithAnAlias,
                        )
                        .into());
                    }
                    _ if glob => GuestBrings::Glob,
                    (alias, _) if leaf.syntax => GuestBrings::Syntax {
                        name: toks.text(src, leaf.path).to_string(),
                        rename: alias.map(|t| toks.text(src, t).to_string()),
                    },
                    (alias, true) => GuestBrings::Module {
                        rename: alias.map(bound).transpose()?,
                    },
                    (alias, false) => GuestBrings::Item {
                        rename: alias.map(bound).transpose()?,
                    },
                },
                places,
                rename_at: leaf.alias.map(|t| toks.span(t)),
                applied: None,
            })
        })
        .collect()
}

/// The tokens of the `use` tree that stands at `at` of `src`, as [`use_tree_at`] reads them: for a host that colors it. What [`tokens_in_term`] says of its tokens holds of
/// these. A `package.` before the tree is part of no token.
pub fn tokens_in_use_tree(src: &str, at: Span) -> Result<Tokens, Refusal> {
    if !at.holds_in(src) {
        return Err(Refusal::no_place(at));
    }
    Ok(crate::token::lex_use_tree(src, at, None)?)
}

/// [`tokens_in_use_tree`] of what [`import_line_at`] reads.
pub fn tokens_in_import_line(src: &str, at: Span) -> Result<Tokens, Refusal> {
    if !at.holds_in(src) {
        return Err(Refusal::no_place(at));
    }
    Ok(crate::token::lex_import_line(src, at, None)?)
}

/// The word that marks an item in the braces of a `use` line as syntax: `use M.{syntax ⟦◌⟧, function}`. It is a
/// word only there, before an item's name. The text thus says of itself where raw bodies are, so
/// reading it needs nothing but the text.
pub const MARKER: &str = "syntax";

/// What a name of syntax says: `⟦◌⟧`, `quote {◌}` ([`shape`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shape<'a> {
    /// the word that stands before the pair, if there is one: `quote`
    pub word: Option<&'a str>,
    /// the pair's two delimiters, between which the raw body stands
    pub open: &'a str,
    pub close: &'a str,
}

/// The shape of `name` if it can name syntax: a PAIR, `open◌close`, or one WORD, a space and a pair.
///
/// A pair has one hole. Each of its parts is a name by itself with no letter and no digit in it, and neither part is the
/// beginning of the other. (Such an opener is known as the BEGINNING of a run, so that `⟦len⟧` needs no spaces; one made of
/// letters would cut names apart.) Behind a word the pair may also be one of antt's own brackets, `(◌)`, `{◌}` or `[◌]`,
/// which by themselves would turn every bracket of a file raw. No opener is `-` alone.
///
/// A word is a name by itself that holds a letter or a digit, and no `◌`. It is matched as a whole token, and is reserved in a
/// file that brings the syntax in.
pub fn shape(name: &str) -> Option<Shape<'_>> {
    let (word, pair) = match name.split_once(' ') {
        Some((word, pair)) => (Some(word), pair),
        None => (None, name),
    };
    let (open, close) = pair.split_once(antt_text::atoms::HOLE)?;
    let named = |p: &str| {
        !p.is_empty()
            && p.chars()
                .all(|c| crate::token::is_name_char(c) && c != antt_text::atoms::HOLE)
            && crate::token::not_a_name(p).is_none()
    };
    let sign = |p: &str| named(p) && !p.chars().any(char::is_alphanumeric);
    let signs = sign(open) && sign(close) && !open.starts_with(close) && !close.starts_with(open);
    let brackets = matches!((open, close), ("(", ")") | ("{", "}") | ("[", "]"));
    let word_is_one = word.is_none_or(|w| named(w) && w.chars().any(char::is_alphanumeric));
    // (with a body that begins with a dash it would make `--`, which begins a comment)
    (word_is_one && open != "-" && (signs || (word.is_some() && brackets))).then_some(Shape {
        word,
        open,
        close,
    })
}

/// The two delimiters of `name` if it can name syntax ([`shape`]).
pub fn delimiters(name: &str) -> Option<(&str, &str)> {
    shape(name).map(|s| (s.open, s.close))
}

/// What a name that [`delimiters`] does not take is told, after a colon.
pub(crate) const WHAT_NAMES_SYNTAX: &str = "syntax is named by two delimiters around one `◌`, as in `⟦◌⟧`, or by one word and such a pair, as in `quote {◌}`, with one space between them; a delimiter must be a name by itself (so not `→` or another sign that antt reserves) that holds no letter or digit and does not begin the other, and behind a word the pair may also be `(◌)`, `{◌}` or `[◌]`; the first delimiter may not be `-` alone, which before a dash would begin a comment; the word must be a name by itself that holds a letter or a digit, and no `◌`";

/// Where the text that begins at byte `from` of `src` meets the `close` that matches: the offset at which
/// that starts. The pair is counted, blind to everything else: a string or a comment of either language is
/// not known for one. `None`: the text ends first. At each place `close` is tried before `open`; both are
/// non-empty. It is the count behind [`LexScope::pair`], by which antt's lexer ends a use of imported syntax unless its plug-in
/// says otherwise ([`Plugin::extent`]). (The count that passes over antt's comments and quoted texts is [`pair_end`].)
pub fn body_end(src: &str, from: usize, open: &str, close: &str) -> Option<usize> {
    assert!(
        !open.is_empty() && !close.is_empty(),
        "body_end: an empty delimiter matches everywhere"
    );
    // (bytes: in UTF-8 a character's bytes match only where a character starts)
    let (text, open, close) = (src.as_bytes(), open.as_bytes(), close.as_bytes());
    let (mut at, mut depth) = (from, 0usize);
    while at < text.len() {
        if text[at..].starts_with(close) {
            if depth == 0 {
                return Some(at);
            }
            depth -= 1;
            at += close.len();
        } else if text[at..].starts_with(open) {
            depth += 1;
            at += open.len();
        } else {
            at += 1;
        }
    }
    None
}

/// [`body_end`] with antt's comments and quoted texts passed over, by THE rule ([`comments`]): a delimiter in one does not
/// count. Where the text that begins at byte `from` of `src` meets the `close` that matches: `Ok(Some(end))`, the offset
/// at which that starts. `Ok(None)`: the text ends first. `Err(at)`: a `{-` at byte `at` is met first, which nothing
/// closes. `from` lies outside every comment and quoted text, as a body's beginning does. For a host that looks for the
/// end of antt's text in its own. It is the count behind [`LexScope::pair_in_antt`], for a plug-in whose body is antt's own text.
///
/// Give the whole text and an offset, not a slice that begins at the body: whether dashes at `from` begin a comment goes
/// by the character before them. After `{` they do, after `⟦` they do not.
///
/// At each place a comment or a quoted text is tried first, then `close`, then `open`; both are non-empty. So the `{` of
/// a `{-` is never the opener `{`.
pub fn pair_end(src: &str, from: usize, open: &str, close: &str) -> Result<Option<usize>, usize> {
    assert!(
        !open.is_empty() && !close.is_empty(),
        "pair_end: an empty delimiter matches everywhere"
    );
    crate::token::pair_end(src, from, open, close)
}

/// The comments of antt's in the stretch `at` of `src`, in order: THE rule, a function of the characters.
/// It is for a stretch of antt's own text that holds no use of imported syntax: in a raw body nothing is a comment of
/// antt's. Outside a comment
/// and outside a quoted text, `--` begins one to the line's end where nothing stands before it, or a space, a line's
/// end, or one of `( ) { } ⦃ ⦄ . ; , @ " »`, and after no other character; and `{-` opens one wherever it
/// stands, which its `-}` closes; inside one only `{-` and `-}` count, and they nest. In a quoted text nothing
/// begins one: from a `"` to the next `"` on its line that no backslash takes along
/// (`antt_text::quoted::extent`). Nor does a text begin in a byte literal, `b'"'` as a word of its own (`antt_text::quoted::byte`). `at` is a range of `src` on character boundaries that begins outside every comment
/// and quoted text, as a body does. A comment that `at`'s end cuts is given as far as that.
pub fn comments(src: &str, at: Span) -> Vec<Span> {
    assert!(
        at.holds_in(src),
        "comments: no range of the text between characters"
    );
    let src = &src[..at.end as usize];
    let (at, to) = (at.start as usize, src.len());
    crate::token::comments(src, at, to)
        .map(|(comment, _)| comment)
        .collect()
}

/// [`comments`], with the kind of each. Nothing after `at`'s end is read, so a block comment that the end cuts has `closed: false`, as one that nothing closes has.
pub fn comments_by_kind(src: &str, at: Span) -> Vec<(Span, Comment)> {
    assert!(
        at.holds_in(src),
        "comments_by_kind: no range of the text between characters"
    );
    let src = &src[..at.end as usize];
    let (at, to) = (at.start as usize, src.len());
    crate::token::comments(src, at, to).collect()
}

/// One use of imported syntax in a text, as the lexer reads it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Use {
    /// the module that the import line names, as written there
    pub module: String,
    /// how the import line named `module` ([`SyntaxImport::path`])
    pub path: ImportPath,
    /// the export's own name in that module, whatever the line renames it to
    pub export: String,
    /// from the opener's first byte to the closer's last
    pub whole: Span,
    pub body: Span,
}

/// The syntax that the header of the file `src` brings in, in the order written. The header alone is read, and no plug-in is asked
/// anything. For a host that has to know which plug-ins a file wants before it can hand them over: each import names its module
/// ([`SyntaxImport::module`]).
pub fn syntax_of_the_header(src: &str) -> Result<Vec<SyntaxImport>, crate::error::SyntaxError> {
    Ok(crate::token::lex_header(src, crate::token::Guests::NONE)?.syntax)
}

/// The uses of imported syntax in the file `src`, in order, by the lexer alone: nothing is resolved. For a
/// front end that has to know every body before [`Plugin::build`] is called for the first. The outermost
/// only: what stands inside a body is its plug-in's to read. No plug-in need be registered, so each use ends
/// where [`LexScope::pair`] says: that is where the checker will end it if its plug-in leaves
/// [`Plugin::extent`] as it is. Otherwise: [`uses_in_file_with`].
pub fn uses_in_file(src: &str) -> Result<Vec<Use>, crate::error::SyntaxError> {
    uses_in_file_with(src, crate::token::Guests::NONE)
}

/// [`uses_in_file`] with the plug-ins that say where their uses end.
pub fn uses_in_file_with(
    src: &str,
    guests: crate::token::Guests<'_>,
) -> Result<Vec<Use>, crate::error::SyntaxError> {
    Ok(uses(src, &crate::token::lex_with(src, guests)?))
}

/// [`uses_in_file`] for the antt term written at `at`, a range of `src`, with `syntax` in force
/// ([`crate::session::entry::GuestScope::syntax`]): what [`Scope::term`],
/// [`crate::session::entry::Entry::term`] and [`crate::fmt::format_term`] will meet there.
pub fn uses_in_term(src: &str, at: Span, syntax: &[SyntaxImport]) -> Result<Vec<Use>, Refusal> {
    uses_in_term_with(src, at, syntax, crate::token::Guests::NONE)
}

/// [`uses_in_term`] with the plug-ins that say where their uses end.
pub fn uses_in_term_with(
    src: &str,
    at: Span,
    syntax: &[SyntaxImport],
    guests: crate::token::Guests<'_>,
) -> Result<Vec<Use>, Refusal> {
    Ok(uses(src, &tokens_in_term(src, at, syntax, guests)?))
}

/// The tokens of the antt term written at `at`, a range of `src`, as antt's lexer reads it with `syntax` in force and the plug-ins among
/// `guests` saying where their uses end: what [`uses_in_term_with`] and [`names_in_term`] go by. For a host that colors such a term, or
/// looks for a word in it.
///
/// What a host may rely on. [`Tokens::toks`] holds the tokens in order, and the last is a [`TokKind::Eof`], empty, at `at`'s end.
/// The text is lexed and not laid out, so none of the tokens that layout adds is among them. Each has its kind and its place in `src`
/// ([`crate::token::Token::kind`], [`crate::token::Token::span`]). A use of syntax is three tokens: the opener, the raw body, the closer. A
/// dotted name is one, which [`crate::token::segments`] cuts. [`Tokens::text`] gives what a token spells, and
/// [`Tokens::written`] the token as it stands. Comments are no tokens: those before a token, and those after it on its line,
/// are its [`Tokens::leading`] and [`Tokens::trailing`], and those after the last token's line are the `Eof`'s. A token's column is
/// that of `src`, and its line is counted from 0 at the line that `at` begins on.
pub fn tokens_in_term(
    src: &str,
    at: Span,
    syntax: &[SyntaxImport],
    guests: crate::token::Guests<'_>,
) -> Result<Tokens, Refusal> {
    if !at.holds_in(src) {
        return Err(Refusal::no_place(at));
    }
    // (no refusal of the lexer's holds a line that it counted)
    Ok(crate::token::lex_stretch_for_spans(
        src, at, syntax, guests,
    )?)
}

/// A token of a text as antt's grammar reads it ([`term_as_read`]).
#[derive(Clone, Debug)]
pub struct TokenRead {
    pub kind: TokKind,
    /// as `antt fmt` writes it; empty where a block opens or closes
    pub text: String,
    /// Where it stands; in `use` lines that [`file_as_read`] has put in order, where they all stand; in a list that it has written, the brackets stand at the chain's `[]` and the
    /// commas at its `∷`. It is no part of what two tokens are compared by.
    pub at: Span,
}

impl PartialEq for TokenRead {
    fn eq(&self, other: &TokenRead) -> bool {
        (self.kind, &self.text) == (other.kind, &other.text)
    }
}

impl Eq for TokenRead {}

/// The term at `at` as antt's grammar reads it, for a host that moves its lines. Two terms with equal lists parse to one tree. A term and its layout by `antt fmt` have equal lists,
/// unless a plug-in lays out a body of its syntax.
///
/// A block stands between [`TokKind::VOpen`] and [`TokKind::VClose`], and a new line that parts two of its items is a `;`. Left out: comments, `|` after `[`, and `;` or `,` before a
/// closer. The body of a use of `syntax` is one entry, as written, for the host to compare.
///
/// Refused: an `at` that is no range of `src`, and what the lexer, the layout or the parser refuses.
pub fn term_as_read(
    src: &str,
    at: Span,
    syntax: &[SyntaxImport],
    guests: crate::token::Guests<'_>,
) -> Result<Vec<TokenRead>, Refusal> {
    let parsed = |toks| {
        let toks = crate::layout::layout_term(src, toks)?;
        crate::parse::parse_term(src, &toks, 0, guests.stack).map(|_| toks)
    };
    // (as in `names_in_term`: a map of the lines of `src` is made only to word a refusal)
    let toks = parsed(tokens_in_term(src, at, syntax, guests)?).or_else(|_| {
        let lines = crate::span::LineMap::new(src);
        parsed(crate::token::lex_stretch(src, at, syntax, &lines, guests)?)
    })?;
    Ok(as_read(src, &toks, false))
}

/// [`term_as_read`] of a whole file, without the tokens that `antt fmt` removes, and with lists and the `use` lines as it writes them. So two files that read as equal tokens
/// have one tree up to those rules, which this shares with the formatter and cannot check, if `◌∷◌` associates to the right and no dotted name begins an operator.
pub fn file_as_read(
    src: &str,
    guests: crate::token::Guests<'_>,
) -> Result<Vec<TokenRead>, crate::error::SyntaxError> {
    let parsed = |src: &str| {
        let toks = crate::layout::layout(src, crate::token::lex_with(src, guests)?)?;
        let cst = crate::parse::parse(src, &toks, guests.stack)?;
        Ok::<_, crate::error::SyntaxError>((toks, cst))
    };
    let read = |src: &str, written: &(Tokens, crate::cst::Cst)| {
        let of = (src, &written.0, &written.1);
        let listed = crate::fmt::lists::all_in_brackets(of, None, guests.stack);
        let (toks, cst) = listed.as_ref().unwrap_or(written);
        let bare = crate::fmt::brackets::without_the_needless(src, toks, (cst, &[]), guests.stack);
        as_read(src, bare.as_ref().map_or(toks, |it| &it.0), false)
    };
    let written = parsed(src)?;
    let sorted = crate::fmt::uses::in_one_form(src, &written.0, &written.1).and_then(|it| {
        let mut read = read(&it.text, &parsed(&it.text).ok()?);
        read.iter_mut().for_each(|t| t.at = it.back(t.at));
        Some(read)
    });
    Ok(sorted.unwrap_or_else(|| read(src, &written)))
}

/// [`term_as_read`] of the `use` tree at `at`. Refused: what [`use_tree_at`] refuses.
pub fn use_tree_as_read(
    src: &str,
    at: Span,
    stack: antt_terms::StackBudget,
) -> Result<Vec<TokenRead>, Refusal> {
    use_tree_at(src, at, stack)?;
    let toks = tokens_in_use_tree(src, at)?;
    let rooted = crate::token::rooted_in(src, at, toks.span(TokIx(0)));
    Ok(as_read(src, &toks, rooted))
}

/// [`term_as_read`] of the import line at `at`. Refused: what [`import_line_at`] refuses.
pub fn import_line_as_read(
    src: &str,
    at: Span,
    stack: antt_terms::StackBudget,
) -> Result<Vec<TokenRead>, Refusal> {
    import_line_at(src, at, stack)?;
    Ok(as_read(src, &tokens_in_import_line(src, at)?, false))
}

/// The list of `toks`, which have parsed. `rooted`: the lexer left a `package.` out of the first token.
fn as_read(src: &str, toks: &Tokens, rooted: bool) -> Vec<TokenRead> {
    let kind = |k: usize| toks.toks[k].kind;
    let after = |word, k: usize| k > 0 && kind(k - 1) == TokKind::Rw(word);
    let stays = |k: &usize| match kind(*k) {
        TokKind::Rw(Rw::Bar) => !after(Rw::LBrack, *k),
        TokKind::Comma if crate::fmt::ends_a_bare_list(toks, *k) => false,
        TokKind::Semi | TokKind::Comma => !kind(k + 1).closes_bracket(),
        other => other != TokKind::Eof,
    };
    let read = |k: usize| {
        let at = toks.toks[k].span;
        let text = crate::fmt::in_its_one_spelling(src, toks, TokIx(k as u32));
        let head = k - usize::from(k > 0 && kind(k - 1) == TokKind::LParen);
        let first = after(Rw::Use, head) || after(Rw::From, head);
        let rooted = (rooted && k == 0) || (first && crate::token::behind_package(src, at));
        let (kind, text) = match kind(k) {
            TokKind::VSep => (TokKind::Semi, ";".to_string()),
            other if rooted => (other, format!("package.{text}")),
            other => (other, text.into_owned()),
        };
        TokenRead { kind, text, at }
    };
    (0..toks.len()).filter(stays).map(read).collect()
}

/// Where the antt term that begins at byte `from` of `src` ends, for a host whose own text holds antt: the offset of the first
/// token that is written `until` and stands outside every bracket of antt's opened since `from` (`( )`, `{ }`, `[ ]`,
/// `{! !}`) and outside every use of `syntax`, which is in force throughout. antt's lexer reads the text. So antt's comments
/// and quoted texts are passed over, each use of syntax ends where its plug-in among `guests` says ([`Plugin::extent`]), and
/// `until` must stand there as a token of its own. A closer that meets an open bracket of another kind is refused, at that
/// bracket. What [`LexScope::antt`] gives a plug-in, from outside.
pub fn term_end(
    src: &str,
    from: usize,
    until: &str,
    syntax: &[SyntaxImport],
    guests: crate::token::Guests<'_>,
) -> Result<usize, Refusal> {
    if !Span::at(from.min(u32::MAX as usize)).holds_in(src) {
        return Err(Refusal::no_place(Span::at(from.min(u32::MAX as usize))));
    }
    Ok(crate::token::antt_end(src, from, until, syntax, guests)?)
}

fn uses(src: &str, toks: &Tokens) -> Vec<Use> {
    (toks.toks.windows(3))
        .filter(|w| w[0].kind == TokKind::SyntaxOpen)
        .map(|w| {
            let import = (toks.syntax.iter())
                .find(|s| s.opens(w[0].span.text(src)))
                .expect("the lexer read the opener off this list");
            Use {
                module: import.module.to_string(),
                path: import.path.clone(),
                export: import.export.to_string(),
                whole: w[0].span.join(w[2].span),
                body: w[1].span,
            }
        })
        .collect()
}

/// What an `import` that brings syntax is told when there is no plug-in for its module, `module` as the line names it: by the lexer, where the text uses the syntax, by the
/// checker and by the formatter alike. (Only the checker knows which module imports, and says so.)
pub(crate) fn not_registered(module: &str) -> crate::message::ImportRefused {
    crate::message::ImportRefused {
        written: module.to_string(),
        from: None,
        mounts: Default::default(),
        why: crate::message::WhyNot::NoPlugin {
            root: root_of(module).to_string(),
        },
    }
}

/// The refusal of a text whose header imports the syntax `import` from a module that has no plug-in: [`not_registered`]'s sentence, at the module's name on the line. (Out of line:
/// [`extent`] is called as deep as uses of syntax nest.)
#[cold]
#[inline(never)]
pub(crate) fn no_plugin_for(import: &SyntaxImport) -> crate::error::SyntaxError {
    crate::error::SyntaxError::finds(import.module_at, || {
        crate::matter::parse::Finding::NoPlugInForAnImportedSyntax {
            syntax: crate::token::imported(import),
            refused: Box::new(not_registered(&import.module)),
        }
    })
}

/// The first segment of a module's name.
fn root_of(module: &str) -> &str {
    module.split('.').next().unwrap_or(module)
}

// ------------------------------------------------------------------------------- the plug-in

/// What a host registers for one root. Every method takes `&self`, because
/// [`Plugin::build`] is called again while a call of it is under way ([`Scope::term`]): keep state
/// under a lock, and do not hold it across a call of [`Scope::term`]. Several threads may call at once, each for a module of its own but in [`Plugin::module`] and [`Plugin::tactics`] ([`crate::session::CheckOptions::places`]).
///
/// WHAT A PLUG-IN MAY GO BY. For a module that is loaded from the cache antt calls neither [`Plugin::build`] nor [`Plugin::fill`], and for one whose mark holds
/// ([`Plugin::mark`]) it may not call [`Plugin::module`] or [`Plugin::tactics`] either. So what they make may rest only on what a cached file is held to:
/// - the text, the names that a [`Bracket`] states, and the identity ([`PluginModule::identity`]);
/// - what a table says of a name that the plug-in asks it for ([`Filling::named`], [`Scope::export`]), found or not;
/// - all that a table says that antt hands over ([`ModuleExports`]: [`Filling::import`], [`Filling::imports`], [`Scope::exports`]), but for
///   [`ModuleExports::file`]. The cached file of the module in hand is then held to that whole table, and is made again whenever any name that it shows moves: so
///   ask by name wherever that will do. Where a lower step of a build has carried only a part of a module, and the part lacks names, "not found" and
///   taking the table, or one whose rows lead to it, stop the module in hand;
/// - a row's `name` and `kind` ([`Scope::global`], [`Filling::global`]), its implicit arguments ([`Filling::implicit_arguments`]) and level parameters ([`Filling::level_names`]), and whether an item has a field or a member;
/// - the prelude ([`Filling::prelude`]), and the module's own table so far ([`Filling::exports`]);
/// - which spellings mean nothing in a scope that it states ([`Filling::mean_nothing`]);
/// - whether two ids that it got in this call are equal;
/// - whether a group that it submitted in this call was admitted, which names were minted for it, and whether an `open` that defines nothing has a report. (Where a
///   limit of the run decided that, the module is made again under any other limit.)
/// - what the host handed over ([`Scope::handed`]): the list is `fill`'s own, so the identity vouches for it;
/// - that a term was refused ([`Scope::term`], [`Filling::term`]). (One refusal goes by the run and not by the text, that at the stack's limit, and a
///   plug-in cannot tell it from another: pass a refusal on where that will do.)
///
/// It may NOT rest on these five, which the cache does not hold. A plug-in that goes by one is served what it made before:
/// - a row's `site`, which moves with a comment line;
/// - the number of a [`GlobalId`] or of a file, or the order of two: they are numbers of this run;
/// - an id or an answer that it got in an EARLIER call, for this module or another, and kept in `&self`: a module's cached
///   file is held to what was asked in the call that made it, so ask again;
/// - the words or the place of a refusal that it drops;
/// - how a group was checked: whether it was installed from a record ([`Submitted::installed`]), and what its reports say of records, memory and the
///   clock ([`Submitted::reports`]).
pub trait Plugin: Send + Sync {
    /// The root it owns: one segment of a module name, `Rattle`. It is the name of a library, which the host's project lists
    /// with [`crate::project::Source::Plugin`] for its source, and every module of that library, `Rattle` and `Rattle.…`, is
    /// the plug-in's to supply. It must not change.
    fn root(&self) -> &str;

    /// One line that says which code this is: for whoever reports a verdict
    /// ([`Behind`]), for the words that lay a fault on the plug-in, and as the maker of the names
    /// that it generates.
    fn describe(&self) -> String;

    /// Whether the library under this root is at hand in this session. `false`: the host was not handed it, and has registered the plug-in
    /// only so that the root is a plug-in's. Only under such a root does a part from a directory below the cache stand for a module that
    /// [`Plugin::module`] refuses ([`crate::carried`]). Under a root that is at hand such a name is no module, whatever lies below.
    /// A plug-in that answers `false` makes no module: what it makes is not taken. A plug-in that wraps another passes this call on: the default would answer for it.
    /// The answer must not change: [`Plugins::new`] keeps it.
    fn at_hand(&self) -> bool {
        true
    }

    /// Whether a module of this library for which the check was not asked, and whose checked file lies in a directory below the cache, may stand as judged by the cache's own record.
    /// It is then not visited. Of its file the length and the seal are read in each run, so a module whose file is another by now, or is gone, is
    /// visited as ever; damage inside it is seen only when something needs the file. A plug-in that wraps another passes this call on.
    fn stands_below(&self) -> bool {
        false
    }

    /// The children of the module `name` (dotted, beginning with the root; the root itself is the library's root module):
    /// what the `mod` lines of a file's header say. A module is there because its parent declares it, and a child that is not
    /// `pub` can be named by its parent and the modules below that, and by nobody else: by a `use` line, by a path in a file's text,
    /// and by an import that is stated for a module ([`PluginModule::built`]). Of a path `Rattle.a.b.c` the module is the
    /// longest beginning to which children lead, step by step, from the root.
    ///
    /// `Some`: these are its children, all of them. (A `mod` line in its text is then allowed if the child can be had, and
    /// decides nothing.) `None`: read the `mod` lines of its text, as for a file; a module that is filled with groups then has
    /// no children. [`Child::among`] makes the answer from a plain list of modules that are open to all.
    ///
    /// A child's name is a name of its parent, so a module declares nothing of that spelling, and brings in nothing under it but that
    /// child.
    ///
    /// A name that has children and for which [`Plugin::module`] answers `Err` is a node with no text: paths
    /// go through it, and it has no names of its own. (Where a path asks it for one, that `Err` is shown too: it may say why a
    /// module could not be made.)
    ///
    /// It is asked for each module that a path goes through, and again when the module is checked, so it should be cheap. Its
    /// answer for a name must not change for as long as [`Plugin::module`]'s is kept.
    fn children(&self, name: &str) -> Option<Vec<Child>> {
        let _ = name;
        None
    }

    /// The module `name` (dotted, beginning with the root), or why there is none. It is asked for the modules that stated
    /// children lead to, but perhaps not for one whose mark holds ([`Plugin::mark`]). It is also asked for a name that is none: what a path gives below a node with no text, where that
    /// is not among the node's children, so that the reason shown is the plug-in's own; and, under a root that is not at hand
    /// ([`Plugin::at_hand`]), for a name of which a directory below the cache holds a part ([`crate::carried`]).
    ///
    /// The thread that checks asks at most once for each name through one resolver ([`WithPlugins`]): the answer is kept with what else the
    /// resolver has seen ([`crate::session::Modules::kept`]) until that is told to `forget`, or, over a resolver that keeps
    /// nothing, for as long as the [`WithPlugins`] lives. It must not change in that time. A check on several threads also asks ahead, from its other threads and
    /// beside any other method of the plug-in, also for a module that it then does not read or has asked for before.
    fn module(&self, name: &str) -> Result<PluginModule, String>;

    /// A MARK of the module `name`: by it a check leaves alone a module that it has judged before. It is asked in every check that goes by that record, so it should be cheap. `Some`: the very string that
    /// [`Plugin::module`] would state as [`PluginModule::identity`], with all that this promises. And since the module is then not asked for, equal marks mean, in one build of the program, that
    /// [`Plugin::module`] and [`Plugin::tactics`] give the same in all else too: the text, the imports and the `use` lines among it. [`Plugin::children`] is not under it, and goes on being
    /// asked. `None`, the default: the module is asked for, and hashed; so it must be for a module whose text the plug-in does not make.
    fn mark(&self, name: &str) -> Option<String> {
        let _ = name;
        None
    }

    /// The tactics that the module `name` exports beside what its text or its groups declare, each under its name there
    /// ([`crate::tactic`]). It is asked after [`Plugin::module`] has answered `Ok` for the name, and like that also ahead, on other threads and more than once: it must
    /// not change while that answer is kept. Each is `pub`, and is brought in,
    /// renamed, handed on and shadowed like any other name of the module. A name must be one that antt's text could declare,
    /// and none that the module declares; the shapes must be well made ([`crate::tactic::ill_shaped`]).
    ///
    /// What a tactic's code does is no part of the module's text, and not every key of the cache names the running program. So
    /// [`PluginModule::identity`] must change whenever what a tactic of the module gives for a call may change, as it must for
    /// [`Plugin::build`]. It is hashed, with [`Plugin::describe`], into each tactic's row, so that no cached verdict of a
    /// declaration that calls the tactic outlives it.
    fn tactics(&self, name: &str) -> Vec<NamedTactic> {
        let _ = name;
        Vec::new()
    }

    /// Where the body of the use that opens at `at` ends: the offset, in the one text, at which its closer
    /// starts. The lexer asks at each opener of the plug-in's syntax. As it stands here, the pair is counted
    /// ([`LexScope::pair`]), blind to everything else: a language that uses the delimiters itself wants its own. A plug-in that
    /// writes its own reads [`LexScope::text`] from [`Opening::from`] on, and where its text holds antt again asks antt where
    /// that ends ([`LexScope::antt`]). All that stands between is the plug-in's: nothing there is a comment or a quoted text of antt's.
    ///
    /// antt holds the answer to this: it lies in the text, at or after `at.from`, and the closer stands there. The answer may turn on the text from the opener to that closer and on nothing
    /// after it, nor on where in the text the use stands: where antt reads a stretch by itself ([`Scope::term`]),
    /// the text that it shows ends sooner, and the formatter asks about a text of its own making, the opener, the
    /// new body and the closer, to see that the body reads back as one. An `Err` is an error of the text, at a
    /// place at or after the opener.
    fn extent(&self, at: &Opening<'_>, cx: &mut LexScope<'_>) -> Result<usize, Refusal> {
        let _ = at;
        cx.pair()
    }

    /// The node that one use of a syntax export stands for. It is made with the public formers
    /// of [`Scope::group`], every place in it a range of [`Bracket::src`], and is elaborated where the
    /// use stands. A panic that comes out of a call of [`Scope`] or of a former must be let through: it
    /// leaves antt's state as it was in the middle of the work. `build` is written for every `'t`, so the
    /// plug-in can keep no name or variable in `&self`; one that somebody else is to bind goes by
    /// [`Group::hoist`].
    ///
    /// `build` may be called any number of times for one use, and any result, a refusal too, may be dropped: antt may scope-check a
    /// file's text once more, with nothing elaborated, to learn where its names lead. (It then lexes the text once more too, and asks
    /// [`Plugin::extent`] again.) So `build` must change nothing in the plug-in. On antt's
    /// side: a refusal from a call whose result is dropped is not reported. A call for a use in a text that a plug-in asked antt to
    /// read ([`Filling::term`], [`Scope::term`]) is made only while that request is under way. Each call for one use is handed the
    /// same [`Bracket`], and gets the same answers from [`Scope::exports`], [`Scope::export`] and [`Scope::handed`].
    /// Not so from [`Scope::term`]: every text that is elaborated is first scope-checked with nothing elaborated, and that
    /// reading refuses a term which names, by a path, a module that has not been fetched yet. The text is then read again with the module at hand.
    fn build<'t>(&self, at: &Bracket<'_>, cx: &mut Scope<'_, '_, 't>) -> Result<Node, Refusal>;

    /// The body of one use, formatted: what is to stand between the delimiters. It is for the
    /// plug-in to see that formatting its output again gives the same, and that what
    /// [`Plugin::build`] makes of it means the same. antt holds it to reading back as one body, and to nothing else: what the
    /// plug-in's language takes for a comment is the plug-in's to keep. Behind the opener `{` that asks for one thing that is easily
    /// missed: a body may not begin with `-` or `!`, since `{-` and `{!` are each one token of antt's. So of `quote { -x }` the space
    /// stays, and a formatter that trims its answer must put it back.
    /// The answer's further lines may begin at any column, even left of the text around the use.
    /// [`Bracket::file`] is `None` here: the formatter reads a text and knows no session.
    ///
    /// `format` may be called several times for one use, at the same place or another, and any answer may be dropped (to word a refusal, and to settle the shapes around a body of several lines). So it must change nothing in the plug-in.
    fn format(&self, at: &Bracket<'_>, cx: &mut FmtScope<'_>) -> Result<String, Refusal>;

    /// Submit the groups of the module `name`, for which [`Plugin::module`] answered
    /// [`PluginModule::built`]. `names` is a table over what the module's author wrote ([`Stretch`]), with no name in it yet. Called when the
    /// session comes to elaborate the module; in a check not at all where the module is taken from the cache, and never
    /// where one of the imports stated for it cannot be had. It may be called again for the same module: by a check that starts over, and by
    /// [`crate::session::print_modules`], which fills a module also where its cached file holds. Each call for one text, stated imports and
    /// identity is to submit the same groups, hints and all (but for comments, which only a print shows: [`Filling::comment`]). So what an earlier call left in `&self` must not change them: a count that runs on
    /// from fill to fill gives other generated names, and another print. And [`PluginModule::identity`] must change whenever the
    /// groups submitted here may change: whatever `fill` reads that is neither the module's text nor its stated
    /// imports is vouched for by the identity alone (and those too, if the plug-in states a mark). There is one exception, the front end's own code: a checked file must also name the running
    /// program's build id, so a host may leave its code out of the identity, if the conditions of docs/packaging.md §4.3a, "What a host may lean
    /// on", hold. A panic that comes out of a call of [`Filling`] must be let through, as for
    /// [`Plugin::build`]. An `Err` stops the module, as an error between
    /// two declarations stops a file: what was submitted stands, and nothing can import it. It may be kept, so the identity vouches for it as for the groups.
    fn fill<'t>(
        &self,
        name: &str,
        m: Filling<'_, 't>,
        names: NameTable<'_, 't>,
    ) -> Result<(), Refusal> {
        let _ = (m, names);
        let found = crate::matter::scope::Finding::PlugInDoesNotFill {
            module: crate::session::module_as_it_is_named(name),
            plugin: crate::session::as_it_calls_itself(&self.describe()),
        };
        Err(ScopeError::of(Span::default(), found).into())
    }

    /// Where the place `at` of the module `name` lies in a file that a reader can open: the file, and the
    /// bytes of it. `None`: nowhere. An editor is then given no place. For an item of a module that the plug-in fills, it is given the
    /// module's name and the item's whole name instead (`antt_ide::DefSite::Built`). `at` says the place in the plug-in's own terms
    /// ([`crate::session::Placed`]): its handle for what it built, or for a stretch with the bytes of that. Of a module that is a text, which the
    /// host's resolver has, it is bytes of the text, and `stated` is the path that the resolver stated with it. As it stands here, such a text
    /// is the stated file's own, so the place is the same bytes of that file, and what the plug-in built lies nowhere.
    /// [`crate::session::Placed::Nowhere`] stands for the module as a whole: the module's name on a `use` line leads there, and so does its name on
    /// the `mod` line that declares it, whether or not anything imports it.
    ///
    /// Only an editor's analysis asks ([`crate::ide`]), when the session is over: once for each distinct place in the
    /// module that one of its answers may name, whether the module was elaborated or loaded from the cache, and once more, as a whole, for a module that a `mod` line of
    /// the analyzed text declares. No verdict and nothing that is cached rests on the answer, and antt does not hold it to anything: a
    /// place past the file's end is shown as the file's end.
    fn place(
        &self,
        name: &str,
        stated: Option<&std::path::Path>,
        at: &crate::session::Placed,
    ) -> Option<(std::path::PathBuf, Span)> {
        use crate::session::Placed;
        let _ = name;
        let at = match at {
            Placed::Text(bytes) => Span::new(bytes.start as usize, bytes.end as usize),
            Placed::Nowhere => Span::default(),
            Placed::Host(_) | Placed::Written { .. } => return None,
        };
        Some((stated?.to_path_buf(), at))
    }
}

/// A module that a plug-in fills with groups ([`Plugin::fill`]): a part of what
/// [`crate::session::entry::Entry`] offers a front end for a module of its own, each method with the
/// signature that it has there. What opens and ends a module is left out, and what asks about the
/// whole run. antt makes the module's one [`NameTable`], over the buffer of the module's stretches ([`Stretch`]), and hands it to
/// [`Plugin::fill`] beside this. A table that the plug-in makes itself has another `'t`, and a call that is
/// passed it does not compile:
/// ```compile_fail,E0521
/// # use antt_elab::{names::{NameTable, branded}, plugin::Filling, span::Span};
/// # use antt_elab::session::entry::GuestScope;
/// fn fill<'t>(mut m: Filling<'_, 't>, mut names: NameTable<'_, 't>) {
///     branded(|brand| {
///         let mut own = NameTable::new("", brand);
///         let mut g = m.builder().group(&[], &[]);
///         m.term(&mut own, &mut g, Span::new(0, 0), &GuestScope::default());
///     });
/// }
/// ```
/// With the table that it is handed it does:
/// ```
/// # use antt_elab::{names::{NameTable, branded}, plugin::Filling, span::Span};
/// # use antt_elab::session::entry::GuestScope;
/// # fn fill<'t>(mut m: Filling<'_, 't>, mut names: NameTable<'_, 't>) {
/// #     branded(|brand| {
/// #         let mut own = NameTable::new("", brand);
/// #         let mut g = m.builder().group(&[], &[]);
/// m.term(&mut names, &mut g, Span::new(0, 0), &GuestScope::default());
/// #     });
/// # }
/// ```
pub struct Filling<'e, 't> {
    entry: &'e mut Entry<'t>,
    stretches: &'e [Laid],
    /// the buffer in which they lie
    buffer: &'e str,
}

impl<'e, 't> Filling<'e, 't> {
    /// The budget of the thread that fills the module. One that was measured on another thread says nothing here.
    pub fn stack(&self) -> antt_terms::StackBudget {
        self.entry.stack()
    }

    pub(crate) fn new(
        entry: &'e mut Entry<'t>,
        stretches: &'e [Laid],
        buffer: &'e str,
    ) -> Filling<'e, 't> {
        Filling {
            entry,
            stretches,
            buffer,
        }
    }

    /// The entry that serves the filling, for this crate's tests: they have antt's own scope checker fill a module, and that reads the
    /// entry's table of globals after each group (`tests/filled.rs`).
    #[cfg(test)]
    pub(crate) fn entry(&self) -> &Entry<'t> {
        self.entry
    }

    /// Where the `n`th of the module's stretches lies ([`BuiltModule::stretches`], counted from 0): the place to give antt for the whole of it. A
    /// part of it is so many bytes further on. Every place of the module's groups is a range of a stretch, or a ticket
    /// ([`crate::names::NameTable::place`]).
    ///
    /// # Panics
    /// If the module has no such stretch.
    pub fn stretch(&self, n: usize) -> Span {
        self.stretches[n].at
    }

    /// The bytes of the `n`th stretch, as the plug-in gave them ([`Stretch::bytes`]).
    ///
    /// # Panics
    /// If the module has no such stretch.
    pub fn written(&self, n: usize) -> &'e str {
        self.stretches[n].at.text(self.buffer)
    }

    /// [`Entry::builder`].
    pub fn builder(&self) -> crate::build::Builder<'t> {
        self.entry.builder()
    }

    /// [`Entry::submit`]. What the plug-in builds next is not to go by the holes and axioms that the reports find under the group: they are found anew
    /// in each run, and a cached file of this module is not dropped when they change.
    pub fn submit(&mut self, names: &NameTable<'_, 't>, group: &Built<'t>) -> Submitted<'t> {
        self.entry.submit(names, group)
    }

    /// [`Filling::submit`], for a caller that needs the names alone: the group's body may be checked later, on another thread. What became of the group is told
    /// in the module's report, and by [`Filling::is_admitted`] after [`Filling::settle`]. Until then, what is told of its row may change if the body is refused: build only uses of the row on it.
    pub fn submit_ahead(
        &mut self,
        names: &NameTable<'_, 't>,
        group: &Built<'t>,
    ) -> crate::session::entry::Minted<'t> {
        let it = self.entry.submit_so(names, group, false);
        crate::session::entry::Minted {
            minted: it.minted,
            generated: it.generated,
            refused: it.refused,
        }
    }

    /// Waits until all that was submitted ahead is admitted or refused.
    pub fn settle(&mut self, names: &NameTable<'_, 't>) {
        self.entry.settle(names)
    }

    /// [`Entry::comment`].
    pub fn comment(&mut self, words: &str) -> Result<(), Refusal> {
        self.entry.comment(words)
    }

    /// [`Entry::submit_refused`].
    pub fn submit_refused(
        &mut self,
        names: &NameTable<'_, 't>,
        declared: &[Declared<'t>],
        err: ScopeError,
    ) -> Submitted<'t> {
        self.entry.submit_refused(names, declared, err)
    }

    /// [`Entry::submit_refused_group`].
    pub fn submit_refused_group(
        &mut self,
        names: &NameTable<'_, 't>,
        begun: &crate::build::Group<'t>,
        declared: &[Declared<'t>],
        err: ScopeError,
    ) -> Submitted<'t> {
        self.entry.submit_refused_group(names, begun, declared, err)
    }

    /// [`Entry::term`]: the antt term written at `at` of the module's text.
    pub fn term(
        &mut self,
        names: &mut NameTable<'_, 't>,
        g: &mut crate::build::Group<'t>,
        at: Span,
        scope: &GuestScope<'t>,
    ) -> Result<Node, Refusal> {
        self.entry.term(names, g, at, scope)
    }

    /// [`Entry::mean_nothing`].
    pub fn mean_nothing(
        &mut self,
        names: &mut NameTable<'_, 't>,
        at: Span,
        scope: &GuestScope<'t>,
        spellings: &[Name],
    ) -> Result<Vec<bool>, Refusal> {
        self.entry.mean_nothing(names, at, scope, spellings)
    }

    /// [`Entry::prelude`].
    pub fn prelude(&self) -> &ModuleExports {
        self.entry.prelude()
    }

    /// [`Entry::named`], of the imports stated with the module: what `module` exports as `spelling`. The question is recorded, found or
    /// not: the module's cached file is held to what `module`'s table says of that spelling, and to nothing else of the table. So the
    /// file keeps its bytes while other names of `module` come, go and change. (But a table that has syntax counts whole, whatever is asked
    /// of it.)
    ///
    /// A stated import may be opened only now, which is why this, [`Filling::import`] and [`Filling::imports`] take `&mut self`.
    pub fn named(&mut self, module: &str, spelling: &Name) -> Vec<&crate::scope::Import> {
        self.entry.open_what_is_shut(Some(module));
        self.entry.named(module, spelling)
    }

    /// [`Entry::takes`]
    pub fn takes(&mut self, module: &str) -> Option<u32> {
        self.entry.open_what_is_shut(Some(module));
        self.entry.takes(module)
    }

    /// [`Entry::parameters_of`]
    pub fn parameters_of(&mut self, module: &str) -> Option<crate::ast::GlobalId> {
        self.entry.open_what_is_shut(Some(module));
        self.entry.parameters_of(module)
    }

    /// [`Entry::import`], of the imports stated with the module. The module's cached file is then held to ALL that this table says and
    /// to the tables that its rows lead into: it is made again whenever a name of `module` that the view shows comes, goes or changes, and, if `module` is a
    /// plug-in's, whenever its identity moves. (A step above holds it to less, if `module` was a part.) Call it only to go through a table. Whoever wants to know of one name asks [`Filling::named`].
    pub fn import(&mut self, module: &str) -> Option<&Result<Arc<ModuleExports>, String>> {
        self.entry.open_what_is_shut(Some(module));
        self.entry.import(module)
    }

    /// [`Entry::refused`], of the imports stated with the module.
    pub fn refused(&self, module: &str) -> Option<&crate::message::WhyNot> {
        self.entry.refused(module)
    }

    /// [`Entry::imports`], of the imports stated with the module. It counts as [`Filling::import`] of every one of them.
    pub fn imports(&mut self) -> &[(ImportLine, Result<Arc<ModuleExports>, String>)] {
        self.entry.open_what_is_shut(None);
        self.entry.imports()
    }

    /// [`Entry::field`]. The question is recorded, whatever the answer: the module's cached file is held to it. A field that is not `pub` is handed out
    /// too. A group that cites it is refused, unless the module is the record's own or stands below it.
    pub fn field(&self, record: GlobalId, name: &Name) -> Option<GlobalId> {
        self.entry.field(record, name)
    }

    /// [`Entry::exports`]: the module's whole table so far, the rows of private names among them (`public: false`), and the rows that its
    /// `use` lines brought. A row that denotes a module holds that module's table: the cached file is then held to all that each such
    /// table says, as for [`Filling::import`].
    pub fn exports(&self) -> ModuleExports {
        self.entry.exports_handed_over()
    }

    /// [`Entry::global`]. What [`Plugin::fill`] submits may rest on the row's `name` and `kind`, and not on its `site`, as for [`Scope::global`].
    pub fn global(&self, g: GlobalId) -> Option<&GlobalEntry> {
        self.entry.global(g)
    }

    /// [`Entry::is_admitted`]
    pub fn is_admitted(&self, g: GlobalId) -> bool {
        self.entry.is_admitted(g)
    }

    /// [`Entry::is_an_instance`]
    pub fn is_an_instance(&self, g: GlobalId) -> bool {
        self.entry.is_an_instance(g)
    }

    /// [`Entry::level_names`]
    pub fn level_names(&self, g: GlobalId) -> Option<&[String]> {
        self.entry.level_names(g)
    }

    /// [`Entry::levels_taken`]
    pub fn levels_taken(&self, g: GlobalId) -> u32 {
        self.entry.levels_taken(g)
    }

    /// [`Entry::implicit_arguments`]
    pub fn implicit_arguments(&self, g: GlobalId) -> Option<&[Option<ImplicitBinder>]> {
        self.entry.implicit_arguments(g)
    }
}

/// One module under a plug-in's root: what its plug-in builds of it, and what it states that no text says.
#[derive(Clone, Debug)]
pub struct PluginModule {
    /// `Some`: the plug-in builds the module. `None`: it does not. The module is then a text, like a file's, which the host's resolver
    /// has: the one that stands inside [`WithPlugins`] is asked for it by the module's name ([`crate::session::Modules::read`];
    /// [`crate::session::HeldTexts`] serves texts that a host holds). Its `use` lines say what it imports, and its `mod` lines what its
    /// children are, unless [`Plugin::children`] says that. A plug-in hands antt no source text. (For a node that
    /// has children and no text, [`Plugin::module`] answers `Err`, not this. So it does for every name where the library is not at hand:
    /// [`Plugin::at_hand`].)
    pub built: Option<BuiltModule>,
    /// its syntax exports, each a name that [`shape`] reads: `⟦◌⟧`, `quote {◌}`
    pub syntax: Vec<String>,
    /// Whatever the module's text does not say and its meaning rests on (a hash of the foreign source, say). It must
    /// change whenever one of these may change: what [`Plugin::build`] returns for a use of this module's syntax; where
    /// [`Plugin::extent`] says that such a use ends; the groups that [`Plugin::fill`] submits for this module, the handles under which it
    /// asks for their places, and those of the lines that are stated with the module ([`crate::names::NameTable::place`],
    /// [`BuiltImport::at`]: the module's checked file holds them); what a
    /// tactic of the module gives for a call ([`Plugin::tactics`]). Where antt loads a module from the cache, this one or
    /// one that uses it, it makes none of these calls for that module, so it cannot see such a change for itself. The
    /// identity is hashed with the text, into each tactic's row, and into the hash of the module's whole table. A cached file is held to
    /// that hash if its check asked anything of a table with syntax, or went through the table. So no such file, and no file of the module itself,
    /// outlives the identity. An importer that only asked a module WITHOUT syntax by name is not
    /// held to the identity. It is held to the rows and items that it read, each by a hash of its own, and its file stands while those do,
    /// whatever else was generated anew. In a program that has fixed its own build id, nothing else vouches for the plug-in's code
    /// (docs/packaging.md §4.3a, "A program that is linked anew finds the cache cold"; "What a host may lean on" has the other cases).
    pub identity: String,
    /// Of a text: its `use` lines serve that text alone, as a file's do. antt then hands the plug-in no table through them ([`Scope::exports`]), and a module that it fills, but for
    /// one below this module, cites nothing through them. So a line that the text does not use is warned of, and counts for nothing in the unfolding order.
    /// antt ignores it for a module that the plug-in builds, and does not ask it of a text that is handed in as the file to check. Where the text's library is at hand as a
    /// built part alone, no answer of the plug-in's is at hand, and a filled module may cite through the lines that the text uses.
    pub keeps_its_imports: bool,
}

impl PluginModule {
    /// The module of these fields. A host that makes one by this call, and not by a literal that names every field, is not broken when the type gets a field more.
    pub fn new(
        built: Option<BuiltModule>,
        syntax: Vec<String>,
        identity: impl Into<String>,
    ) -> PluginModule {
        PluginModule {
            built,
            syntax,
            identity: identity.into(),
            keeps_its_imports: false,
        }
    }
}

/// A module that its plug-in builds: groups of the surface builder ([`crate::build`]), which [`Plugin::fill`] submits when the session
/// comes to elaborate the module, and what is stated with them.
#[derive(Clone, Debug, Default)]
pub struct BuiltModule {
    /// What an author WROTE of the module, piece by piece: the terms that antt is to read ([`Filling::term`]), and the names that are written.
    /// All else that the plug-in builds stands in no text, at a ticket ([`crate::names::NameTable::place`]). Empty, if nothing was written.
    pub stretches: Vec<Stretch>,
    /// The modules that the groups may cite, each as an import line would write it. Each is held to what a `use` line of the module would be
    /// held to: the library's declared dependencies, and the tree of modules. They are stated here because the
    /// session orders its modules before it elaborates any. What such a module passes on by `pub use` may be cited too, whichever
    /// module declares it, with its constructors, fields and members: the declaring module need not be stated.
    pub imports: Vec<BuiltImport>,
    /// The `use` lines of the module, leaf by leaf: the names and modules that it brings into its own table, and with `pub`
    /// passes on. So a reader of the module cannot tell it from a text with those lines. They are read before
    /// [`Plugin::fill`] is called, and the first that is refused stops the module. A group that declares a name which one of
    /// them brings is refused, as in a text. The module that a line's path leads to counts as stated among `imports`, and so does each module that has a row through
    /// which the path goes down. A line that ends at a child of a row's module is to say that it brings a module ([`BuiltUse::of_form`]); else it is told that the module has no such name. What antt shows of a group that holds no term read for the
    /// plug-in writes an item by these lines, as of a text. A group that holds such a term goes by that term's scope ([`GuestScope`]), and the lines bring no name into that scope. (But an
    /// `instance` that they bring is a candidate for what such a term leaves out.)
    pub uses: Vec<BuiltUse>,
    /// The leaves of the `use` trees that the module's terms will be read with ([`GuestScope::uses`]), in any order, each once or more often. They are stated here because the session
    /// orders its modules before it elaborates any: the module that a leaf's path leads to counts as stated among `imports`, under its own name, also where the path comes to it through a row, or ends at one. Where a leaf brings a module, its path also serves as `module` in [`Filling::named`], written from the library's name on, not from a mount. They make no row of the module's table and bring nothing
    /// into any scope. Each is read once, by itself, before [`Plugin::fill`] is called, as it is read when a term comes with it, and the first that is refused stops the module, at the leaf's
    /// place: so a leaf with which no term comes is refused too. (What two leaves do to one another is seen where a term comes with both.) A leaf that comes with a term and is not
    /// stated here goes down to no child behind a row for which nothing was fetched: it is told that the row's module has no such name.
    pub reads: Vec<GuestUse>,
    /// How long the module takes to fill and check, as the length in bytes of a text that would take as long. A check on several threads begins the heaviest chains of
    /// modules first. It is a guess that moves the order of the work alone: no verdict, hash or file goes by it.
    pub work: usize,
}

/// One piece of an author's text ([`BuiltModule::stretches`]).
///
/// antt lays a module's stretches out in a buffer of its own, one after the other: between two a newline, and before each as many spaces as
/// its `column` says. So its lexer and its layout rule meet each stretch at the author's columns. [`Filling::stretch`] gives a stretch's range
/// in that buffer, and every place in a written text that the plug-in gives antt is a range of the buffer. The buffer is antt's, and a place in it
/// says nothing to a reader. [`crate::session::ModuleReport::placed`] says which stretch a place of a report lies in, by the plug-in's own
/// handle, and which bytes of that stretch. Where the WORDS of a refusal name a place, antt's own wording gives the buffer's line and column:
/// a host words such a refusal with [`crate::elab::error::ElabError::words_placing`], which hands it each place to say in its own way.
/// (A stretch of no bytes that begins the buffer has the place that stands for nowhere.)
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stretch {
    pub bytes: String,
    /// the column at which its first byte stood in the author's file, counted from 0, in characters: layout goes by columns. Behind a tab there is no such column: refuse that text.
    pub column: u32,
    /// the plug-in's own name for where it came from
    pub handle: Handle,
}

impl Stretch {
    /// A stretch whose first byte stood in the author's first column.
    pub fn at_the_margin(bytes: impl Into<String>, handle: Handle) -> Stretch {
        Stretch {
            bytes: bytes.into(),
            column: 0,
            handle,
        }
    }
}

/// A module that the groups of a built module may cite ([`BuiltModule::imports`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BuiltImport {
    /// the module's whole name, which meets no scope ([`ImportLine::module`])
    pub module: String,
    /// where a refusal of it is reported
    pub at: StatedAt,
}

impl BuiltImport {
    /// The import of these fields. A host that makes one by this call, and not by a literal that names every field, is not broken when the type gets a field more.
    pub fn new(module: impl Into<String>, at: impl Into<StatedAt>) -> BuiltImport {
        BuiltImport {
            module: module.into(),
            at: at.into(),
        }
    }
}

/// Where a line that is stated with a built module stands ([`BuiltImport::at`], [`BuiltUse::at`]). Of a refusal there
/// [`crate::session::ModuleReport::placed`] answers with the handle, or with the stretch's handle and the bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StatedAt {
    /// Nobody wrote the line: the plug-in's own name for the place.
    Host(Handle),
    /// An author wrote it: these bytes of the `stretch`th of the module's stretches ([`BuiltModule::stretches`], counted from 0), counted from that
    /// stretch's first byte.
    Written {
        stretch: usize,
        bytes: std::ops::Range<u32>,
    },
}

impl From<Handle> for StatedAt {
    fn from(handle: Handle) -> StatedAt {
        StatedAt::Host(handle)
    }
}

/// [`UseLine`], as a plug-in states it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BuiltUse {
    /// [`UseLine::path`]
    pub path: String,
    /// [`UseLine::rename`]
    pub rename: Option<Name>,
    /// [`UseLine::public`]
    pub public: bool,
    /// [`UseLine::unfoldable`]
    pub unfoldable: bool,
    /// where a refusal of it is reported
    pub at: StatedAt,
    /// [`UseLine::form`]
    pub form: Option<LeafForm>,
    /// [`UseLine::applied`]
    pub applied: Option<(usize, crate::ast::Passes)>,
}

impl BuiltUse {
    /// The line of these fields, which does not say its form ([`BuiltUse::of_form`]). A host that makes one by this call, and not by a literal that names every field, is not
    /// broken when the type gets a field more.
    pub fn new(
        path: impl Into<String>,
        rename: Option<Name>,
        public: bool,
        unfoldable: bool,
        at: impl Into<StatedAt>,
    ) -> BuiltUse {
        BuiltUse {
            path: path.into(),
            rename,
            public,
            unfoldable,
            at: at.into(),
            form: None,
            applied: None,
        }
    }

    /// [`UseLine::of_form`]
    pub fn of_form(self, form: LeafForm) -> BuiltUse {
        BuiltUse {
            form: Some(form),
            ..self
        }
    }
}

/// A tactic under the name by which a module exports it ([`Plugin::tactics`]).
#[derive(Clone)]
pub struct NamedTactic {
    pub name: String,
    pub code: std::sync::Arc<dyn crate::tactic::Tactic>,
}

impl std::fmt::Debug for NamedTactic {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{} {:?}", self.name, self.code.shapes())
    }
}

/// The same name for the very same value: the two point at one allocation.
impl PartialEq for NamedTactic {
    fn eq(&self, other: &NamedTactic) -> bool {
