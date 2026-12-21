// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `antt fmt` (spec §7.5): one canonical layout, no options, lines of at most [`WIDTH`] columns where a break can help. It runs on the CST, after layout
//! and parsing and before scope checking, so it formats files that do not type-check. Parentheses are never added; of a file, the tokens that [`brackets`] names are removed, `a ∷ b ∷ []` is written as a list ([`lists`]), and its `use` lines get one form ([`uses`]).
//!
//! After that the formatter is a printer over the *token stream*, so that no other token and no comment can be lost. Two tables steer it. The side table is filled from
//! the CST: which tokens start a block item and whether a blank line precedes it, which openers begin a separated group (cases and faces by `|`, record
//! fields by `;`, tuple components and lists by `,`) and which tokens start its items. The plan ([`plan`]) says where a line may be broken. It needs the
//! operators in scope, which the caller hands over ([`format_among`]). Where the writer broke a line decides only to which token a comment belongs.
//!
//! A separated group or a `do` takes several lines if it does not fit on one, or if it holds a body of imported syntax that is laid out over several.
//! So does a `do` behind such a body, on the line of its closer, unless the bracket around the `do` ends it: the plug-in chose where that line
//! begins, so the statements might stand at or left of the block around the `do`, and the lines after them might be read into the `do`'s block.
//! To find all that out, the text is laid out, and laid out again while a run meets a new such body or `do` (spec §7.5).
//!
//! The body of imported syntax (`crate::plugin`) is not antt's to lay out: its plug-in formats it,
//! and hands the antt that it finds inside back ([`FmtScope::term`]). A file that imports syntax is
//! formatted only with that plug-in ([`format_with`]).
//!
//! Guarantees (tested): parsing the output gives the same CST modulo trivia, spans, those tokens and that form, formatting is idempotent, and
//! texts that differ only in line breaks away from comments get one layout. Of a body these are its plug-in's to keep; antt guarantees only that it reads
//! back as one body, and that the layout around it is stable if the plug-in keeps its own layout.

use crate::cst::*;
use crate::error::{SyntaxError, SyntaxErrorKind};
use crate::matter::parse::NotReadBack;
use crate::message::Message;
use crate::plugin::{Bracket, Plugins, Refusal};
use crate::session::operators::Operator;
use crate::span::Span;
use crate::token::{Rw, SyntaxImport, TokIx, TokKind, Tokens, Trivium};
use std::borrow::Cow;

mod binders;
pub(crate) mod brackets;
pub(crate) mod lists;
mod plan;
pub(crate) mod uses;
pub use plan::WIDTH;
use plan::{Opens, Plan, Shape, Text};

/// Format a source file, with the operators that it declares itself and no others ([`format_among`]). Fails only if the file does not parse, is nested deeper than the
/// calling thread, whose budget `stack` is, can read ([`crate::parse_file`]), would have a line
/// indented by more than [`MAX_INDENT`] columns, or imports syntax ([`format_with`]).
pub fn format(src: &str, stack: antt_terms::StackBudget) -> Result<String, SyntaxError> {
    format_with(src, stack, &Plugins::default())
}

/// [`format`] with the host's plug-ins, each of which formats the bodies of its own syntax
/// ([`crate::plugin::Plugin::format`]). A file that imports syntax from a module that none of them
/// owns is refused, in the checker's words for the same import.
pub fn format_with(
    src: &str,
    stack: antt_terms::StackBudget,
    plugins: &Plugins,
) -> Result<String, SyntaxError> {
    let (toks, cst) = crate::parse_file_with(src, stack, plugins)?;
    format_cst_with(src, &toks, &cst, stack, plugins)
}

/// [`format_with`] of a text whose header brings these operators ([`crate::session::operators::brought`]). A line is broken at the loosest operator first, and only
/// the modules that declare them say which that is. `width` is [`WIDTH`], but in tests, which hold that a text has one layout however its lines were broken.
pub fn format_among(
    src: &str,
    stack: antt_terms::StackBudget,
    plugins: &Plugins,
    brought: &[Operator],
    width: usize,
) -> Result<String, SyntaxError> {
    let (toks, cst) = crate::parse_file_with(src, stack, plugins)?;
    laid_out_file(src, &toks, &cst, stack, plugins, brought, Some(width))
}

/// `src` with its imports in the forms that have no brackets ([`uses::with_no_brackets`]), then formatted by `laid` (operators, width) if that is given. `None`: the new text would
/// bring other names, have other comments, or be read otherwise in the rest, as where a block's column moves.
#[doc(hidden)]
pub fn with_the_new_imports(
    (src, own): (&str, Option<&str>),
    stack: antt_terms::StackBudget,
    plugins: &Plugins,
    laid: Option<(&[Operator], usize)>,
) -> Result<Option<String>, SyntaxError> {
    let (old, cst) = crate::parse_file_with(src, stack, plugins)?;
    let new = uses::with_no_brackets(src, &old, &cst, own);
    let read = crate::parse_file_with(&new.text, stack, plugins).ok();
    let holds = |it: &(Tokens, Cst)| {
        let brought = uses::brought_and_comments(&new.text, &it.0, &it.1);
        new.keeps_the_rest((src, &old), &it.0)
            && brought == uses::brought_and_comments(src, &old, &cst)
    };
    let Some((toks, cst)) = read.filter(holds) else {
        return Ok(None);
    };
    Ok(match laid {
        Some((brought, width)) => {
            laid_out_file(&new.text, &toks, &cst, stack, plugins, brought, Some(width)).ok()
        }
        None => Some(new.text),
    })
}

/// [`format`] of a file already parsed.
pub fn format_cst(
    src: &str,
    toks: &Tokens,
    cst: &Cst,
    stack: antt_terms::StackBudget,
) -> Result<String, SyntaxError> {
    format_cst_with(src, toks, cst, stack, &Plugins::default())
}

/// [`format_with`] of a file already parsed.
pub fn format_cst_with(
    src: &str,
    toks: &Tokens,
    cst: &Cst,
    stack: antt_terms::StackBudget,
    plugins: &Plugins,
) -> Result<String, SyntaxError> {
    laid_out_file(src, toks, cst, stack, plugins, &[], None)
}

fn laid_out_file(
    src: &str,
    toks: &Tokens,
    cst: &Cst,
    stack: antt_terms::StackBudget,
    plugins: &Plugins,
    brought: &[Operator],
    width: Option<usize>,
) -> Result<String, SyntaxError> {
    if let Some(s) = (toks.syntax.iter()).find(|s| plugins.of_module(&s.module).is_none()) {
        return Err(crate::plugin::no_plugin_for(s));
    }
    // (a refusal is told of the text as it was written)
    let sorted = uses::in_one_form(src, toks, cst).and_then(|it| {
        let (toks, cst) = crate::parse_file_with(&it.text, stack, plugins).ok()?;
        laid_out_as_ordered((&it.text, &toks, &cst), stack, plugins, brought, width).ok()
    });
    sorted.map_or_else(
        || laid_out_as_ordered((src, toks, cst), stack, plugins, brought, width),
        Ok,
    )
}

fn laid_out_as_ordered(
    (src, toks, cst): (&str, &Tokens, &Cst),
    stack: antt_terms::StackBudget,
    plugins: &Plugins,
    brought: &[Operator],
    width: Option<usize>,
) -> Result<String, SyntaxError> {
    let listed = lists::all_in_brackets((src, toks, cst), Some(brought), stack);
    let (toks, cst) = listed.as_ref().map_or((toks, cst), |it| (&it.0, &it.1));
    let bare = brackets::without_the_needless(src, toks, (cst, brought), stack);
    let (toks, cst) = bare.as_ref().map_or((toks, cst), |(toks, cst)| (toks, cst));
    with_its_lines_broken((src, toks, cst), stack, plugins, brought, width)
}

/// The text with every token where it stands.
pub(crate) fn with_its_lines_broken(
    (src, toks, cst): (&str, &Tokens, &Cst),
    stack: antt_terms::StackBudget,
    plugins: &Plugins,
    brought: &[Operator],
    width: Option<usize>,
) -> Result<String, SyntaxError> {
    let at = Place {
        column: 0,
        indent: 0,
    };
    let own = crate::session::operators::declared(src, toks, cst);
    let lines = Lines {
        brought: [&own, brought].concat(),
        width,
        ..Lines::default()
    };
    let walk = |a: &mut Annotator<'_>| a.decl_block(&cst.file);
    let out = settled(src, toks, cst, walk, plugins, stack, at, Text::File, &lines)?;
    Ok(if out.is_empty() { out } else { out + "\n" })
}

/// Where a piece of text that is formatted by itself will stand, in code points from 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Place {
    /// the column of its first character
    pub column: usize,
    /// the indentation of the line that its first character stands on (behind a body of several lines: of the line that the body began on)
    pub indent: usize,
}

/// antt as the GUEST of another formatter: the antt term written at `at`, a range of `src`, laid out
/// as it would be in a declaration indented by `place.indent`; if it begins its line, as a body that stands there under its `=`. The first line is not indented and the
/// last has no newline. `at` may begin and end with comments. What comes back begins with no space, but for one
/// before a first `--` comment where `place` is not its line's beginning: right behind `{` or a name, `--` begins none.
/// It may end in a `--` comment: write nothing behind it on that line. A comment on its own line after the last token
/// goes 4 past `place.indent`. Laid out again at the same place, the text does not change. `syntax` is what is in force there
/// ([`crate::session::entry::GuestScope::syntax`] makes it of leaves given as data). The mirror
/// of [`crate::plugin::Plugin::format`].
///
/// It takes time in proportion to the term and to the line that the term begins on, and not to `src`, unless it refuses; each body and each `do` may add one more layout of the term (spec §7.5).
/// A plug-in that lays out the antt in its bodies with this function, and not with [`FmtScope::term`], may double the time at each level.
pub fn format_term(
    src: &str,
    at: Span,
    syntax: &[SyntaxImport],
    plugins: &Plugins,
    place: Place,
    stack: antt_terms::StackBudget,
) -> Result<String, Refusal> {
    format_term_among(src, at, syntax, plugins, &[], place, WIDTH, stack)
}

/// [`format_term`] of a term in whose scope these operators are, in a text whose lines hold `width` columns. The operators' number adds to the time.
pub fn format_term_among(
    src: &str,
    at: Span,
    syntax: &[SyntaxImport],
    plugins: &Plugins,
    brought: &[Operator],
    place: Place,
    width: usize,
    stack: antt_terms::StackBudget,
) -> Result<String, Refusal> {
    // Lines are counted from the term's first: the layout pass asks only which tokens share a line. A map of `src`'s lines takes time in proportion to `src`, so it is made only to word
    // a refusal, which may name a line.
    let from_the_stretch = Lines {
        from_the_stretch: true,
        brought: brought.to_vec(),
        width: Some(width),
        ..Lines::default()
    };
    match format_term_in(src, at, syntax, plugins, place, stack, &from_the_stretch) {
        // (a plug-in may have put the words of a refusal into what it answered)
        Ok(laid_out) if !from_the_stretch.refused.get() => Ok(laid_out),
        _ => {
            let lines = Lines {
                brought: brought.to_vec(),
                width: Some(width),
                ..Lines::default()
            };
            format_term_in(src, at, syntax, plugins, place, stack, &lines)
        }
    }
}

/// [`format_term`] for what [`crate::plugin::use_tree_at`] reads: the tree of a `use` line written at `at`, a range of `src`, with its names in the order and the groups that
/// are written: on one line, or with its groups opened if it does not fit. The first line is not indented and the last has no newline. As for a term, `at` may begin and end with
/// comments, and what comes back may end in a `--` comment: write nothing behind it on that line. It goes by the tokens and judges no name: `a._.{x}`, which
/// [`crate::plugin::use_tree_at`] refuses, comes back as it is written.
pub fn format_use_tree(
    src: &str,
    at: Span,
    place: Place,
    width: usize,
    stack: antt_terms::StackBudget,
) -> Result<String, Refusal> {
    if !at.holds_in(src) {
        return Err(Refusal::no_place(at));
    }
    let lines = Lines {
        width: Some(width),
        ..Lines::default()
    };
    let plugins = Plugins::default();
    let laid_out = |map: Option<&crate::span::LineMap>| -> Result<String, Refusal> {
        let toks = crate::token::lex_use_tree(src, at, map)?;
        let line = crate::parse::parse_use_tree(src, &toks, stack)?;
        let ann = annotate(
            &toks,
            stack,
            |a| a.use_tree(&line, &line.tree),
            &Cst::default(),
        )?;
        let text = Text::UseTree;
        let mut printer = Printer::new(src, &toks, &ann, &plugins, stack, place, text, &lines);
        printer.rooted_tree = crate::token::rooted_in(src, at, toks.span(line.kw));
        Ok(printer.printed()?)
    };
    // (as in `format_term`: a map of `src`'s lines is made only to word a refusal)
    laid_out(None).or_else(|_| {
        let map = crate::span::LineMap::new(src);
        laid_out(Some(&map))
    })
}

/// [`format_use_tree`] for what [`crate::plugin::import_line_at`] reads: one whole import line, in the form that is written.
pub fn format_import_line(
    src: &str,
    at: Span,
    place: Place,
    width: usize,
    stack: antt_terms::StackBudget,
) -> Result<String, Refusal> {
    if !at.holds_in(src) {
        return Err(Refusal::no_place(at));
    }
    let lines = Lines {
        width: Some(width),
        ..Lines::default()
    };
    let plugins = Plugins::default();
    let laid_out = |map: Option<&crate::span::LineMap>| -> Result<String, Refusal> {
        let toks = crate::token::lex_import_line(src, at, map)?;
        let cst = crate::parse::parse_import_line(src, &toks, stack)?;
        let ann = annotate(&toks, stack, |a| a.decl(DeclId(0)), &cst)?;
        let text = Text::UseTree;
        Ok(Printer::new(src, &toks, &ann, &plugins, stack, place, text, &lines).printed()?)
    };
    laid_out(None).or_else(|_| laid_out(Some(&crate::span::LineMap::new(src))))
}

/// The `use` tree at `at` as a whole import line with no brackets, laid out by [`format_import_line`]: `from a.b use c` for `a.b.{c}`, `use a.b` for `a.b`. A tree that has no such form
/// (an inner group is empty or brings syntax) keeps its braces behind `use`. Refused: what [`format_use_tree`] refuses.
// TODO: delete this once every host's text has the new forms
pub fn import_line_of_a_tree(
    src: &str,
    at: Span,
    place: Place,
    width: usize,
    stack: antt_terms::StackBudget,
) -> Result<String, Refusal> {
    let old = format!("use {}", format_use_tree(src, at, place, width, stack)?);
    let read = |text: &str| -> Result<_, SyntaxError> {
        let toks = crate::token::lex_import_line(text, Span::new(0, text.len()), None)?;
        let cst = crate::parse::parse_import_line(text, &toks, stack)?;
        let brought = uses::brought_and_comments(text, &toks, &cst);
        Ok((
            uses::with_no_brackets(text, &toks, &cst, None).text,
            brought,
        ))
    };
    let at_the_tree = |e: Refusal| Refusal { at, ..e };
    let (new, brought) = read(&old).map_err(|e| at_the_tree(e.into()))?;
    let holds = read(&new).is_ok_and(|it| it.1 == brought);
    let line = if holds { new } else { old };
    format_import_line(&line, Span::new(0, line.len()), place, width, stack).map_err(at_the_tree)
}

/// What is made of the text once and shared by all that is formatted in it: its line map, made when first
/// needed, and what was learned of its bodies.
#[derive(Default)]
struct Lines {
    /// the operators that hold in all of the text: those that it declares for its module, and those that its header brings
    brought: Vec<Operator>,
    map: std::cell::OnceCell<crate::span::LineMap>,
    /// if set, no map is made: each term's tokens count their lines from the term's first ([`crate::token::lex_stretch_for_spans`])
    from_the_stretch: bool,
    /// a term was refused, the outermost or one inside a body
    refused: std::cell::Cell<bool>,
    /// where the bodies begin that came back from their plug-ins on several lines while a separated group or a `do` around them was
    /// being laid out on one ([`settled`]); and where a `do` stands whose block was being laid out on the last line of a body and was
    /// not ended by its bracket (of several that end together, the outermost: [`Around::astray`]). It is kept for the whole text: a term inside a body is laid out anew each time the body is,
    /// and if it learned this anew each time, the cost would double with each level of bodies in bodies
    grown: std::cell::RefCell<std::collections::BTreeSet<u32>>,
    /// how many columns a line may hold, if not [`WIDTH`]
    width: Option<usize>,
    /// the text is being laid out with no width, to fill `bodies`
    measuring: std::cell::Cell<bool>,
    /// by where a body begins: how wide its plug-in lays it out where lines have no width; `None` if it takes several lines even there
    bodies: std::cell::RefCell<crate::hash::Map<u32, Option<usize>>>,
}

/// Lays out what `walk` goes over, to stand at `at`, and again for as long as a run adds to [`Lines::grown`]: in a run that adds nothing, every shape was chosen by the one set,
/// and nothing proved a shape wrong. It ends, since the set only grows: after at most one run more than the text has bodies and `do`s, and within three runs if no body's number of lines turns on its place (spec §7.5). The first refusal that is met ends it.
/// A text that holds bodies has one run more, the first: with no width, to fill [`Lines::bodies`].
fn settled(
    src: &str,
    toks: &Tokens,
    cst: &Cst,
    walk: impl FnOnce(&mut Annotator<'_>),
    plugins: &Plugins,
    stack: antt_terms::StackBudget,
    at: Place,
    text: Text,
    lines: &Lines,
) -> Result<String, SyntaxError> {
    let mut ann = annotate(toks, stack, walk, cst)?;
    ann.operators = lines.brought.to_vec();
    let moved = with_signs_at_their_operands(src, toks, &ann, text, lines);
    let toks = moved.as_ref().unwrap_or(toks);
    let run = || loop {
        let noted = lines.grown.borrow().len();
        let mut printer = Printer::new(src, toks, &ann, plugins, stack, at, text, lines);
        printer.run();
        if lines.grown.borrow().len() == noted || printer.refused.is_some() {
            return printer.finished();
        }
    };
    let unmeasured = |t: &crate::token::Token| {
        t.kind == TokKind::SyntaxBody && !lines.bodies.borrow().contains_key(&t.span.start)
    };
    if !lines.measuring.get() && toks.toks.iter().any(unmeasured) {
        lines.measuring.set(true);
        let measured = run();
        lines.measuring.set(false);
        measured?;
    }
    run()
}

/// `toks`, with the comments that part a sign ([`Plan::signs`]) from its second operand by a line's end put before the sign. Those on the line of the first operand
/// trail it, as in `A → -- c`; the others lead the sign. `None` if there are no such comments.
fn with_signs_at_their_operands(
    src: &str,
    toks: &Tokens,
    ann: &Ann,
    text: Text,
    lines: &Lines,
) -> Option<Tokens> {
    let ends_a_line = |x: &Trivium| matches!(x, Trivium::Comment(at) if at.text(src).starts_with("--") || at.text(src).contains('\n'));
    let comment = |x: &Trivium| matches!(x, Trivium::Comment(_));
    let parted = |k: usize| {
        toks.trailing(TokIx(k as u32)).iter().any(ends_a_line)
            || toks.leading(TokIx(k as u32 + 1)).iter().any(comment)
    };
    let may_be_a_sign = |k: usize| {
        matches!(
            toks.toks[k].kind,
            TokKind::Name | TokKind::Rw(Rw::Arrow | Rw::Times)
        )
    };
    if !(1..toks.len().saturating_sub(1)).any(|k| may_be_a_sign(k) && parted(k)) {
        return None;
    }
    let plan = plan::plan(src, toks, ann, text, WIDTH, lines);
    let mut signs = plan.signs().iter().filter(|&&k| parted(k)).peekable();
    signs.peek()?;
    let mut moved = toks.clone();
    for &k in signs {
        let [before, sign, operand] = &mut moved.toks[k - 1..=k + 1] else {
            unreachable!("a sign stands between two tokens")
        };
        // (the trivia stand in the order of the text, so the ranges of neighbors touch)
        let between = &src[before.span.end as usize..sign.span.start as usize];
        if !before.kind.is_virtual() && !between.contains('\n') {
            (before.trailing.1, sign.leading.0) = (sign.trailing.1, sign.trailing.1);
        }
        let end = operand.leading.1;
        (sign.leading.1, sign.trailing, operand.leading) = (end, (end, end), (end, end));
    }
    Some(moved)
}

/// [`format_term`], with what is shared by all that is formatted in the text.
fn format_term_in(
    src: &str,
    at: Span,
    syntax: &[SyntaxImport],
    plugins: &Plugins,
    place: Place,
    stack: antt_terms::StackBudget,
    lines: &Lines,
) -> Result<String, Refusal> {
    let laid_out = || -> Result<String, Refusal> {
        if !at.holds_in(src) {
            return Err(Refusal::no_place(at));
        }
        if let Some(s) = syntax
            .iter()
            .find(|s| plugins.of_module(&s.module).is_none())
        {
            return Err(crate::plugin::no_plugin_for(s).into());
        }
        let guests = crate::token::Guests::new(plugins, stack);
        let toks = match lines.from_the_stretch {
            true => crate::token::lex_stretch_for_spans(src, at, syntax, guests)?,
            false => {
                let map = lines.map.get_or_init(|| crate::span::LineMap::new(src));
                crate::token::lex_stretch(src, at, syntax, map, guests)?
            }
        };
        let toks = crate::layout::layout_term(src, toks)?;
        let (cst, e) = crate::parse::parse_term(src, &toks, 0, stack)?;
        let walk = |a: &mut Annotator<'_>| a.expr(e);
        let text = Text::Term;
        Ok(settled(
            src, &toks, &cst, walk, plugins, stack, place, text, lines,
        )?)
    };
    laid_out().inspect_err(|_| lines.refused.set(true))
}

/// What [`crate::plugin::Plugin::format`] is handed: where the body will stand, and the way back to
/// antt's formatter.
pub struct FmtScope<'a> {
    src: &'a str,
    syntax: &'a [SyntaxImport],
    plugins: &'a Plugins,
    stack: antt_terms::StackBudget,
    place: Place,
    lines: &'a Lines,
}

impl FmtScope<'_> {
    /// Where the body's first character will stand.
    pub fn place(&self) -> Place {
        self.place
    }

    /// How many columns a line of the text may hold.
    pub fn width(&self) -> usize {
        self.lines.width.unwrap_or(WIDTH)
    }

    /// [`crate::plugin::LexScope::antt`], for a plug-in that finds its way through a body again: where the
    /// antt text that begins at `from` ends.
    pub fn antt(&self, from: usize, until: &str) -> Result<usize, Refusal> {
        if !Span::at(from.min(u32::MAX as usize)).holds_in(self.src) {
            return Err(Refusal::no_place(Span::at(from.min(u32::MAX as usize))));
        }
        let guests = crate::token::Guests::new(self.plugins, self.stack);
        Ok(crate::token::antt_end(
            self.src,
            from,
            until,
            self.syntax,
            guests,
        )?)
    }

    /// The antt term written at `at`, a range of the one text, formatted ([`format_term`]) to stand
    /// at `place`. It may hold uses of syntax again, for each of which
    /// [`crate::plugin::Plugin::format`] is called before this returns. What comes back may END in a `--`
    /// comment of the term's: whatever is then written on the same line would be a part of the comment.
    pub fn term(&mut self, at: Span, place: Place) -> Result<String, Refusal> {
        format_term_in(
            self.src,
            at,
            self.syntax,
            self.plugins,
            place,
            self.stack,
            self.lines,
        )
    }
}

// --------------------------------------------------------------------------- annotations

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Sep {
    Bar,
    Semi,
    Comma,
}

impl Sep {
    fn kind(self) -> TokKind {
        match self {
            Sep::Bar => TokKind::Rw(Rw::Bar),
            Sep::Semi => TokKind::Semi,
            Sep::Comma => TokKind::Comma,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(crate) struct GroupAnn {
    pub(crate) close: TokIx,
    pub(crate) sep: Option<Sep>,
    /// a space after the opener and before the closer (`[ ]`, `{! !}`, `record { f = e }`; an
    /// EMPTY brace group closes up: `record {}`)
    pub(crate) spaced: bool,
}

#[derive(Clone, Copy, Default, Debug)]
pub(crate) struct TokAnn {
    pub(crate) group: Option<GroupAnn>,
    /// first token of an item of the innermost separated group
    pub(crate) item_start: bool,
    /// last token of such an item, and whether the item is the group's last
    pub(crate) item_end: bool,
    pub(crate) last_item: bool,
    /// first token of a layout-block item that wants a blank line before it
    pub(crate) blank_before: bool,
    /// a closer whose group is `spaced`
    pub(crate) spaced_closer: bool,
    /// stands tight against the token before it: the `{` of a `use` line's group, `a.b.{c}`, or a projection, `(g x).f`
    pub(crate) glued: bool,
    /// no token of antt's: text that is written as it stands, whatever it holds ([`laid_out`])
    pub(crate) as_it_stands: bool,
    /// the `where` that ends the head of a `module`, `data` or `record` declaration
    pub(crate) ends_a_head: bool,
}

/// What the printer knows of each token beyond the token: the side table of a text's `Tokens`.
pub(crate) struct Ann {
    pub(crate) toks: Vec<TokAnn>,
    /// the operators that are in scope though the tokens do not declare them
    pub(crate) operators: Vec<Operator>,
}

/// Tokens that no text was lexed into, laid out as a file's are: for whoever makes the tokens of `src` and their side table itself
/// ([`crate::print`]). They begin with the virtual token that opens the body and end with the one that ends the text; the separators
/// of separated groups are left out. The lines are indented by `indent` more than a file's. With the text comes the byte at which
/// each token was written.
pub(crate) fn laid_out(
    src: &str,
    toks: &Tokens,
    ann: &Ann,
    indent: usize,
    stack: antt_terms::StackBudget,
) -> Result<(String, Vec<u32>), SyntaxError> {
    let (lines, plugins) = (Lines::default(), Plugins::default());
    let at = Place { column: 0, indent };
    let mut printer = Printer::new(src, toks, ann, &plugins, stack, at, Text::File, &lines);
    printer.run();
    match printer.refused.take() {
        Some(refused) => Err(refused),
        None => Ok((printer.out, printer.written_at)),
    }
}

/// The annotations of what `walk` goes over: a file's declarations, or one term.
fn annotate(
    toks: &Tokens,
    stack: antt_terms::StackBudget,
    walk: impl FnOnce(&mut Annotator<'_>),
    cst: &Cst,
) -> Result<Ann, SyntaxError> {
    stack.check_thread();
    let mut a = Annotator {
        cst,
        toks,
        ann: Ann {
            toks: vec![TokAnn::default(); toks.len()],
            operators: Vec::new(),
        },
        stack,
        too_deep: None,
    };
    walk(&mut a);
    match a.too_deep {
        None => Ok(a.ann),
        Some(t) => Err(SyntaxError::too_deep(toks.span(t), stack.bytes())),
    }
}

struct Annotator<'a> {
    cst: &'a Cst,
    toks: &'a Tokens,
    ann: Ann,
    stack: antt_terms::StackBudget,
    /// where the walk ran out of stack, if it did: it has gone no further down since
    too_deep: Option<TokIx>,
}

/// What a declaration is, for the blank-line rule between block items.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum DeclSort {
    Fixity,
    Sig,
    /// an `unfolding` line
    Line,
    Def,
    Import,
    Other,
}

/// Whether a line of the sort `c` follows one of the sort `p` with no blank line between them.
pub(crate) fn together(p: DeclSort, c: DeclSort) -> bool {
    p == DeclSort::Fixity
        || (p == DeclSort::Sig && c == DeclSort::Def)
        || (p == DeclSort::Sig && c == DeclSort::Line)
        || (p == DeclSort::Line && c == DeclSort::Def)
        || (p == DeclSort::Def && c == DeclSort::Def)
        || (p == DeclSort::Import && c == DeclSort::Import)
}

impl Annotator<'_> {
    fn group(&mut self, open: TokIx, close: TokIx, sep: Option<Sep>, spaced: bool) {
        self.ann.toks[open.ix()].group = Some(GroupAnn { close, sep, spaced });
        self.ann.toks[close.ix()].spaced_closer = spaced;
    }

    fn item(&mut self, first: TokIx, last: TokIx, is_last: bool) {
        self.ann.toks[first.ix()].item_start = true;
        self.ann.toks[last.ix()].item_end = true;
        self.ann.toks[last.ix()].last_item = is_last;
    }

    /// Called on entry to each recursive function of the walk, with the first token of what it was
    /// given: whether the walk has run out of stack, here or earlier.
    fn gives_out(&mut self, first: TokIx) -> bool {
        if self.too_deep.is_none() && self.stack.exhausted() {
            self.too_deep = Some(first);
        }
        self.too_deep.is_some()
    }

    fn sort(&self, mut d: DeclId) -> DeclSort {
        while let Decl::Marked { inner, .. } = self.cst.decl(d) {
            d = *inner;
        }
        match self.cst.decl(d) {
            Decl::Fixity(_) => DeclSort::Fixity,
            Decl::Sig { .. } => DeclSort::Sig,
            Decl::Unfolding { .. } => DeclSort::Line,
            Decl::Def { .. } => DeclSort::Def,
            Decl::Use(_) | Decl::Mod { .. } | Decl::Open(_) => DeclSort::Import,
            it if it.is_the_module_line() || self.cst.is_scanned(d) => DeclSort::Import,
            _ => DeclSort::Other,
        }
    }

    /// A block of declarations: one blank line between items, except that a fixity line, a
    /// signature and the clauses after it, and consecutive `use`, `mod` and `open` lines (in any mix) stay together. Every
    /// definition follows its signature, so consecutive clauses are one function's (an operator
    /// clause `zero + n = n` does not even begin with the function's name, so nothing better
    /// than adjacency is available before scope checking).
    fn decl_block(&mut self, items: &[DeclId]) {
        for (k, &d) in items.iter().enumerate() {
            // (the `module` line may be the text's first)
            if k > 0 && self.cst.first_of_a_decl(d) > self.cst.first_of_a_decl(items[0]) {
                let together = together(self.sort(items[k - 1]), self.sort(d));
                let first = self.cst.first_of_a_decl(d);
                self.ann.toks[first.ix()].blank_before = !together;
            }
            self.decl(d);
        }
    }

    /// A `use` line's tree: each group a comma group, one item per entry. (A `from` line has none.)
    fn use_tree(&mut self, line: &UseDecl, tree: &UseTree) {
        if line.from.is_some() || self.gives_out(tree.span_tokens().0) {
            return;
        }
        if let UseTree::Group {
            open, items, close, ..
        } = tree
        {
            self.group(*open, *close, Some(Sep::Comma), false);
            self.ann.toks[open.ix()].glued = true;
            for (k, it) in items.iter().enumerate() {
                let it = line.item(*it);
                let (first, last) = it.span_tokens();
                self.item(first, last, k + 1 == items.len());
                self.use_tree(line, it);
            }
        }
    }

    /// `use {a, b as c, f.d, f.{…}}` of an `open`: comma groups, one item per entry.
    fn using_list(&mut self, u: &UsingList) {
        let bare = u.open == u.kw;
        if !bare {
            self.group(u.open, u.close, Some(Sep::Comma), false);
        }
        for g in &u.groups {
            self.group(g.open, g.close, Some(Sep::Comma), false);
        }
        let toks = self.toks;
        let behind_a_dot = |t: TokIx| toks.kind(TokIx(t.0 - 1)) == TokKind::Dot;
        // (by token: whether it stands in braces)
        let (mut open, mut braced) = (0, Vec::new());
        for t in (u.open.0..=u.close.0).map(TokIx) {
            self.ann.toks[t.ix()].glued = behind_a_dot(t);
            braced.push(open > 0);
            open += i32::from(toks.kind(t) == TokKind::LBrace);
            open -= i32::from(toks.kind(t) == TokKind::RBrace);
        }
        let names = u.items.iter().map(|it| (it.name, it.local()));
        for (mut first, last) in names.chain(u.groups.iter().map(|g| (g.field, g.close))) {
            while behind_a_dot(first) {
                first = TokIx(first.0 - 2);
            }
            let closes = |ahead: u32| self.toks.kind(TokIx(last.0 + ahead)) == TokKind::RBrace;
            let after_a_comma = self.toks.kind(TokIx(last.0 + 1)) == TokKind::Comma && closes(2);
            let is_last = closes(1) || after_a_comma;
            if braced[first.ix() - u.open.ix()] {
                self.item(first, last, is_last);
            }
        }
    }

    fn decl(&mut self, d: DeclId) {
        if self.gives_out(self.cst.first_of_a_decl(d)) {
            return;
        }
        let (cst, mut d) = (self.cst, d);
        // (marks are followed by a loop)
        while let Decl::Marked { inner, .. } = cst.decl(d) {
            d = *inner;
        }
        match cst.decl(d) {
            Decl::Fixity(_) | Decl::Unfolding { .. } => {}
            Decl::Bundle { names, last, .. } => {
                if self.toks.kind(*last) == TokKind::RParen {
                    self.group(TokIx(names[0].0 - 1), *last, Some(Sep::Comma), false);
                    for (k, &name) in names.iter().enumerate() {
                        self.item(name, name, k + 1 == names.len());
                    }
                }
            }
            Decl::Use(u) => {
                if let Some(it) = &u.applied {
                    if it.open < cst.expr_toks(it.whole).0 {
                        self.group(it.open, it.close, None, false);
                    }
                    self.expr(it.whole);
                }
                self.use_tree(u, &u.tree)
            }
            Decl::Mod { .. } => {}
            Decl::Open(o) => {
                self.expr(o.value);
                self.using_list(&o.using);
            }
            Decl::Ruleset { list, .. } => self.expr(*list),
            Decl::Sig { levels, ty, .. } => {
                self.level_params(levels.as_ref());
                self.expr(*ty);
            }
            Decl::Def { lhs, body, wh, .. } => {
                self.expr(*lhs);
                self.expr(*body);
                if let Some(b) = wh {
                    self.decl_block(&b.items);
                }
            }
            Decl::Data(dd) => {
                self.ann.toks[dd.cons.kw.ix()].ends_a_head = true;
                self.level_params(dd.levels.as_ref());
                self.binders(&dd.params);
                self.expr(dd.ty);
                for c in &dd.cons.items {
                    match c {
                        ConDecl::Con { ty, .. } => self.expr(*ty),
                        ConDecl::Fixity(_) => {}
                    }
                }
            }
            Decl::Record(rd) => {
                self.ann.toks[rd.fields.kw.ix()].ends_a_head = true;
                self.level_params(rd.levels.as_ref());
                self.binders(&rd.params);
                self.expr(rd.ty);
                for f in &rd.fields.items {
                    match f {
                        FieldDecl::Field { ty, opened, .. } => {
                            self.expr(*ty);
                            let list = opened.as_ref().and_then(|line| line.list.as_ref());
                            list.into_iter().for_each(|list| self.using_list(list));
                        }
                        FieldDecl::Fixity(_) => {}
                    }
                }
            }
            Decl::Mutual(b) => self.decl_block(&b.items),
            Decl::Module {
                underscore,
                own,
                again,
                levels,
                params,
                body,
                ..
            } => {
                again.iter().for_each(|it| self.lam_binder(it));
                self.ann.toks[body.kw.ix()].ends_a_head = underscore.or(*own).is_some();
                self.level_params(levels.as_ref());
                self.binders(params);
                self.decl_block(&body.items);
                if let Some(first) = body.items.first().filter(|_| underscore.is_none()) {
                    self.ann.toks[cst.first_of_a_decl(*first).ix()].blank_before = true;
                }
            }
            Decl::Marked { .. } => unreachable!("followed at the head"),
        }
    }

    fn levels(&mut self, (open, close): (TokIx, TokIx), levels: &[Level]) {
        self.group(open, close, Some(Sep::Comma), false);
        for (k, l) in levels.iter().enumerate() {
            let (first, last) = level_toks(l);
            self.item(first, last, k + 1 == levels.len());
            self.level(l);
        }
    }

    fn level_params(&mut self, l: Option<&LevelParams>) {
        if let Some(l) = l {
            self.group(l.open, l.close, None, false);
            for bound in &l.bounds {
                if let Some((open, close)) = bound.parentheses {
                    self.group(open, close, None, false);
                }
                self.level(&bound.least);
            }
        }
    }

    fn typed_binder(&mut self, t: &TypedBinder) {
        self.group(t.open, t.close, None, false);
        self.expr(t.ty);
    }

    fn binders(&mut self, bs: &[Binder]) {
        for b in bs {
            match b {
                Binder::Typed(t) | Binder::Implicit(t) => self.typed_binder(t),
                Binder::Cof { open, cof, close } => {
                    self.group(*open, *close, None, true);
                    self.cof(cof);
                }
            }
        }
    }

    fn exprs(&mut self, es: &[ExprId]) {
        for &e in es {
            self.expr(e);
        }
    }

    /// A tuple, or a list.
    fn tuple(&mut self, open: TokIx, elems: &[ExprId], close: TokIx) {
        let a_list = self.toks.kind(open) != TokKind::LParen;
        self.group(open, close, Some(Sep::Comma), a_list);
        for (k, &e) in elems.iter().enumerate() {
            let (first, last) = self.cst.expr_toks(e);
            self.item(first, last, k + 1 == elems.len());
            self.expr(e);
        }
    }

    fn expr(&mut self, e: ExprId) {
        if self.gives_out(self.cst.expr_toks(e).0) {
            return;
        }
        let cst = self.cst;
        match cst.expr(e) {
            Expr::Seq(items) => {
                for it in items {
                    self.item_(it);
                }
            }
            Expr::Lam { binders, body, .. } => {
                for b in binders {
                    self.lam_binder(b);
                }
                self.expr(*body);
            }
            Expr::Let {
                lhs, ty, val, body, ..
            } => {
                self.let_head(lhs, ty, *val);
                self.expr(*body);
            }
            Expr::Unfold { body, .. } => self.expr(*body),
            Expr::Do(block) => {
                for s in &block.items {
                    match s {
                        Stmt::Bind { binder, val, .. } => {
                            self.lam_binder(binder);
                            self.expr(*val);
                        }
                        Stmt::Let { lhs, ty, val, .. } => self.let_head(lhs, ty, *val),
                        Stmt::Expr(e) => self.expr(*e),
                    }
                }
            }
            Expr::Pi { binders, cod, .. } => {
                self.binders(binders);
                self.expr(*cod);
            }
            Expr::Arrow { dom, cod, .. } => {
                self.expr(*dom);
                self.expr(*cod);
            }
        }
    }

    fn lam_binder(&mut self, b: &LamBinder) {
        match b {
            LamBinder::Name(_) | LamBinder::Underscore(_) => {}
            LamBinder::Implicit { open, close, .. } => self.group(*open, *close, None, false),
            LamBinder::Typed(t) => self.typed_binder(t),
            LamBinder::Tuple { open, elems, close } => self.tuple(*open, elems, *close),
            LamBinder::Record {
                open,
                fields,
                close,
                ..
            } => self.record_fields(*open, fields, *close),
            LamBinder::Annotated {
                open,
                pat,
                ty,
                close,
                ..
            } => {
                self.group(*open, *close, None, false);
                match pat {
                    AnnotatedPat::Tuple { open, elems, close } => self.tuple(*open, elems, *close),
                    AnnotatedPat::Record {
                        open,
                        fields,
                        close,
                        ..
                    } => self.record_fields(*open, fields, *close),
                }
                self.expr(*ty);
            }
        }
    }

    /// The braces of `record { … }`: a value's, a type's or a pattern's.
    fn record_fields(&mut self, open: TokIx, fields: &[RecField], close: TokIx) {
        self.group(open, close, Some(Sep::Semi), true);
        let rest = self.toks.rest_before(close);
        for (k, f) in fields.iter().enumerate() {
            let last = k + 1 == fields.len() && rest.is_none();
            self.item(f.name, self.cst.expr_toks(f.val).1, last);
            self.expr(f.val);
        }
        if let Some(rest) = rest {
            self.item(rest, rest, true);
        }
    }

    /// `let lhs (: A)? = e`
    fn let_head(&mut self, lhs: &LetLhs, ty: &Option<(TokIx, ExprId)>, val: ExprId) {
        match lhs {
            LetLhs::Name(_) | LetLhs::Instance(_) => {}
            LetLhs::Tuple { open, elems, close } => self.tuple(*open, elems, *close),
            LetLhs::Record {
                open,
                fields,
                close,
                ..
            } => self.record_fields(*open, fields, *close),
        }
        if let Some((_, t)) = ty {
            self.expr(*t);
        }
        self.expr(val);
    }

    fn item_(&mut self, it: &Item) {
        match it {
            Item::Name(_)
            | Item::QName(_)
            | Item::Numeral(_)
            | Item::Text(_)
            | Item::Underscore(_)
            | Item::Hole(_)
            | Item::Syntax { .. }
            | Item::Times(_)
            | Item::I(_)
            | Item::F(_) => {}
            Item::Proj(t) => self.ann.toks[t.ix()].glued = true,
            Item::HoleFilled { open, inner, close } => {
                self.group(*open, *close, None, true);
                if let Some(e) = inner {
                    self.expr(*e);
                }
            }
            Item::SigmaBinder { binder, .. } => self.typed_binder(binder),
            Item::Paren { open, inner, close }
            | Item::Action {
                open, inner, close, ..
            } => {
                self.group(*open, *close, None, false);
                self.expr(*inner);
            }
            Item::Tail(e) => self.expr(*e),
            Item::Tuple { open, elems, close } | Item::List { open, elems, close } => {
                self.tuple(*open, elems, *close)
            }
            Item::CofParen { open, cof, close } => {
                self.group(*open, *close, None, false);
                self.cof(cof);
            }
            Item::CofBrack { open, cof, close } => {
                self.group(*open, *close, None, true);
                self.cof(cof);
            }
            Item::Sys(s) => {
                self.group(s.open, s.close, Some(Sep::Bar), true);
                for (k, f) in s.faces.iter().enumerate() {
                    self.item(
                        cof_toks(&f.cof).0,
                        self.cst.expr_toks(f.body).1,
                        k + 1 == s.faces.len(),
                    );
                    self.cof(&f.cof);
                    self.expr(f.body);
                }
            }
            Item::NamedArg {
                open, val, close, ..
            } => {
                self.group(*open, *close, None, false);
                self.expr(*val);
            }
            Item::InstancePun { open, close, .. } => self.group(*open, *close, None, false),
            Item::Levels {
                open,
                levels,
                close,
            } => self.levels((*open, *close), levels),
            Item::RecordLit {
                open,
                fields,
                close,
                ..
            }
            | Item::RecTy {
                open,
                fields,
                close,
                ..
            } => self.record_fields(*open, fields, *close),
            Item::RecordUpdate {
                of,
                open,
                fields,
                close,
                ..
            } => {
                self.expr(*of);
                self.record_fields(*open, fields, *close);
            }
            Item::Type { level, .. } => self.level(level),
            Item::Coe {
                r, s, line, body, ..
            } => {
                self.exprs(&[*r, *s]);
                self.line(line);
                self.expr(*body);
            }
            Item::Hcom {
                r, s, cap, tubes, ..
            } => {
                self.exprs(&[*r, *s, *cap]);
                self.tubes(tubes);
            }
            Item::Com {
                r,
                s,
                line,
                cap,
                tubes,
                ..
            } => {
                self.exprs(&[*r, *s]);
                self.line(line);
                self.expr(*cap);
                self.tubes(tubes);
            }
            Item::Elim {
                scrut,
                motives,
                cases,
                ..
            } => {
                if let Some(s) = scrut {
                    self.expr(*s);
                }
                if let Some((_, ms)) = motives {
                    self.exprs(ms);
                }
                self.group(cases.open, cases.close, Some(Sep::Bar), true);
                for (k, c) in cases.cases.iter().enumerate() {
                    self.item(
                        self.cst.expr_toks(c.lhs).0,
                        self.cst.expr_toks(c.body).1,
                        k + 1 == cases.cases.len(),
                    );
                    self.expr(c.lhs);
                    self.expr(c.body);
                }
            }
        }
    }

    fn line(&mut self, l: &Line) {
