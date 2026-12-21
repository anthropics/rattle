// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What antt filled in: for each written `_` and each omitted implicit argument of a file, the
//! solution as an edit of the file's text, for `antt info`.
//!
//! EVERY EDIT IS CHECKED BEFORE IT IS GIVEN OUT. The text that [`source`] writes is a guess at what
//! a person would write; where it is inserted is worked out on the syntax tree. So the edited text
//! is elaborated again, here, and its kernel items are compared with the unedited file's
//! ([`tree`]). THE PROMISE of an [`Answer`]: all its edits, applied together to the text it was
//! asked about, give a text that this antt under these limits elaborates to the same statuses
//! and the same kernel items. Nothing is promised of some of them without the others. What cannot
//! be shown to keep the promise is declined, with a reason ([`Declined`]).

mod source;
pub mod tree;
mod whole_paths;

use crate::ast::{GlobalId, ImplicitBinder};
use crate::cst::{Cst, Decl, DeclId, Expr, Item};
use crate::elab::error::ElabErrorKind;
use crate::elab::{Blank, Filled, Gather, Global, KernelRef};
use crate::hash::{Map, Set};
use crate::scope::{ResKind, Resolution};
use crate::session::{self, CheckOptions, Checked, Status};
use crate::span::Span;
use crate::token::{TokIx, Tokens};
use antt_terms::syntax::{DefId, TmId};
use antt_text::names::{Made, Segment, bare, made_first, made_last, segments, where_bound};
pub(crate) use source::LONGEST;
use source::NameAs;

/// What to ask about.
pub struct Request<'a> {
    pub path: &'a std::path::Path,
    /// the file's text, which may be newer than the disk's
    pub text: &'a str,
    /// a byte offset: the blank there, the blanks of the application whose head is there, or those
    /// of the declaration whose name is there; `None`: every blank of the file
    pub at: Option<u32>,
    pub limits: antt_terms::store::Limits,
    /// the native extensions that every elaboration runs under
    pub natives: antt_terms::native::NativeSet,
    pub cache: Option<session::Cache>,
    /// the most elaborations of edited text, the closing ones apart: [`ROUNDS`], except in tests
    pub rounds: u32,
}

/// The fillings asked for, in source order.
#[derive(Debug)]
pub struct Answer {
    pub fillings: Vec<Filling>,
    /// what the fillings that have a text change in the text asked about, all together: by rising
    /// offset, none overlapping another. Besides the texts themselves: parentheses that one
    /// needs, `◌⊕◌ … (a) (b)` for `a ⊕ b`, and a `use` line for a name that the file does not bring in
    pub changes: Vec<Change>,
    /// why nothing could be said of the file at all
    pub stopped: Option<Stopped>,
    /// how many times the file was elaborated
    pub elaborations: u32,
    /// every panic of antt's own that those elaborations caught and went on from, each with the name of its module, in their order
    /// ([`session::Checked::all_caught`]). All but the first elaborate an edited text: a check of antt's that fails there has failed
    pub caught: Vec<(String, crate::report::Caught)>,
}

/// Why nothing could be said of a file.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Stopped {
    /// in words, after the line and column where there is a place
    pub why: String,
    /// a limit was met, or a bug stopped the check ([`crate::elab::error::ElabError::blames_antt`]), so antt could not tell;
    /// else the file is no module of a library, or does not parse, or something else in it stopped the check
    pub could_not_tell: bool,
}

/// One blank, and what stands for it.
#[derive(Clone, Debug)]
pub struct Filling {
    pub blank: Blank,
    /// the function or constructor whose argument was omitted; empty for a `_`
    pub of: String,
    /// the omitted argument's binder; its name is empty for a `_`
    pub binder: ImplicitBinder,
    /// the `_`, or the application
    pub at: Span,
    /// the byte to ask at for this blank and those of the same head ([`Request::at`]): the `_`, the
    /// head's name, or the operator between its operands; for a blank that has no place, its
    /// declaration's name
    pub ask: u32,
    /// what it was solved to, as source text, or why that is not given
    pub outcome: Result<String, Declined>,
}

/// At byte `offset` of the text asked about, take `delete` bytes out and put `insert` in.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Change {
    pub offset: u32,
    pub delete: u32,
    pub insert: String,
}

/// Why a blank gets no text.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Declined {
    /// there is no place in the text where it can be written; which case it is
    Place(&'static str),
    /// the solution names something that cannot be written at the blank; what
    Name(String),
    /// the solution has a form that [`source`] does not write, and the text that a goal would show does not serve; which form
    Form(&'static str),
    /// the text would be longer than [`source::LONGEST`]
    Long,
    /// its declaration is not admitted, so there is nothing to compare an edited text with
    Unadmitted(String, Status),
    /// nothing solved the metavariable that stands for it
    Unsolved,
    /// a resource limit was met in filling in its solution, in writing that as text or in elaborating
    /// the edited text; which, in words
    Limit(String),
    /// with the text written, the file is refused: the text, and the refusal's kind and words
    Refused(String, ElabErrorKind, String),
    /// with the text written, alone or with the answer's other texts, some status or kernel item of
    /// the file does not come back the same
    Differs,
    /// the answer's elaborations ran out before it was settled: [`Request::rounds`] of trial, or
    /// [`CLOSINGS`] of closing
    Budget,
}

impl Declined {
    /// The reason's name, for a program.
    pub fn kind(&self) -> &'static str {
        match self {
            Declined::Place(_) => "place",
            Declined::Name(_) => "name",
            Declined::Form(_) => "form",
            Declined::Long => "long",
            Declined::Unadmitted(..) => "unadmitted",
            Declined::Unsolved => "unsolved",
            Declined::Limit(_) => "limit",
            Declined::Refused(..) => "refused",
            Declined::Differs => "differs",
            Declined::Budget => "budget",
        }
    }

    /// The reason in words, for a reader who sees only them and the blank's place.
    pub fn why(&self) -> String {
        match self {
            Declined::Place(case) => format!("`antt info` can't write it in: {case}"),
            Declined::Name(which) => format!("it uses {which}"),
            Declined::Form(what) => {
                format!("it contains {what}, and `antt info` found no text for it that elaborates as before")
            },
            Declined::Long => format!("as text it is longer than {} bytes", source::LONGEST),
            Declined::Unadmitted(name, status) => format!(
                "{} is not admitted ({}{}), so an edit has nothing to be compared with; mend what `antt check` reports, or if that is a limit raise --step-limit",
                if name.is_empty() { "a declaration of the file".into() } else { format!("`{name}`") },
                status.name(),
                if *status == Status::Skipped { ": it uses a definition with a hole or an error" } else { "" }
            ),
            Declined::Unsolved => {
                "antt left it unsolved here, though the declaration checks; there is nothing to write"
                    .into()
            }
            Declined::Limit(words) => format!("a resource limit was met {words}"),
            Declined::Refused(text, _, words) => format!(
                "written as `{text}` it is refused (the file as it stands is not in doubt): {words}"
            ),
            Declined::Differs => {
                "with it written out the file does not elaborate as before; leave it as it is".into()
            }
            Declined::Budget => "it was not settled: this answer's trial elaborations ran out first; if you asked for more than this place, ask here alone".into(),
        }
    }

    /// antt's own words for refusing the text, if that is the reason.
    pub fn refusal(&self) -> Option<&str> {
        match self {
            Declined::Refused(_, _, words) => Some(words),
            _ => None,
        }
    }
}

/// The most elaborations of edited text for one answer, the closing ones apart.
pub const ROUNDS: u32 = 32;

/// The most closing elaborations: after them nothing is given out.
const CLOSINGS: u32 = 8;

/// The most edited texts that may fail to parse: after them what is on trial is given up.
const UNPARSED: u32 = 256;

/// Answer `req`.
pub fn answer(req: &Request<'_>) -> Answer {
    answer_in(req, &session::Held::new(false))
}

/// [`answer`], in the session that is `held`.
pub fn answer_in(req: &Request<'_>, held: &session::Held) -> Answer {
    req.limits.stack.check_thread();
    let mut runs = Runs {
        req,
        held,
        count: 0,
        caught: Vec::new(),
        by_records: false,
    };
    // (by whichever way the answer ends, it has what its runs caught)
    let answer = answer_by(req, &mut runs);
    Answer {
        caught: runs.caught,
        ..answer
    }
}

/// The text of the declarations that touch `at`; or `at`, unless it lies in a line that binds or gives terms to those below it, which has its types from each of them.
/// With it, all the places that have types.
pub(crate) fn groups_at(
    text: &str,
    at: Span,
    stack: antt_terms::StackBudget,
) -> Option<(Option<Span>, Vec<Span>)> {
    let (toks, cst) = crate::parse_file(text, stack).ok()?;
    let syntax = Syntax::of(text, &toks, &cst);
    let touch = |it: &Span| it.start <= at.end && at.start < it.end;
    let regions = || syntax.regions.all.iter();
    let owners = Vec::from_iter(regions().filter(|it| touch(&it.0)).map(|it| &it.1));
    let for_all = |(d, it): (DeclId, &Decl)| match it {
        Decl::Module { kw, body, .. } => Some(toks.span(*kw).join(toks.span(body.kw))),
        Decl::Use(line) if line.applied.is_none() => None,
        Decl::Use(_) | Decl::Open(_) => Some(syntax.decl_span(d)),
        _ => None,
    };
    let mut all = Vec::from_iter((0..).map(DeclId).zip(&cst.decls).filter_map(for_all));
    let alone = (!owners.is_empty() || !all.iter().any(touch)).then(|| {
        let theirs = regions().filter(|it| owners.contains(&&it.1));
        theirs.fold(at, |all, it| all.join(it.0))
    });
    all.extend(regions().map(|it| it.0));
    Some((alone, all))
}

/// [`answer`], but for [`Answer::caught`], which is left in `runs`.
fn answer_by(req: &Request<'_>, runs: &mut Runs<'_, '_>) -> Answer {
    let stopped = |why: String, could_not_tell: bool, count: u32| Answer {
        fillings: Vec::new(),
        changes: Vec::new(),
        stopped: Some(Stopped {
            why,
            could_not_tell,
        }),
        elaborations: count,
        caught: Vec::new(),
    };
    // (a file that is no module of a library is not checked, whatever its text holds)
    if let Err(why) = crate::session::resolver_for(req.path, req.limits.stack) {
        return stopped(placed(req.text, Span { start: 0, end: 0 }, &why), false, 0);
    }
    let (toks, cst) = match crate::parse_file(req.text, req.limits.stack) {
        Ok(parsed) => parsed,
        Err(e) => {
            let at_a_limit = e.kind == crate::error::SyntaxErrorKind::ResourceLimit;
            return stopped(
                placed(req.text, e.span, &e.message.finding()),
                at_a_limit,
                0,
            );
        }
    };
    let syntax = Syntax::of(req.text, &toks, &cst);
    // (asked at a place that is neither a `_` nor a name: nothing is elaborated for it)
    if req.at.is_some_and(|at| !syntax.may_hold_a_blank(at)) {
        return Answer {
            fillings: Vec::new(),
            changes: Vec::new(),
            stopped: None,
            elaborations: 0,
            caught: Vec::new(),
        };
    }
    let what = Gather::Fillings(syntax.asked_about(req.at));
    let owner = req.at.and_then(|at| syntax.owner(at));
    runs.by_records = owner.is_some();
    let mut base = match runs.check(req.text, what) {
        Ok(c) => c,
        // (the session was refused, or a limit was met outside any task)
        Err(why) => return stopped(why, true, runs.count),
    };
    if let Some(e) = &base.stopped {
        return stopped(
            placed(req.text, e.span, &e.words()),
            e.at_a_limit() || e.blames_antt(),
            runs.count,
        );
    }
    // (the other declarations may have come from their records)
    (base.filled).retain(|it| owner.is_none() || syntax.owner(it.site.start) == owner);
    let before = World::of(&base);
    let Rows {
        by_item: rows,
        by_number,
        by_name: rows_by_name,
        by_site,
        shared,
    } = rows_of(&base);
    // What to write before the declared name of another file's item: a qualifier of the file's header. It is read from the list of the header's
    // spellings that printed terms use (`antt_text::show::Home::texts`), so it may stand for a module that passes the
    // item on. A declared name that holds a dot (a field's `R.f`, a member's `C.encode`) is looked up by what it begins with: `Q.R` gives `Q`.
    // TODO: the names that pass levels alone, `Ways::at_levels_to`
    // (An item has one spelling in all texts of the answer: so none whose first name a named block takes.)
    let inside = toks.in_blocks.get().into_iter().flat_map(|it| &**it);
    let inside = inside.filter_map(|it| Some(it.1.trim_end().rsplit_once('.')?.1));
    let inside = crate::hash::TextSet::from_iter(inside);
    let free = |text: &&str| !inside.contains(antt_text::show::first_name(text));
    let by_a_qualifier = |g: &Global| -> Option<String> {
        let home = base.modules.iter().find(|m| m.file == g.site.file)?;
        let head = g.name.split_once('.').map_or(&*g.name, |(head, _)| head);
        let whole = format!("{}.{head}", home.name);
        (base.table.home.texts(&whole).filter(free))
            .find_map(|text| Some(text.strip_suffix(head)?.strip_suffix('.')?.to_string()))
    };
    // Or, for a constructor, its data type as the header writes it: `Q.N`, or `N` where the header brings the type alone. The header gives no spelling
    // for a constructor whose spelling another constructor of its module shares, and `N.c` is read for every constructor.
    #[allow(
        clippy::disallowed_methods,
        reason = "read after the end, never inside a group's elaboration"
    )]
    let qualifier = |g: &Global| -> Option<String> {
        by_a_qualifier(g).or_else(|| {
            let KernelRef::Con(c) = g.kernel else {
                return None;
            };
            base.modules.iter().find(|m| m.file == g.site.file)?;
            let data = base.globals.data(c.data)?;
            let sort = &data.sorts[data.con(c).sort as usize].name;
            base.table.home.texts(sort).find(free).map(str::to_string)
        })
    };
    // (No edit adds a `use` line: that would reach what is not compared, such as declarations that are not admitted and the file's child modules.)
    let paths = whole_paths::WholePaths::of(req, &toks, &cst, &base.table.home.mounts);
    let whole = |g: &Global| -> Option<String> {
        let home = base.modules.iter().find(|m| m.file == g.site.file)?;
        (!g.private).then(|| paths.to(&home.name, &g.name))
    };
    // (no probe: a leaf is one level deep. `fillings/source.rs` probes at every node before it asks for
    // one, and the margin below that probe covers it. A probe here could unwind where nothing catches it)
    let leaf = |t: antt_terms::syntax::TmId, levels: &[std::sync::Arc<str>]| {
        antt_text::print::Printer::of(&base.globals, antt_terms::StackBudget::UNLIMITED)
            .with_level_names(levels.to_vec())
            .term(&[], t)
    };
    #[allow(
        clippy::disallowed_methods,
        reason = "read after the end, never inside a group's elaboration"
    )]
    let parameters =
        |c: antt_terms::syntax::ConRef| base.globals.data(c.data).map_or(0, |d| d.params.len());
    #[allow(
        clippy::disallowed_methods,
        clippy::disallowed_fields,
        reason = "read after the end, never inside a group's elaboration"
    )]
    let twin = |d: antt_terms::syntax::DefId| {
        let h = crate::elab::twin::wrapper_name(&base.globals.def(d)?.name)?;
        let h = base.globals.lookup(h)?;
        let body = base.globals.def(h)?.body.term()?;
        Some((
            h,
            crate::elab::twin::wrapper_of(base.globals.terms(), body)?,
        ))
    };
    // (a name that another row has too may mean that one: written qualified from the first, unless the file has it by that name)
    let (mut name_as, mut doubtful) = (Map::default(), Set::default());
    for (g, plain) in shared {
        doubtful.insert(source::key(g));
        // (not behind its data type from the first: the declared name is tried before that)
        if !plain && by_a_qualifier(g).is_some() {
            name_as.insert(source::key(g), NameAs::Qualified);
        }
    }
    let names = source::Names {
        terms: base.globals.terms(),
        rows,
        qualifier: &qualifier,
        whole: &whole,
        leaf: &leaf,
        parameters: &parameters,
        twin: &twin,
        no_value: crate::session::names_a_module(&base.table),
        name_as: std::cell::RefCell::new(name_as),
        doubtful,
        stack: req.limits.stack,
    };
    let mut blanks = Blanks::new(
        req,
        (names, by_site),
        &base,
        (&by_number, &rows_by_name),
        &syntax,
        &before,
    );
    blanks.settle(runs, &syntax, &before);
    let (fillings, changes) = blanks.finish(&syntax);
    #[cfg(antt_second_reading)]
    crate::second_reading::twin(&base, &fillings, || {
        runs.check(&edited(req.text, &changes), Gather::Names)
    });
    Answer {
        fillings,
        changes,
        stopped: None,
        elaborations: runs.count,
        caught: Vec::new(),
    }
}

#[allow(
    clippy::disallowed_methods,
    reason = "read after the end, never inside a group's elaboration"
)]
fn rows_of(c: &Checked) -> Rows<'_> {
    use {antt_terms::syntax::Tm, std::collections::BTreeSet};
    let mut rows = Rows {
        by_item: Map::default(),
        by_number: Map::default(),
        by_name: Map::default(),
        by_site: Map::default(),
        shared: Vec::new(),
    };
    let homes: Map<_, _> = c.modules.iter().map(|m| (m.file, &m.name)).collect();
    let brought = (c.names_of_the_header.iter()).filter_map(|it| Some((it.item?, &*it.spelling)));
    let brought: Set<_> = brought.collect();
    let mut named = BTreeSet::from_iter(c.resolutions.iter().filter_map(|it| it.item));
    named.extend(c.names_of_the_header.iter().filter_map(|it| it.item));
    named.extend(c.filled.iter().filter_map(|it| it.head));
    let solutions = Vec::from_iter(c.filled.iter().filter_map(|it| it.solution));
    c.globals.terms().for_each_reachable(&solutions, |_, node| {
        let forms = |d| [KernelRef::Def(d), KernelRef::Field(d), KernelRef::Sealed(d)];
        let long = |d| {
            c.globals
                .lookup(crate::elab::twin::wrapper_name(&c.globals.def(d)?.name)?)
        };
        let mut row = |it: &[KernelRef]| named.extend(c.table.row_that_is(it).map(|it| it.0));
        match node {
            Tm::Def(d, _) => [d].into_iter().chain(long(d)).for_each(|d| row(&forms(d))),
            Tm::DataTy(s, _) | Tm::Elim(s, _) => row(&[KernelRef::Sort(s)]),
            Tm::Con(it, _) | Tm::PathCon(it, _) => row(&[KernelRef::Con(it)]),
            Tm::RecordTy(r, _) => row(&[KernelRef::Record(r)]),
            _ => {}
        }
    });
    // (its own and the built-in ones; in an order that does not go by the session, the file's own last)
    let of_no_import = |it: &(GlobalId, &Global)| !homes.contains_key(&it.1.site.file);
    let others = (named.into_iter()).filter_map(|it| Some((it, c.table.filled(it)?)));
    let others = others.filter(|it| !of_no_import(it));
    let mut all =
        Vec::from_iter((c.table.rows_with(Some(c.file)).filter(of_no_import)).chain(others));
    all.sort_by_key(|(_, g)| {
        (
            g.site.file == c.file,
            homes.get(&g.site.file),
            g.site.span.start,
        )
    });
    let mut met: Map<&str, u32> = Map::default();
    (all.iter()).for_each(|(_, g)| *met.entry(g.name.as_str()).or_default() += 1);
    for (number, g) in all {
        rows.by_number.insert(number, g);
        rows.by_site.entry(site_of(c, g)).or_default().push(g);
        if g.kernel != KernelRef::Unadmitted {
            rows.by_item.insert(g.kernel, g);
        }
        rows.by_name.insert(g.name.as_str(), g);
        if met[g.name.as_str()] > 1 {
            let plain = g.site.file == c.file || brought.contains(&(number, g.name.as_str()));
            rows.shared.push((g, plain));
        }
    }
    rows
}

/// Where `g` is declared, as the resolutions of `c` say it.
fn site_of(c: &Checked, g: &Global) -> (crate::scope::FileId, u32) {
    match g.site.file == c.file {
        true => (crate::scope::FileId(0), g.site.span.start),
        false => (g.site.file, g.site.span.start),
    }
}

/// The kernel's name for `item`. The types and constructors of one data declaration go by one name.
#[allow(
    clippy::disallowed_methods,
    reason = "read after the end, never inside a group's elaboration"
)]
fn kernel_name(c: &Checked, item: KernelRef) -> Option<std::sync::Arc<str>> {
    let data = |id| Some(c.globals.data(id)?.sorts.first()?.name.clone());
    match item {
        KernelRef::Def(d) | KernelRef::Sealed(d) | KernelRef::Field(d) => {
            Some(c.globals.def(d)?.name.clone())
        }
        KernelRef::Sort(s) => data(s.data),
        KernelRef::Con(con) => data(con.data),
        KernelRef::Record(r) => Some(c.globals.record(r)?.name.clone()),
        _ => None,
    }
}

/// The term that a `use` or `open` line of the file gives, if `d` is the definition that antt made of it.
#[allow(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "read after the end, never inside a group's elaboration"
)]
fn given_by_a_line(c: &Checked, d: DefId) -> Option<TmId> {
    use antt_terms::globals::{DefBody, ItemRef};
    let def = c.globals.def(d).filter(|_| c.made(ItemRef::Def(d)))?;
    let made = segments(&def.name).any(|it| it == Segment::Made(Made::Generated));
    match def.body {
        DefBody::Checked(t) if made && bare(&def.name) != crate::scope::PARAMETERS => Some(t),
        _ => None,
    }
}

/// Rows by where they are declared.
type BySite<'c> = Map<(crate::scope::FileId, u32), Vec<&'c Global>>;

/// The elaborator's rows, of what the file declares, names or sees, and of what was filled in: the same whatever else the session has opened.
struct Rows<'c> {
    /// by the kernel item each stands for
    by_item: Map<KernelRef, &'c Global>,
    by_number: Map<GlobalId, &'c Global>,
    /// by declared name: the last row of the name
    by_name: Map<&'c str, &'c Global>,
    by_site: BySite<'c>,
    /// those whose declared name another row has too, and whether the file has them by that name
    shared: Vec<(&'c Global, bool)>,
}

/// `message` after the line and column of `at` in `text`.
fn placed(text: &str, at: Span, message: &str) -> String {
    let (line, column) = crate::span::LineMap::new(text).line_col(text, at.start);
    format!("{line}:{column}: {message}")
}

/// `text` with `changes` made ([`Answer::changes`]).
pub fn edited(text: &str, changes: &[Change]) -> String {
    let (mut out, mut from) = (String::with_capacity(text.len()), 0);
    for c in changes {
        out.push_str(&text[from..c.offset as usize]);
        out.push_str(&c.insert);
        from = (c.offset + c.delete) as usize;
    }
    out.push_str(&text[from..]);
    out
}

/// The elaborations of one answer.
struct Runs<'r, 'a> {
    req: &'r Request<'a>,
    held: &'r session::Held,
    count: u32,
    /// [`Answer::caught`], so far
    caught: Vec<(String, crate::report::Caught)>,
    /// one declaration is asked about, so the others may come from the file's records
    by_records: bool,
}

impl Runs<'_, '_> {
    /// No run writes a record of the file into the cache. Over a cache the imports are opened by need, as in an editor's check.
    fn check(&mut self, text: &str, what: Gather) -> Result<Checked, String> {
        self.count += 1;
        let opts = CheckOptions {
            record_info: false,
            implicits_shown: false,
            no_advice: false,
            for_a_report: false,
            folds: None,
            heads: None,
            parts_of_the_goal: Vec::new(),
            whole_types: None,
            types_within: None,
            computed_types: false,
            normal_form_of: None,
            limits: self.req.limits,
            allow_holes: false,
            interfaces: crate::interface::Taken::Mounted,
            natives: self.req.natives,
            axioms: Default::default(),
            cache: self.req.cache.clone(),
            cache_below: Vec::new(),
            passes: Vec::new(),
            carry: None,
            item_encoder: Default::default(),
            session_wanted: true,
            by_statement: true,
            keeps_records: |_, _| true,
            keeps_files: |_| true,
            shows_goals: |_, _| false,
            lists_tactics: |_| false,
            progress: None,
            places: None,
            kernel: None,
        };
        let path = self.req.path;
        let by_need =
            (opts.cache.is_some()).then(|| session::resolver_for(path, opts.limits.stack).ok());
        match antt_terms::store::catch_resource_limit(|| match by_need.flatten() {
            Some((module, mut found)) => {
                // (recording gives the names; the span lies past the end, so no type is printed)
                let opts = CheckOptions {
                    record_info: true,
                    types_within: Some(Span::at(text.len() + 1)),
                    session_wanted: false,
                    keeps_records: match self.by_records {
                        true => |_, _| true,
                        false => |_, _| false,
                    },
                    ..opts
                };
                let (said, asked) = (crate::ide::said_of(path), (opts, false, what));
                let (of, at) = ((&*module, &mut *found), (&said, &Default::default()));
                (self.held.check((path, text), of, at, &asked)).unwrap_or_else(|| {
                    let asked = (asked.0, what, false);
                    session::try_check_gathering_by_need((path, text), &module, &mut *found, asked)
                })
            }
            None => session::try_check_path_gathering(path, text, opts, what),
        }) {
            Ok(Ok(checked)) => {
                let caught = checked.all_caught().into_iter();
                (self.caught).extend(caught.map(|(module, c)| (module.to_string(), c.clone())));
                Ok(checked)
            }
            Ok(Err(refused)) => Err(refused.to_string()),
            Err(limit) => Err(antt_text::words::in_words(&limit).to_string()),
        }
    }
}

// ------------------------------------------------------------------------ what is compared

/// Whether the kernel holds nothing to compare an edit of such a declaration with: it is neither admitted nor an axiom, of which the
/// kernel holds the type.
fn unadmitted(status: Status) -> bool {
    !matches!(status, Status::Admitted | Status::Axiom)
}

/// The unit that an item belongs to, by its kernel name after the file's prefix: a declaration, `f`,
/// or a `where`-bound function, `f.@where.g`, `f.@where.g.@where.h`. (What else follows a declared name was
/// generated under it.) `in_blocks`: what named blocks declare, `X.f`.
fn unit_of<'n>(rest: &'n str, in_blocks: &Set<&str>) -> &'n str {
    let dots = || rest.match_indices('.').map(|(dot, _)| dot);
    let declared = |end: &usize| in_blocks.contains(&rest[..*end]);
    let from = dots().chain([rest.len()]).rfind(declared);
    let ends = |dot: &usize| {
        let beside = [made_last(&rest[..*dot]), made_first(&rest[dot + 1..])];
        *dot >= from.unwrap_or(0) && !beside.contains(&Some(Made::Where))
    };
    &rest[..dots().find(ends).unwrap_or(rest.len())]
}

/// What one elaboration of the file left: each declaration's status, and a digest of each kernel
/// item under the unit it belongs to ([`unit_of`]).
struct World {
    decls: Vec<(String, Status)>,
    items: std::collections::BTreeMap<String, Vec<(String, tree::TreeDigest)>>,
}

impl World {
    #[allow(
        clippy::disallowed_methods,
        reason = "it lists the kernel's items after the end, never inside a group's elaboration"
    )]
    fn of(c: &Checked) -> World {
        use antt_terms::globals::ItemRef;
        use antt_terms::syntax::{DataId, RecordId};
        let g = &c.globals;
        let prefix = c.module.as_ref().map_or(String::new(), |m| format!("{m}."));
        // the part of a kernel name after the file's prefix
        let own = |name: &str| -> Option<String> {
            let rest = name.strip_prefix(prefix.as_str())?;
            (!rest.is_empty()).then(|| rest.to_string())
        };
        let defs = || {
            let all = (0..).map(DefId).zip(g.defs().iter());
            all.filter_map(|(id, d)| d.filter(|_| c.made(ItemRef::Def(id))))
        };
        // a numbered auxiliary, `f.@12`, is named by a metavariable's number, which any edit moves:
        // each is renamed by its place among its declaration's
        let mut renamed: Map<String, String> = Map::default();
        let mut count: Map<String, u32> = Map::default();
        for d in defs() {
            if let Some((of, _)) = d.name.rsplit_once('.')
                && antt_text::names::numbered_by_antt(&d.name)
                && own(&d.name).is_some()
            {
                let k = count.entry(of.to_string()).or_insert(0);
                // (no name holds a NUL, so no other item has the new name)
                renamed.insert(d.name.to_string(), format!("{of}.\0{k}"));
                *k += 1;
            }
        }
        fn renaming<F: for<'n> Fn(&'n str) -> std::borrow::Cow<'n, str>>(f: F) -> F {
            f
        }
        let rename = renaming(|n| match renamed.get(n) {
            Some(r) => std::borrow::Cow::Owned(r.clone()),
            None => std::borrow::Cow::Borrowed(n),
        });
        let mut walk = tree::Walk::new(g, &rename);
        let given = (0..).map(DefId).zip(g.defs().iter());
        let given: Map<_, _> =
            (given.filter_map(|(d, _)| Some((d, given_by_a_line(c, d)?)))).collect();
        let mut items: std::collections::BTreeMap<String, Vec<(String, tree::TreeDigest)>> =
            Default::default();
        let in_blocks = (c.decls.iter().map(|d| &*d.name)).filter(|it| bare(it) != *it);
        let in_blocks = Set::from_iter(in_blocks);
        let mut put = |rest: String, digest: tree::TreeDigest| {
            items
                .entry(unit_of(&rest, &in_blocks).to_string())
                .or_default()
                .push((rest, digest));
        };
        for d in defs() {
            if own(&d.name).is_some() {
                let shown = rename(&d.name).into_owned();
                let rest = own(&shown).unwrap_or(shown);
                put(rest, walk.definition_as_meant(d, &given, g.limits().stack));
            }
        }
        let datas = (0..).map(DataId).zip(g.datas().iter());
        for d in datas.filter_map(|(id, d)| d.filter(|_| c.made(ItemRef::Data(id)))) {
            // (the data types of a `mutual` block are one item: it stands under each one's name)
            let digest = walk.data(d);
            for rest in d.sorts.iter().filter_map(|s| own(&s.name)) {
                put(rest, digest);
            }
        }
        let records = (0..).map(RecordId).zip(g.records().iter());
        for r in records.filter_map(|(id, r)| r.filter(|_| c.made(ItemRef::Record(id)))) {
            if let Some(rest) = own(&r.name) {
                put(rest, walk.record(r));
            }
        }
        #[cfg(antt_second_reading)]
        crate::second_reading::statuses_alone(items.values_mut());
        World {
            decls: c.decls.iter().map(|d| (d.name.clone(), d.status)).collect(),
            items,
        }
    }

    /// Names of the unedited text, at `moved`, mean something else here: what holds them has not come out the same.
    fn with_names_moved(mut self, moved: &[u32], syntax: &Syntax<'_>) -> World {
        // (no unit is empty otherwise, and no name holds a NUL)
        let units = moved.iter().map(|at| syntax.unit(*at).unwrap_or("\0"));
        (self.items).extend(units.map(|it| (it.to_string(), Vec::new())));
        self
    }

    /// Whether the two have the same declarations in the same order.
    fn same_shape(&self, other: &World) -> bool {
        self.decls.len() == other.decls.len()
            && self.decls.iter().zip(&other.decls).all(|(a, b)| a.0 == b.0)
    }

    /// Whether everything came out the same in both.
    fn all_same(&self, other: &World) -> bool {
        self.decls == other.decls && self.items == other.items
    }

    /// Whether declaration number `k` came out the same in both, its `where`-bound functions too.
    fn same(&self, other: &World, k: usize) -> bool {
        let (name, status) = &self.decls[k];
        other.decls.get(k) == Some(&(name.clone(), *status))
            && self.units_under(name).eq(other.units_under(name))
    }

    /// The units that are `unit` or lie under it, with their items.
    fn units_under<'w>(
        &'w self,
        unit: &'w str,
    ) -> impl Iterator<Item = (&'w String, &'w Vec<(String, tree::TreeDigest)>)> {
        let below = where_bound(unit, "");
        (self.items.range(unit.to_string()..))
            .take_while(move |(u, _)| u.starts_with(unit))
            .filter(move |(u, _)| u.len() == unit.len() || u.starts_with(&below))
    }

    /// Whether the unit came out the same in both: its own items, and those of the units under it
    /// but for the ones that `apart` says are judged on their own.
    fn same_unit(&self, other: &World, unit: &str, apart: &dyn Fn(&str) -> bool) -> bool {
        let kept = |(u, _): &(&String, &Vec<(String, tree::TreeDigest)>)| *u == unit || !apart(u);
        (self.units_under(unit).filter(kept)).eq(other.units_under(unit).filter(kept))
    }
}

// ------------------------------------------------------------------------------ the syntax

/// The file's syntax tree, indexed for placing edits.
struct Syntax<'s> {
    text: &'s str,
    toks: &'s Tokens,
    cst: &'s Cst,
    /// for the first byte of each name that stands in an application sequence: the sequence, and
    /// the name's place in it
    names: std::collections::BTreeMap<u32, (&'s [Item], usize)>,
    /// for the first byte of each `_` in an application sequence: whether an application may stand in its place without parentheses
    underscores: std::collections::BTreeMap<u32, bool>,
    /// the first byte of each term that a keyword form takes as one word, `a` in `coe r s (i. A) a`: an application needs parentheses there
    atoms: Set<u32>,
    /// the texts of all declarations, `where`-bound ones too, each with the name of the top-level
    /// declaration that it belongs to
    regions: Texts<String>,
    /// the texts of the declarations and of the `where`-bound functions, each with its unit's name
    /// ([`unit_of`])
    units: Texts<String>,
    /// where a top-level declaration's name is written as what is declared: in its signature, at the
    /// start of a clause, after `data` or `record`
    declared: Texts<String>,
    /// for each such name, the first of those places
    named_first: Map<String, u32>,
    /// the left sides of the clauses and of the cases of an `elim`: a `_` there is a pattern
    patterns: Texts<()>,
}

/// [`Syntax`]'s texts while the tree is walked.
#[derive(Default)]
struct Walked {
    regions: Vec<(Span, String)>,
    units: Vec<(Span, String)>,
    left_sides: Vec<(Span, ())>,
    names: Vec<(Span, String)>,
}

/// Texts of the file, any two of them apart or nested, each with something known of it.
struct Texts<T> {
    /// by rising start
    all: Vec<(Span, T)>,
    /// for each, the furthest end among it and those before it
    reach: Vec<u32>,
}

impl<T> Texts<T> {
    fn of(mut all: Vec<(Span, T)>) -> Texts<T> {
        all.sort_by_key(|(s, _)| (s.start, std::cmp::Reverse(s.end)));
        let mut furthest = 0;
        let reach = (all.iter())
            .map(|(s, _)| {
                furthest = furthest.max(s.end);
                furthest
            })
            .collect();
        Texts { all, reach }
    }

    /// Those that hold byte `at`, the innermost first.
    fn around(&self, at: u32) -> impl Iterator<Item = &(Span, T)> {
        let upto = self.all.partition_point(|(s, _)| s.start <= at);
        (0..upto)
            .rev()
            .take_while(move |k| at < self.reach[*k])
            .map(|k| &self.all[k])
            .filter(move |(s, _)| at < s.end)
    }
}

impl<'s> Syntax<'s> {
    fn of(text: &'s str, toks: &'s Tokens, cst: &'s Cst) -> Syntax<'s> {
        let mut names = std::collections::BTreeMap::new();
        let mut underscores = std::collections::BTreeMap::new();
        let (mut patterns, mut atoms) = (Vec::new(), Vec::new());
        for e in cst.exprs() {
            let Expr::Seq(items) = e else { continue };
            for (i, it) in items.iter().enumerate() {
                match it {
                    Item::Name(t) | Item::QName(t) => {
                        names.insert(toks.span(*t).start, (items.as_slice(), i));
                    }
                    Item::Underscore(t) => {
                        underscores.insert(toks.span(*t).start, items.len() == 1);
                    }
                    Item::Elim {
                        scrut,
                        motives,
                        cases,
                        ..
                    } => {
                        patterns
                            .extend(cases.cases.iter().map(|c| (cst.expr_span(toks, c.lhs), ())));
                        atoms.extend(scrut.iter().chain(motives.iter().flat_map(|it| &it.1)));
                    }
                    Item::Coe { body: it, .. }
                    | Item::Hcom { cap: it, .. }
                    | Item::Com { cap: it, .. }
                    | Item::RecordUpdate { of: it, .. } => atoms.push(*it),
                    _ => {}
                }
            }
        }
        let atoms: Set<u32> = (atoms.iter().map(|e| cst.expr_span(toks, *e).start)).collect();
        for (at, alone) in &mut underscores {
            *alone &= !atoms.contains(at);
        }
        let mut s = Syntax {
            text,
            toks,
            cst,
            names,
            underscores,
            atoms,
            regions: Texts::of(Vec::new()),
            units: Texts::of(Vec::new()),
            declared: Texts::of(Vec::new()),
            named_first: Map::default(),
            patterns: Texts::of(Vec::new()),
        };
        let mut walked = Walked::default();
        s.blocks(&cst.file, &mut walked);
        patterns.append(&mut walked.left_sides);
        s.patterns = Texts::of(patterns);
        s.regions = Texts::of(walked.regions);
        s.declared = Texts::of(walked.names);
        for (span, n) in s.declared.all.iter().rev() {
            s.named_first.insert(n.clone(), span.start);
        }
        s.units = Texts::of(walked.units);
        s
    }

    fn word(&self, t: TokIx) -> &'s str {
        let s = self.toks.span(t);
        &self.text[s.start as usize..s.end as usize]
    }

    /// The name that token `t` spells: its text less the delimiters of an escape, `t` for `«t»`.
    fn name(&self, t: TokIx) -> std::borrow::Cow<'s, str> {
        crate::names::spelled(self.word(t))
    }

    /// Fills `out` from the declarations of the file and of every block within them.
    fn blocks(&self, file: &'s [DeclId], out: &mut Walked) {
        /// A block that is being walked.
        struct Open<'s> {
            rest: std::slice::Iter<'s, DeclId>,
            /// the top-level declaration that the block lies in, if it is a `where` block or lies in
            /// one: what it declares belongs to that one
            top: Option<String>,
            /// the unit that the block's clause belongs to
            under: Option<String>,
            /// the names that this block's signatures have declared so far
            signatures: Vec<&'s str>,
        }
        let within = |items: &'s [DeclId], top: Option<String>, under: Option<String>| Open {
            rest: items.iter(),
            top,
            under,
            signatures: Vec::new(),
        };
        // (a work list and not recursion: blocks nest as deep as the text does)
        let mut open = vec![within(file, None, None)];
        while let Some(b) = open.last_mut() {
            let Some(mut id) = b.rest.next().copied() else {
                open.pop();
                continue;
            };
            let (top, under) = (b.top.as_deref(), b.under.as_deref());
            let unit = |n: &str| match under {
                Some(u) => where_bound(u, n),
                None => n.to_string(),
            };
            // (a top-level declaration can be asked about at its name)
            let named = |out: &mut Walked, t: TokIx, n: &str| {
                if top.is_none() {
                    out.names.push((self.toks.span(t), n.to_string()));
                }
            };
            while let Decl::Marked { inner, .. } = self.cst.decl(id) {
                id = *inner;
            }
            let inner: Option<Open<'s>> = match self.cst.decl(id) {
                Decl::Sig { name, ty, .. } => {
                    let n = self.toks.declared(self.text, *name);
                    let span = (self.toks.span(*name)).join(self.cst.expr_span(self.toks, *ty));
                    out.regions.push((span, top.unwrap_or(n).to_string()));
                    out.units.push((span, unit(n)));
                    named(out, *name, n);
                    b.signatures.push(n);
                    None
                }
                Decl::Def { lhs, body, wh, .. } => {
                    let Expr::Seq(items) = self.cst.expr(*lhs) else {
                        continue;
                    };
                    let sig = (b.signatures.iter().rev()).find(|n| self.defines(items, bare(n)));
                    let name: &str = sig.map_or("", |n| n);
                    let mut span = (self.cst.expr_span(self.toks, *lhs))
                        .join(self.cst.expr_span(self.toks, *body));
                    if let Some(last) = wh.as_ref().and_then(|w| w.items.last()) {
                        span = span.join(self.decl_span(*last));
                    }
                    let head = match items.first() {
                        Some(Item::Name(t)) if self.name(*t) == bare(name) => Some(*t),
                        _ => None,
                    };
                    out.left_sides
                        .push((self.cst.expr_span(self.toks, *lhs), ()));
                    let owner = top.unwrap_or(name).to_string();
                    out.regions.push((span, owner.clone()));
                    out.units.push((span, unit(name)));
                    if let Some(t) = head {
                        named(out, t, name);
                    }
                    (wh.as_ref()).map(|w| within(&w.items, Some(owner), Some(unit(name))))
                }
                Decl::Data(crate::cst::DataDecl { name, .. })
                | Decl::Record(crate::cst::RecordDecl { name, .. })
                | Decl::Ruleset { name, .. }
                | Decl::Bundle { name, .. } => {
                    let n = self.toks.declared(self.text, *name);
                    out.regions
                        .push((self.decl_span(id), top.unwrap_or(n).to_string()));
                    out.units.push((self.decl_span(id), unit(n)));
                    named(out, *name, n);
                    None
                }
                Decl::Mutual(x) | Decl::Module { body: x, .. } => {
                    Some(within(&x.items, b.top.clone(), b.under.clone()))
                }
                Decl::Fixity(_)
                | Decl::Unfolding { .. }
                | Decl::Use(_)
                | Decl::Mod { .. }
                | Decl::Open(_)
                | Decl::Marked { .. } => None,
            };
            open.extend(inner);
        }
    }

    /// Whether a clause with the left side `items` defines `name`: it begins with the name, or
    /// `name` is an operator and its first part stands among the items.
    fn defines(&self, items: &[Item], name: &str) -> bool {
        let part = antt_text::atoms::atoms(name).next().unwrap_or(name);
        let is = |it: &Item, w: &str| matches!(it, Item::Name(t) if self.name(*t) == w);
        items.first().is_some_and(|it| is(it, name))
            || (antt_text::atoms::has_a_hole(name) && items.iter().any(|it| is(it, part)))
    }

    fn decl_span(&self, d: DeclId) -> Span {
        let (first, last) = (self.cst.first_of_a_decl(d), self.cst.last_of_a_decl(d));
        self.toks.span(first).join(self.toks.span(last))
    }

    /// Whether byte `at` may be a place to ask at: a `_`, a name in an application, or the first
    /// bytes of a declaration's text.
    fn may_hold_a_blank(&self, at: u32) -> bool {
        self.underscores.contains_key(&at)
            || (self.names.range(..=at).next_back())
                .is_some_and(|(_, (items, i))| at < self.end(&items[*i]))
            || self.declaration_named_at(at).is_some()
    }

    /// A span that touches every blank asked for at `at` ([`Request::at`]).
    fn asked_about(&self, at: Option<u32>) -> Span {
        let Some(at) = at else {
            return Span::new(0, self.text.len());
        };
        let name = self.names.range(..=at).next_back();
        let here = Span::new(name.map_or(at, |it| *it.0) as usize, at as usize);
        let whole = self.declaration_named_at(at);
        (self.regions.all.iter())
            .filter(|(_, of)| whole == Some(of))
            .fold(here, |all, (its, _)| all.join(*its))
    }

    /// The top-level declaration whose name, written as what is declared, holds byte `at`.
    fn declaration_named_at(&self, at: u32) -> Option<&str> {
        self.declared.around(at).next().map(|(_, n)| n.as_str())
    }

    /// Where the name of the top-level declaration that holds byte `at` is written first.
    fn declaration_of(&self, at: u32) -> Option<u32> {
        let name = self.owner(at)?;
        self.named_first.get(name).copied()
    }

    /// The name of the top-level declaration whose text holds byte `at`.
    fn owner(&self, at: u32) -> Option<&str> {
        self.regions.around(at).next().map(|(_, n)| n.as_str())
    }

    /// The innermost unit whose text holds byte `at`.
    fn unit(&self, at: u32) -> Option<&str> {
        self.units.around(at).next().map(|(_, n)| n.as_str())
    }

    fn end(&self, it: &Item) -> u32 {
        self.toks.span(self.cst.item_toks(it).1).end
    }
}

// ------------------------------------------------------------------------------ the blanks

/// Where a blank's text goes.
#[derive(Clone, Copy, Debug)]
enum Place {
    /// in place of the `_`; `alone`: nothing stands beside it, so the text needs no parentheses
    Underscore { alone: bool },
    /// as ` {binder = text}` at `offset`, number `rank` among those that go there; `wrap`: the head
    /// is itself an argument, so parentheses go round it and its braces, from this byte on
    Braces {
        offset: u32,
        rank: usize,
        wrap: Option<u32>,
    },
    /// the head is a binary operator in operator form, `a ⊕ b`, where braces cannot be written: the
    /// application becomes `◌⊕◌ {binder = text} (a) (b)`. `whole`: the two operands and what lies
    /// between; `between`: from the end of the left one to the start of the right one; `wrap`:
    /// something stands beside the application, so it needs parentheses of its own
    Operator {
        whole: Span,
        between: Span,
        /// the operator's own token
        name: Span,
        rank: usize,
        wrap: bool,
    },
}

/// One blank on its way to an edit or a reason.
struct State<'b> {
    filled: Filled,
    /// its declaration's index in [`Checked::decls`]
    decl: Option<usize>,
    /// the unit that it stands in ([`unit_of`]); empty if none was found
    unit: String,
    /// where to ask for it if it has no place of its own: its declaration's name
    home: u32,
    place: Option<Place>,
    /// whether its text writes the implicit arguments inside it
    implicits: bool,
    /// `Some`: its text is [`Filled::shown`], and this is why it has no other
    shown_for: Option<Declined>,
    /// with `shown_for`: the items that its solution mentions, through what lines give, by [`kernel_name`]
    mentions: Set<std::sync::Arc<str>>,
    written: Option<source::Written<'b>>,
    declined: Option<Declined>,
}

/// Which of the pieces at one offset comes first. First what closes or follows text that ends
/// there, the shorter text first; then what opens text that begins there, the longer first. Within
/// one text: by `part`, then by `rank`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct Order {
    opens: bool,
    /// the text's length if it ends here; `u32::MAX` less its length if it begins here
    length: u32,
    part: u8,
    rank: usize,
}

impl Order {
    /// After a text of `length` bytes that ends here.
    fn after(length: u32, part: u8, rank: usize) -> Order {
        Order {
            opens: false,
            length,
            part,
            rank,
        }
    }

    /// Before a text of `length` bytes that begins here.
    fn before(length: u32, part: u8, rank: usize) -> Order {
        Order {
            opens: true,
            length: u32::MAX - length,
            part,
            rank,
        }
    }
}

impl State<'_> {
    /// It has no text by [`source`], for the reason `why`. The last spelling to try is the one that a goal would show; if that fails too, the first reason is given.
    fn show_or_decline(&mut self, (base, names): (&Checked, &source::Names<'_>), why: Declined) {
        use antt_terms::syntax::Tm as K;
        let tried = self.written.take().map(|w| w.text);
        let (Some(mut text), Some(solution)) = (self.filled.shown.take(), self.filled.solution)
        else {
            return self.decline(why);
        };
        let (written, mut levels) = (&self.filled.written, Set::<u32>::default());
        let depth = written.len() as u32;
        crate::elab::derived::free_levels(names.terms, solution, depth, &mut |l| {
            _ = levels.insert(l)
        });
        let name = |l: u32| written[l as usize].as_ref().map(|it| it.0.clone()).ok_or(l);
        let a_form = matches!(why, Declined::Form(_));
        let variables = match levels.into_sorted().map(name).collect() {
            Err(l) if a_form => {
                let bound_as = self.filled.bound_as.get(l as usize);
                return self.decline(source::cannot_be_named(bound_as));
            }
            Ok(_) if a_form && text.ends_with(antt_text::print::CUT_MARKER) => {
                return self.decline(Declined::Long);
            }
            Err(_) => return self.decline(why),
            Ok(variables) => variables,
        };
        let cut = text.ends_with(antt_text::print::CUT_MARKER);
        if matches!(self.place, Some(Place::Underscore { .. })) && text.contains(' ') {
            text = format!("({text})");
        }
        let again = tried.as_ref() == Some(&text) || matches!(why, Declined::Limit(_));
        if cut || again || !crate::ide::is_whole(&text) {
            return self.decline(why);
        }
        let (mut roots, mut met) = (vec![solution], Set::<DefId>::default());
        while let Some(root) = roots.pop() {
            names.terms.for_each_reachable(&[root], |_, node| {
                let item = match node {
                    K::Def(d, _) => {
                        roots.extend(given_by_a_line(base, d).filter(|_| met.insert(d)));
                        KernelRef::Def((names.twin)(d).map_or(d, |(h, _)| h))
                    }
                    K::DataTy(s, _) | K::Elim(s, _) => KernelRef::Sort(s),
                    K::Con(c, _) | K::PathCon(c, _) => KernelRef::Con(c),
                    K::RecordTy(r, _) => KernelRef::Record(r),
                    _ => return,
                };
                self.mentions.extend(kernel_name(base, item));
            });
        }
        let items = Vec::new();
        self.written = Some(source::Written {
            text,
            variables,
