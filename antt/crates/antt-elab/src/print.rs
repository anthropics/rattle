// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The print of a module that a host built: the groups that it submitted through the surface builder ([`crate::build`]), written
//! as a text of antt's surface language, with places. docs/printing-what-was-built.md has the design, what is promised of the bytes,
//! and where the print reads back, as it is meant to, and where not yet.
//!
//! It is made when a person asks ([`crate::session::print_modules`]), and nothing in antt goes by it. The entry that fills the module
//! then keeps each group that has passed the session's check, whatever its verdict ([`Kept`]). That check is what makes a group safe to
//! walk here. When the module has been filled the entry prints what it kept: the header ([`Printing::header`]), then each group
//! ([`Printing::group`]). It does so again where the module cites what its header brings no name for. The first time tells which items those
//! are, and every name of the module's own ([`Noted`]); `use` lines are chosen for them ([`lines`]). And again where a name that one group wrote stands
//! in the way of a later group's ([`Printing::again`]). The last time is the print.
//!
//! Every name is held against what a reader of the print finds where it stands ([`Layer`], [`Pen::unhide`], [`Pen::a_row_hides`]).
//!
//! The walk makes no text. It makes what `antt fmt`'s printer takes: tokens, and the side table that says which brackets are groups
//! of what. That printer lays them out ([`crate::fmt::laid_out`]). It breaks the lines as it does a file's.

use crate::ast::{
    Arg, ArgPat, Ast, Binder, BinderId, BinderKind, Cof, Dim, Face, Fixity, GlobalId, Head, Labels,
    LamBinder, LetPat, Level, Passes, Pat, PatHead, Tm, TmRef, Tube, TuplePat,
};
use crate::cst::Assoc;
use crate::elab::{About, parts_of};
use crate::fmt::{Ann, DeclSort, GroupAnn, Sep, TokAnn};
use crate::hash::{Map, Set, TextMap, TextSet};
use crate::names::Name;
use crate::scope::{
    Clause, ClauseLhs, FieldOpened, FieldsOpened, GlobalKind, ModuleId, OpenedName, Scoped,
    ScopedKind, Toks,
};
use crate::session::PRIM_PREFIX;
use crate::session::entry::LeafForm;
use crate::span::Span;
use crate::token::{ESCAPE_CLOSE, ESCAPE_OPEN, Rw, TokIx, TokKind, Token, Tokens};
use antt_text::atoms::{self, Piece};
use antt_text::show::{Home, Operator, Place as Side, Spelling, Step, first_name};
use std::ops::Range;
use std::sync::Arc;

mod net;
mod types;
#[cfg(test)]
pub(crate) use net::comparable;
pub(crate) use net::{AsBuilt, Kind, Listed, Net, REFUSES_IT, THE_MODULE, tables_differ};
pub(crate) use types::{Items, color_of};
pub use types::{Shown, Typed};

/// A built module as a text, and what the names in that text stand for.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Printed {
    pub text: String,
    /// by where they begin; none lies within another
    pub places: Vec<Place>,
    /// A `--` line of the text says that a group is left out of it, that one does not read back as it stands there, or that the module stopped before its end.
    pub incomplete: bool,
    /// The types at the places that have any, by place, if the types were recorded ([`crate::session::CheckOptions::record_info`]); else
    /// none. They come from the check of the groups themselves, and not from the text.
    pub types: Vec<Typed>,
    /// what `types` point into, each distinct one once: many places have one type. (Two with one text may name other items.)
    pub shown: Vec<Shown>,
    /// The groups of the text that antt's own scope checker still reads otherwise than they were built, each by what the session calls it, with how; `(module)`
    /// where the whole text is meant. The text has been written with that in view: for a group that was read as something else a
    /// line stands. So what is listed is what the reader refuses or could not read, and a `--` line says so of each, above it
    /// or at the end (but in a print that is a refused header alone). A group that is not listed may yet read back wrong: the scope checker elaborates nothing.
    pub read_otherwise: Vec<(String, String)>,
}

/// One name of a [`Printed::text`]. A dotted name is one place, and each part of an operator is one.
#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct Place {
    /// the bytes of the print
    pub at: Range<u32>,
    /// The place that the built tree holds for the name, or for the nearest node around it.
    /// [`crate::session::ModuleReport::placed`] of the module's report says what it is a place of, in the host's own terms.
    pub from: Span,
    pub stands: Stands,
    /// how an editor colors the name, as it colors such a name in a text; `None` for an author's bytes ([`Stands::Written`])
    pub kind: Option<antt_ide::TokenKind>,
    /// The declared field that a projection's or a record term's label names, by its whole name, `lib.M.R.f`, if the types were recorded ([`Printed::types`])
    /// and it was read as one field throughout.
    pub field: Option<Arc<str>>,
    /// Where the name's item is declared: the item that a use names ([`Stands::Global`]), or `field`. None if no text or host declares it.
    pub declared_at: Option<DeclaredAt>,
    /// Which node or name of the tree it is, as a recorded type says it ([`crate::elab::Info::about`]). It is no part of what two places are
    /// compared by: it is how the types come to the place.
    pub(crate) about: Option<About>,
    /// the label's token, by which `field` comes to the place
    pub(crate) label: Option<TokIx>,
}

/// Where an item is declared.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeclaredAt {
    /// the module, by its whole name; the prelude's is `Prim`
    pub module: Arc<str>,
    /// a place of that module, as [`Place::from`] is of the printed one
    pub at: Span,
}

impl PartialEq for Place {
    fn eq(&self, other: &Place) -> bool {
        let Place {
            at,
            from,
            stands,
            kind,
            field,
            declared_at,
            about: _,
            label: _,
        } = self;
        (at, from, stands, kind) == (&other.at, &other.from, &other.stands, &other.kind)
            && (field, declared_at) == (&other.field, &other.declared_at)
    }
}

impl Eq for Place {}

/// A place of a print: its number in [`Printed::places`].
#[derive(Copy, Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PlaceId(pub u32);

/// What a name in a print stands for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Stands {
    /// it is declared here, and this is its whole name, `lib.M.x`; a constructor's stands behind its data type's, `lib.M.List.[]`. A
    /// `where`-bound function has none
    Declared(Option<Arc<str>>),
    /// a variable or a level parameter is bound here
    Bound,
    /// a use of what that place declares or binds
    Local(PlaceId),
    /// a use of an item, by its whole name
    Global(Arc<str>),
    /// a constructor's bare name that these share, in the order of their names: elaboration picks one
    OneOf(Box<[Arc<str>]>),
    /// a module, by its whole name
    Module(Arc<str>),
    /// a name that the print does not resolve, such as a field's in a projection or a named argument's
    Label,
    /// Text that its author wrote, byte for byte as the module's source has it at [`Place::from`]: what was refused as it was read, of which the tree has no more than that. (All
    /// else that an author wrote is written from the tree.)
    Written,
}

/// What the printer asks of the session about a row.
pub(crate) struct Row {
    /// its whole name, `lib.M.x`
    pub whole: Arc<str>,
    /// at which byte of that the name begins under which it was declared
    pub own: Option<u32>,
    pub kind: GlobalKind,
    /// it is marked `pattern`
    pub pattern: bool,
}

/// How a place names the item `g`: by its whole name. A constructor's is written behind its data type's, `lib.M.List.[]`, since two data
/// types of a module may share a constructor's name.
pub(crate) fn name_in_a_place(row: &dyn Fn(GlobalId) -> Row, g: GlobalId) -> Arc<str> {
    let of = row(g);
    match of.kind {
        GlobalKind::Con { sort } => {
            let own = &of.whole[of.own.unwrap_or(0) as usize..];
            format!("{}.{own}", row(sort).whole).into()
        }
        _ => of.whole,
    }
}

/// The constructors `candidates`, which share a bare name, in the order of the names that places give them. (A tree has them in the order
/// in which its maker found them, which may be that in which the session loaded their modules.)
fn in_order(row: &dyn Fn(GlobalId) -> Row, candidates: &[GlobalId]) -> Vec<(Arc<str>, GlobalId)> {
    let named = candidates.iter().map(|c| (name_in_a_place(row, *c), *c));
    let mut named: Vec<_> = named.collect();
    named.sort_by(|a, b| a.0.cmp(&b.0));
    named
}

/// What a bare name stands for that the constructors `candidates` share.
pub(crate) fn one_of(row: &dyn Fn(GlobalId) -> Row, candidates: &[GlobalId]) -> Stands {
    let named = in_order(row, candidates).into_iter();
    Stands::OneOf(named.map(|(name, _)| name).collect())
}

/// What comes with each group: the table that its names are in, the session's rows, and the stack of the thread.
pub(crate) struct Rows<'a> {
    pub tk: Toks<'a>,
    pub row: &'a dyn Fn(GlobalId) -> Row,
    /// which modules a path of the module's text leads to; `None`: that is not known, and every path is taken to lead
    pub around: Option<&'a crate::elab::around::Around>,
    /// whether a path can go down from the one module to the other: no private `mod` line bars it, and the print is read back with the lower module at hand
    pub leads_down: &'a dyn Fn(&str, &str) -> bool,
    /// the fixity that a record's body declares for the field of that row
    pub fixity_of_a_field: &'a dyn Fn(GlobalId) -> Option<Fixity>,
    /// whether the data type of that row has a constructor of that name
    pub has_constructor: &'a dyn Fn(GlobalId, &str) -> bool,
    /// whether that row is a constructor's, whose whole name a constructor of another data type has too
    pub shares_its_name: &'a dyn Fn(GlobalId) -> bool,
    /// the row of a name that `Prim` exports
    pub of_prim: &'a dyn Fn(&str) -> GlobalId,
    pub stack: antt_terms::StackBudget,
}

/// Why a group is left out that nests deeper than [`MOST_DEEP`], or whose lines would be indented further than `antt fmt` goes.
const TOO_DEEP: &str = "it nests too deeply to print";

/// Why a group is left out that has more than [`MOST_WORDS`].
const TOO_LONG: &str = "it is too long to print";

/// Why a group is left out for which the stack ran out before the print's own bounds were met. Alone of the reasons it hangs on the run,
/// and not on what was built: on the stack that the session was given, on how much of it the host had used, and on the build of antt.
pub(crate) const OUT_OF_STACK: &str = "the stack ran out on this run, which is no fault of the group; a run with more stack may print it";

/// How deep a group's print may nest: terms, patterns, levels, cofibrations and `where` blocks in one another. It is counted, so that
/// whether a group is too deep hangs on the group alone. It lies above what antt can admit on its own stack of 1 GiB
/// (`tools/nesting-floor`: under 70,000 calls in one another). By what four nested forms took a level in the dev profile,
/// a walk that deep takes under 80 MiB of stack.
const MOST_DEEP: u32 = 100_000;

/// How many words a group's print may have. (A tree may share a term between places, and a text writes it out at each.)
const MOST_WORDS: usize = 1 << 24;

/// How many walks over a module may follow the first ([`Printing::again`]).
pub(crate) const MOST_FURTHER_WALKS: usize = 4;

/// What a whole name is written behind where its first name is hidden.
pub(crate) const BEHIND_PACKAGE: &str = "package.";

/// The built-in `×` as an operator.
fn times() -> Operator {
    let fixity = Fixity {
        assoc: Assoc::Right,
        level: crate::fixity::TIMES_LEVEL,
    };
    Operator::named("◌×◌", Some(fixity.for_the_printer()))
}

/// Whether a text can use `name` in operator form: it is an operator's name, and has a fixity or needs none.
pub(crate) fn in_force(name: &str, fixity: Option<Fixity>) -> bool {
    let closed =
        !name.starts_with(antt_text::atoms::HOLE) && !name.ends_with(antt_text::atoms::HOLE);
    crate::fixity::is_operator_name(name) && (closed || fixity.is_some())
}

/// Whether the operator's name `name` has a form for an application of which these places are `filled`: it has as many places; and if one is open, so that the form is a section, one at
/// least is filled, and what is filled stands at the open ends of the name alone ([`Pen::op_shape`]).
pub(crate) fn has_a_form_for(name: &str, filled: &[bool]) -> bool {
    let at_an_end = |open: bool, place: Option<&bool>| usize::from(open && place == Some(&true));
    let at_the_ends = at_an_end(name.starts_with(antt_text::atoms::HOLE), filled.first())
        + at_an_end(name.ends_with(antt_text::atoms::HOLE), filled.last());
    let all = filled.iter().filter(|f| **f).count();
    atoms::holes(name) == filled.len() && (all == filled.len() || (all > 0 && all == at_the_ends))
}

// ------------------------------------------------------------------------------- what is kept until the module is filled

/// What an entry keeps of a module that is to be printed, while the module is filled.
#[derive(Default)]
pub(crate) struct Kept {
    /// the module's source, which the groups' spans point into: an entry's text, or the buffer of a built module's stretches
    src: String,
    /// a copy of the table that the groups' names are in: its owner, the plug-in, has let it go by the time the module is printed
    toks: Tokens,
    pub children: Vec<crate::session::Child>,
    pub uses: Vec<crate::session::entry::UseLine>,
    pub parts: Vec<Part>,
    /// the lines that the host has said since the last part ([`Kept::says`]): they stand above the next one
    said: Vec<String>,
    /// what the scope checker that read the module's `use` lines was told, for the one that reads the print ([`Net`])
    pub told: Option<Told>,
    pub applied: Applied,
}

/// How the print writes names that pass levels or terms.
#[derive(Clone, Default)]
pub(crate) struct Applied {
    /// How many level parameters the `module` line has, if it is written as a line of the header: every group stands under it, and if it binds terms a group takes them ([`Self::parameters`]).
    pub as_a_line: Option<u32>,
    /// the definition that [`crate::build::Group::parameters`] made; the `module` line is written in its place
    pub parameters: Option<GlobalId>,
    pub giving: Vec<Giving>,
    /// by item, the best first
    pub ways: Vec<Way>,
    /// the lines of the print's own that give some of those ways
    pub lines: Vec<Line>,
    /// the names for modules that are brought by stated lines which are written without their levels
    pub written_plain: Vec<String>,
    /// the stated leaves that are written as two lines: the leaf's number, the second line's path (`N.K`), and the applied module's path
    pub through: Vec<(usize, String, String)>,
}

/// An item, what its name passes, the text that means it so, and its fixity as an operator.
pub(crate) type Way = (GlobalId, Passes, String, Option<Fixity>);

/// The line that stands for a definition which lists terms for a module ([`crate::build::Group::arguments`]): `from M t̄ use f, g as g'`, or `use M t̄ as N`.
#[derive(Clone)]
pub(crate) struct Giving {
    pub by: GlobalId,
    /// the module's whole name, and the path by which the line names it
    pub module: (Arc<str>, String),
    pub gives: Gives,
}

/// What such a line brings.
#[derive(Clone)]
pub(crate) enum Gives {
    /// each with its path behind the module and its name here
    Items(Vec<(GlobalId, String, String)>),
    /// the module, under this name
    Module(String),
}

/// The first spelling of `name` that is free, with each of its parts; an operator's name is primed part by part.
pub(crate) fn first_free(name: &str, taken: &dyn Fn(&str) -> bool) -> String {
    let free = |it: &String| !taken(it) && !parts_of(it).any(taken);
    let mut spellings = (0..).map(|k| each_part_primed(name, k));
    spellings.find(free).expect("they have no end")
}

impl Applied {
    fn way(&self, g: GlobalId, passes: &Passes) -> Option<(&str, Option<Fixity>)> {
        (!passes.is_empty()).then_some(())?;
        let from = self.ways.partition_point(|it| it.0 < g);
        // (a shortcut other than the line's own is nothing that a text can say)
        let same = |it: &&Way| {
            it.1 == *passes && [passes.steps(), it.1.fewest()].contains(&passes.fewest())
        };
        let its = (self.ways[from..].iter().take_while(|it| it.0 == g)).find(same)?;
        Some((&its.2, its.3))
    }
}

/// What the loader tells a scope checker of a module's surroundings, as far as it bears on a built module's header.
pub(crate) struct Told {
    /// [`crate::scope::Scoper::with_loaded`]
    pub available: std::sync::Arc<crate::scope::LoadedModules>,
    /// [`crate::scope::Scoper::with_private_links`]
    pub private_links: Vec<String>,
    /// [`crate::scope::Scoper::with_homes`]
    pub homes: std::sync::Arc<Map<crate::scope::FileId, String>>,
    /// [`crate::scope::Scoper::read_once_with`]
    pub mod_lines: Option<std::sync::Arc<crate::session::tree::ModLines>>,
}

/// What the print does with a group. Each is written at first; what antt's own scope checker then makes of the text decides ([`Net`]).
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) enum How {
    /// it is written, from its tree
    Written,
    /// It is written again, under the next names of the supply: it did not read back as it was built, and what it spelled is struck ([`Printing::strikes`]).
    /// If that mends it, it stays so.
    Again,
    /// Other names did not mend it, so it is written once more, under its first names, with each operator that has all its arguments in prefix form, `◌+◌ a b`. What a reader makes of
    /// `a + b` hangs on every name in scope that begins like `◌+◌` (`fixity.rs`, `led_fixity`), and on whether other constructors share the name. If that mends it, it stays so.
    Prefix,
    /// it is written, under a line that says with what words antt's own scope checker refuses it
    Refused(String),
    /// a line stands for it: antt's own scope checker would read it as something other than what was built
    LeftOut,
}

/// What a line at the end of a print says of the text as a whole.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) enum OfTheWhole {
    /// antt's own scope checker refuses something in it that is no group's, with these words
    Refused(String),
    /// it could not read the text, or some of it, on this run
    NotRead,
    /// it still reads this group otherwise, in this way, after the last round ([`MOST_ROUNDS`])
    Still(String, String),
}

/// What came of writing a group.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Held {
    /// the print does not hold it: a line stands for it
    No,
    /// The print holds it, as the text that scopes to its tree. (The shapes that a host can build and no text gives, and that mean the same as one which a text does give, are evened
    /// out on both sides before the trees are compared: `print/net.rs`.)
    AsBuilt,
}

/// What stands at one place of a print.
pub(crate) enum Part {
    /// a group that has passed the session's check
    Group {
        group: Box<Scoped>,
        /// the ids that the session gave its names
        minted: Vec<(TokIx, GlobalId)>,
        /// of an `open` line, the fields that the session found for its names
        fields: Option<FieldsOpened>,
        /// what the session calls it
        name: String,
        /// those of its declarations that antt refused as they were built, by their names in the module's report: each was rejected, or was skipped for the sake of
        /// another that was not admitted
        refused: Vec<String>,
        /// the host's comment on it, line by line ([`Kept::says`])
        said: Vec<String>,
    },
    /// a line that says that this is left out, and why ([`Printing::left_out_under`]); the `module _` blocks that it stands in, outermost first, if they are known; and the
    /// host's comment on it
    LeftOut(String, &'static str, Option<Vec<ModuleId>>, Vec<String>),
    /// a comment of the host's that no group follows ([`Printing::says_after_all`])
    Said(Vec<String>),
    /// the line that says that the module stopped ([`Printing::ends_early`])
    EndsEarly,
}

impl Kept {
    /// The module's header, as its plug-in gave it.
    pub(crate) fn headed(
        &mut self,
        children: &[crate::session::Child],
        uses: &[crate::session::entry::UseLine],
    ) {
        (self.children, self.uses) = (children.to_vec(), uses.to_vec());
    }

    pub(crate) fn group(
        &mut self,
        tk: Toks<'_>,
        group: &Scoped,
        (minted, fields): (&[(TokIx, GlobalId)], Option<FieldsOpened>),
        name: String,
        refused: Vec<String>,
    ) {
        // (one table, over one text, for every group of an entry)
        if self.src.len() != tk.src().len() {
            self.src = tk.src().to_string();
        }
        self.toks.catch_up(tk.tokens());
        self.parts.push(Part::Group {
            group: Box::new(group.clone()),
            minted: minted.to_vec(),
            fields,
            name,
            refused,
            said: std::mem::take(&mut self.said),
        });
    }

    fn groups(&self) -> impl Iterator<Item = &Scoped> {
        self.parts.iter().filter_map(|part| match part {
            Part::Group { group, .. } => Some(&**group),
            _ => None,
        })
    }

    /// How many level parameters the `module` line has and whether it binds terms, if a group stands under it; and whether all do.
    pub(crate) fn under_the_line(&self) -> (Option<(u32, bool)>, bool) {
        let line = |g: &Scoped| {
            let member = g.below().next().filter(|_| g.modules.is_empty());
            let first = member.unwrap_or(g).modules.first();
            let first = first.filter(|it| it.0 == ModuleId::OF_THE_LINE)?;
            Some((first.2, !first.1.is_empty()))
        };
        let all = self.groups().all(|g| line(g).is_some());
        (self.groups().find_map(line), all)
    }

    /// The groups that `Group::parameters` or `Group::arguments` made, each with its index among the parts, its definition and its value.
    fn lists(&self) -> impl Iterator<Item = (usize, &Scoped, GlobalId, TmRef)> {
        let parts = self.parts.iter().enumerate();
        parts.filter_map(|(k, part)| match part {
            Part::Group { group, minted, .. } => match &group.kind {
                ScopedKind::Open { names, openee, .. } if names.is_empty() => {
                    Some((k, &**group, minted.first()?.1, *openee))
                }
                _ => None,
            },
            _ => None,
        })
    }

    /// Puts first the group that takes the parameters of the `module` line as a text's line does, if there is one, and gives its definition. `so_named`: whether a definition is named [`crate::scope::PARAMETERS`].
    pub(crate) fn parameters_first(
        &mut self,
        so_named: &dyn Fn(GlobalId) -> bool,
    ) -> Option<GlobalId> {
        let (at, _, takes, _) = self.lists().find(|(_, g, def, value)| {
            matches!(g.ast.get(*value), Tm::RecordLit(fields) if fields.is_empty())
                && so_named(*def)
                && !g.private
                && g.modules.len() == 1
        })?;
        self.parts[..=at].rotate_right(1);
        Some(takes)
    }

    /// The `Group::arguments` definitions whose value applies a global, each with its blocks and that global.
    pub(crate) fn terms_given(&self) -> Vec<(GlobalId, Vec<ModuleId>, GlobalId)> {
        let given = self.lists().filter_map(|(_, g, def, mut value)| {
            while let Tm::App(f, _) = g.ast.get(value) {
                value = *f;
            }
            match g.ast.get(value) {
                Tm::Head(Head::Global(to, passes)) if passes.is_empty() => {
                    Some((def, g.blocks(), *to))
                }
                _ => None,
            }
        });
        given.collect()
    }

    /// The names that are written best, or only, as names that pass their arguments: operators, what stands bare among a tactic's arguments or in a set, what passes terms, and what is
    /// `far`: no import has a name for it that passes nothing. Each once, in the order met; for a derived name, its data type.
    pub(crate) fn want_a_name(&self, far: &dyn Fn(GlobalId) -> bool) -> Vec<(GlobalId, Passes)> {
        let (mut wanted, mut todo) = (Vec::new(), Vec::from_iter(self.groups()));
        todo.reverse();
        while let Some(g) = todo.pop() {
            let (entries, a_set) = (
                g.ast.among_the_arguments_of_tactics(),
                matches!(g.kind, ScopedKind::Ruleset { .. }),
            );
            for (at, t) in (0..).map(TmRef).zip(g.ast.terms()) {
                let (head, wants) = match t {
                    Tm::OpApp { op, .. } => (op, true),
                    Tm::Head(head) => (head, a_set || entries.contains(&at)),
                    _ => continue,
                };
                let (item, passes) = match head {
                    Head::Global(item, passes) => (*item, passes),
                    Head::Derived(it) => (it.sort, &it.passes),
                    _ => continue,
                };
                let terms = passes.rows().next().is_some();
                if (terms || !passes.levels().is_empty())
                    && passes.binder().is_none()
                    && !wanted.contains(&(item, passes.clone()))
                    && (wants || terms || far(item))
                {
                    wanted.push((item, passes.clone()));
                }
            }
            todo.extend(g.below());
        }
        wanted
    }

    /// [`crate::ast::over_bounds`] of what each name passes, by the bounds of its group.
    pub(crate) fn join_with_the_bounds(&mut self) {
        let groups = self.parts.iter_mut().filter_map(|part| match part {
            Part::Group { group, .. } => Some((&mut **group, Default::default())),
            _ => None,
        });
        let mut todo = Vec::from_iter(groups);
        while let Some((g, around)) = todo.pop() {
            let its = g.ast.levels_at_least(usize::MAX).ok();
            let bounds = its.filter(|it| !it.is_empty()).unwrap_or(around);
            for t in g.ast.terms_mut().filter(|_| !bounds.is_empty()) {
                if let Tm::Head(head) | Tm::OpApp { op: head, .. } = t {
                    match head {
                        Head::Global(_, it) => *it = crate::ast::over_bounds(it, &bounds),
                        Head::Derived(it) => {
                            it.passes = crate::ast::over_bounds(&it.passes, &bounds)
                        }
                        _ => {}
                    }
                }
            }
            todo.extend(g.below_mut().map(|below| (below, bounds.clone())));
        }
    }

    /// Whether a name in some group passes something.
    pub(crate) fn a_name_passes(&self) -> bool {
        let mut todo = Vec::from_iter(self.groups());
        std::iter::from_fn(|| todo.pop().inspect(|g| todo.extend(g.below())))
            .any(|g| g.ast.a_name_passes())
    }

    /// The spellings that the groups bind or declare, anywhere.
    pub(crate) fn names_bound(&self, stack: antt_terms::StackBudget) -> TextSet<String> {
        let (tk, no_name) = (self.toks(), |_| Arc::from(""));
        let of = |g: &Scoped| {
            let key = crate::incr::key::GroupKey::scoping_fault_and_binders(tk, &no_name, g, stack);
            let binders = key.1.into_iter().map(|it| it.0).collect();
            // (the value of a line has no name in the print)
            let a_line = matches!(g.kind, ScopedKind::Open { .. });
            let members = if a_line { Vec::new() } else { g.members() };
            [binders, members, g.names_opened()].concat()
        };
        (self
            .groups()
            .flat_map(of)
            .map(|tok| tk.text(tok).to_string()))
        .collect()
    }

    /// [`Ast::write_out_what_names_pass`], in each group, but for what has a way, and for what is marked `pattern`, whose calls are read by their text.
    pub(crate) fn write_out_what_names_pass(
        &mut self,
        own: &dyn Fn(GlobalId, &Passes) -> Option<usize>,
        pattern: &dyn Fn(GlobalId) -> bool,
    ) {
        let applied = &self.applied;
        for part in &mut self.parts {
            let mut todo = match part {
                Part::Group { group, .. } => vec![&mut **group],
                _ => continue,
            };
            let under = todo[0].blocks().first() == Some(&ModuleId::OF_THE_LINE);
            while let Some(g) = todo.pop() {
                // (in a block's own header the lines of the block are not yet in force)
                let line = g.modules.first().filter(|_| applied.as_a_line.is_none());
                let types = line.iter().flat_map(|it| &it.1).map(|b| b.ty);
                let above = g.ast.reached_from(types.collect());
                let stay = |at: TmRef, g, passes: &Passes| {
                    let closed = passes.levels().iter().flatten().all(|l| l.params_below(0));
                    let in_force = closed || (under && !above[at.0 as usize]);
                    pattern(g) || (in_force && applied.way(g, passes).is_some())
                };
                // (the entries of a set are no terms)
                if !matches!(g.kind, ScopedKind::Ruleset { .. }) {
                    g.ast.write_out_what_names_pass(own, &stay);
                }
                todo.extend(g.below_mut());
            }
        }
    }

    /// The host's comment on the group that it submits next: `words`, line by line.
    pub(crate) fn says(&mut self, words: &str) {
        self.said.extend(words.lines().map(str::to_string));
    }

    /// No group follows: what the host has said since the last one stands by itself.
    pub(crate) fn ends(&mut self) {
        if !self.said.is_empty() {
            self.parts.push(Part::Said(std::mem::take(&mut self.said)));
        }
    }

    pub(crate) fn left_out(
        &mut self,
        what: String,
        why: &'static str,
        under: Option<Vec<ModuleId>>,
    ) {
        let said = std::mem::take(&mut self.said);
        self.parts.push(Part::LeftOut(what, why, under, said));
    }

    pub(crate) fn ends_early(&mut self) {
        self.ends();
        self.parts.push(Part::EndsEarly);
    }

    /// The table that the kept groups' names are in.
    pub(crate) fn toks(&self) -> Toks<'_> {
        Toks::new(&self.src, &self.toks)
    }
}

/// What a walk over a module tells whoever chooses `use` lines for its print ([`lines`]).
#[derive(Default)]
pub(crate) struct Noted {
    /// the items of other modules that the header gives no way to write, so that they were written by their whole names
    pub whole: Set<GlobalId>,
    /// those of them that stand elsewhere than among names to unfold or before a constructor
    pub whole_in_a_term: Set<GlobalId>,
    /// those of them whose whole names would not read back, and of such a constructor its data type
    pub shut: Set<GlobalId>,
    /// The items that the tree applies as operators, and that the module's text cannot: those of other modules that no line brings, and any whose section stands where its name stays hidden
    /// ([`Pen::makes_way_for_a_section`]). (A line can bring those of other modules.)
    pub operators: Set<GlobalId>,
    /// those of them that the tree applies with a place left open: a section has no other form than the operator's, so such a one is brought under another name if its own is taken
    pub in_sections: Set<GlobalId>,
    /// The items of which the tree has a section that is theirs alone, each with which places of that section are filled. One whose name cannot write the section, or is shared by constructors,
    /// for all of which a reader takes it, is brought under a name of its own besides, unless it has one that can.
    pub alone_in_sections: Set<(GlobalId, Vec<bool>)>,
    /// Every spelling of the module's own: what it declares, binds and opens, by the names in the tree and by those in the print, with the
    /// parts of those that are shaped like an operator's name. (Not a label, which is looked up in a type and not in the scope.)
    pub own: TextSet<String>,
    /// the items that an author's `do` blocks looked up under the items' own names, and that a block in the print would not find. (A line can bring those of other modules.)
    pub looked_up: Set<GlobalId>,
    /// where the tree has several constructors under one name, of which the type decides: that name, and the constructors, in the tree's order.
    /// The one name may be brought for them all.
    pub shared: Set<(String, Vec<GlobalId>)>,
    /// those of them whose every text is hidden at some place: a row that denotes just these gives another
    pub shared_and_hidden: Set<Vec<GlobalId>>,
    /// Every spelling that the walk met: the names in the tree, with the parts of those that are shaped like an operator's, and the first name of every
    /// name that it wrote. (Not what it respelled a name to: a further walk may choose that again.)
    pub written: TextSet<String>,
    /// the names that stood in the way of a later group's, when they were written already: a further walk respells them ([`Printing::again`])
    pub in_the_way: Set<Early>,
    /// The first walk met a section that it could not write ([`Pen::op_app`]). A line that is chosen after that walk may bring the operator, so the walk does not count it against
    /// the group yet, and a further walk is owed.
    pub a_section_waits: bool,
}

/// A name that one group's walk writes and that is in view in later groups' walks. Those cannot respell it: only a further walk over the module can.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Early {
    /// a variable of a `module _` block's header; or of a pun, `{x}` or a field's label, which its own group's walk cannot respell either ([`Pen::pun`], [`Pen::bound_apart`])
    Parameter(BinderId),
    /// the name that an `open` line gives a field, by that name's token
    Opened(TokIx),
}

// ------------------------------------------------------------------------------- the module's state

/// A name that an `open` line in force brings.
struct Opened {
    /// the opened value: its head, and the labels of the projections from it
    head: Head,
    labels: Vec<String>,
    field: String,
    /// what the name stands for: the field, if the record has it
    stands: Stands,
    /// the name as the print's line spells it
    name: Arc<str>,
    /// the name's token in the tree
    tok: TokIx,
    fixity: Option<Fixity>,
    /// how many blocks stood open where the line stands: it leaves with the innermost
    depth: usize,
}

/// A `module _` block that stands open, with what its header bound.
struct Block {
    id: ModuleId,
    levels: Vec<(Arc<str>, PlaceId)>,
    /// each with whether text finds it by its spelling, so that no walk can respell it
    binders: Vec<(BinderId, Arc<str>, PlaceId, bool)>,
    /// those of them that the header spells otherwise than they were built: as built, as written
    respelled: Vec<(Arc<str>, Arc<str>)>,
    /// its first group's place in `spelled_by_group`
    begins: usize,
}

/// Where a bare name of the module's comes from. Of two of one spelling a reader finds the one that comes later in this order; constructors from one place share the spelling.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Source {
    Prelude,
    /// a `use` line, the module's or the print's own
    Line,
    /// a declaration of the module's
    Module,
}

/// The variables that a `module _` block's header binds ([`Pen::block_header`]): each one's id, its entry of [`Pen::bound`], whether text finds it by its spelling, and its
/// name as it was built.
type Parameters = Vec<(BinderId, u32, bool, Arc<str>)>;

/// [`Printing::stands_at`]
type StandsAt = ((usize, usize), usize, Option<DeclSort>, Vec<Waiting>);

/// A line on a group that is left out ([`Printing::left_out_under`]): the group's blocks, the host's comment on the group, the line.
type Waiting = (Vec<ModuleId>, Vec<String>, String);

/// The print of one module in the making.
#[derive(Default)]
pub(crate) struct Printing {
    out: Printed,
    home: Home,
    /// the texts `Q.x` that mean a member of the item `Q`, and not the `x` of the module that the header brings as `Q` too
    covered: TextSet<String>,
    /// the operators that the module's text can write in operator form where the print stands: each one's bare name and fixity
    operators: Map<GlobalId, (Arc<str>, Option<Fixity>)>,
    /// The parts of every name of the module so far that is shaped like an operator's, with a fixity or without. (Those of `open` lines' names are
    /// counted with the names in view: [`Pen::parts`].) A reader takes a bare name so spelled for the part: so no binder is spelled so, and a name that is stands in parentheses.
    parts: TextSet<String>,
    /// the spellings that the module has: what its header brings, items' names and modules', what it has declared so far, and what its `open` lines have brought
    taken: TextSet<String>,
    /// what a reader finds, behind every name in view, for each of them that is an item's: the items, which are several where constructors share the spelling, and where they come from
    brought: TextMap<String, (Source, Vec<GlobalId>)>,
    /// [`Kept::applied`]
    applied: Applied,
    /// the leaves that are written under the `module` line, since they name its level parameters, each with whether its path stands behind `package.`: those that the module states, and the print's own
    under_the_line: [Vec<(Leaf, bool)>; 2],
    /// the group in hand stands under that line
    is_under_the_line: bool,
    /// how long the text and the list of places were where that line begins
    line_begins: (usize, usize),
    /// only `use` lines stand below that line so far, so the next one needs no blank line
    header_goes_on: bool,
    /// the lines in force that give terms ([`Giving::by`]), each with how many blocks stood open where it stands
    given: Vec<(GlobalId, usize)>,
    /// those of them that name a module before a dot
    modules: TextSet<String>,
    /// those of them that the module has declared so far: no `open` line may bring such a name
    declared: TextSet<String>,
    /// what an earlier walk over the module found in the way ([`Noted::in_the_way`]): each is respelled where it is written
    respelled: Set<Early>,
    /// every spelling that an earlier walk met anywhere in the module: nothing is respelled to one of them
    met: TextSet<String>,
    /// [`Printing::will_declare`]
    declared_by_some_group: TextSet<String>,
    /// In the group in hand a closed operator that is an argument stands bare. A reader may take it otherwise: another operator may go on at its first part (`◌⟪◌⟫` beside
    /// `⟪◌⟫`), or begin with it (`⟪◌`). So not where the group is tried again.
    spares_parentheses: bool,
    /// the spellings that are struck ([`Printing::strikes`])
    struck: TextSet<String>,
    /// the group in hand is tried again ([`How::Again`]): its binders keep clear of what is struck too
    again_under_other_names: bool,
    /// the group in hand is tried with no operator form but a section's ([`How::Prefix`])
    prefix_alone: bool,
    /// for each group so far, in their order: every spelling that its walk met, with those of the headers that were opened for it ([`Printing::spelled_by_group`])
    spelled_by_group: Vec<Vec<String>>,
    /// those of them that are constructors', or marked `pattern`, which a pattern's variable cannot be spelled like
    constructors: TextSet<String>,
    /// what stands in the print for each declaration under a generated name, and for each item that a line of the print's own is for
    renamed: Map<GlobalId, Arc<str>>,
    /// constructors that share a row, and the text that means that row behind a name for its module, if the module has one
    together: Vec<(Together, Option<String>)>,
    blocks: Vec<Block>,
    /// of what was declared in blocks with parameters, the outermost of these
    declared_in: Map<GlobalId, ModuleId>,
    opened: Vec<Opened>,
    /// what the last line written is, for the blank line before the next; `None` at the head of the text or of a block
    last: Option<DeclSort>,
    noted: Noted,
    /// the fixity lines that the print has so far, those of `where` blocks apart: the name, the fixity
    fixity_lines: Vec<(String, Fixity)>,
    /// those of the group in hand, which join the others if the group is printed
    fixity_lines_of_this_group: Vec<(String, Fixity)>,
    /// Lines on groups that are left out, which wait until it is known what comes next ([`Printing::left_out_under`]), in their order.
    waiting: Vec<Waiting>,
    /// the host's comment on the part in hand, until it is written: above the group, or above the line that stands for it
    said: Vec<String>,
    /// the walk is a further one over the module ([`Printing::again`]): the print's own `use` lines have been chosen
    further: bool,
}

/// Why a group is left out in which `name` is hidden by a nearer name of that spelling which cannot be respelled ([`Pen::uses_as`], [`Pen::written`]).
fn hidden(name: &str) -> String {
    let name = crate::names::shown(name);
    format!(
        "`{name}` is hidden in it by a nearer `{name}` that cannot be respelled, and the surface language has no way yet to say which is meant"
    )
}

/// Why a group is left out that binds `name` where a `module _` block around it has an implicit parameter of that name too ([`Pen::joins_the_blocks`]).
fn twice_in_one_telescope(name: &str) -> String {
    let name = crate::names::shown(name);
    format!(
        "both it and a `mod _` block around it have an implicit parameter `{name}`: rename one where it is built. (Text finds an implicit parameter by its name, so the print can rename neither, and no text has both.)"
    )
}

/// The words of the line above the record `name`, some of whose parameters the print spells otherwise than they were built ([`Pen::finish`]): each as built, and as written.
fn another_record(name: &str, respelled: &[(Arc<str>, Arc<str>)]) -> String {
    let shown = |(built, written): &(Arc<str>, Arc<str>)| {
        let (built, written) = (crate::names::shown(built), crate::names::shown(written));
        format!("`{built}` as `{written}`")
    };
    let respelled: Vec<String> = respelled.iter().map(shown).collect();
    format!(
        "`{}` reads back as another kernel item than was built (no verdict changes): this print writes {}, and a record's item holds its parameters' names, those of the `mod _` blocks around it too. To keep the item, rename them where they are built.",
        crate::names::shown(name),
        respelled.join(", ")
    )
}

/// Why a group is left out for the sake of constructors that share a name ([`Pen::constructor`]).
const NO_SHARED_NAME: &str = "no name here means each of the constructors that share a name in it, and that name means something else here";

/// Why a group is left out that holds a section which the print cannot write as one where it stands ([`Pen::op_app`]).
const A_SECTION_THAT_IS_NOT_WRITTEN: &str = "it holds an operator with a place left open, a section, which this print cannot write here: the operator has no fixity, or cannot be written by its bare name here; or every place is open, or a place that is filled is not at an end of the name";

/// Why a group is left out in which a level is raised by more than one numeral of a text says ([`Pen::level`]).
const A_LEVEL_PAST_THE_GRAMMAR: &str =
    "a level in it is raised by more than a numeral of a text can say";

/// Why an `open` line is left out in whose value a hole stands ([`Pen::open_line`]).
const A_HOLE_IN_AN_OPEN: &str =
    "a hole stands in the value that it opens, which a front end can build and no text can write";

/// Why a group is left out that [`Pen::applied_line`] cannot write.
const NO_MODULE_LINE: &str = "it takes the parameters of the file's `mod … where` line, and this print has no such line for it";
const NO_USE_LINE: &str =
    "it gives arguments to a module, and this print cannot write them as a `use` line";
const A_HOLE_IN_A_USE: &str =
    "a hole stands among the arguments that it gives to a module, and no text can write that";

/// The words of the line that says that `what` does not read back as it stands in the print, with the reader's own words, cut short.
fn does_not_read_back(what: &str, refusal: &str) -> String {
    // (what stands in parentheses there are numbers for whoever looks into it, which hang on the session's ids)
    let refusal = refusal
        .split(" (written out as bytes")
        .next()
        .unwrap_or(refusal);
    let one_line = refusal.split_whitespace().collect::<Vec<_>>().join(" ");
    let said = match one_line.char_indices().nth(MOST_OF_A_REFUSAL) {
        Some((at, _)) => format!("{}…", &one_line[..at]),
        None => one_line,
    };
    format!("{what} does not read back as it stands here (no verdict changes): {said}")
}

/// How many characters of a reader's refusal a line of the print shows ([`Printing::does_not_read_back`]).
const MOST_OF_A_REFUSAL: usize = 160;

/// How often a module's print is written, read by antt's own scope checker, and written again otherwise ([`How`]). What is still read otherwise after the last time
/// gets a line at the print's end.
pub(crate) const MOST_ROUNDS: usize = 8;

#[cfg(test)]
thread_local! {
    /// a test's own number in the place of [`MOST_ROUNDS`]
    pub(crate) static ROUNDS_IN_THIS_TEST: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
    /// a test has the header's `use` lines written without their `pub`, to see that whoever reads the print back tells ([`tables_differ`])
    pub(crate) static NO_LINE_IS_PUB_IN_THIS_TEST: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// [`MOST_ROUNDS`], or a test's own number.
pub(crate) fn most_rounds() -> usize {
    #[cfg(test)]
    if let Some(rounds) = ROUNDS_IN_THIS_TEST.get() {
        return rounds;
    }
    MOST_ROUNDS
}

/// The line above the `use` lines that a print has and its module does not state.
const THE_PRINTS_OWN: &str =
    "-- the `use` lines below are this print's own: the module states none of them";

impl Printing {
    /// The print begins: of a module whose items are written as `home` says. `covered`: [`Printing::covered`].
    pub(crate) fn begins(&mut self, home: Home, covered: &[String]) {
        *self = Printing {
            home,
            covered: covered.iter().cloned().collect(),
            ..Printing::default()
        };
    }

    /// The walk that begins is a further one over the module: it respells what the walks before it found in the way, `early`, and nothing to a spelling that
    /// the last of them met anywhere in the module.
    pub(crate) fn again(&mut self, early: &Set<Early>, last: &Noted) {
        self.further = true;
        self.respelled.absorb_copies(early);
        self.met.extend(last.written.sorted().cloned());
    }

    /// Under these spellings a group did not read back as it was built, so the next names of the supply are tried. What has a generated name, and so none
    /// of its own, is not to be spelled like one of them: a declaration or a `module _` block's parameter anywhere in the module, since those are in view of other groups;
    /// a binder in the group that is tried again ([`How::Again`]).
    pub(crate) fn strikes(&mut self, struck: &TextSet<String>) {
        self.struck.extend(struck.sorted().cloned());
    }

    /// The groups of the module declare or open these names, which are given or written: a later group's among them. A declaration with a generated name is not spelled like one of
    /// them, and nothing is respelled to one.
    pub(crate) fn will_declare(&mut self, names: impl Iterator<Item = String>) {
        self.declared_by_some_group.extend(names);
    }

    /// For each group, in their order: every spelling that its walk met.
    pub(crate) fn spelled_by_group(&mut self) -> Vec<Vec<String>> {
        std::mem::take(&mut self.spelled_by_group)
    }

    /// From here on `name` can be written bare, denotes `g`, which is of this kind, and has this fixity. But a name of the prelude's that the module will declare or open denotes nothing
    /// until then.
    pub(crate) fn brings(
        &mut self,
        from: Source,
        name: &str,
        g: GlobalId,
        kind: GlobalKind,
        fixity: Option<Fixity>,
    ) {
        self.taken.insert(name.to_string());
        let covered = from == Source::Prelude && self.declared_by_some_group.contains(name);
        match self.brought.get_mut(name) {
            _ if covered => _ = self.brought.insert(name.to_string(), (from, Vec::new())),
            Some((before, items)) if *before == from => items.push(g),
            // (what the name meant until now is hidden)
            hidden => {
                if hidden.is_some() {
                    self.constructors.remove(name);
                    self.operators.retain(|_, (bare, _)| **bare != *name);
                }
                self.brought.insert(name.to_string(), (from, vec![g]));
            }
        }
        if matches!(kind, GlobalKind::Con { .. }) {
            self.constructors.insert(name.to_string());
        }
        self.parts.extend(parts_of(name).map(str::to_string));
        if in_force(name, fixity) && !covered {
            self.operators.insert(g, (name.into(), fixity));
        }
    }

    /// [`Self::brings`], of a name that passes levels: it is the operator's name at those alone ([`Applied::ways`]).
    pub(crate) fn brings_applied(&mut self, name: &str, g: GlobalId, kind: GlobalKind) {
        let plain = self.operators.remove(&g);
        self.brings(Source::Line, name, g, kind, None);
        self.operators.remove(&g);
        (self.operators).extend(plain.filter(|it| *it.0 != *name).map(|it| (g, it)));
    }

    /// After [`Self::brings`]: a pattern reads `name` as it reads a constructor's, if it is `marked` `pattern`.
    pub(crate) fn matches(&mut self, name: &str, marked: bool) {
        if marked {
            self.constructors.insert(name.to_string());
        }
    }

    /// The module's header: a `mod` line for each child that is given for it, by name, and the `use` lines, on which each leaf stands with what it
    /// brought. `in_scope`: whether the path of the leaf of that number begins with another line's name. `own`: the leaves that the print has beside those that the module states ([`lines`]).
    pub(crate) fn header(
        &mut self,
        rows: &Rows<'_>,
        children: &[crate::session::Child],
        uses: &[(&crate::session::entry::UseLine, Stands)],
        in_scope: &dyn Fn(usize) -> bool,
        own: &[(&crate::session::entry::UseLine, Stands)],
    ) {
        // A line that is given as data begins at the libraries. A reader of the text looks for its first name in the module's own scope first: so the path
        // stands behind `package.` where a child, a name that another line gives or a declaration of the module is spelled like that name.
        let given_by = |leaf: &crate::session::entry::UseLine| {
            let last = leaf.path.rsplit('.').next().unwrap_or(&leaf.path);
            let gives = (leaf.rename.as_ref()).map_or(last, |rename| rename.canonical());
            antt_text::atoms::canonical(gives).into_owned()
        };
        let hidden: Set<*const crate::session::entry::UseLine> = (uses.iter().chain(own))
            .enumerate()
            .filter_map(|(k, (leaf, _))| (!in_scope(k)).then_some(*leaf))
            .filter(|leaf| {
                let first = first_name(&leaf.path);
                children.iter().any(|child| child.name == first)
                    || self.declared_by_some_group.contains(first)
                    || (uses.iter().chain(own))
                        .any(|(other, _)| !std::ptr::eq(*other, *leaf) && given_by(other) == first)
            })
            .map(std::ptr::from_ref)
            .collect();
        let a_module = |(leaf, brought): &&(&crate::session::entry::UseLine, Stands)| {
            matches!(brought, Stands::Module(_)) || leaf.form == Some(LeafForm::Module)
        };
        let brought = uses.iter().chain(own).filter(a_module);
        (self.modules).extend(brought.map(|(leaf, _)| given_by(leaf)));
        (self.modules).extend(children.iter().map(|child| child.name.clone()));
        let as_a_line = self.applied.as_a_line.is_some();
        let mut here = |all: &[(&crate::session::entry::UseLine, Stands)], whose: usize| {
            let mut here = Vec::new();
            for (leaf, stands) in all {
                let rooted = hidden.contains(&std::ptr::from_ref(*leaf));
                let mut leaf = (*leaf).clone();
                let levels = leaf.applied.iter().flat_map(|it| it.1.levels());
                let closed = levels.flatten().all(|l| l.params_below(0));
                // (no line in a block takes a mark)
                if !closed && !as_a_line && (leaf.public || leaf.unfoldable) {
                    leaf.applied = None;
                }
                match closed || leaf.applied.is_none() {
                    true => here.push(((leaf, stands.clone()), rooted)),
                    false => self.under_the_line[whose].push(((leaf, stands.clone()), rooted)),
                }
            }
            here
        };
        let (uses, own) = (here(uses, 0), here(own, 1));
        let mut pen = Pen::new(self, rows, &[]);
        // (a host gives them in whatever order it has them)
        let mut children: Vec<_> = children.iter().collect();
        children.sort_by(|a, b| a.name.cmp(&b.name));
        for child in children {
            pen.line(DeclSort::Import);
            if child.public {
                pen.rw(Rw::Pub);
            }
            pen.rw(Rw::Mod);
            let whole = format!("{}{}", pen.p.home.prefix, child.name);
            pen.written(
                &child.name,
                Mark::Is(Stands::Module(whole.into())),
                Span::default(),
            );
        }
        pen.leaves(&uses);
        if let Err(why) = pen.finish() {
            self.left_out("the header", &why);
        }
        if own.is_empty() {
            return;
        }
        self.out.text += THE_PRINTS_OWN;
        self.out.text.push('\n');
        let mut pen = Pen::new(self, rows, &[]);
        pen.leaves(&own);
        if let Err(why) = pen.finish() {
            self.left_out("the header", &why);
        }
    }

    /// From here on the item `g` is written as `text`, which a line makes mean it. A name that the print chose for a module is hidden by nothing in the module; a stated
    /// module's name may be.
    pub(crate) fn writes(&mut self, g: GlobalId, text: &str) {
        self.renamed.insert(g, text.into());
    }

    /// From here on each set of constructors is written by its text, where the tree has them under one name.
    pub(crate) fn writes_together(&mut self, rows: &[(Together, Option<String>)]) {
        self.together = rows.to_vec();
    }

    /// What the walk so far tells whoever chooses the print's own lines.
    pub(crate) fn noted(&self) -> &Noted {
        &self.noted
    }

    /// Whether a reader of the module takes the bare name `name` for something: a name that the header brings or the module has declared, or a
    /// part of an operator's name among those.
    pub(crate) fn has(&self, name: &str) -> bool {
        self.taken.contains(name) || self.parts.contains(name)
    }

    /// Whether a line of the header brings the bare name `name`, or the module has declared it.
    fn names(&self, name: &str) -> bool {
        (self.brought.get(name)).is_some_and(|(from, _)| *from != Source::Prelude)
    }

    /// Whether a group above the one in hand, in the innermost block, may have written `name` for what the header brings.
    fn written_above(&self, name: &str) -> bool {
        let begins = self.blocks.last().map_or(0, |block| block.begins);
        let above = &self.spelled_by_group[begins..self.spelled_by_group.len() - 1];
        self.names(name)
            && (above.iter().flatten()).any(|it| it == name || parts_of(name).any(|p| it == p))
    }

    /// Whether the name by which a text of the module applies `g` as an operator means other items too: constructors that share it, for all of which a reader takes it.
    pub(crate) fn shares_its_operator(&self, g: GlobalId) -> bool {
        let several = |(_, items): &(Source, Vec<GlobalId>)| items.len() > 1;
        let shared = |(name, _): &(Arc<str>, _)| self.brought.get(&**name).is_some_and(several);
        self.operators.get(&g).is_some_and(shared)
    }

    /// Whether the name by which a text of the module applies `g` as an operator has no form for an application of which these places are `filled` ([`has_a_form_for`]): a stated line may
    /// give an operator a name of any shape.
    pub(crate) fn is_known_by_a_name_with_no_form_for(&self, g: GlobalId, filled: &[bool]) -> bool {
        let formless = |(known, _): &(Arc<str>, _)| !has_a_form_for(known, filled);
        self.operators.get(&g).is_some_and(formless)
    }

    /// An operator's name that means `g` and nothing else, if the header brings one or the module has declared one: the first in the order of spellings that has a form for an application of
    /// which these places are `filled` ([`has_a_form_for`]). Whether something hides it at a place is the caller's to ask.
    pub(crate) fn operator_of_its_own(&self, g: GlobalId, filled: &[bool]) -> Option<&str> {
        let (_, fixity) = self.operators.get(&g)?;
        let fits = |name: &str| in_force(name, *fixity) && has_a_form_for(name, filled);
        (self.brought.sorted())
            .find(|(name, (_, items))| items[..] == [g] && fits(name))
            .map(|(name, _)| name.as_str())
    }

    pub(crate) fn applies(&mut self, applied: &Applied) {
        self.applied = applied.clone();
        for line in &applied.giving {
            if let Gives::Module(name) = &line.gives {
                self.taken.insert(name.clone());
            }
        }
        let modules = applied.lines.iter().filter(|it| it.brings.is_none());
        self.taken.extend(modules.map(|it| it.name().to_string()));
    }

    /// [`Applied::ways`], where the line that gives it is in force.
    fn way(&self, g: GlobalId, passes: &Passes) -> Option<(&str, Option<Fixity>)> {
        // (no block is open while the line's own header is written, if it is written as a block)
        let below_it = self.is_under_the_line && !self.blocks.is_empty();
        let in_force = match passes.steps().first() {
            Some(Step::Terms(by)) => self.given.iter().any(|it| it.0.0 == *by),
            _ => below_it || self.applied.as_a_line.is_some() || passes.begins_below(0),
        };
        (self.applied.way(g, passes)).filter(|_| in_force)
    }

    /// [`Self::way`], at any levels.
    fn some_way(&self, g: GlobalId) -> Option<&str> {
        let from = self.applied.ways.partition_point(|it| it.0 < g);
        let mut its = self.applied.ways[from..].iter().take_while(|it| it.0 == g);
        its.find_map(|it| Some(self.way(g, &it.1)?.0))
    }

    /// How far what is written now is indented.
    fn margin(&self) -> usize {
        let the_line = self.applied.as_a_line.is_some() && !self.blocks.is_empty();
        2 * (self.blocks.len() - usize::from(the_line))
    }

    /// Writes the file's `mod … where` line, below the rest of the header, if it is written as a line. `first`: the first group, with its names' ids.
    pub(crate) fn module_line(
        &mut self,
        rows: &Rows<'_>,
        first: Option<(&Scoped, &[(TokIx, GlobalId)])>,
    ) {
        // (what is said of the print's own lines ends here, if stated ones follow)
        if !self.under_the_line[0].is_empty()
            && self.applied.as_a_line.is_some()
            && self.out.text.contains(THE_PRINTS_OWN)
        {
            self.out.text.push('\n');
        }
        self.line_begins = (self.out.text.len(), self.out.places.len());
        let written = match (self.applied.as_a_line, first) {
            (None, _) => return,
            (Some(_), Some((g, minted))) => {
                let member = g.below().next().filter(|_| g.modules.is_empty());
                self.opens_a_block(rows, minted, (member.unwrap_or(g), 0, 0))
            }
            (Some(levels), None) => {
                let mut pen = Pen::new(self, rows, &[]);
                pen.line(DeclSort::Import);
                pen.begins_a_section(true);
                pen.opens(TokKind::LBrace, None, false);
                for name in primed("ℓ").take(levels as usize) {
                    let no = pen.new_bound(name.into(), true, false, Where::Nowhere);
                    pen.next_kind = Some(antt_ide::TokenKind::Level);
                    pen.name(
                        TokKind::Name,
                        Text::Of(no),
                        Mark::Binds(no),
                        Span::default(),
                    );
                    pen.levels.push(no);
                }
                pen.closes();
                pen.ends_the_head();
                pen.block(|_| {});
                pen.leaves(&pen.p.under_the_line.concat());
                pen.finish().map(|_| ())
            }
        };
        if let Err(why) = written {
            self.left_out("the `mod … where` line", &why);
        }
        (self.last, self.header_goes_on) = (Some(DeclSort::Other), true);
    }

    /// One group that has passed the session's check, with the ids that the session gave its names. `name`: what the session calls
    /// the group, for the line that stands for it if it is left out. `refused`: what antt refused of it as it was built ([`Part::Group`]), which a line above it says. `said`: the host's comment on it, which stands above all that. What is
    /// ill typed as it was built need not be so as it is read: a host can say what no text says, that a `0` is a number and never an end of the interval.
    pub(crate) fn group(
        &mut self,
        rows: &Rows<'_>,
        g: &Scoped,
        (minted, fields): (&[(TokIx, GlobalId)], &[FieldOpened]),
        (name, refused, said): (&str, &[String], &[String]),
        how: &How,
    ) -> Held {
        let name = format!("`{}`", crate::names::shown(name));
        self.said = said.to_vec();
        self.spelled_by_group.push(Vec::new());
        // (a `mutual` block's wrapper lists no blocks: its members do, all the same ones)
        let under = match &g.kind {
            ScopedKind::Mutual(members) => members.first().unwrap_or(g),
            _ => g,
        };
        let blocks = g.blocks();
        self.is_under_the_line = blocks.first() == Some(&ModuleId::OF_THE_LINE);
        self.again_under_other_names = *how == How::Again;
        self.spares_parentheses = !matches!(how, How::Again | How::Prefix);
        self.prefix_alone = *how == How::Prefix;
        if *how == How::LeftOut {
            let why =
                "antt's own scope checker would read it as something other than what was built";
            self.left_out_under(Some(&blocks), &name, why);
            return Held::No;
        }
        let of_an_author = g.what_antt_read();
        self.fixity_lines_of_this_group.clear();
        self.writes_what_waits(&blocks);
        let shared = self.open_of(&blocks);
        self.leaves_all_but(shared);
        // (if the group is left out, the headers that were opened for its sake are taken back)
        let before = self.stands_at();
        let mut outer = 0;
        for (k, (.., nlevels)) in under.modules.iter().enumerate() {
            let own = outer..outer + *nlevels as usize;
            outer = own.end;
            if k < shared {
                continue;
            }
            self.writes_what_waits(&blocks);
            if let Err(why) = self.opens_a_block(rows, minted, (under, k, own.start)) {
                self.goes_back_to(before);
                let with_it = format!("a `mod _` block's header, and with it {name},");
                self.left_out_under(Some(&blocks[..k]), &with_it, &why);
                return Held::No;
            }
        }
        self.writes_what_waits(&blocks);
        // (the lines above the group are written when it is known that the group is: [`Pen::finish`])
        let mut above = self.said.clone();
        let lists = match &g.kind {
            ScopedKind::Open { names, openee, .. } if names.is_empty() => {
                minted.first().map(|it| (it.1, *openee))
            }
            _ => None,
        };
        // (The print is written from the tree alone. Whoever comes from an author's file looks for the author's words.)
        if !of_an_author.is_empty() {
            let what = if lists.is_some() { "this line" } else { &name };
            above.push(format!("in {what} its author wrote:"));
        }
        for at in of_an_author {
            let words = at.text(rows.tk.src()).trim_end().lines();
            above.extend(words.map(|line| format!("  {line}")));
        }
        if !refused.is_empty() {
            let named = |name: &String| format!("`{}`", crate::names::shown(name));
            let all: Vec<String> = refused.iter().map(named).collect();
            above.push(format!(
                "antt refused {} as it was built: the module's report says why",
                all.join(", ")
            ));
        }
        if g.ast.derives_nothing() {
            above.push(format!(
                "{name} was built with no derived definitions, and this text gets them: what uses it may be read otherwise"
            ));
        }
        if let How::Refused(refusal) = how {
            above.push(does_not_read_back(&name, refusal));
        }
        // (the `module` line stands for it, and is written already)
        if lists.is_some_and(|it| Some(it.0) == self.applied.parameters) {
            let line = |said: &String| format!("{}\n", format!("-- {said}").trim_end());
            let (above, (text, places)) =
                (String::from_iter(above.iter().map(line)), self.line_begins);
            self.out.text.insert_str(text, &above);
            for place in &mut self.out.places[places..] {
                place.at = place.at.start + above.len() as u32..place.at.end + above.len() as u32;
            }
            self.out.incomplete |= matches!(how, How::Refused(_));
            self.said.clear();
            return Held::AsBuilt;
        }
        self.header_goes_on &= lists.is_some() && blocks.len() == 1;
        if self.header_goes_on {
            self.last = Some(DeclSort::Import);
        }
        let mut pen = Pen::new(self, rows, minted);
        (pen.above, pen.does_not_read_back) = (above, matches!(how, How::Refused(_)));
        pen.fields = fields;
        match lists {
            Some((by, value)) => pen.applied_line(g, by, value),
            None => {
                pen.declare_all(g, Layer::Member);
                pen.group(g, outer, Standing::Alone);
            }
        }
        if let Err(why) = pen.finish() {
            self.goes_back_to(before);
            self.left_out_under(Some(&blocks), &name, &why);
            return Held::No;
        }
        if self.header_goes_on {
            self.last = Some(DeclSort::Other);
        }
        let gives = |it: &&Block| !(it.levels.is_empty() && it.binders.is_empty());
        if let Some(block) = self.blocks.iter().find(gives) {
            (self.declared_in).extend(minted.iter().map(|it| (it.1, block.id)));
        }
        (self.given).extend(lists.map(|it| (it.0, self.blocks.len())));
        let new = std::mem::take(&mut self.fixity_lines_of_this_group);
        self.fixity_lines.extend(new);
        self.said.clear();
        Held::AsBuilt
    }

    /// Writes the header of the `k`th block that `under` stands in, whose level parameters begin at `from` among the group's; and under the `module` line what waited for it.
    fn opens_a_block(
        &mut self,
        rows: &Rows<'_>,
        minted: &[(TokIx, GlobalId)],
        (under, k, from): (&Scoped, usize, usize),
    ) -> Result<(), String> {
        let (id, binders, nlevels) = &under.modules[k];
        let the_line = *id == ModuleId::OF_THE_LINE;
        let as_a_line = the_line && self.applied.as_a_line.is_some();
        let mut pen = Pen::new(self, rows, minted);
        let levels = &under.levels[from..from + *nlevels as usize];
        let (levels, bound) = pen.block_header(&under.ast, (binders, levels), as_a_line);
        let settled = pen.finish()?;
        let kept = |no: u32| {
            let (name, at) = &settled[no as usize];
            at.map(|at| (Arc::clone(name), at))
        };
        let respelled = (bound.iter())
            .map(|(_, no, _, built)| (Arc::clone(built), Arc::clone(&settled[*no as usize].0)))
            .filter(|(built, written)| built != written);
        self.blocks.push(Block {
            id: *id,
            levels: levels.into_iter().filter_map(kept).collect(),
            respelled: respelled.collect(),
            begins: self.spelled_by_group.len().saturating_sub(1),
            binders: (bound.into_iter())
                .filter_map(|(id, no, label, _)| kept(no).map(|(name, at)| (id, name, at, label)))
                .collect(),
        });
        // (no blank line stands between a block's header and its first line)
        self.last = None;
        if as_a_line {
            self.last = Some(DeclSort::Import);
        }
        let [stated, own] = self.under_the_line.clone();
        for (leaves, own) in [(stated, false), (own, true)] {
            if the_line && !leaves.is_empty() {
                let mut pen = Pen::new(self, rows, minted);
                (pen.above).extend(own.then(|| THE_PRINTS_OWN["-- ".len()..].to_string()));
                pen.leaves(&leaves);
                pen.finish()?;
            }
        }
        Ok(())
    }

    /// Where the print stands: how long its text and its list of places are, how many blocks stand open, what the last line is, and which lines wait.
    fn stands_at(&self) -> StandsAt {
        let out = (self.out.text.len(), self.out.places.len());
        (out, self.blocks.len(), self.last, self.waiting.clone())
    }

    /// Takes back what has been written, and the blocks that have been opened, since [`Printing::stands_at`] gave what is handed over: the headers that were opened for a group
    /// which is then left out. No header is written for the sake of the line that stands for it: a block that holds nothing but a comment is no text.
    fn goes_back_to(&mut self, ((text, places), open, last, waiting): StandsAt) {
        self.out.text.truncate(text);
        self.out.places.truncate(places);
        self.blocks.truncate(open);
        self.opened.retain(|o| o.depth <= open);
        self.given.retain(|it| it.1 <= open);
        (self.last, self.waiting) = (last, waiting);
    }

    /// Says in the print that `what` is left out of it, and why: where the print stands, but after the lines that wait.
    pub(crate) fn left_out(&mut self, what: &str, why: &str) {
        self.left_out_under(None, what, why);
    }

    /// [`Printing::left_out`] of a group that stands in the blocks `under`, outermost first; `None`: they are not known, and are taken for those that stand open. The line
    /// stands in those blocks. If they are the ones that stand open, and no line waits, it is written at once. Else it waits until it is known
    /// what comes next ([`Printing::writes_what_waits`]).
    pub(crate) fn left_out_under(&mut self, under: Option<&[ModuleId]>, what: &str, why: &str) {
        let open: Vec<ModuleId> = self.blocks.iter().map(|b| b.id).collect();
        let under = under.unwrap_or(&open);
        let line = format!("{what} is left out of this print (no verdict changes): {why}");
        let said = std::mem::take(&mut self.said);
        // (a line that waits is not overtaken)
        match *under == *open && self.waiting.is_empty() {
            true => self.lacks_under(&said, &line),
            false => self.waiting.push((under.to_vec(), said, line)),
        }
    }

    /// [`Printing::left_out_under`] of a group that the session did not take, on which the host's comment is `said`.
    pub(crate) fn not_taken(
        &mut self,
        under: Option<&[ModuleId]>,
        (what, why): (&str, &str),
        said: &[String],
    ) {
        self.said = said.to_vec();
        self.left_out_under(under, what, why);
    }

    /// A comment of the host's that no group follows: it stands at the end of what is printed, in no block.
    pub(crate) fn says_after_all(&mut self, said: &[String]) {
        self.writes_what_waits(&[]);
        self.leaves_all_but(0);
        self.says_together(said);
    }

    /// How many of the blocks `under`, from the outermost on, stand open.
    fn open_of(&self, under: &[ModuleId]) -> usize {
        (self.blocks.iter().zip(under))
            .take_while(|(open, id)| open.id == **id)
            .count()
    }

    /// Leaves the innermost blocks until `keep` stand open.
    fn leaves_all_but(&mut self, keep: usize) {
        let keep = keep.max(usize::from(self.applied.as_a_line.is_some()));
        if keep < self.blocks.len() {
            self.blocks.truncate(keep);
            self.opened.retain(|o| o.depth <= keep);
            self.given.retain(|it| it.1 <= keep);
            // (a blank line follows a block)
            self.last = Some(DeclSort::Other);
        }
    }

    /// Writes the lines that wait, in their order, now that what comes next stands in the blocks `next`. Each is written in as many of its own blocks as stand open; for
    /// that, blocks are left which neither it nor what comes next stands in. It stops at a line that stands in a block of `next` whose header is yet
    /// to be written. No header is written for a line's sake: a block that holds nothing but a comment is no text. So a line may stand in fewer blocks than
    /// its own; and in one that is not its own, where it follows an earlier line into it.
    fn writes_what_waits(&mut self, next: &[ModuleId]) {
        while let Some((under, ..)) = self.waiting.first() {
            let with_next = (under.iter().zip(next)).take_while(|(a, b)| a == b).count();
            if with_next > self.open_of(next) {
                break;
            }
            let keep = self.open_of(under).max(self.open_of(next));
            self.leaves_all_but(keep);
            let (_, said, line) = self.waiting.remove(0);
            self.lacks_under(&said, &line);
        }
    }

    /// Says in the print that `what` does not read back as it stands there ([`does_not_read_back`]).
    pub(crate) fn does_not_read_back(&mut self, what: &str, refusal: &str) {
        self.lacks(&does_not_read_back(what, refusal));
    }

    /// Says that at the end of the print.
    pub(crate) fn the_whole_does_not_read_back(&mut self, said: &OfTheWhole) {
        self.writes_what_waits(&[]);
        self.blocks.clear();
        match said {
            OfTheWhole::Refused(refusal) => self.does_not_read_back("this print", refusal),
            OfTheWhole::NotRead => self.says(
                "antt's own scope checker has not read this print back, or not all of it: the stack ran out on this run, or a check of antt's own failed",
            ),
            OfTheWhole::Still(name, how) => {
                let name = format!("`{}`", crate::names::shown(name));
                self.does_not_read_back(&name, how);
            }
        }
    }

    /// Says in the print that it ends before the module does: the module's plug-in stopped, or was not asked to begin.
    pub(crate) fn ends_early(&mut self) {
        self.writes_what_waits(&[]);
        self.blocks.clear();
        self.lacks("the module stopped here, and this print with it: the module's report says why");
    }

    /// A `--` line that says what the print lacks.
    fn lacks(&mut self, said: &str) {
        self.says(said);
        (self.out.incomplete, self.header_goes_on) = (true, false);
    }

    /// [`Printing::lacks`], right under the host's comment `above` on what is lacking.
    fn lacks_under(&mut self, above: &[String], said: &str) {
        self.says_together(above);
        if !above.is_empty() {
            self.last = None;
        }
        self.lacks(said);
    }

    /// `--` lines with no blank line between them.
    fn says_together(&mut self, lines: &[String]) {
        for (k, line) in lines.iter().enumerate() {
            if k > 0 {
                self.last = None;
            }
            self.says(line);
        }
    }

    /// A `--` line of the print's own.
    fn says(&mut self, said: &str) {
        let margin = " ".repeat(self.margin());
        let blank = if self.last.is_some() { "\n" } else { "" };
        let line = format!("{margin}-- {said}");
        self.out.text += &format!("{blank}{}\n", line.trim_end());
        self.last = Some(DeclSort::Other);
    }

    /// The print.
    pub(crate) fn done(mut self) -> Printed {
        self.writes_what_waits(&[]);
        self.out
    }
}

// ------------------------------------------------------------------------------- what the walk makes

/// A word's text.
enum Text {
    Fixed(&'static str),
    Own(Box<str>),
    /// the spelling of this binder or declared name ([`Pen::bound`]), which is settled when the walk is over
    Of(u32),
}

/// A statement of a `do` block that has statements after it ([`Pen::was_a_statement`]).
enum Statement<'x> {
    /// `b ← e`, with the node of the head, which stands at the `←`, and the rest
    Bind(&'x LamBinder, TmRef, TmRef, TmRef),
    /// `e`, and the rest
    Then(TmRef, TmRef),
}

struct Word {
    kind: TokKind,
    text: Text,
}

/// What a word, or a stretch of one, stands for, until the places are made.
enum Mark {
    Is(Stands),
    /// this binder or declared name is bound or declared here
    Binds(u32),
    /// a use of it
    Uses(u32),
}

struct Marked {
    /// [`Place::about`]
    about: Option<About>,
    /// [`Place::label`]
    label: Option<TokIx>,
    /// [`Place::kind`], where the printer decides it
    kind: Option<antt_ide::TokenKind>,
    word: u32,
    /// which bytes of the word are meant: all from this one to the word's end
    skip: u32,
    from: Span,
    what: Mark,
}

/// Where a [`Bound`] is bound or declared.
#[derive(Clone, Copy)]
enum Where {
    /// its word is not written, or not yet
    Nowhere,
    /// at this mark of the walk
    Mark(u32),
    /// at a place of the print so far
    Place(PlaceId),
}

/// In which of the layers that a reader looks a bare name up in a [`Bound`] lies, in the reader's order: whatever lies in an earlier layer is found first, and
/// within a layer what came into view last (`scope/plain_names.rs`, `Scoper::named_spelled`). Behind them all lie the module's earlier declarations and what its header brings.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Layer {
    /// a variable, a parameter of a `module _` block among them
    Local,
    /// a name that the group in hand declares
    Member,
    /// a `where` function, or a name that an `open` line brings
    Block,
}

/// A binder, a level parameter, a name that the group declares, or a name that an `open` line brings.
struct Bound {
    /// its name, or the hint for one
    base: Arc<str>,
    /// It cannot be respelled: text finds it by its spelling, or its spelling is written already. Once set it stays set, and the name is never `primed`.
    fixed: bool,
    /// text finds it by its spelling
    label: bool,
    generated: bool,
    /// It is to be respelled. Once set it stays set.
    primed: bool,
    layer: Layer,
    /// only a further walk over the module can respell it: an earlier group's walk wrote it, or it is a pun
    early: Option<Early>,
    /// it is declared, with this id if it has one; `None`: it is bound
    declared: Option<Option<GlobalId>>,
    /// it is a bare name of the module once the group has ended
    joins: bool,
    at: Where,
}

/// Whose binders a telescope is ([`Pen::telescope`]).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Telescope {
    /// a function type's domains
    Pi,
    /// the parameters of a `module _` block or a data type, which join those of the blocks around them ([`Pen::joins_the_blocks`])
    Parameters,
    /// a record's parameters
    OfARecord,
    /// a product's named components
    Other,
}

/// How much may stand bare where a term is wanted.
#[derive(Clone, Copy)]
enum Want {
    /// any expression
    Any,
    /// a sequence of items: an arrow's domain
    Sequence,
    /// an operand of this operator at this place
    Operand(Operator, Side),
    /// what arguments follow
    Head,
    /// what the dot of a projection follows
    Projected,
    /// one item
    Atom,
    /// An explicit argument of an application: one item, or a closed operator in operator form. (The sequence in which it stands is sorted into operands by the names in
    /// scope; where a keyword's form wants one item, the parser cuts one off before that.)
    Argument,
}

/// What kind of text a term is written as.
enum Rank {
    /// a λ, a `let`, an `unfold … in`, a `do` block: it reaches as far right as it can
    Tail,
    Arrow,
    Times,
    Operator(Operator),
    /// a keyword's form or a restriction: items that no further item may follow
    Items,
    /// an application
    Spine,
    /// What is read otherwise with anything beside it: a tactic's call takes the items that follow it, a system behind an item
    /// restricts that item, and a section's open place takes in what stands there.
    Alone,
    Atom,
}

/// Where a group stands, which decides the marks that it takes.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Standing {
    /// at the top of the module or of a `module _` block
    Alone,
    /// in a `mutual` block, which says for all its members what unfolds, and whether they are all private
    Member { private: bool },
    /// in a `where` block: no mark, and its clause's level parameters
    Helper,
}

/// What a walk leaves of each of its [`Bound`]s: how it is spelled, and its place.
type Settled = Vec<(Arc<str>, Option<PlaceId>)>;

/// The bracket that opens an implicit binder, argument or pattern.
fn opener(instance: bool) -> TokKind {
    match instance {
        true => TokKind::LInstance,
        false => TokKind::LBrace,
    }
}

/// The walk over one group, or over a header.
struct Pen<'a> {
    p: &'a mut Printing,
    rows: &'a Rows<'a>,
    minted: &'a [(TokIx, GlobalId)],
    /// of an `open` line, the fields that the session found for its names; empty if it found none
    fields: &'a [FieldOpened],
    words: Vec<Word>,
    /// the first word of a call's argument, with a word that another shape of the tactic has at that place: spelled so, it is escaped
    at_a_words_place: Set<(usize, &'static str)>,
    ann: Vec<TokAnn>,
    /// the operators that were written in operator form, with their fixities
    operators: std::collections::BTreeMap<Arc<str>, Option<antt_text::show::Fixity>>,
    marks: Vec<Marked>,
    /// the brackets that stand open: each one's opener
    open: Vec<u32>,
    blank: bool,
    /// for each block that stands open, the sort of its last line
    sorts: Vec<Option<DeclSort>>,
    /// the sorts of the walk's first and last lines at the top
    ends: Option<(DeclSort, DeclSort)>,
    bound: Vec<Bound>,
    /// the variables in force by id, the names that the group declares by token, and all that is in view by spelling: innermost last
    by_id: Map<BinderId, Vec<u32>>,
    /// The nested actions `(← e)` of the `do` statement that is being written, each by the variable that stands for it: the node of its head, which stands at
    /// the `←`, and `e`. Each is written where its variable is used, which is once.
    actions: Map<BinderId, (TmRef, TmRef)>,
    by_tok: Map<TokIx, u32>,
    by_name: TextMap<Arc<str>, Vec<u32>>,
    /// what came into view, in order
    scope: Vec<(Option<BinderId>, u32)>,
    /// how many names in view have each part ([`parts_of`])
    parts: TextMap<String, u32>,
    /// the level parameters in scope
    levels: Vec<u32>,
    /// the fixities of those of `bound` that have one
    fixities: Vec<(u32, Fixity)>,
    /// from which place of `scope` on stand the binders of the list in hand ([`Pen::one_list`]); past its end, if none is in hand
    list_from: usize,
    /// at which places of `scope` stand the parameters of the `module _` blocks that stood open when the walk began
    of_blocks: std::ops::Range<usize>,
    /// the names that an `open` line of the walk brings, which are in force once the walk has ended well, each with its entry of `bound`
    opened: Vec<(Opened, u32)>,
    /// for each of [`Printing::opened`], its entry of `bound`
    of_opened: Vec<u32>,
    /// the first name of every name written
    spelled: TextSet<String>,
    /// The next name that is written heads a term. Only there does a reader look for operators' parts, so only there does a name that
    /// is spelled like one stand in parentheses.
    heads_a_term: bool,
    /// the record type with no field is written next, where a reader takes it for a type ([`Self::ty`])
    a_type: bool,
    /// the name that is written next is a definition's, and the dot of a projection follows it
    before_a_dot: bool,
    /// the name that is being written stands on an `unfolding` line or after `unfold` ([`Pen::unfolded`])
    names_what_unfolds: bool,
    /// the name is a data type's, before `.c`
    before_a_constructor: bool,
    /// how many of the walk's functions that call themselves stand open ([`Pen::gives_out`])
    depth: u32,
    /// the `--` lines that stand right above what the walk makes, if that is printed
    above: Vec<String>,
    /// one of them says that it does not read back, so that the print lacks something
    does_not_read_back: bool,
    /// the walk writes a record: its name, and its own parameters ([`another_record`])
    record: Option<(u32, Vec<u32>)>,
    /// what is being bound or declared is in view of other groups: a declaration, a `module _` block's parameter ([`Printing::strikes`])
    seen_by_other_groups: bool,
    /// why the walk has given out, if it has
    gave_out: Option<&'static str>,
    /// Why the group's print would not read back as what was built, if the walk has found that it would not. The walk goes on, for what it notes
    /// ([`Noted`]), and the group is left out of the print.
    unreadable: Option<String>,
    /// the arena that [`Pen::is_meant_whole`] was last asked of, by its address, and its marks
    marks_of: std::cell::RefCell<(usize, Vec<u8>)>,
    /// the node whose form is being written, if its arena has a number: the arena's number, the node, and whether it is a name and no more
    node: Option<(u32, TmRef, bool)>,
    /// what the next name that is written is, where that is not the name at the head of `node`
    next_is: Option<About>,
    /// the color of the next name that is written, where the form that it stands in decides it ([`Place::kind`])
    next_kind: Option<antt_ide::TokenKind>,
}

impl<'a> Pen<'a> {
    /// A walk that begins under the blocks that stand open.
    fn new(p: &'a mut Printing, rows: &'a Rows<'a>, minted: &'a [(TokIx, GlobalId)]) -> Pen<'a> {
        let mut pen = Pen {
            p,
            rows,
            minted,
            fields: &[],
            words: Vec::new(),
            at_a_words_place: Set::default(),
            ann: Vec::new(),
            operators: Default::default(),
            marks: Vec::new(),
            open: Vec::new(),
            blank: false,
            sorts: vec![None],
            ends: None,
            bound: Vec::new(),
            by_id: Map::default(),
            actions: Map::default(),
            by_tok: Map::default(),
            by_name: TextMap::default(),
            scope: Vec::new(),
            parts: TextMap::default(),
            levels: Vec::new(),
            fixities: Vec::new(),
            list_from: usize::MAX,
            of_blocks: 0..0,
            opened: Vec::new(),
            of_opened: Vec::new(),
            spelled: TextSet::default(),
            heads_a_term: false,
            a_type: false,
            before_a_dot: false,
            names_what_unfolds: false,
            before_a_constructor: false,
            depth: 0,
            above: Vec::new(),
            does_not_read_back: false,
            record: None,
            seen_by_other_groups: false,
            gave_out: None,
            unreadable: None,
            marks_of: Default::default(),
            node: None,
            next_is: None,
            next_kind: None,
        };
        pen.push(TokKind::VOpen, Text::Fixed(""));
        for k in 0..pen.p.opened.len() {
            let (name, tok) = (Arc::clone(&pen.p.opened[k].name), pen.p.opened[k].tok);
            let no = pen.new_bound(name, true, false, Where::Nowhere);
            let b = &mut pen.bound[no as usize];
            (b.layer, b.early) = (Layer::Block, Some(Early::Opened(tok)));
            pen.of_opened.push(no);
            pen.enter(None, no);
        }
        let blocks = std::mem::take(&mut pen.p.blocks);
        let first = pen.scope.len();
        for block in &blocks {
            for (name, at) in &block.levels {
                let no = pen.new_bound(Arc::clone(name), true, false, Where::Place(*at));
                pen.levels.push(no);
            }
            for (id, name, at, label) in &block.binders {
                let no = pen.new_bound(Arc::clone(name), true, false, Where::Place(*at));
                let b = &mut pen.bound[no as usize];
                (b.label, b.early) = (*label, (!label).then_some(Early::Parameter(*id)));
                pen.enter(Some(*id), no);
            }
        }
        pen.p.blocks = blocks;
        pen.of_blocks = first..pen.scope.len();
        pen
    }

    /// A new entry of `bound`: a variable, which keeps its spelling until something says otherwise.
    fn new_bound(&mut self, base: Arc<str>, fixed: bool, generated: bool, at: Where) -> u32 {
        self.bound.push(Bound {
            base,
            fixed,
            label: false,
            generated,
            primed: false,
            layer: Layer::Local,
            early: None,
            declared: None,
            joins: false,
            at,
        });
        self.bound.len() as u32 - 1
    }

    /// Called on entry to each function of the walk that calls itself: whether the walk has met a bound, here or earlier. If not, it
    /// stands one level deeper until the function calls [`Pen::comes_up`]. The print's own bounds are asked first, so that the stack
    /// is the reason only where it alone is one.
    fn gives_out(&mut self) -> bool {
        let out_of_stack = self.rows.stack.exhausted();
        if self.gave_out.is_none() {
            self.gave_out = if self.depth >= MOST_DEEP {
                Some(TOO_DEEP)
            } else if self.words.len() > MOST_WORDS {
                Some(TOO_LONG)
            } else {
                out_of_stack.then_some(OUT_OF_STACK)
            };
        }
        self.depth += u32::from(self.gave_out.is_none());
        self.gave_out.is_some()
    }

    /// Called where a function leaves that asked [`Pen::gives_out`] and was told no.
    fn comes_up(&mut self) {
        self.depth -= 1;
    }

    // ---- words, brackets, lines

    fn push(&mut self, kind: TokKind, text: Text) -> u32 {
        self.words.push(Word { kind, text });
        self.ann.push(TokAnn {
            blank_before: !kind.is_virtual() && std::mem::take(&mut self.blank),
            ..TokAnn::default()
        });
        self.words.len() as u32 - 1
    }

    /// A word that stands for nothing.
    fn word(&mut self, kind: TokKind, text: Text) {
        self.push(kind, text);
    }

    fn rw(&mut self, r: Rw) {
        self.word(TokKind::Rw(r), Text::Fixed(r.spelling()));
    }

    /// The `where` that ends a declaration's head ([`TokAnn::ends_a_head`]).
    fn ends_the_head(&mut self) {
        self.rw(Rw::Where);
        self.ann.last_mut().expect("just pushed").ends_a_head = true;
    }

    fn number(&mut self, n: u64) {
        let kind = u32::try_from(n).map_or(TokKind::BigNumeral, TokKind::Numeral);
        self.word(kind, Text::Own(n.to_string().into()));
    }

    /// An opening bracket. `sep`: what stands between the items in it, if it holds a list. `spaced`: a space follows it.
    fn opens(&mut self, kind: TokKind, sep: Option<Sep>, spaced: bool) {
        let text = match kind {
            TokKind::LParen => "(",
            TokKind::LBrace => "{",
            TokKind::LInstance => "⦃",
            TokKind::HoleOpen => "{!",
            _ => Rw::LBrack.spelling(),
        };
        let at = self.push(kind, Text::Fixed(text));
        // (the closer is written in when it is there)
        let close = TokIx(at);
        self.ann[at as usize].group = Some(GroupAnn { close, sep, spaced });
        self.open.push(at);
    }

    /// The closer of the innermost open bracket.
    fn closes(&mut self) {
        let open = self.open.pop().expect("a bracket stands open") as usize;
        let (kind, text) = match self.words[open].kind {
            TokKind::LParen => (TokKind::RParen, ")"),
            TokKind::LBrace => (TokKind::RBrace, "}"),
            TokKind::LInstance => (TokKind::RInstance, "⦄"),
            TokKind::HoleOpen => (TokKind::HoleClose, "!}"),
            _ => (TokKind::Rw(Rw::RBrack), Rw::RBrack.spelling()),
        };
        let at = self.push(kind, Text::Fixed(text));
        let group = self.ann[open]
            .group
            .as_mut()
            .expect("an opener has its group");
        group.close = TokIx(at);
        self.ann[at as usize].spaced_closer = group.spaced;
    }

    /// The items of the separated group that was just opened.
    fn items<T>(&mut self, all: &[T], mut one: impl FnMut(&mut Self, &T)) {
        for (k, x) in all.iter().enumerate() {
            let first = self.words.len();
            one(self, x);
            if first < self.words.len() {
                self.ann[first].item_start = true;
                // (the separator follows the item's last written word: an item may end in the virtual token that closes a `do` block)
                let written = |w: &Word| !w.kind.is_virtual();
                let last =
                    (self.words.iter().rposition(written)).expect("the item has a written word");
                let last = &mut self.ann[last];
                (last.item_end, last.last_item) = (true, k + 1 == all.len());
            }
        }
    }

    /// `inside`, in parentheses if `wrapped`.
    fn parenthesized(&mut self, wrapped: bool, inside: impl FnOnce(&mut Self)) {
        if wrapped {
            self.opens(TokKind::LParen, None, false);
        }
        inside(self);
        if wrapped {
            self.closes();
        }
    }

    /// A line of this sort begins: a new item of the innermost block.
    fn line(&mut self, sort: DeclSort) {
        let last = self.sorts.last_mut().expect("a block stands open");
        if let Some(before) = last.replace(sort) {
            self.push(TokKind::VSep, Text::Fixed(""));
            self.blank = !crate::fmt::together(before, sort);
        }
        if self.sorts.len() == 1 {
            self.ends = Some((self.ends.map_or(sort, |(first, _)| first), sort));
        }
    }

    /// A line of a `data` or a `record` block begins, which no blank line parts from the line before it.
    fn row(&mut self) {
        let last = self.sorts.last_mut().expect("a block stands open");
        if last.replace(DeclSort::Other).is_some() {
            self.push(TokKind::VSep, Text::Fixed(""));
        }
    }

    /// The block that the keyword just written opens, filled by `inside`.
    fn block(&mut self, inside: impl FnOnce(&mut Self)) {
        self.push(TokKind::VOpen, Text::Fixed(""));
        self.sorts.push(None);
        inside(self);
        self.sorts.pop();
        self.push(TokKind::VClose, Text::Fixed(""));
    }

    // ---- names

    /// A word that stands for something.
    fn name(&mut self, kind: TokKind, text: Text, what: Mark, from: Span) {
        let about = self.next_is.take().or(self.node.map(|at| match at {
            (tree, node, true) => About::Node(tree, node),
            (tree, node, false) => About::Head(tree, node),
        }));
        let kind_of_name = self.next_kind.take();
        let word = self.push(kind, text);
        if let Mark::Binds(no) = what {
            self.bound[no as usize].at = Where::Mark(self.marks.len() as u32);
        }
        self.marks.push(Marked {
            about,
            label: None,
            kind: kind_of_name,
            word,
            skip: 0,
            from,
            what,
        });
    }

    /// The name `name`, dotted or not, of what no binder of the walk binds, as a text writes it.
    fn written(&mut self, name: &str, what: Mark, from: Span) {
        let first = first_name(name);
        if !self.unhide(first, None).is_empty() {
            self.cannot_be_read_back(|| hidden(first));
        }
        self.spelled.insert(first.to_string());
        let kind = match name.contains('.') {
            true => TokKind::QName,
            false => TokKind::Name,
        };
        let text = self.as_written(name);
        let a_part = std::mem::take(&mut self.heads_a_term) && self.is_part(name);
        // (behind a path, or a name that a module has too, the dot would lead on into a module)
        let leads_on = std::mem::take(&mut self.before_a_dot)
            && (name.contains('.') || self.p.modules.contains(name));
        self.parenthesized(a_part || leads_on, |pen| {
            pen.name(kind, Text::Own(text.into()), what, from)
        });
    }

    /// A new binder or declared name, spelled as the token `tok` says. `label`: text finds it by its spelling.
    fn bound(&mut self, tok: TokIx, label: bool) -> u32 {
        use crate::names::Origin;
        let (base, generated) = match self.rows.tk.origin(tok) {
            Origin::Generated { hint, .. } => (hint, true),
            Origin::Given { name, .. } => (name, false),
            Origin::Written(_) => (self.rows.tk.text(tok), false),
        };
        let fixed = label;
        // (no text may bind a part of an operator in scope, or the name of a level parameter in scope)
        let a_level = (self.levels.iter()).any(|l| *self.bound[*l as usize].base == *base);
        let id = self.rows.tk.binder_id(tok);
        let again = self.p.respelled.contains(&Early::Parameter(id));
        let unbindable = a_level || self.is_part(base);
        let struck = generated
            && (self.p.again_under_other_names || self.seen_by_other_groups)
            && self.p.struck.contains(base);
        let primed = !fixed && (unbindable || again || struck);
        let no = self.new_bound(base.into(), fixed, generated, Where::Nowhere);
        let b = &mut self.bound[no as usize];
        (b.label, b.primed) = (label, primed);
        no
    }

    /// The binders that come into view in `inside` make one list: a λ's, a telescope's, the patterns of a clause or of a case.
    fn one_list(&mut self, inside: impl FnOnce(&mut Self)) {
        let around = std::mem::replace(&mut self.list_from, self.scope.len());
        inside(self);
        self.list_from = around;
    }

    /// The word that binds or declares `no`, whose name is the token `tok`.
    fn binds(&mut self, no: u32, tok: TokIx) {
        self.next_is = Some(About::Name(tok));
        let text = match self.bound[no as usize].label && self.is_a_bare_number(tok) {
            true => Text::Own(self.rows.tk.text(tok).into()),
            false => Text::Of(no),
        };
        self.name(TokKind::Name, text, Mark::Binds(no), self.rows.tk.span(tok));
    }

    /// Whether `tok` is a record's label that is a number, with no marks.
    fn is_a_bare_number(&self, tok: TokIx) -> bool {
        matches!(self.rows.tk.tokens().kind(tok), TokKind::Numeral(_))
    }

    /// The binder whose name is the token `tok`, written. It is not in force yet ([`Pen::enter`]). `None` for a `_`.
    fn binder(&mut self, tok: TokIx, label: bool) -> Option<(BinderId, u32)> {
        if self.rows.tk.tokens().kind(tok) == TokKind::Rw(Rw::Underscore) {
            self.rw(Rw::Underscore);
            return None;
        }
        let no = self.bound(tok, label);
        self.binds(no, tok);
        Some((self.rows.tk.binder_id(tok), no))
    }

    /// `as x` behind a field's label, which is written as `written`, where the tree has a binder apart from it. Else the label is a pun ([`Pen::pun`]): where it is found in the way, a
    /// further walk writes it out, `f as f'`.
    fn bound_apart(&mut self, label: TokIx, written: u32, binder: TokIx) -> Option<u32> {
        let early = Early::Parameter(self.rows.tk.binder_id(binder));
        if binder == label && !self.p.respelled.contains(&early) {
            self.bound[written as usize].early = Some(early);
            return None;
        }
        let no = self.bound(binder, false);
        self.rw(Rw::As);
        self.binds(no, binder);
        Some(no)
    }

    /// The pun `x` of `{x}`: the token `tok` is an implicit argument's label and the variable that is bound to it. As it stands it cannot be respelled, since text finds the argument by the
    /// spelling. Where it is found in the way, a further walk writes it out, `{x = x'}`, and respells the variable alone ([`Pen::stands_in_the_way`]).
    fn pun(&mut self, tok: TokIx) -> Option<(BinderId, u32)> {
        let early = Early::Parameter(self.rows.tk.binder_id(tok));
        let written_out = self.p.respelled.contains(&early);
        if written_out {
            self.label(tok, false, Stands::Label);
            self.rw(Rw::Eq);
        }
        let bound = self.binder(tok, !written_out)?;
        self.bound[bound.1 as usize].early = (!written_out).then_some(early);
        Some(bound)
    }

    /// `no` comes into view, and into force under `id` if it is a variable.
    fn enter(&mut self, id: Option<BinderId>, no: u32) {
        if let Some(id) = id {
            self.by_id.entry(id).or_default().push(no);
        }
        let base = Arc::clone(&self.bound[no as usize].base);
        // (no text binds a name twice in one list: one of the two is respelled, the later one unless it cannot be)
        let list = self.scope.get(self.list_from..).unwrap_or(&[]);
        let alike = list
            .iter()
            .find(|(_, other)| self.bound[*other as usize].base == base);
        if let Some(&(_, earlier)) = alike {
            let (new, old) = (&self.bound[no as usize], &self.bound[earlier as usize]);
            let gives_way = if new.fixed && !old.fixed { earlier } else { no };
            self.bound[gives_way as usize].primed |= !self.bound[gives_way as usize].fixed;
        }
        for part in parts_of(&base) {
            *self.parts.entry(part.to_string()).or_default() += 1;
        }
        self.by_name.entry(base).or_default().push(no);
        self.scope.push((id, no));
    }

    fn enter_all(&mut self, binders: impl IntoIterator<Item = (BinderId, u32)>) {
        for (id, no) in binders {
            self.enter(Some(id), no);
        }
    }

    /// `no` joins the parameters of the `module _` blocks around it in one telescope: it is an inner block's parameter, or a data type's. No text has a name twice
    /// there, whether or not anything mentions them (`Scoper::check_not_module_param`). So `no` is respelled if a block's parameter is spelled like it. If it cannot
    /// be, a further walk over the module respells the block's parameter; if that cannot be respelled either, the group is left out. (A record's parameters and fields
    /// join them too, but the kernel refuses a record with a name twice among them.)
    fn joins_the_blocks(&mut self, no: u32) {
        let base = Arc::clone(&self.bound[no as usize].base);
        let alike: Vec<u32> = (self.scope[self.of_blocks.clone()].iter())
            .map(|(_, parameter)| *parameter)
            .filter(|parameter| self.bound[*parameter as usize].base == base)
            .collect();
        if alike.is_empty() {
            return;
        }
        if !self.bound[no as usize].fixed {
            self.bound[no as usize].primed = true;
            return;
        }
        // (where a further walk respells the block's parameter, this walk goes on, for what it notes)
        let gives_way =
            (alike.iter()).all(|parameter| self.bound[*parameter as usize].early.is_some());
        self.stands_in_the_way(&alike, None);
        if !gives_way {
            self.cannot_be_read_back(|| twice_in_one_telescope(&base));
        }
    }

    /// Takes out of view all but the first `len` names of `scope`.
    fn leave(&mut self, len: usize) {
        while self.scope.len() > len {
            let (id, no) = self.scope.pop().expect("the loop's condition");
            if let Some(id) = id {
                self.by_id.get_mut(&id).expect("it is in force").pop();
            }
            let base = &self.bound[no as usize].base;
            self.by_name.get_mut(base).expect("it is in view").pop();
            for part in parts_of(base) {
                *self
                    .parts
                    .get_mut(part)
                    .expect("counted when it came into view") -= 1;
            }
        }
    }

    /// Whether a reader takes the bare name `name` here for a part of an operator.
    fn is_part(&self, name: &str) -> bool {
        self.p.parts.contains(name) || self.parts.get(name).is_some_and(|n| *n > 0)
    }

    /// `name` as a text writes it. What stands behind `package.` is a whole name.
    fn as_written(&self, name: &str) -> String {
        match name.strip_prefix(BEHIND_PACKAGE) {
            Some(whole) => format!("{BEHIND_PACKAGE}{}", crate::names::written(whole)),
            None => crate::names::written(name).into_owned(),
        }
    }

    /// The names in view that keep the spelling `name` and that a reader finds before `behind`; before what lies behind them all, if that is `None`.
    fn nearer(&self, name: &str, behind: Option<u32>) -> Vec<u32> {
        let Some(alike) = self.by_name.get(name) else {
            return Vec::new();
        };
        // (an earlier layer first; within a layer, what came into view last)
        let rank = |k: usize| (self.bound[alike[k] as usize].layer, std::cmp::Reverse(k));
        let own = behind.and_then(|no| alike.iter().position(|b| *b == no));
        (0..alike.len())
            .filter(|k| own.is_none_or(|own| rank(*k) < rank(own)))
            .map(|k| alike[k])
            .filter(|no| !self.bound[*no as usize].primed)
            .collect()
    }

    /// Whether a name in view that cannot be respelled has the spelling `name`.
    fn is_hidden_for_good(&self, name: &str) -> bool {
        (self.nearer(name, None).iter()).any(|no| self.bound[*no as usize].fixed)
    }

    /// What a reader finds for the bare name `name` among the names in view.
    fn found(&self, name: &str) -> Option<u32> {
        let alike = self.nearer(name, None);
        let rank = |k: &usize| (self.bound[alike[*k] as usize].layer, std::cmp::Reverse(*k));
        (0..alike.len()).min_by_key(rank).map(|k| alike[k])
    }

    /// Sees to it that no nearer name is read where `name` is written. `behind`: which of the names in view is meant; `None`: none of
    /// them, but something that lies behind them all. Each nearer name of that spelling is respelled. Returns those that cannot be.
    fn unhide(&mut self, name: &str, behind: Option<u32>) -> Vec<u32> {
        let mut left = self.nearer(name, behind);
        left.retain(|nearer| {
            let b = &mut self.bound[*nearer as usize];
            b.primed = !b.fixed;
            !b.primed
        });
        left
    }

    /// No way is left to write a name so that a reader finds what is meant, because of `hiders`. A further walk over the module respells `hidden` itself, if that is
    /// a name that an `open` line brought: a kernel item holds its variables' names, but no name that an `open` line brings. Else those of `hiders` that
    /// an earlier group's walk wrote; or, if one of them cannot be respelled so, `hidden`, if such a walk wrote it.
    fn stands_in_the_way(&mut self, hiders: &[u32], hidden: Option<u32>) {
        if hiders.is_empty() {
            return;
        }
        let early = |no: &u32| self.bound[*no as usize].early;
        let own = hidden.as_ref().and_then(early);
        let mut found: Vec<Early> = hiders.iter().filter_map(early).collect();
        if found.len() < hiders.len() || matches!(own, Some(Early::Opened(_))) {
            found = own.into_iter().collect();
        }
        self.p.noted.in_the_way.extend(found);
    }

    /// The group's print would be read as something other than what was built, for this reason, and the walk has no way to mend that: the group is left out.
    fn cannot_be_read_back(&mut self, why: impl FnOnce() -> String) {
        self.unreadable.get_or_insert_with(why);
    }

    /// The node `t` of `ast` as a whole, as a recorded type says it.
    fn whole(&self, ast: &Ast, t: TmRef) -> Option<About> {
        Some(About::Node(ast.tree(), ast.as_built(t)))
    }

    /// A use of the binder or declared name `no`.
    fn uses(&mut self, no: u32, from: Span) {
        self.uses_as(no, from, Mark::Uses(no));
    }

    /// A use of `no`, which stands for `what`.
    fn uses_as(&mut self, no: u32, from: Span, what: Mark) {
        let base = Arc::clone(&self.bound[no as usize].base);
        let mut past = match self.bound[no as usize].primed {
            true => Vec::new(),
            false => self.unhide(&base, Some(no)),
        };
        // (what hides it cannot be respelled: then it is, if it can be; but a record's parameter, whose name the kernel's item holds, waits for a further walk that can)
        let waits = || {
            (self.record.iter()).any(|(_, own)| own.contains(&no))
                && (past.iter()).all(|it| self.bound[*it as usize].early.is_some())
        };
        if !past.is_empty() && !self.bound[no as usize].fixed && !waits() {
            self.bound[no as usize].primed = true;
            past.clear();
        }
        // (a further walk may mend it; if none does, the surface has no way yet to say which of the names alike is meant)
        self.stands_in_the_way(&past, Some(no));
        if !past.is_empty() {
            self.cannot_be_read_back(|| hidden(&base));
        }
        // (respelled, it is no part any more)
        let a_part = std::mem::take(&mut self.heads_a_term)
            && self.is_part(&base)
            && !self.bound[no as usize].primed;
        self.parenthesized(a_part, |pen| {
            pen.name(TokKind::Name, Text::Of(no), what, from)
        });
    }

    /// A use of the variable `id`.
    fn local(&mut self, id: BinderId, from: Span) {
        let no = self.by_id.get(&id).and_then(|v| v.last().copied());
        self.uses(no.expect("the session's check found each use bound"), from);
    }

    /// A use of the variable `id` in a formula, a dimension's or a cofibration's, which as a whole stands at `from`: the tree has no place for the variable
    /// itself.
    fn variable_of_a_formula(&mut self, id: BinderId, from: Span) {
        self.local(id, from);
    }

    /// A use of the name that the token `tok` declares in this group.
    fn member(&mut self, tok: TokIx, from: Span) {
        let no = self.by_tok.get(&tok).copied();
        self.uses(
            no.expect("a group mentions as its own only a name that is in view"),
            from,
        );
    }

    /// How the item `g` is written where the walk stands.
    fn spelling(&mut self, g: GlobalId) -> String {
        let row = (self.rows.row)(g);
        // (Two data types of the module may share a constructor's name. Bare, it means them all: one that is meant alone is written behind its type. So is one whose name is
        // hidden by a name that cannot be respelled, such as a constructor of the type that is being declared.)
        let of_the_module = |at: u32| row.whole[..at as usize] == *self.p.home.prefix;
        let own = &row.whole[row.own.unwrap_or(0) as usize..];
        let others = |(_, items): &(Source, Vec<GlobalId>)| items.iter().any(|i| *i != g);
        let best = match row.kind {
            GlobalKind::Con { sort }
                if row.own.is_some_and(of_the_module)
                    && !self.p.renamed.contains_key(&g)
                    && (self.p.brought.get(own).is_some_and(others)
                        || self.is_hidden_for_good(own)) =>
            {
                Err(sort)
            }
            _ => self.by_the_best_way(g),
        };
        best.unwrap_or_else(|sort| {
            self.before_a_constructor = true;
            let its_type = self.by_the_best_way(sort).expect("no constructor");
            self.before_a_constructor = false;
            format!("{its_type}.{own}")
        })
    }

    /// [`Pen::spelling`] without its rule for the module's own constructors: the name that the print has given `g`, else the best way that the header and the module's own
    /// names give, else the whole name. `Err`: the data type behind which the constructor `g` is to be written.
    fn by_the_best_way(&mut self, g: GlobalId) -> Result<String, GlobalId> {
        if let Some(name) = self.p.renamed.get(&g)
            && !(name.contains('.') && self.is_hidden_for_good(first_name(name)))
        {
            return Ok(name.to_string());
        }
        let row = (self.rows.row)(g);
        let (shut, open): (Vec<_>, Vec<_>) = (self.p.home.ways_to(&row.whole, row.own).into_iter())
            .partition(|way| self.is_shut(&row, way));
        let is_shut = |s: &str| shut.iter().any(|way| *way.text(&row.whole) == *s);
        // (a generated binder hides nothing, since it is respelled; unless it cannot be)
        let hides = |b: &&u32| {
            let b = &self.bound[**b as usize];
            !b.primed && (!b.generated || b.fixed)
        };
        let in_view = |s: &str| {
            (self.by_name.get(first_name(s))).map_or(0, |alike| alike.iter().filter(hides).count())
        };
        // Where a bare name for `g` cannot stand though it means `g`. A tactic's name that is a part of an operator in scope: in parentheses it takes no list and no option. A name to
        // unfold that the prelude brings: a reader unfolds by a bare name only what a line of the header or the module itself gives the right to (`scope/blocks.rs`, `unfolded`).
        // And where it means the type that `g` stands behind, `use Prim.{Dec as yes}`: [`Pen::a_row_hides`] lets that pass, for the first name of a path behind the type.
        let a_tactic = matches!(row.kind, GlobalKind::Tactic(..));
        let bare_ways: Vec<Spelling> = match row.kind {
            GlobalKind::Con { .. } => {
                let mut ways = self.p.home.ways_to(&row.whole, row.own);
                ways.retain(|way| !way.text(&row.whole).contains('.'));
                ways
            }
            _ => Vec::new(),
        };
        let cannot_stand = |s: &str| match self.p.brought.get(s) {
            Some((from, items)) if items.contains(&g) => {
                (a_tactic && self.is_part(s))
                    || (self.names_what_unfolds && *from == Source::Prelude)
            }
            Some(_) => bare_ways.iter().any(|way| *way.text(&row.whole) == *s),
            None => false,
        };
        let hidden = |s: &str| {
            in_view(s) + usize::from(self.a_row_hides(s, g) || cannot_stand(s) || is_shut(s))
        };
        let (mut way, past) = self.p.home.written_where(&row.whole, row.own, &hidden);
        let no_way = open.is_empty();
        let takes_nothing = self.names_what_unfolds || self.before_a_constructor;
        if no_way {
            self.p.noted.whole.insert(g);
            (self.p.noted.whole_in_a_term).extend((!takes_nothing).then_some(g));
        }
        // (No way is free: the best one is cleared, if it can be. An own item is not written whole here: inside its `module _` blocks that would mean it at
        // other arguments. For an item of the prelude's nothing is cleared, since `package.Prim.x` is always free: a given name stays.)
        let own = row.whole.starts_with(&*self.p.home.prefix);
        let of_the_prelude = row
            .own
            .is_some_and(|at| row.whole[..at as usize] == *PRIM_PREFIX);
        let a_given_name_stays = of_the_prelude && in_view(&way.text(&row.whole)) > 0;
        if past > 0
            && !of_the_prelude
            && let Some(best) = open.into_iter().next()
        {
            let text = best.text(&row.whole);
            let hiders = self.unhide(first_name(&text), None);
            if own {
                self.stands_in_the_way(&hiders, None);
            }
            if (hiders.is_empty() && !self.a_row_hides(&text, g)) || own {
                way = best;
            }
        }
        // (Where no path leads to the item's module: through one that passes the item on, as in a goal. The search is spared while a line may still be chosen for the item.)
        let whole = matches!(way, Spelling::ByName | Spelling::Whole);
        let asks = whole && row.own.is_some() && (self.p.further || !no_way);
        let around = self.rows.around.filter(|_| asks);
        let a_field = |_: &str| matches!(row.kind, GlobalKind::Field { .. });
        let through = around.and_then(|it| it.way_to(&it.as_asked(&row.whole, a_field)));
        if let GlobalKind::Con { sort } = row.kind
            && (whole || matches!(way, Spelling::Behind(..)))
            && !own
            && !matches!(through, Some(Spelling::Through(_)))
        {
            // (a name that passes levels to the type passes none to a constructor)
            if let Some(its_type) = self.p.some_way(sort).filter(|_| whole) {
                return Ok(format!("{its_type}.{}", self.own_name(g)));
            }
            // (behind its module's name a constructor's name means all that share it there)
            if (self.rows.shares_its_name)(g) {
                return Err(sort);
            }
        }
        // (what is unfolded is the item, whatever its name passes: so such a name serves where no path leads)
        if whole
            && self.names_what_unfolds
            && !matches!(through, Some(Spelling::Through(_)))
            && self.is_shut(&row, &Spelling::Whole)
            && let Some(text) = self.p.some_way(g)
        {
            return Ok(text.to_string());
        }
        if whole && self.is_shut(&row, &Spelling::Whole) {
            self.p.noted.shut.insert(g);
            if let GlobalKind::Con { sort } = row.kind {
                self.p.noted.shut.insert(sort);
            }
        }
        let text = match &through {
            Some(Spelling::Through(path)) => self.p.home.mounts.written(path),
            _ if whole => self.p.home.mounts.written(&row.whole),
            _ => way.text(&row.whole),
        };
        let text = text.into_owned();
        let hidden = a_given_name_stays
            || !self.unhide(first_name(&text), None).is_empty()
            || self.a_row_hides(&text, g);
        Ok(match hidden {
            // (a whole name whose first name, its library's or the prelude's, is hidden)
            true if whole => format!("{BEHIND_PACKAGE}{text}"),
            _ => text,
        })
    }

    /// Whether `way` goes down from a module, or as the whole name from a library, to the module of `row` and would not read back.
    fn is_shut(&self, row: &Row, way: &Spelling) -> bool {
        let from = match way {
            Spelling::Behind(_, from) => *from,
            Spelling::Whole => first_name(&row.whole).len() as u32 + 1,
            _ => return false,
        };
        let module = |upto: u32| &row.whole[..upto as usize - 1];
        (row.own)
            .is_some_and(|own| own > from && !(self.rows.leads_down)(module(from), module(own)))
    }

    /// A use of the module's own item `g` by the module's whole path, which means it as other modules see it ([`Head::FromOutside`]): inside the item's blocks no
    /// shorter way says that. A constructor whose name others have goes behind its type.
    fn meant_from_outside(&mut self, g: GlobalId, from: Span) {
        let own = self.own_name(g);
        let others = |(_, items): &(Source, Vec<GlobalId>)| items.iter().any(|i| *i != g);
        let name = match (self.rows.row)(g).kind {
            GlobalKind::Con { sort } if self.p.brought.get(&own).is_some_and(others) => {
                format!("{}.{own}", self.whole_path_of(sort))
            }
            _ => self.whole_path_of(g),
        };
        self.written(&name, Mark::Is(self.item(g)), from);
    }

    /// The module's whole path to its own item `g`, behind `package.` where a nearer name would be read in its place.
    fn whole_path_of(&mut self, g: GlobalId) -> String {
        let whole = (self.p.home.mounts.written(&(self.rows.row)(g).whole)).into_owned();
        let hidden =
            !self.unhide(first_name(&whole), None).is_empty() || self.a_row_hides(&whole, g);
        match hidden {
            true => format!("{BEHIND_PACKAGE}{whole}"),
            false => whole,
        }
    }

    /// Whether a reader who has passed every name in view finds something else where `name` is written for the item `g`: a bare name that the header brings
    /// or the module has declared is spelled like `name`, or like its first name as a reader takes it ([`first_name`]), and means neither `g` nor the type that `g` is written behind. (A
    /// reader looks the first name of a path up as a term's before it takes it for a library's or the prelude's, and then reads the rest as
    /// projections: `scope/means.rs`, `head`. But a name that the header gives a module comes before what `use` lines and the prelude bring: a path to `g` behind it, and its first
    /// name, are hidden only where a member of the item covers the path.) A bare name under which the header brings several constructors means them all, so it hides
    /// each of them that is meant alone.
    fn a_row_hides(&self, name: &str, g: GlobalId) -> bool {
        let Some((from, items)) = self.p.brought.get(first_name(name)) else {
            return false;
        };
        let row = (self.rows.row)(g);
        // (Asked of a bare name, this lets it pass as a path's first name. Not if it is itself a way to `g`: bare, it means what was brought.)
        let by_a_module = || {
            let ways = self.p.home.ways_to(&row.whole, row.own);
            let (down, others): (Vec<_>, Vec<_>) = (ways.iter())
                .map(|way| (matches!(way, Spelling::Behind(..)), way.text(&row.whole)))
                .partition(|(down, _)| *down);
            *from != Source::Module
                && !self.p.covered.contains(name)
                && (down.iter()).any(|(_, text)| **text == *name || first_name(text) == name)
                && (others.iter()).all(|(_, text)| **text != *name)
        };
        let behind = match row.kind {
            GlobalKind::Con { sort } => Some(sort),
            GlobalKind::Field { record, .. } => Some(record),
            _ => None,
        };
        let shared =
            first_name(name) == name && items.contains(&g) && items.iter().any(|other| *other != g);
        let meant = items.contains(&g) || behind.is_some_and(|owner| items.contains(&owner));
        shared || !(meant || by_a_module())
    }

    /// A use of the item `g`.
    fn global(&mut self, g: GlobalId, from: Span) {
        let name = self.spelling(g);
        if name.contains('@') {
            let shown = crate::names::shown(&name);
            self.cannot_be_read_back(|| format!("it names `{shown}`, which no text can write"));
        }
        self.written(&name, Mark::Is(self.item(g)), from);
    }

    /// The item `g` on an `unfolding` line or after `unfold`.
    fn unfolded(&mut self, g: GlobalId, from: Span) {
        self.names_what_unfolds = true;
        self.global(g, from);
        self.names_what_unfolds = false;
    }

    /// The head `op` as a name in view, if it is one: a variable, a name of the group's, a name that an `open` line in force brings.
    fn in_view(&self, ast: &Ast, op: &Head) -> Option<u32> {
        match op {
            Head::Sibling(tok) | Head::Where(tok) => self.by_tok.get(tok).copied(),
            Head::Local(id) => self.by_id.get(id).and_then(|v| v.last().copied()),
            Head::ProjOf { of, field } => {
                self.opened_at(ast, *of, *field).map(|k| self.of_opened[k])
            }
            _ => None,
        }
    }

    /// What a use of the item `g` stands for.
    fn item(&self, g: GlobalId) -> Stands {
        Stands::Global(name_in_a_place(self.rows.row, g))
    }

    /// What a bare name stands for that the constructors `candidates` share.
    fn one_of(&self, candidates: &[GlobalId]) -> Stands {
        one_of(self.rows.row, candidates)
    }

    /// How the bare name is written that the constructors `candidates` share: by the best text that the module has for every one of
    /// them, which after `use M.{nil as empty}` is `empty`. If it has none, by the name under which the first of them was declared.
    fn shared_name(&self, candidates: &[GlobalId]) -> String {
        let first = in_order(self.rows.row, candidates)[0].1;
        let best = self.shared_texts(candidates).into_iter().next();
        best.map_or_else(|| self.own_name(first), |(text, _)| text)
    }

    /// The texts that the module has for every one of `candidates`, the best first, each with whether it is a whole path.
    fn shared_texts(&self, candidates: &[GlobalId]) -> Vec<(String, bool)> {
        // (a name that the prelude or a line brings for each of them)
        let for_all = |(_, (_, items)): &(&String, &(Source, Vec<GlobalId>))| {
            candidates.iter().all(|c| items.contains(c))
        };
        let brought = (self.p.brought.sorted().filter(for_all)).map(|(name, _)| name.clone());
        let row = (self.p.together.iter()).find(|(row, _)| row.all == candidates);
        let behind = row.and_then(|(_, text)| text.clone());
        let whole = |path: &str| (self.p.home.mounts.written(path).into_owned(), true);
        let texts = |(_, c): &(Arc<str>, GlobalId)| -> Vec<(String, bool)> {
            let row = (self.rows.row)(*c);
            let ways = self.p.home.ways_to(&row.whole, row.own);
            let own = self.p.home.short(&row.whole).len() < row.whole.len();
            // (A bare name that a line brings goes by the whole name, which they may share: it may be brought for one of them alone.)
            let open = (ways.iter().chain([&Spelling::Whole]))
                .filter(|way| !matches!(way, Spelling::As(name) if !name.contains('.')))
                .filter(|way| own || !self.is_shut(&row, way));
            let text = |way: &Spelling| match way {
                Spelling::Whole => whole(&row.whole),
                _ => (way.text(&row.whole).into_owned(), false),
            };
            open.map(text).collect()
        };
        let named = in_order(self.rows.row, candidates);
        let (first, others) = named.split_first().expect("the session's check found one");
        let others: Vec<_> = others.iter().map(texts).collect();
        let shared = |text: &_| others.iter().all(|theirs| theirs.contains(text));
        let to_the_row = row.and_then(|(row, _)| {
            let path = format!("{}.{}", row.module, row.rest);
            match self.rows.around.and_then(|around| around.way_to(&path)) {
                None => Some(whole(&path)),
                Some(Spelling::Through(path)) => Some(whole(&path)),
                Some(_) => None,
            }
        });
        (brought.chain(behind).map(|text| (text, false)))
            .chain(texts(first).into_iter().filter(shared))
            .chain(to_the_row)
            .filter(|(text, _)| !self.p.covered.contains(text))
            .collect()
    }

    /// The name under which `g` was declared.
    fn own_name(&self, g: GlobalId) -> String {
        let row = (self.rows.row)(g);
        row.whole[row.own.unwrap_or(0) as usize..].to_string()
    }

    /// [`Pen::shared_name`], noted for whoever chooses the print's own lines ([`Noted::shared`]).
    fn shared_and_noted(&mut self, candidates: &[GlobalId]) -> String {
        let name = self.shared_name(candidates);
        (self.p.noted.shared).insert((name.clone(), candidates.to_vec()));
        name
    }

    /// A constructor's name: one constructor's, or the bare name that several share.
    fn constructor(&mut self, candidates: &[GlobalId], from: Span) {
        if let [one] = candidates {
            return self.global(*one, from);
        }
        let best = self.shared_and_noted(candidates);
        let texts = self.shared_texts(candidates);
        // (no name serves them all, and the one that is written means something else here)
        let others =
            |(_, items): &(Source, Vec<GlobalId>)| !candidates.iter().any(|c| items.contains(c));
        if texts.is_empty() && self.p.brought.get(&best).is_some_and(others) {
            self.cannot_be_read_back(|| NO_SHARED_NAME.to_string());
        }
        // (As for one item: the first text that no name hides which cannot give way, else a whole path behind `package.`. A line's name for a module comes before its name for an item.)
        let free = |(text, whole): &&(String, bool)| {
            let first = first_name(text);
            let hides = |(from, _): &(Source, _)| *whole || *from == Source::Module;
            !self.is_hidden_for_good(first)
                && (first == text || !self.p.brought.get(first).is_some_and(hides))
        };
        let name = match (texts.iter().find(free), texts.iter().find(|it| it.1)) {
            (Some((text, _)), _) => text.clone(),
            (None, Some((whole, _))) => format!("{BEHIND_PACKAGE}{whole}"),
            (None, None) => {
                let hidden = (!texts.is_empty()).then(|| candidates.to_vec());
                self.p.noted.shared_and_hidden.extend(hidden);
                best
            }
        };
        self.written(&name, Mark::Is(self.one_of(candidates)), from);
    }

    /// The module's source at `at`; nothing if that is no range of it.
    fn host_text(&self, at: Span) -> &'a str {
        match at.holds_in(self.rows.tk.src()) {
            true => at.text(self.rows.tk.src()),
            false => "",
        }
    }

    /// The label that the token `tok` names. (antt's own token of a projection holds the dot.)
    fn label_text(&self, tok: TokIx) -> &'a str {
        self.rows.tk.text(tok).trim_start_matches('.')
    }

    /// A name that no scope resolves, such as a field's or a named argument's, which stands for `stands`. `dot`: behind the dot of a
    /// projection.
    fn label(&mut self, tok: TokIx, dot: bool, stands: Stands) {
        let tk = self.rows.tk;
        let name = match dot || self.is_a_bare_number(tok) {
            true => crate::names::label(self.label_text(tok)),
            // (an update's `t.0x1` is the field `1` of `t`, and `t.«0x1»` a field of that name)
            false if tk.tokens().kind(tok) == TokKind::QName => {
                tk.tokens().written(tk.src(), tok).into()
            }
            false => crate::names::written(self.label_text(tok)),
        };
        let (kind, text) = match dot {
            true => (TokKind::ProjName, format!(".{name}")),
            false => (TokKind::Name, name.into_owned()),
        };
        if dot {
            self.next_kind = Some(antt_ide::TokenKind::Projection);
        }
        self.name(
            kind,
            Text::Own(text.into()),
            Mark::Is(stands),
            self.rows.tk.span(tok),
        );
        self.ann.last_mut().expect("just pushed").glued = dot;
        if let Some(mark) = self.marks.last_mut() {
            (mark.skip, mark.label) = (u32::from(dot), Some(tok));
        }
    }

    // ---- declarations

    /// The level parameters `toks` come into scope, written in braces if there are any.
    fn level_names(&mut self, ast: &Ast, toks: &[TokIx]) {
        if toks.is_empty() {
            return;
        }
        self.opens(TokKind::LBrace, None, false);
        for tok in toks {
            let no = self.bound(*tok, true);
            let k = self.levels.len() as u32;
            let bound = ast.level_bounds().iter().find(|it| it.0 == k);
            self.parenthesized(bound.is_some() && toks.len() > 1, |pen| {
                pen.next_kind = Some(antt_ide::TokenKind::Level);
                pen.binds(no, *tok);
                if let Some((_, least)) = bound {
                    pen.word(TokKind::Name, Text::Fixed("≥"));
                    pen.level(least, 0, pen.rows.tk.span(*tok));
                }
            });
            self.levels.push(no);
        }
        self.closes();
    }

    /// `mod _`, or `mod` and the module's own last name for the line whose body is the file.
    fn begins_a_section(&mut self, the_files: bool) {
        self.rw(Rw::Mod);
        if !the_files {
            return self.rw(Rw::Underscore);
        }
        let home = &self.p.home;
        let whole = home.mounts.written(home.prefix.trim_end_matches('.'));
        let own = whole.rsplit('.').next().expect("a path has a name");
        let own = crate::names::written(&atoms::canonical(own)).into_owned();
        self.word(TokKind::Name, Text::Own(own.into()));
    }

    /// The header of a `mod _` block, or the file's `mod … where` line. Returns what it binds: its level parameters and its variables.
    fn block_header(
        &mut self,
        ast: &Ast,
        (binders, levels): (&[Binder], &[TokIx]),
        as_a_line: bool,
    ) -> (Vec<u32>, Parameters) {
        self.line(match as_a_line {
            true => DeclSort::Import,
            false => DeclSort::Other,
        });
        self.begins_a_section(as_a_line);
        let (first_level, first) = (self.levels.len(), self.scope.len());
        self.level_names(ast, levels);
        self.seen_by_other_groups = true;
        self.telescope(ast, binders, Telescope::Parameters);
        self.seen_by_other_groups = false;
        self.ends_the_head();
        let variables = self.scope[first..].iter();
        (
            self.levels[first_level..].to_vec(),
