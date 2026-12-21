// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The net under the print of a built module. The printer spells names by a model of the scope checker ([`super`]), and a model can fall short. So
//! when a module's print is written, antt's own scope checker reads it, elaborating nothing, and each group that it reads is held against the
//! group that was built: the same tree, up to what hangs on who made its names and to the order of the constructors that share a name ([`crate::incr::key::GroupKey::likeness`]), and to a tactic's own set that only the reading has. What the model
//! misses is then seen, whatever it is: a name that a reader finds something else for, an application that is grouped otherwise, a line
//! that layout takes for something else.
//!
//! The module's table is held too: what the reading exports against what was built ([`tables_differ`]). docs/printing-what-was-built.md, section 3, says what the net does not see.

use crate::ast::{Arg, Ast, Binder, BinderKind, Dim, GlobalId, Head, Passes, Tm, TmRef};
use crate::hash::Map;
use crate::names::Origin;
use crate::scope::{
    Admit, FieldsOpened, FileId, GlobalKind, GlobalTable, ModuleExports, ModuleId, NamesOnly,
    ScopeError, ScopeErrorKind, Scoped, ScopedKind, Toks,
};
use crate::span::Span;
use crate::token::TokIx;

/// `g` as two readings are compared ([`even_out`]).
pub(crate) fn comparable(g: &Scoped) -> Scoped {
    let mut g = g.clone();
    even_out(&mut g);
    g
}

/// Takes out of `g` what two readings of one text, or a built tree and its print's reading, may differ in and mean the same by. The list of what `open` lines
/// above the group bring goes: it only decides how the group is displayed. So do the `open` lines of `where` blocks, which the print leaves out, and the record that a host names for an opened value, which no text names. Each application of an operator becomes the application of its
/// name, which the print writes where the operator's form is not in force. One Π over several binders is split at each
/// unnamed domain, and a product's last component loses its name and, unless the type that it shares calls a tactic, gets a type of its own, as a text has them. The numerals `0` and `1` become the ends of a dimension, which
/// is how a text's are read; the elaborator makes the numeral of them again where a number is wanted. What a host says of a whole `mutual` block, that it is
/// private, is said of each member.
fn even_out(g: &mut Scoped) {
    // (a loop: groups nest as deep as a text likes)
    let mut todo = vec![g];
    while let Some(g) = todo.pop() {
        even_out_the_terms(g);
        match &mut g.kind {
            ScopedKind::Function { clauses, .. } => {
                for c in clauses.iter_mut() {
                    (c.where_).retain(|w| !matches!(w.kind, ScopedKind::Open { .. }));
                }
                todo.extend(clauses.iter_mut().flat_map(|c| &mut c.where_));
            }
            ScopedKind::Mutual(members) => {
                // (in a text each member says for itself whether it is private, and the block says nothing)
                let private = std::mem::take(&mut g.private);
                members.iter_mut().for_each(|m| m.private |= private);
                todo.extend(members);
            }
            ScopedKind::Open { record, .. } => *record = None,
            ScopedKind::Data(_) | ScopedKind::Record(_) | ScopedKind::Ruleset { .. } => {}
        }
    }
}

/// Takes the tactics' own sets off the calls in `g`, and gives each tactic with the set that it had.
fn without_own_sets(g: &mut Scoped) -> Vec<(GlobalId, Tm)> {
    let (mut todo, mut all) = (vec![g], Vec::new());
    while let Some(g) = todo.pop() {
        for t in (0..g.ast.len() as u32).map(TmRef) {
            if let call @ Tm::Tactic { own: Some(_), .. } = g.ast.get(t)
                && let mut call = call.clone()
                && let Tm::Tactic { tactic, own, .. } = &mut call
            {
                all.extend(own.take().map(|set| (*tactic, g.ast.get(set).clone())));
                g.ast.replace(t, call);
            }
        }
        match &mut g.kind {
            ScopedKind::Function { clauses, .. } => {
                todo.extend(clauses.iter_mut().flat_map(|c| &mut c.where_))
            }
            ScopedKind::Mutual(members) => todo.extend(members),
            _ => {}
        }
    }
    all
}

/// [`even_out`], of `g`'s own arena.
fn even_out_the_terms(g: &mut Scoped) {
    g.opened.clear();
    // (`Passes::by_way_of` is a shortcut to the same arguments, which a host may leave out)
    for t in g.ast.terms_mut() {
        if let Tm::Head(head) | Tm::OpApp { op: head, .. } = t {
            match head {
                Head::Global(_, it) => *it = Passes::by(it.steps().to_vec()),
                Head::Derived(it) => it.passes = Passes::by(it.passes.steps().to_vec()),
                _ => {}
            }
        }
    }
    for k in 0..g.ast.len() as u32 {
        let t = TmRef(k);
        let (op, args) = match g.ast.get(t).clone() {
            Tm::OpApp { op, args, .. } => (op, args),
            Tm::Numeral(digits) if matches!(&*digits, "0" | "1") => {
                let end = if &*digits == "0" { Dim::Zero } else { Dim::One };
                g.ast.replace(t, Tm::Dim(end));
                continue;
            }
            Tm::Pi(binders, cod) => {
                split_at_the_unnamed(&mut g.ast, t, binders, cod);
                continue;
            }
            Tm::Times(mut components) => {
                if let Some(last) = components.last_mut() {
                    // (written again, the type stands under the names before it, which a tactic in it would reach)
                    let (mut todo, mut a_tactic) = (vec![last.ty], false);
                    while let Some(part) = todo.pop().filter(|_| last.repeats) {
                        a_tactic |= matches!(g.ast.get(part), Tm::Tactic { .. });
                        g.ast.children(part, &mut todo);
                    }
                    (last.name, last.repeats) = (None, a_tactic);
                }
                g.ast.replace(t, Tm::Times(components));
                continue;
            }
            _ => continue,
        };
        let Some(args) = args.into_iter().collect::<Option<Vec<_>>>() else {
            continue;
        };
        let named = match op {
            Head::ProjOf { of, field } => Tm::Proj(of, field),
            head => Tm::Head(head),
        };
        // (a host may build an operator's application with no place at all: that is its name)
        let Some((last, before)) = args.split_last() else {
            g.ast.replace(t, named);
            continue;
        };
        let at = g.ast.span(t);
        let mut f = g.ast.push(at, named);
        for a in before {
            f = g.ast.push(at, Tm::App(f, Arg::Explicit(*a)));
        }
        g.ast.replace(t, Tm::App(f, Arg::Explicit(*last)));
    }
}

/// In a text an unnamed domain is a Π of its own, `(x : A) → B → C`. A host can build one Π over several binders with such a domain among them: it becomes the Πs
/// that the text gives.
fn split_at_the_unnamed(ast: &mut Ast, t: TmRef, binders: Vec<Binder>, cod: TmRef) {
    let unnamed = |b: &Binder| b.name.is_none() && b.kind != BinderKind::Cof;
    if binders.len() < 2 || !binders.iter().any(unnamed) {
        return;
    }
    // the runs, each an unnamed domain or what stands between two of them
    let mut runs: Vec<Vec<Binder>> = Vec::new();
    for b in binders {
        match runs.last_mut() {
            Some(run) if !unnamed(&b) && !run.iter().any(unnamed) => run.push(b),
            _ => runs.push(vec![b]),
        }
    }
    let at = ast.span(t);
    let mut cod = cod;
    while runs.len() > 1 {
        let run = runs.pop().expect("more than one");
        cod = ast.push(at, Tm::Pi(run, cod));
    }
    ast.replace(t, Tm::Pi(runs.pop().expect("one is left"), cod));
}

/// A group that the print holds, as it was built.
#[derive(Clone, Copy)]
pub(crate) struct AsBuilt<'k> {
    pub group: &'k Scoped,
    /// the ids that the session gave its names
    pub minted: &'k [(TokIx, GlobalId)],
    /// of an `open` line, the fields that the session found for its names
    pub fields: Option<&'k FieldsOpened>,
    /// what the session calls it
    pub name: &'k str,
    /// its number among the groups that were kept of the module
    pub nth: usize,
}

/// A group that is read otherwise than it was built.
pub(crate) struct Listed {
    /// its number among the groups that were kept of the module, if it is one of them
    pub nth: Option<usize>,
    /// what the session calls it, or what the reading does, or [`THE_MODULE`]
    pub name: String,
    pub how: String,
    pub kind: Kind,
}

/// In what way a group is read otherwise than it was built.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Kind {
    /// as something else, in silence
    SomethingElse,
    /// the reader refuses it: so whoever reads the print back hears of it
    Refused,
    /// The reader has nothing in its place: it went past it, for what it made of another group, or ended before it. Whoever reads the print back misses it
    Lost,
    /// this run's stack ran out in the reading, or a check of antt's own failed in it: nothing is known of the group
    NotRead,
}

/// What stands before the scope checker's own words, where it refuses something.
pub(crate) const REFUSES_IT: &str = "the scope checker refuses it: ";

/// What stands in [`super::Printed::read_otherwise`] for the name of a group where the whole text is meant.
pub(crate) const THE_MODULE: &str = "(module)";

/// The session's side of the scope check of a print ([`Admit`]). It elaborates nothing. Each group that the scope checker reads gets the ids of the group that
/// was built in its place, so that the module's own items are the same items in both readings, and is held against that group.
pub(crate) struct Net<'k> {
    /// the groups that the print holds, in its order
    built: Vec<AsBuilt<'k>>,
    /// for each of them, the name by which it is found again in the reading ([`found_by`])
    found_by: Vec<Option<&'k str>>,
    /// which of them is found by each such name
    by_name: Map<&'k str, usize>,
    /// the table that their names are in
    tk: Toks<'k>,
    /// how many of them the scope checker has come to or passed
    read: usize,
    /// which `module _` block of the reading each built one is, and the other way round
    blocks: (Map<ModuleId, ModuleId>, Map<ModuleId, ModuleId>),
    file: FileId,
    stack: antt_terms::StackBudget,
    /// the groups that are read otherwise than they were built
    otherwise: Vec<Listed>,
    /// [`AsBuilt::fields`] of the group read last, if it was read as it was built
    fields: Option<&'k FieldsOpened>,
}

impl<'k> Net<'k> {
    pub(crate) fn new(
        built: Vec<AsBuilt<'k>>,
        tk: Toks<'k>,
        file: FileId,
        stack: antt_terms::StackBudget,
    ) -> Net<'k> {
        let found_by: Vec<_> = built.iter().map(|built| found_by(tk, built)).collect();
        // (Of two that are found by one name, the first. A `mutual` block is found by each member's first name too: if it is refused, the member at fault
        // is told first.)
        let given = |tok: &TokIx| !matches!(tk.origin(*tok), Origin::Generated { .. });
        let members = |k: usize| match &built[k].group.kind {
            ScopedKind::Mutual(members) => members.iter().filter_map(first_declared).collect(),
            _ => Vec::new(),
        };
        let mut by_name = Map::default();
        for k in (0..built.len()).rev() {
            by_name.extend(
                members(k)
                    .iter()
                    .filter(|tok| given(tok))
                    .map(|tok| (tk.text(*tok), k)),
            );
            by_name.extend(found_by[k].map(|by| (by, k)));
        }
        Net {
            by_name,
            found_by,
            built,
            tk,
            read: 0,
            fields: None,
            blocks: Default::default(),
            file,
            stack,
            otherwise: Vec::new(),
        }
    }

    /// The scope check is over: the groups that it never came to are read otherwise too. Not so if it `stopped` before the text's end: then nothing is known of what
    /// comes after, and what stopped it is said of the whole.
    pub(crate) fn done(mut self, stopped: bool) -> Vec<Listed> {
        if !stopped {
            self.passes(self.built.len());
        }
        self.otherwise
    }

    /// The built group `of` is read otherwise.
    fn says(&mut self, of: AsBuilt<'k>, how: impl Into<String>, kind: Kind) {
        self.otherwise.push(Listed {
            nth: Some(of.nth),
            name: of.name.to_string(),
            how: how.into(),
            kind,
        });
    }

    /// The reading has something under the name `of` that stands in no built group's place.
    fn says_of_none(&mut self, of: Option<&str>, how: impl Into<String>, kind: Kind) {
        self.otherwise.push(Listed {
            nth: None,
            name: of.unwrap_or(THE_MODULE).to_string(),
            how: how.into(),
            kind,
        });
    }

    /// The reading has gone past the built groups before number `upto` without coming to them.
    fn passes(&mut self, upto: usize) {
        for k in self.read..upto {
            let lost = self.built[k];
            let how = "the scope checker does not come to it";
            self.says(lost, how, Kind::Lost);
        }
        self.read = self.read.max(upto);
    }

    /// The built group in whose place the scope checker has read a group that declares `first` first, or nothing. `an_open`: whether that is an `open` line, if
