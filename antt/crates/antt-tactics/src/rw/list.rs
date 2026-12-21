// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The list of a call, sorted: equations, givens, definitions to open, rules for side conditions.

use super::open::{marked, settle};
use super::told::entry;
use crate::iff::{Converses, End};
use crate::lemma::Lemma;
use crate::list::{Entry, Function, Head, Is, Opened, Read};
use crate::no::{Class, Fields, Part};
use crate::rules::ReadsRules;
use crate::search::Lent;
use crate::walk::IN_THE_CASES;
use crate::{No, Res, Tc};
use antt_tree::Place;
use antt_tree::call::{For, Remark};
use antt_tree::finding::Kind;
use antt_tree::syntax::TmId;
use antt_values::{BlankId, DefId, Tm, Val, View};
use std::cell::OnceCell;

pub struct Equation {
    pub text: TmId,
    pub at: Place,
    /// it has the mark `←`
    pub back: bool,
    pub entry: Opened,
    /// its place among the givens, if it is one too
    pub given: Option<usize>,
    /// the definition of which it is the bare name, if no ruleset has brought it
    pub named: Option<DefId>,
}

/// An entry that can stand where an equation lacks an argument of its type.
pub struct Given {
    pub entry: Opened,
    pub val: Val,
    /// it has filled one
    pub filled: bool,
    /// its place among the equations, if it is one too
    pub equation: Option<usize>,
}

/// An entry that is no equation, of which a note tells if it is of no use.
struct Spare {
    text: TmId,
    at: Place,
    /// by the call's author, and not by a ruleset
    written: bool,
    /// what it names, so that an entry listed twice is told once
    thing: Result<DefId, Tm>,
    given: Option<usize>,
    ty: Val,
    /// what it is if it does not end in `↔`
    is: Idle,
    /// whether it does, once that has been asked
    an_iff: OnceCell<bool>,
}

#[derive(Clone, Copy, PartialEq)]
enum Idle {
    AnIff,
    /// a name whose calls cannot be opened
    Shut(DefId),
    AFunction,
    /// no note tells of it
    AFact,
}

#[derive(Default)]
pub struct List {
    pub equations: Vec<Equation>,
    /// in the order of the list
    pub givens: Vec<Given>,
    /// the definitions whose calls are opened
    pub opened: Vec<DefId>,
    pub lent: Lent,
    spare: Vec<Spare>,
}

impl List {
    pub fn read(tc: &mut Tc, given: &crate::Given, tactic: &'static str) -> Res<List> {
        let (mut list, all) = (List::default(), given.list.as_deref().unwrap_or(&[]));
        for it in all {
            let forced = it.back || all.len() == 1;
            match &it.is {
                Is::Name(heads) => list.name(tc, it, heads.first(), forced)?,
                Is::Where(f, term) => list.local(tc, it, (f, term.as_ref()), forced)?,
                Is::Term(term) => list.term(tc, it, term, forced)?,
            }
        }
        if !list.equations.is_empty() {
            return Ok(list);
        }
        let named = |it: &Entry| match &it.is {
            Is::Name(heads) => Some((it.text, tc.definition(heads.first()?)?.0)),
            _ => None,
        };
        let named = all.iter().find_map(named);
        let more = match list.spare.iter().find(|it| it.idle(tc) == Idle::AnIff) {
            Some(it) => Part::Form(NO_IFF, it.quoted()),
            None => super::to_compute_with(named),
        };
        let (kind, code) = (Kind::RewriteNeedsPath, "rw-list-has-no-equation");
        Err(No::new(kind, Class::CallIllFormed, code, given.list_at)
            .with("tactic", Part::Word(tactic))
            .with("@more", more))
    }

    /// A definition's bare name. `forced`: it is an equation whatever its type.
    fn name(&mut self, tc: &mut Tc, it: &Entry, head: Option<&Head>, forced: bool) -> Res {
        let known = head.and_then(|head| Some((head, tc.definition(head)?)));
        let Some((head, (d, sealed))) = known else {
            let (kind, class) = (Kind::DependsOnUnadmitted, Class::EntryUnusable);
            return Err(No::new(kind, class, "", it.at));
        };
        let as_a_term = |tc: &mut Tc| {
            let kept = || No::new(Kind::CannotInfer, Class::Kept, "", it.at);
            tc.named_opened(it.text, head).ok_or_else(kept)
        };
        let f = if forced {
            None
        } else {
            tc.named_function(head)
        };
        let Some(f) = f.filter(|f| !ends_in_a_path(tc, f.ty)) else {
            let entry = as_a_term(tc)?;
            self.equation(tc, it, entry, Some(d));
            return Ok(());
        };
        let (unfolds, a_function) = (tc.unfolds_here(d), is_a_function(tc, f.ty));
        let ty = f.ty;
        if unfolds {
            self.opened.push(d);
            self.opened.extend(tc.holder(d));
        }
        // (a sealed name may be listed to be opened, and as a term it would leave its levels open)
        let given = if a_function || sealed && !unfolds && !f.levels.is_empty() {
            let rule = Lemma::Def(head.clone(), d);
            self.lent.rules.push((it.text, rule, f));
            None
        } else {
            let entry = as_a_term(tc)?;
            Some(self.given(tc, entry, None))
        };
        let is = match !unfolds && (a_function || sealed) {
            true => Idle::Shut(d),
            false => Idle::AFact,
        };
        if !unfolds || given.is_some() {
            self.adds_spare(it, Ok(d), given, (ty, is));
        }
        Ok(())
    }

    /// The name of a `where` function: the function, and the name as a term.
    fn local(
        &mut self,
        tc: &mut Tc,
        it: &Entry,
        (whole, term): (&Read, Option<&Read>),
        forced: bool,
    ) -> Res {
        let f = (!forced).then(|| tc.function(whole));
        let Some(f) = f.filter(|f| !ends_in_a_path(tc, f.ty)) else {
            let entry = tc.opened(term.unwrap_or(whole));
            self.equation(tc, it, entry, None);
            return Ok(());
        };
        let head = tc.m.terms.head_of(whole.term);
        self.opened.extend(tc.m.terms.def(head).map(|it| it.0));
        if is_a_function(tc, f.ty) {
            self.lent.rules.push((it.text, Lemma::Term(f.term), f));
            return Ok(());
        }
        let entry = tc.opened(term.unwrap_or(whole));
        let (thing, given) = (entry.term, self.given(tc, entry, None));
        self.adds_spare(it, Err(thing), Some(given), (f.ty, Idle::AFact));
        Ok(())
    }

