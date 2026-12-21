


























                        tc.note(it.at, "shut-and-idle", fields);
                    if let Some(fields) = it.shut(tc, d) {
                    }
                continue;
                Idle::AFact => {}
                Idle::AFunction => tc.note(it.at, "rw-made-no-use-of", it.quoted()),
                Idle::AnIff => tc.note(it.at, NO_IFF, it.quoted()),
                Idle::Shut(d) => {
                in_brackets: entry.in_brackets.clone(),
                Is::Name(heads) => list.name(tc, it, heads.first(), forced)?,
                Is::Term(term) => list.term(tc, it, term, forced)?,
                Is::Where(f, term) => list.local(tc, it, (f, term.as_ref()), forced)?,
                levels: Vec::new(),
                settle(tc, &it.entry, true)?;
                tc.dropped(it.entry.text, it.entry.term, it.entry.ty);
                term: entry.term,
                ty: entry.ty,
                }
            && let Some((code, fields)) = self.besides(tc)
            .with("@more", more))
            .with("tactic", Part::Word(tactic))
            _ => None,
            an_iff: OnceCell::new(),
            at: it.at,
            at: it.at,
            back: it.back,
            entry,
            entry,
            equation,
            false => Idle::AFact,
            false => Idle::AFact,
            false => self.is,
            filled: false,
            given,
            given,
            Idle::AFunction | Idle::AFact => None,
            Idle::AnIff => Some((NO_IFF, it.quoted())),
            Idle::Shut(d) => Some(("besides", it.shut(tc, d)?)),
            if it.equation.is_none() || it.filled {
            if told.contains(&it.thing) {
            is,
            Is::Name(heads) => Some((it.text, tc.definition(heads.first()?)?.0)),
            it.given.is_some_and(|g| self.givens[g].filled) || self.lent.of_use(it.text)
            let (kind, class) = (Kind::DependsOnUnadmitted, Class::EntryUnusable);
            let entry = as_a_term(tc)?;
            let entry = as_a_term(tc)?;
            let entry = tc.opened(term.unwrap_or(whole));
            let f = Function {
            let forced = it.back || all.len() == 1;
            let kept = || No::new(Kind::CannotInfer, Class::Kept, "", it.at);
            let rule = Lemma::Def(head.clone(), d);
            match &it.is {
            match it.idle(tc) {
            named: named.filter(|_| it.by.is_none()),
            None
            None
            None => super::to_compute_with(named),
            return Err(No::new(kind, class, "", it.at));
            return Ok(());
            return Ok(());
            return Ok(());
            return Ok(());
            return Ok(list);
            self.adds_spare(it, Ok(d), given, (ty, is));
            self.equation(tc, it, entry, None);
            self.equation(tc, it, entry, None);
            self.equation(tc, it, entry, Some(d));
            self.lent.rules.push((it.text, Lemma::Term(f.term), f));
            self.lent.rules.push((it.text, Lemma::Term(f.term), f));
            self.lent.rules.push((it.text, rule, f));
            self.opened.extend(tc.holder(d));
            self.opened.push(d);
            settle(tc, &entry, true)?;
            Some(it) => Part::Form(NO_IFF, it.quoted()),
            Some(self.given(tc, entry, None))
            tc.later.push((Remark::Advice, (tc.at, code, fields)));
            tc.named_function(head)
            tc.named_opened(it.text, head).ok_or_else(kept)
            text: it.text,
            text: it.text,
            thing,
            told.push(it.thing);
            true => Idle::AFunction,
            true => Idle::AnIff,
            true => Idle::Shut(d),
            ty,
            val: tc.m.later_in(tc.cx.env, entry.term),
            written: it.by.is_none(),
            }
            }
            }
            }
            };
        &mut self,
        &mut self,
        (k + 1..self.equations.len()).all(|j| self.has_filled(j))
        (outside.or_else(|| Some(own.find(|it| it.0 == b)?.1))).is_some_and(For::is_a_hole)
        (self.equations[k].given).is_some_and(|g| self.givens[g].filled)
        (ty, is): (Val, Idle),
        (whole, term): (&Read, Option<&Read>),
        // (a call whose last term is refused is made again in the run that seeks advice)
        // (a sealed name may be listed to be opened, and as a term it would leave its levels open)
        // (no match will come to tell a check its goal)
        Err(No::new(kind, Class::CallIllFormed, code, given.list_at)
        for it in &self.givens {
        for it in all {
        for it in self.idle().filter(|it| it.written) {
        forced: bool,
        given: Option<usize>,
        if !list.equations.is_empty() {
        if !unfolds || given.is_some() {
        if a_function && tc.a_plain_point(it.text, entry.term).is_none() {
        if forced || ends_in_a_path(tc, entry.ty) {
        if has_a_check(tc, &entry) {
        if is_a_function(tc, f.ty) {
        if tc.seeks_advice()
        if unfolds {
        it: &Entry,
        it: &Entry,
        let (kind, code) = (Kind::RewriteNeedsPath, "rw-list-has-no-equation");
        let (mut list, all) = (List::default(), given.list.as_deref().unwrap_or(&[]));
        let (thing, given) = (entry.term, self.given(tc, entry, None));
        let (thing, ty) = (entry.term, entry.ty);
        let (unfolds, a_function) = (tc.unfolds_here(d), is_a_function(tc, f.ty));
        let a_fact = !is_a_function(tc, entry.ty) && !has_a_check(tc, &entry);
        let a_function = is_a_function(tc, entry.ty);
        let any = move |thing| (self.spare.iter()).any(|it| it.thing == thing && served(it));
        let as_a_term = |tc: &mut Tc| {
        let ask = || tc.for_a_note(IN_THE_CASES, |tc| tc.ends_in(tc.cx, self.ty)) == Some(End::Iff);
        let entry = tc.opened(term);
        let entry = tc.opened(term.unwrap_or(whole));
        let f = (!forced).then(|| tc.function(whole));
        let f = if forced {
        let given = a_fact.then(|| self.given(tc, entry.clone(), Some(k)));
        let given = if a_function || sealed && !unfolds && !f.levels.is_empty() {
        let given = self.given(tc, entry, None);
        let head = tc.m.terms.head_of(whole.term);
        let is = match !unfolds && (a_function || sealed) {
        let is = match a_function {
        let k = self.equations.len();
        let known = head.and_then(|head| Some((head, tc.definition(head)?)));
        let more = match list.spare.iter().find(|it| it.idle(tc) == Idle::AnIff) {
        let mut own = self.equations.iter().flat_map(|it| &it.entry.blanks);
        let mut told = Vec::new();
        let named = all.iter().find_map(named);
        let named = |it: &Entry| match &it.is {
        let no = tc.to_open(d, self.at).err()?;
        let outside = tc.open.get(b.0 as usize).map(|it| it.stands);
        let served = |it: &Spare| {
        let Some((head, (d, sealed))) = known else {
        let Some(f) = f.filter(|f| !ends_in_a_path(tc, f.ty)) else {
        let Some(f) = f.filter(|f| !ends_in_a_path(tc, f.ty)) else {
        let ty = f.ty;
        match self.an_iff.get_or_init(ask) {
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        self.adds_spare(it, Err(thing), Some(given), (f.ty, Idle::AFact));
        self.adds_spare(it, Err(thing), Some(given), (ty, is));
        self.equations.push(Equation {
        self.givens.len() - 1
        self.givens.push(Given {
        self.idle().find_map(|it| match it.idle(tc) {
        self.lent.terms.push((entry.text, entry.term, entry.ty));
        self.opened.extend(tc.m.terms.def(head).map(|it| it.0));
        self.spare.iter().filter(move |it| !any(it.thing))
        self.spare.push(Spare {
        Some(vec![("refusal", Part::No(no))])
        tc: &mut Tc,
        thing: Result<DefId, Tm>,
        vec![entry(self.text)]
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
        } else {
        } else {
        })
        });
        });
        });
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
    !marked(tc, entry, For::Check).is_empty()
    ) -> Res {
    ) {
    /// A definition's bare name. `forced`: it is an equation whatever its type.
    /// A hole from outside the call, or in an equation.
    /// a name whose calls cannot be opened
    /// by the call's author, and not by a ruleset
    /// Called once the call has its term. What fills an argument does so by its value, so each given goes to the kernel as it is written; the core sees to the
    /// Equation `k` has filled an argument, so it is not applied.
    /// in the order of the list
    /// it has filled one
    /// it has the mark `←`
    /// its place among the equations, if it is one too
    /// its place among the givens, if it is one too
    /// No equation after `k` is still to be applied.
    /// no note tells of it
    /// texts that the call has not opened.
    /// the definition of which it is the bare name, if no ruleset has brought it
    /// the definitions whose calls are opened
    /// The name of a `where` function: the function, and the name as a term.
    /// The spare entries of which no mention has been used.
    /// To tell an `↔` may take long, so only an idle entry is asked, on steps that change no verdict.
    /// What is added to a refusal: the first idle entry that its author may have meant to rewrite or to open.
    /// what it is if it does not end in `↔`
    /// what it names, so that an entry listed twice is told once
    /// whether it does, once that has been asked
    AFact,
    AFunction,
    an_iff: OnceCell<bool>,
    AnIff,
    at: Place,
    fn adds_spare(
    fn equation(&mut self, tc: &mut Tc, it: &Entry, entry: Opened, named: Option<DefId>) {
    fn given(&mut self, tc: &mut Tc, entry: Opened, equation: Option<usize>) -> usize {
    fn idle(&self) -> impl Iterator<Item = &Spare> {
    fn idle(&self, tc: &mut Tc) -> Idle {
    fn local(
    fn name(&mut self, tc: &mut Tc, it: &Entry, head: Option<&Head>, forced: bool) -> Res {
    fn quoted(&self) -> Fields {
    fn shut(&self, tc: &mut Tc, d: DefId) -> Option<Fields> {
    fn term(&mut self, tc: &mut Tc, it: &Entry, term: &Read, forced: bool) -> Res {
    given: Option<usize>,
    is: Idle,
    let end = tc.m.force(end);
    let end = tc.under_its_arguments(tc.cx, ty, &[]).1;
    let ty = tc.m.force(ty);
    matches!(tc.m.view(end), View::Ext(1, ..))
    matches!(tc.m.view(ty), View::Pi(..))
    pub at: Place,
    pub back: bool,
    pub entry: Opened,
    pub entry: Opened,
    pub equation: Option<usize>,
    pub equations: Vec<Equation>,
    pub filled: bool,
    pub fn besides(&self, tc: &mut Tc) -> Option<(&'static str, Fields)> {
    pub fn ends(&mut self, tc: &mut Tc) -> Res {
    pub fn has_filled(&self, k: usize) -> bool {
    pub fn is_a_hole(&self, tc: &Tc, b: BlankId) -> bool {
    pub fn is_the_last(&self, k: usize) -> bool {
    pub fn read(tc: &mut Tc, given: &crate::Given, tactic: &'static str) -> Res<List> {
    pub given: Option<usize>,
    pub givens: Vec<Given>,
    pub lent: Lent,
    pub named: Option<DefId>,
    pub opened: Vec<DefId>,
    pub text: TmId,
    pub val: Val,
    Shut(DefId),
    spare: Vec<Spare>,
    text: TmId,
    thing: Result<DefId, Tm>,
    ty: Val,
    written: bool,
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
#[derive(Clone, Copy, PartialEq)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The list of a call, sorted: equations, givens, definitions to open, rules for side conditions.
/// An entry that can stand where an equation lacks an argument of its type.
/// An entry that is no equation, of which a note tells if it is of no use.
/// Whether it is a function type, of a term, a dimension, a cofibration or a proof.
enum Idle {
fn ends_in_a_path(tc: &mut Tc, ty: Val) -> bool {
fn has_a_check(tc: &Tc, entry: &Opened) -> bool {
fn is_a_function(tc: &mut Tc, ty: Val) -> bool {
impl List {
impl Spare {
pub const NO_IFF: &str = "rw-takes-no-iff";
pub struct Equation {
pub struct Given {
pub struct List {
struct Spare {
use antt_tree::call::{For, Remark};
use antt_tree::finding::Kind;
use antt_tree::Place;
use antt_tree::syntax::TmId;
use antt_values::{BlankId, DefId, Tm, Val, View};
use crate::iff::{Converses, End};
use crate::lemma::Lemma;
use crate::list::{Entry, Function, Head, Is, Opened, Read};
use crate::no::{Class, Fields, Part};
use crate::rules::ReadsRules;
use crate::search::Lent;
use crate::walk::IN_THE_CASES;
use crate::{No, Res, Tc};
use std::cell::OnceCell;
use super::open::{marked, settle};
use super::told::entry;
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
