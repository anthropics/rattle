// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What each entry of a list is: an equation, a given, a fact, a definition to open, or several of these.

use super::copies::Laid;
use super::{Entries, Given, Listed, NoEquation, Role, Taken, Unfit, Unopened, equations};
use crate::added::*;
use crate::iff::End;
use crate::lemma::Lemma;
use crate::list::{Entry, Function, Head, Is, Read};
use crate::no::{Class, No, Part, Res};
use crate::tc::Tc;
use crate::written::{How, Written};
use antt_tree::finding::Kind;
use antt_tree::{Item, Place};
use antt_values::data::any_node;
use antt_values::{DefId, Map, Node, Set, Tm, Val};

/// The share for a second look at the type of an entry that names a `where` function.
const TO_WRITE_A_TYPE: u64 = 10_000;

const A_FACT_ALONE: Taken = Taken::Fact {
    given: None,
    proves: false,
};

struct Reading<'k> {
    out: Entries,
    lemmas: Vec<(Unopened, Laid)>,
    /// none for `simp`
    kept: Option<&'k mut Vec<Unopened>>,
    /// the names met: each head with its mark, its entry, and its number among the givens
    names: Map<Item, Vec<(Head, bool, usize, Option<usize>)>>,
    /// the first entry of each term and mark
    terms: Map<(Tm, bool), usize>,
    at: Place,
}

/// A lemma with its type looked at.
struct Seen {
    lemma: Lemma,
    f: Function,
    laid: Laid,
    end: End,
}

impl Seen {
    fn of(tc: &mut Tc, lemma: Lemma, f: Function, reads_iff: bool) -> Seen {
        let laid = tc.open_some(f.ty, &[], usize::MAX);
        let end = End::of(tc, tc.cx, laid.1, reads_iff);
        Seen {
            lemma,
            f,
            laid,
            end,
        }
    }

    /// Of a term. The type of a `where` function is handed over as it was elaborated, which may hide a pair of functions behind a redex.
    fn of_a_term(tc: &mut Tc, f: Function, reads_iff: bool) -> Seen {
        let it = Seen::of(tc, Lemma::Term(f.term), f, reads_iff);
        let local = |node: Node| matches!(node, Node::Def(d, _) if tc.locals.contains(&d));
        if !reads_iff
            || it.end != End::Neither
            || !any_node(tc.m.terms, it.f.term, &mut Set::default(), local)
        {
            return it;
        }
        let anew = tc.a_look(TO_WRITE_A_TYPE, |tc| {
            let ty = Written::default().of(tc, tc.cx, (it.f.ty, Val::NONE), How::Folded);
            let ty = tc.m.eval_in(tc.cx.env, ty);
            Seen::of(tc, it.lemma.clone(), Function { ty, ..it.f.clone() }, true)
        });
        anew.filter(|it| it.end == End::Iff).unwrap_or(it)
    }

    fn is_a_function(&self) -> bool {
        !self.laid.0.is_empty()
    }

    fn has_a_level(&self) -> bool {
        !self.f.levels.is_empty()
    }
}

impl Reading<'_> {
    fn given(&mut self, tc: &mut Tc, it: &Seen, entry: usize) -> Option<usize> {
        (!it.has_a_level()).then_some(())?;
        let val = tc.m.eval_in(tc.cx.env, it.f.term);
        let mut given = Given::new(val, it.f.ty, Some(entry));
        given.variable = (tc.m.terms.var(it.f.term)).map(|x| tc.cx.depth - 1 - x);
        self.out.givens.push(given);
        Some(self.out.givens.len() - 1)
    }

    fn take(&mut self, it: &Seen, entry: usize, back: bool, taken: Taken) {
        let lemma = Unopened::new(it.lemma.clone(), &it.f, entry, back, taken);
        self.lemmas.push((lemma, it.laid.clone()));
    }

    fn keep(&mut self, it: &Seen, entry: usize, back: bool) {
        if let Some(kept) = &mut self.kept {
            let lemma = it.lemma.clone();
            kept.push(Unopened::new(lemma, &it.f, entry, back, A_FACT_ALONE));
        }
    }

    /// Refuses `←` on what cannot be turned around.
    fn may_be_marked(&self, tc: &Tc, it: &Seen, (k, entry): (usize, &Entry)) -> Res {
        if !entry.back || it.end != End::Neither {
            return Ok(());
        }
        let code = match self.kept {
            Some(_) => "search-mark-on-what-ends-in-no-path",
            None => "simp-mark-on-no-equation",
        };
        let no = No::new(Kind::RewriteNeedsPath, Class::EntryUnusable, code, entry.at)
            .with("entry", self.out.listed[k].part());
        let its = (!it.has_a_level()).then(|| Part::says(tc.cx, it.f.ty));
        Err(match self.kept {
            Some(_) => no,
            None => no.with("its_type", its.unwrap_or(Part::Absent)),
        })
    }

    /// Takes a constructor or a term, and gives its number among the givens. `a_rule`: it may be a fact.
    fn at_hand(
        &mut self,
        tc: &mut Tc,
        it: &Seen,
        (k, back): (usize, bool),
        a_rule: bool,
        given: Option<usize>,
    ) -> Option<usize> {
        let given = given.or_else(|| self.given(tc, it, k));
        let rewrites = self.kept.is_none();
        if rewrites && it.end != End::Neither {
            self.take(it, k, back, Taken::Equation { given });
        }
        let a_fact = !rewrites || !back && it.end != End::Path;
        if a_fact && a_rule && (it.is_a_function() || it.has_a_level()) {
            let proves = it.end == End::Neither;
            self.take(it, k, false, Taken::Fact { given, proves });
        }
        given
    }

    fn opens(&mut self, tc: &mut Tc, d: DefId, k: usize) -> bool {
        match tc.to_open(d, tc.at) {
            Ok(holder) => {
                self.out.opened.push(d);
                self.out.opened.extend((holder != d).then_some(holder));
                self.out.roles[k].opens = Some(d);
                true
            }
            Err(no) => {
                self.out.roles[k].shut = Some(no);
                false
            }
        }
    }

    /// The same for a definition's name in a list of `simp`'s.
    fn definition(
        &mut self,
        tc: &mut Tc,
        (it, d): (&Seen, DefId),
        (k, entry): (usize, &Entry),
        given: Option<usize>,
    ) -> Option<usize> {
        let is_given = it.end == End::Path || !it.is_a_function();
        let given = given.or_else(|| is_given.then(|| self.given(tc, it, k))?);
        if it.end != End::Neither {
            self.take(it, k, entry.back, Taken::Equation { given });
        }
        if it.end == End::Path {
            return given;
        }
        let opens = self.opens(tc, d, k);
        // (an `↔`, or an axiom that is no function, is not listed for its calls)
        if it.end == End::Iff || given.is_some() && !tc.is_sealed(d) {
            self.out.roles[k].shut = None;
        }
        if !entry.back && (it.is_a_function() || it.has_a_level()) {
            let proves = !opens && it.end == End::Neither;
            self.take(it, k, false, Taken::Fact { given, proves });
        }
        given
