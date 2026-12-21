// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The note of a probe of `grind`: a call of `grind_qf` on the instances that the proof has used, and whether it proves the goal.

use super::list::Listed;
use super::proof::{Bound, P, Pf, V};
use super::read::quoted;
use super::{Call, STEPS, Search, courses};
use crate::Tc;
use crate::lemma::Lemma;
use crate::list::Function;
use crate::no::Part;
use antt_values::{Binder, Cx, Name, Set, Tm, Val};
use std::rc::Rc;

/// An instance: its proof, the function with its type, and a term for each argument that is no premise.
pub type Use = (P, (P, Val), Vec<Option<Val>>);

struct Entry {
    term: Tm,
    ty: Val,
    /// it begins with a λ for a premise
    stated: bool,
    plain: bool,
}

impl Search<'_, '_, '_> {
    pub fn notes_a_use(&mut self, by: P, f: (P, Val), terms: &[Option<Val>]) {
        if self.tc.stands.probe == Some(true) && terms.iter().any(Option::is_some) {
            self.uses.push((by, f, terms.to_vec()));
        }
    }

    /// The value of a term at hand, or of a field of one.
    pub fn value_at_hand(&mut self, mut p: P) -> Option<Val> {
        let mut labels = Vec::new();
        while let Pf::Proj(of, label) = self.proofs.row(p).is {
            labels.push(label);
            p = of;
        }
        let whole = match self.proofs.row(p).is {
            Pf::Val(v, _) => v,
            Pf::Tm(t) => self.tc.m.eval_in(self.call.cx.env, t),
            _ => return None,
        };
        Some((labels.iter().rev()).fold(whole, |v, &label| self.tc.m.proj(v, label)))
    }

    /// The rows on which the proof rests.
    fn rows_of(&mut self, proof: P) -> Set<P> {
        let (mut all, mut todo) = (Set::default(), vec![proof]);
        while let Some(p) = todo.pop() {
            if !all.insert(p) {
                continue;
            }
            todo.extend(self.proofs.row(p).is.rows());
            let named = match self.proofs.row(p).is {
                Pf::Val(v, _) => self.bound_in(v),
                Pf::Term(n) => self.bound_in(self.shown(n)),
                _ => Vec::new(),
            };
            let stands = |x| {
                if let Bound::For(p) = self.proofs.var(x).is {
                    Some(p)
                } else {
                    None
                }
            };
            todo.extend(named.into_iter().filter_map(stands));
        }
        all
    }

    /// The function as a value, and how many of the goal's first binders the instance needs; none if it names what a case has bound.
    fn written_at(&mut self, (_, f, terms): &Use, first: &[V]) -> Option<(Val, usize)> {
        let f = self.value_at_hand(f.0)?;
        let mut far = 0;
        for &v in terms.iter().flatten().chain([&f]) {
            for x in self.bound_in(v) {
                far = far.max(1 + first.iter().position(|&it| it == x)?);
            }
        }
        Some((f, far))
    }
}

/// The function applied up to its last term, under a λ for each premise before that.
fn applied(tc: &mut Tc, cx: Cx, (f, mut ty): (Tm, Val), terms: &[Option<Val>]) -> Option<Entry> {
    let last = terms.iter().rposition(Option::is_some)?;
    let (mut inner, mut args, mut doms) = (cx, Vec::new(), Vec::new());
    for term in &terms[..=last] {
        let (dom, pi) = tc.term_pi(ty)?;
        let mut x = term.unwrap_or(Val::NONE);
        if term.is_none() {
            doms.push(quoted(tc.m, inner, dom, Val::NONE)?);
            (inner, x) = tc.m.assume(inner, dom);
        }
        args.push((x, dom));
        ty = tc.m.pi_cod(pi, x);
    }
    let args = args.into_iter().map(|(x, dom)| quoted(tc.m, inner, x, dom));
    let args = args.collect::<Option<Vec<_>>>()?;
    let (f, h) = (tc.m.shift(f, doms.len() as u32), tc.m.name("h"));
    let (mut term, mut whole) = (tc.app(f, &args), quoted(tc.m, inner, ty, Val::NONE)?);
    for &dom in doms.iter().rev() {
        term = tc.m.out().lam(h, Binder::Term, term);
        whole = tc.m.out().pi(h, dom, whole);
    }
    let ty = tc.m.eval_in(cx.env, whole);
    Some(Entry {
        term,
        ty,
        stated: !doms.is_empty(),
        plain: true,
    })
}

/// What `grind_qf` makes of the goal from these entries.
fn came_to(
    tc: &mut Tc,
    call: &Call,
    (cx, goal): (Cx, Val),
    all: &[&Entry],
    steps: u64,
) -> &'static str {
    let listed = |it: &&Entry| {
        let term = match tc.m.infers(it.term) {
            true => it.term,
            false => {
                let ty = tc.m.quote(cx, it.ty);
                tc.mk(antt_values::Node::The(ty, it.term))
            }
        };
        let function = Function {
            term,
            ty: it.ty,
            levels: Vec::new(),
            in_brackets: Vec::new(),
        };
        Listed::a_term(Lemma::Term(term), function)
    };
    let list = all.iter().map(listed).collect();
    let call = Call {
        kit: call.kit.clone(),
        pieces: call.pieces.clone(),
        any_term: Default::default(),
        plain: Default::default(),
        chose_past_a_cut: Default::default(),
        cx,
        goal,
        ground: true,
