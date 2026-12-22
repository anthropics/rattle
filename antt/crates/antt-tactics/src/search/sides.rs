








                continue;
                givens.push(it);
                it.variable = tc.m.terms.var(term).map(|x| cx.depth - 1 - x);
                Lemma::Term(term) => Lemma::Term(tc.m.zonk(cx, term)),
                let mut it = Given::new(val, ty, Some(texts.len()));
                ref name => name.clone(),
                texts.push(text);
            (self.rules.iter()).partition(|it| !matches!(it.1, Lemma::Term(_)));
            .then(|| tc.m.value_at(cx, l))
            cut,
            equations,
            facts,
            givens,
            heads.push(Unopened::new(lemma, f, entry, false, taken));
            if given.is_none() && tc.m.first_open(val).is_some() {
            if tc.m.first_open(val).is_none() && tc.m.first_open(ty).is_none() {
            let (entry, proves) = (given.unwrap_or(texts.len()), false);
            let given = texts[..givens.len()].iter().position(|it| it == text);
            let lemma = match *lemma {
            let taken = Taken::Fact { given, proves };
            let term = tc.m.zonk(cx, term);
            let val = tc.m.eval_in(cx.env, f.term);
            let val = tc.m.eval_in(cx.env, term);
            proof: proof.map(Proof::plain),
            return Ok(Came::default());
            return Ok(Ok(tc.m.eval_in(tc.cx.env, path)));
            texts.extend(given.is_none().then_some(*text));
            varies: cut,
            }
            }
            };
        &mut self,
        (has, texts)
        (plain && tc.m.first_open(its).is_none() && tc.m.conv_ty(cx.depth as usize, its, ty))
        at: antt_tree::Place,
        for &(text, term, ty) in &self.terms {
        for (text, lemma, f) in names.into_iter().chain(terms) {
        if !matches!(self.tc.m.view(head), View::Ext(..)) || self.rules.has.equations.is_empty() {
        if let Some(path) = tc.refl(tc.cx, ty) {
        let (cx, mut texts, mut givens) = (tc.cx, Vec::new(), Vec::new());
        let (has, texts) = self.read.insert(read);
        let (left, cuts) = (self.rules.left.0, self.rules.cut.len());
        let (names, terms): (Vec<_>, Vec<_>) =
        let came = condition(tc, tc.cx, &mut rules, ty, HEIGHT)?;
        let closed = rules.tried.iter().map(|&k| rules.has.givens[k].entry);
        let cut = self.rules.cut.drain(cuts..).any(|it| !it.0);
        let equations = Rc::default();
        let facts = facts.map_or(Rc::default(), |it| it.1.into());
        let facts = tc.opened_all(heads, &givens, false);
        let fitted = rules.has.facts.iter().filter(|it| it.fitted.get());
        let has = Lists {
        let head = self.tc.m.force(goal);
        let its = tc.m.type_at(cx, l);
        let mut heads = Vec::new();
        let mut rules = Rules::of(has.clone(), Rc::default(), Rc::default());
        let plain = tc.m.entry_at(cx, l) == Entry::Var && its != Val::NONE;
        let proof = self.rules.by_simp(self.tc, self.cx, goal)?;
        let read = self.read.take().unwrap_or_else(|| self.lists(tc));
        let used = fitted.map(|it| it.of.entry).chain(closed.flatten());
        Ok(Came {
        Ok(came)
        rules.left = (HEIGHT, tc.more(FITS.into()) as u32);
        self.rules.left.0 = height;
        self.rules.left.0 = left;
        self.used.contains(&text)
        self.used.extend(used.map(|k| texts[k]));
        tc.tells_what_is_open(at);
        tc: &mut Tc,
        ty: Val,
        }
        }
        }
        }
        })
        };
    ) -> Res<Result<Val, Option<bool>>> {
    /// `simp`'s rounds at a goal that is a path. What they ask for has the height that is left.
    /// as the first condition that needs them finds them, with the text of each entry
    /// One condition where the call stands, on bounds of its own; the constant path goes first. A note on open hypotheses goes to `at`.
    /// Some condition has taken up this entry.
    /// text, term and type
    /// The entries in which no blank is open.
    /// the functions; of a term, the text is also among `terms`
    cx: Cx,
    fn lists(&self, tc: &mut Tc) -> (Lists, Vec<TmId>) {
    height: u32,
    let came = Seeker::new(tc, rules, cx).deepens(ty, height)?;
    let levels = Vec::from_iter(since.chain(tc.reach.iter().rev().copied()));
    let made = rules.search.makings.len();
    let since = (tc.cx.depth..cx.depth).rev();
    let used = (came.as_ref().ok()).map(|it| rules.search.used_by(it.by));
    levels.into_iter().find_map(|l| {
    Ok(came.map(|it| it.val))
    pub fn of_use(&self, text: TmId) -> bool {
    pub fn side_condition(
    pub rules: Vec<(TmId, Lemma, Function)>,
    pub terms: Vec<(TmId, Tm, Val)>,
    pub(super) fn by_rounds(&mut self, goal: Val, height: u32) -> Res<Came> {
    read: Option<(Lists, Vec<TmId>)>,
    rules.search.makings.truncate(made);
    rules.tried.extend(used.into_iter().flatten());
    rules: &mut Rules,
    tc.m.only_element(cx.depth, ty)?;
    tc.tells_what_is_open(tc.at);
    tc: &mut Tc,
    ty: Val,
    used: Vec<TmId>,
    }
    }
    }
    }
    })
#[derive(Default)]
) -> Res<Result<Val, Option<bool>>> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The side conditions of `simp` and `rw`: the same search, with no later means.
/// A failure tells whether the fits ran out (`true`), or the `height` (`false`), or neither.
/// Searches for `ty` in `cx` on the fits that `rules` has left. The givens that a proof uses go on `rules.tried`.
/// The entries of `rw` that are no equations.
/// The innermost variable of a type whose elements η makes equal. Any one will do, so the other hypotheses are not asked for.
impl Lent {
impl Seeker<'_, '_, '_> {
pub fn condition(
pub fn its_one_element(tc: &mut Tc, cx: Cx, ty: Val) -> Option<Val> {
pub struct Lent {
use antt_tree::syntax::TmId;
use antt_values::{Cx, Entry, Tm, Val, View};
use crate::added::*;
use crate::lemma::Lemma;
use crate::list::Function;
use crate::no::Res;
use crate::rules::{FITS, Given, HEIGHT, Lists, Rules, Taken, Unopened};
use crate::tc::Tc;
use std::rc::Rc;
use super::proof::Proof;
use super::seeker::Seeker;
use super::table::Came;
}
}
}
}
}
