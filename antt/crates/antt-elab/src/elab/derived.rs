// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The definitions that are derived for a data type (spec §6.7), as a row keeps them; `antt_refiner` makes them. And walks over the free variables of a term.

use antt_terms::syntax::{DefId, Ix, Name, SortRef, Terms, Tm, TmId};

/// What was derived for one sort: the ids matches §7 applies, and the course-of-values equipment
/// matches §11.7's deep structural calls go through.
#[derive(Clone, Debug)]
pub struct SortDerived {
    pub sort: SortRef,
    /// `Y.ap_c` per constructor of THIS sort, by the constructor's index in the signature — empty
    /// for an INDEXED sort, whose `NoConfusion`/`diag`/`no_confusion` are `None` too (K-free
    /// conflict/injectivity over general indices is not derived, matches §7.3)
    pub ap: std::collections::BTreeMap<u32, DefId>,
    /// per constructor of THIS sort, by its index in the signature: its tail helpers
    /// `Y.tail_c_d` as (dependent position `d`, definition) pairs, in order (§6.7)
    /// — an entry, possibly empty, for exactly the constructors `ap` has
    pub tails: std::collections::BTreeMap<u32, Vec<(usize, DefId)>>,
    pub no_confusion: Option<DefId>,
    pub diag: Option<DefId>,
    pub no_confusion_fn: Option<DefId>,
    /// `Y.Below` (the course-of-values memo type), `Y.below` (its constructor) and `Y.rec_below` (the
    /// recursor through it): GMM §4.2's equipment, s6 §6.7, indexed or not (the motive then ranges over the index telescope)
    pub below_ty: Option<DefId>,
    pub below: Option<DefId>,
    pub rec: Option<DefId>,
    /// `Y.@belows`, of the first sort of a `mutual` signature: the record of all its sorts' `Below`s
    pub belows: Option<DefId>,
    /// `Y.set_by_fields`, of an unindexed sort
    pub is_set: Option<DefId>,
    /// `Y.discrete_by_fields`, of such a sort that reaches no recursive field which is a function
    pub discrete: Option<DefId>,
    /// the declaration's level parameter names, and the extra one (`κ`) every definition but the
    /// congruences and `set_by_fields` takes
    pub level_names: Vec<String>,
    pub kappa: String,
}

impl SortDerived {
    /// Every definition of the entry.
    pub fn definitions(&self) -> impl Iterator<Item = DefId> + '_ {
        (self.ap.values().copied())
            .chain(self.tails.values().flatten().map(|(_, d)| *d))
            .chain(
                [
                    self.no_confusion,
                    self.diag,
                    self.no_confusion_fn,
                    self.below_ty,
                    self.below,
                    self.rec,
                    self.belows,
                    self.is_set,
                    self.discrete,
                ]
                .into_iter()
                .flatten(),
            )
    }
}

/// Every free variable of `t` (scoped at depth `depth`), by LEVEL, left to right: each at least once, and first where it first stands.
/// It counts no step, and `t` may be a graph that unfolds to a far larger tree, as a zonk's output and a metavariable's type are:
/// a node is walked once for each number of binders that it is met under.
pub(crate) fn free_levels(ts: &Terms, t: TmId, depth: u32, f: &mut dyn FnMut(u32)) {
    free_levels_but(ts, t, depth, &|_, _| false, f)
}

/// [`free_levels`], passing over each part for which `passed_over` says yes. It is given the part and the depth at which it is scoped.
pub(crate) fn free_levels_but(
    ts: &Terms,
    t: TmId,
    depth: u32,
    passed_over: &dyn Fn(TmId, u32) -> bool,
    f: &mut dyn FnMut(u32),
) {
    // (a work list, here and in `mentions`: a term read back from a computed value can be deeper than the stack)
    let mut seen = crate::hash::Set::<(TmId, u32)>::default();
    let mut work = vec![(t, 0)];
    while let Some((t, under)) = work.pop() {
        match ts.get(t) {
            Tm::Var(Ix(i)) if i >= under && i - under < depth => f(depth - 1 - (i - under)),
            Tm::Var(_) => {}
            _ if passed_over(t, depth + under) || !seen.insert((t, under)) => {}
            _ => {
                let from = work.len();
                ts.push_children_under(t, under, &mut work);
                work[from..].reverse();
            }
        }
    }
}

/// Those of [`free_levels`] at which a path is applied somewhere in `t`: they are dimensions.
pub(crate) fn levels_a_path_is_applied_at(ts: &Terms, t: TmId, depth: u32, f: &mut dyn FnMut(u32)) {
    let mut seen = crate::hash::Set::<(TmId, u32)>::default();
    let mut work = vec![(t, 0)];
    while let Some((t, under)) = work.pop() {
        if !seen.insert((t, under)) {
            continue;
        }
        if let Tm::ExtApp(args) = ts.get(t) {
            for r in ts.ext_app_parts(args).1 {
                match ts.get(r) {
                    Tm::Var(Ix(i)) if i >= under && i - under < depth => f(depth - 1 - (i - under)),
                    _ => {}
                }
            }
        }
        work.extend((ts.children_under(t).into_iter()).map(|(c, k)| (c, under + k)));
    }
}

/// Of the binders that stand one beneath another in `t` and are called `names`, the outermost first: whether each binds a dimension (`true`) or a term. `None` where `t` has no such binder, has both
/// kinds, or binds a cofibration or a proof there.
pub(crate) fn dimensions_among_the_binders(
    ts: &Terms,
    t: TmId,
    names: &[Name],
) -> Vec<Option<bool>> {
    let mut found: Vec<Vec<Option<bool>>> = vec![Vec::new(); names.len()];
    let mut seen = crate::hash::Set::<(TmId, usize)>::default();
    let mut work = vec![(t, 0)];
    while let Some((t, under)) = work.pop() {
        if under == names.len() || !seen.insert((t, under)) {
            continue;
        }
        let node = ts.get(t);
        for (nth, (child, binds)) in ts.children_under(t).into_iter().enumerate() {
            let bound: Vec<(Name, Option<bool>)> = match node {
                _ if binds == 0 => Vec::new(),
                Tm::Lam(x, _) | Tm::Let(x, ..) => vec![(x, Some(false))],
                Tm::Pi(x, domain, _) => match ts.get(domain) {
                    Tm::CofType | Tm::PrfType(_) => vec![(x, None)],
                    domain => vec![(x, Some(domain == Tm::IType))],
                },
                Tm::RecTy(fields) => (0..nth)
                    .map(|k| (ts.field(fields, k).0, Some(false)))
                    .collect(),
                _ => (ts.shape(t).and_then(|(_, children)| children[nth].binder))
                    .map(|x| {
                        (
                            x,
                            (!matches!(node, Tm::CLam(..) | Tm::LamP(..))).then_some(true),
