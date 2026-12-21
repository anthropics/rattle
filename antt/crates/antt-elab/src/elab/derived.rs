












                            (!matches!(node, Tm::CLam(..) | Tm::LamP(..))).then_some(true),
                            x,
                        (
                        )
                    .collect(),
                    .collect(),
                    .into_iter()
                    .map(|k| (ts.field(fields, k).0, Some(false)))
                    .map(|x| {
                    _ => {}
                    domain => vec![(x, Some(domain == Tm::IType))],
                    matches!(ts.get(n), Tm::Var(Ix(i)) if i < d && lvls.contains(&(d - 1 - i))),
                    self.below,
                    self.below_ty,
                    self.belows,
                    self.diag,
                    self.discrete,
                    self.is_set,
                    self.no_confusion,
                    self.no_confusion_fn,
                    self.rec,
                    Tm::CofType | Tm::PrfType(_) => vec![(x, None)],
                    Tm::Var(Ix(i)) if i >= under && i - under < depth => f(depth - 1 - (i - under)),
                    })
                (found[under..].iter_mut().zip(&bound)).for_each(|(of, (_, sort))| of.push(*sort));
                );
                .flatten(),
                .into_iter()
                [
                ]
                _ => (ts.shape(t).and_then(|(_, children)| children[nth].binder))
                _ if binds == 0 => Vec::new(),
                at += 1;
                done.push(
                let from = work.len();
                level(i, under).is_some_and(left_out)
                match ts.get(r) {
                Tm::Lam(x, _) | Tm::Let(x, ..) => vec![(x, Some(false))],
                Tm::Pi(x, domain, _) => match ts.get(domain) {
                Tm::RecTy(fields) => (0..nth)
                ts.push_children_under(t, under, &mut work);
                work.extend(children.iter().rev().map(|&(c, k)| (c, d + k, None)));
                work.push((child, under + bound.len()));
                work.push((n, d, Some(children.len())));
                work.swap(at, k);
                work[from..].reverse();
                }
                },
            )
            .chain(
            .chain(self.tails.values().flatten().map(|(_, d)| *d))
            // (`children_under`, the kernel's, gives the binders each child sits under)
            _ => work.extend((ts.children_under(t).into_iter().rev()).map(|(c, k)| (c, depth + k))),
            _ => work.extend((ts.children_under(t).into_iter().rev()).map(|(c, k)| (c, under + k))),
            _ => {
            _ if !seen.insert((t, depth)) => {}
            _ if !seen.insert((t, under, depth)) => {}
            _ if passed_over(t, depth + under) || !seen.insert((t, under)) => {}
            continue;
            continue;
            crate::hash::room_in_map(seen);
            done.push(any);
            done.push(any);
            for r in ts.ext_app_parts(args).1 {
            if !matches!(ts.get(work[k].0), Tm::Var(Ix(i)) if left_out(i)) {
            if agree && under + bound.len() <= names.len() {
            if children.is_empty() {
            let agree = (bound.iter().zip(&names[under..])).all(|((x, _), name)| x == name);
            let any = done.split_off(done.len() - k).into_iter().any(|b| b);
            let bound: Vec<(Name, Option<bool>)> = match node {
            let children = ts.children_under(n);
            seen.insert((n, d), any);
            Tm::App(..) => push_a_spine(ts, &mut work, t, under, &|i| {
            Tm::Var(_) => {}
            Tm::Var(_) => {}
            Tm::Var(Ix(i)) => level(i, under).into_iter().for_each(&mut *f),
            Tm::Var(Ix(i)) if depth > lvl && i == depth - 1 - lvl => return true,
            Tm::Var(Ix(i)) if i >= under && i - under < depth => f(depth - 1 - (i - under)),
            }
            }
            }
            }
            }
            } else {
            }),
            };
        (self.ap.values().copied())
        for (nth, (child, binds)) in ts.children_under(t).into_iter().enumerate() {
        for k in from..work.len() {
        head = g;
        if !seen.insert((t, under)) {
        if let Some(k) = kids {
        if let Tm::ExtApp(args) = ts.get(t) {
        if under == names.len() || !seen.insert((t, under)) {
        let first = (*sorts.first()?)?;
        let mut at = from;
        let node = ts.get(t);
        match ts.get(t) {
        match ts.get(t) {
        match ts.get(t) {
        return any;
        sorts.iter().all(|it| *it == Some(first)).then_some(first)
        work.extend((ts.children_under(t).into_iter()).map(|(c, k)| (c, under + k)));
        work.push((u, under));
        work.truncate(at);
        |i: u32, under: u32| (i >= under && i - under < depth).then(|| depth - 1 - (i - under));
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if let Some(&any) = seen.get(&(n, d)) {
        } else {
    // (`Some(k)`)
    // (a work list, here and in `mentions`: a term read back from a computed value can be deeper than the stack)
    // (not the mark of a part that a read-back left out)
    // an entry of `work` is a subterm to visit (`None`), or one whose `k` children's answers are now the last `k` of `done`
    /// `Y.@belows`, of the first sort of a `mutual` signature: the record of all its sorts' `Below`s
    /// `Y.ap_c` per constructor of THIS sort, by the constructor's index in the signature — empty
    /// `Y.Below` (the course-of-values memo type), `Y.below` (its constructor) and `Y.rec_below` (the
    /// `Y.discrete_by_fields`, of such a sort that reaches no recursive field which is a function
    /// `Y.set_by_fields`, of an unindexed sort
    /// `Y.tail_c_d` as (dependent position `d`, definition) pairs, in order (§6.7)
    /// conflict/injectivity over general indices is not derived, matches §7.3)
    /// congruences and `set_by_fields` takes
    /// Every definition of the entry.
    /// for an INDEXED sort, whose `NoConfusion`/`diag`/`no_confusion` are `None` too (K-free
    /// per constructor of THIS sort, by its index in the signature: its tail helpers
    /// recursor through it): GMM §4.2's equipment, s6 §6.7, indexed or not (the motive then ranges over the index telescope)
    /// the declaration's level parameter names, and the extra one (`κ`) every definition but the
    /// — an entry, possibly empty, for exactly the constructors `ap` has
    any
    debug_assert_eq!(any, lvls.iter().any(|l| mentions(ts, t, depth, *l)));
    depth: u32,
    depth: u32,
    depth: u32,
    depth: u32,
    f: &mut dyn FnMut(u32),
    f: &mut dyn FnMut(u32),
    f: &mut dyn FnMut(u32),
    false
    found.into_iter().map(one).collect()
    free_levels_but(ts, t, depth, &|_, _| false, f)
    free_levels_once_shown(ts, &mut Default::default(), t, depth, left_out, f)
    if let Some(&any) = seen.get(&(t, depth)) {
    if matches!(ts.get(head), Tm::Meta(m) if m != antt_terms::quote::LEFT_OUT) {
    left_out: &dyn Fn(u32) -> bool,
    left_out: &dyn Fn(u32) -> bool,
    left_out: &dyn Fn(u32) -> bool,
    let (mut head, from) = (t, work.len());
    let any = done.pop().expect("the root's answer");
    let level =
    let mut done: Vec<bool> = Vec::new();
    let mut found: Vec<Vec<Option<bool>>> = vec![Vec::new(); names.len()];
    let mut seen = crate::hash::Set::<(TmId, u32)>::default();
    let mut seen = crate::hash::Set::<(TmId, u32)>::default();
    let mut seen = crate::hash::Set::<(TmId, u32)>::default();
    let mut seen = crate::hash::Set::<(TmId, usize)>::default();
    let mut work = vec![(t, 0)];
    let mut work = vec![(t, 0)];
    let mut work = vec![(t, 0)];
    let mut work = vec![(t, 0)];
    let mut work = vec![(t, depth)];
    let mut work: Vec<(TmId, u32, Option<usize>)> = vec![(t, depth, None)];
    let one = |sorts: Vec<Option<bool>>| {
    lvls: &[u32],
    names: &[Name],
    passed_over: &dyn Fn(TmId, u32) -> bool,
    pub ap: std::collections::BTreeMap<u32, DefId>,
    pub below: Option<DefId>,
    pub below_ty: Option<DefId>,
    pub belows: Option<DefId>,
    pub diag: Option<DefId>,
    pub discrete: Option<DefId>,
    pub fn definitions(&self) -> impl Iterator<Item = DefId> + '_ {
    pub is_set: Option<DefId>,
    pub kappa: String,
    pub level_names: Vec<String>,
    pub no_confusion: Option<DefId>,
    pub no_confusion_fn: Option<DefId>,
    pub rec: Option<DefId>,
    pub sort: SortRef,
    pub tails: std::collections::BTreeMap<u32, Vec<(usize, DefId)>>,
    seen: &mut crate::hash::Map<(TmId, u32), bool>,
    seen: &mut crate::hash::Set<(TmId, u32, u32)>,
    t: TmId,
    t: TmId,
    t: TmId,
    t: TmId,
    t: TmId,
    t: TmId,
    ts: &Terms,
    ts: &Terms,
    ts: &Terms,
    ts: &Terms,
    ts: &Terms,
    ts: &Terms,
    under: u32,
    while let Some((n, d, kids)) = work.pop() {
    while let Some((t, depth)) = work.pop() {
    while let Some((t, under)) = work.pop() {
    while let Some((t, under)) = work.pop() {
    while let Some((t, under)) = work.pop() {
    while let Some((t, under)) = work.pop() {
    while let Tm::App(g, u) = ts.get(head) {
    work.push((head, under));
    work: &mut Vec<(TmId, u32)>,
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
    };
#[derive(Clone, Debug)]
) -> bool {
) -> Vec<Option<bool>> {
) {
) {
) {
) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The definitions that are derived for a data type (spec §6.7), as a row keeps them; `antt_refiner` makes them. And walks over the free variables of a term.
/// (A spine is taken at once: asking each of its applications for the head would be quadratic in its length.)
/// [`free_levels_shown`] over several calls. A node is walked once for each
/// [`free_levels`] of what a print of `t` shows: a variable for which `left_out` says yes is passed over where it stands as an argument of a
/// [`free_levels`], passing over each part for which `passed_over` says yes. It is given the part and the depth at which it is scoped.
/// [`mentions`] for any level in `lvls`, remembering in `seen` the answer for every subterm of `t` with children (keyed by
/// `depth` and number of binders that it is met under: `seen` remembers them from call to call, so `f` is told of a level at least
/// `t`, where `mentions` stops at the first name. Use one `seen` with one `lvls` only, inside a kernel task (`seen` grows
/// a node is walked once for each number of binders that it is met under.
/// by `crate::hash::room_in_map`). It spends no kernel step, so the step limit does not bound it: what does is that a
/// Does `t`, scoped at depth `depth`, mention the variable at LEVEL `lvl`? (It counts no step, and `t` may be a graph that unfolds to a far
/// Every free variable of `t` (scoped at depth `depth`), by LEVEL, left to right: each at least once, and first where it first stands.
/// It counts no step, and `t` may be a graph that unfolds to a far larger tree, as a zonk's output and a metavariable's type are:
/// kinds, or binds a cofibration or a proof there.
/// larger tree, as a zonk's output and a metavariable's type are: a node is walked once for each depth that it is met at.)
/// matches §11.7's deep structural calls go through.
/// metavariable, since the printer leaves it out there (`antt_text::copy::Variables::cannot_be_written`).
/// Of the binders that stand one beneath another in `t` and are called `names`, the outermost first: whether each binds a dimension (`true`) or a term. `None` where `t` has no such binder, has both
/// once over all the calls, not once for each.
/// Puts the head and the arguments of the application `t` on `work`, so that the head comes off first and then the arguments from left to
/// right. Where the head is a metavariable, an argument that is the variable of an index for which `left_out` says yes is passed over.
/// subterm is walked once for each depth it is met at.
/// the subterm and the depth it is scoped at), so that asking again of any of them is one lookup; for that it walks all of
/// Those of [`free_levels`] at which a path is applied somewhere in `t`: they are dimensions.
/// What was derived for one sort: the ids matches §7 applies, and the course-of-values equipment
fn push_a_spine(
impl SortDerived {
pub struct SortDerived {
pub(crate) fn dimensions_among_the_binders(
pub(crate) fn free_levels(ts: &Terms, t: TmId, depth: u32, f: &mut dyn FnMut(u32)) {
pub(crate) fn free_levels_but(
pub(crate) fn free_levels_once_shown(
pub(crate) fn free_levels_shown(
pub(crate) fn levels_a_path_is_applied_at(ts: &Terms, t: TmId, depth: u32, f: &mut dyn FnMut(u32)) {
pub(crate) fn mentions(ts: &Terms, t: TmId, depth: u32, lvl: u32) -> bool {
pub(crate) fn mentions_any_seen(
use antt_terms::syntax::{DefId, Ix, Name, SortRef, Terms, Tm, TmId};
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
