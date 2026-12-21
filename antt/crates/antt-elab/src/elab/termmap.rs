// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Structural maps over kernel terms: rebuild a term with some nodes replaced, under binders and through every form. The cubical fragment goes through the kernel's own `Terms::map_shape`.
//!
//! Every pass counts one step for each node that it visits ([`Steps`]): the terms are shared graphs, and a chain of solutions that each name the next twice is a tree of 2ⁿ nodes over n stored ones.

use crate::hash::Map;
use antt_terms::StackBudget;
use antt_terms::level::Level;
use antt_terms::store::Tables;
use antt_terms::syntax::{Ix, LevelArgs, Name, Terms, Tm, TmId};
use antt_terms::value::Store;
pub use antt_text::copy::of_one_kind;

/// A per-node memo for [`map_term`] (hashed by the kernel's fixed, cheap hasher).
pub(crate) type NodeMemo = Map<TmId, TmId>;

/// Where a term pass counts its steps: the task's store ([`Tables::step`], which refuses past
/// the task's limit exactly as the kernel's own sites do), or — for the passes that run
/// outside any task — nowhere ([`Uncounted`]), or against a count of the caller's own ([`Charged`]). Either way the pass checks the stack at every node.
pub(crate) trait Steps {
    fn step(&mut self);
    /// Checks the stack, and counts nothing: for a pass that recurses somewhere else than from node to node.
    fn probe(&mut self);
}

impl Steps for Store<'_> {
    #[inline]
    fn step(&mut self) {
        Tables::step(self);
        // (a pass recurses a frame per level, and no probed descent went down a numeral's term first)
        self.probe_stack();
    }
    #[inline]
    fn probe(&mut self) {
        self.probe_stack();
    }
}

/// Counts no steps: only for a walk already bounded by the nodes that exist, such as a
/// [`map_term`] with a memo, or a walk over the tree of a term that has just been read back as a tree (not as a graph). It still checks the stack at every node and unwinds below the
/// budget, so outside a task get one from [`outside_a_task`], which catches that.
pub(crate) struct Uncounted(StackBudget);

impl Uncounted {
    /// For a pass inside a kernel task, which catches the unwind as its declaration's refusal.
    /// `stack`: the task's.
    pub(crate) fn in_a_task(stack: StackBudget) -> Uncounted {
        Uncounted(stack)
    }

    #[inline(always)]
    fn probe_stack(&self) {
        if self.0.exhausted() {
            super::meta::stack_exhausted(self.0);
        }
    }
}

impl Steps for Uncounted {
    #[inline]
    fn step(&mut self) {
        self.probe_stack();
    }
    #[inline]
    fn probe(&mut self) {
        self.probe_stack();
    }
}

/// Counts the nodes that a pass visits against a count of its own, and gives the pass up past that: [`visiting_at_most`]. It checks the stack as [`Uncounted`] does.
pub(crate) struct Bounded(Uncounted, u64);

impl Steps for Bounded {
    #[inline]
    fn step(&mut self) {
        self.0.probe_stack();
        match self.1.checked_sub(1) {
            Some(left) => self.1 = left,
            // (as a limit on steps is raised: no panic hook runs, so nothing is printed)
            None => std::panic::resume_unwind(Box::new(antt_terms::store::ResourceLimitExceeded {
                resource: antt_terms::store::Resource::Steps,
                bytes: 0,
                limit: 0,
                steps: 0,
            })),
        }
    }
    #[inline]
    fn probe(&mut self) {
        self.0.probe_stack();
    }
}

/// Runs `pass` inside a kernel task, whose stack is `stack`, without counting its steps as the task's: for a pass that only makes a term to show. `None`: it came to visit more than
/// `most` nodes, and was given up. (What the unwind leaves is harmless, as in [`outside_a_task`].)
pub(crate) fn visiting_at_most<R>(
    stack: StackBudget,
    most: u64,
    pass: impl FnOnce(&mut Bounded) -> R,
) -> Option<R> {
    let mut bounded = Bounded(Uncounted(stack), most);
    match antt_terms::store::catch_resource_limit(|| pass(&mut bounded)) {
        Ok(made) => Some(made),
        // (its own: the pass counts no step of the task's, so it meets no other limit on steps)
        Err(limit) if limit.resource == antt_terms::store::Resource::Steps => None,
        Err(limit) => std::panic::resume_unwind(Box::new(limit)),
    }
}

/// Runs `pass` with `stack` as its budget. `Err`: the `ResourceLimit` error a task would give if the
/// walk runs out of stack or fills the term arena. Panics if `stack` was measured on another thread.
pub(crate) fn outside_a_task<R>(
    stack: StackBudget,
    pass: impl FnOnce(&mut Uncounted) -> R,
) -> Result<R, antt_text::refusal::Refusal> {
    stack.check_thread();
    // (what the unwind leaves is harmless: nodes that nothing names, a memo that is dropped, and of an admission an id that is spent in a group that is withdrawn)
    antt_terms::store::catch_resource_limit(|| pass(&mut Uncounted(stack))).map_err(|limit| {
        let mut e = antt_text::refusal::Refusal::new(
            antt_terms::ErrorKind::ResourceLimit,
            antt_text::words::in_words(&limit).to_string(),
        );
        e.limit = Some(limit.resource);
        e
    })
}

/// The binders of a telescope type `Π Δ. B` (name and domain term, outermost first) and `B`.
pub(crate) fn peel_telescope(ts: &Terms, mut t: TmId) -> (Vec<(Name, TmId)>, TmId) {
    let mut doms = Vec::new();
    while let Tm::Pi(x, dom, body) = ts.get(t) {
        doms.push((x, dom));
        t = body;
    }
    (doms, t)
}

/// `λ Δ. body` over the binders of `doms` ([`peel_telescope`]), each λ of its domain's sort.
pub(crate) fn lambdas_over(ts: &Terms, doms: &[(Name, TmId)], mut body: TmId) -> TmId {
    for (x, dom) in doms.iter().rev() {
        body = ts.add(match ts.get(*dom) {
            Tm::IType => Tm::ILam(*x, body),
            Tm::CofType => Tm::CLam(*x, body),
            Tm::PrfType(p) => Tm::LamP(p, body),
            _ => Tm::Lam(*x, body),
        });
    }
    body
}

/// `t` with, bottom-up: every node for which `replace` answers `Some` replaced by that (and not
/// descended into), and every level-argument list for which `largs` answers `Some` swapped.
/// Subterms in which nothing changes are shared, not copied. With a `memo`, a node met again
/// (the term is a graph: a zonk's output shares subterms) is answered from it, so the pass is
/// linear in the graph, not in the tree it unfolds to — for replacements that depend on the node
/// alone.
pub(crate) fn map_term<S: Steps>(
    ts: &Terms,
    s: &mut S,
    t: TmId,
    mut memo: Option<&mut NodeMemo>,
    replace: &mut dyn FnMut(&Terms, &mut S, TmId) -> Option<TmId>,
    largs: &mut dyn FnMut(&Terms, LevelArgs) -> Option<LevelArgs>,
) -> TmId {
    if let Some(memo) = &memo
        && let Some(&r) = memo.get(&t)
    {
        return r;
    }
    s.step();
    let r = map_term_node(ts, s, t, memo.as_deref_mut(), replace, largs);
    if let Some(memo) = memo {
        memo.insert(t, r);
    }
    r
}

fn map_term_node<S: Steps>(
    ts: &Terms,
    s: &mut S,
    t: TmId,
    mut memo: Option<&mut NodeMemo>,
    replace: &mut dyn FnMut(&Terms, &mut S, TmId) -> Option<TmId>,
    largs: &mut dyn FnMut(&Terms, LevelArgs) -> Option<LevelArgs>,
) -> TmId {
    if let Some(r) = replace(ts, s, t) {
        return r;
    }
    let mut go = |c: TmId| map_term(ts, s, c, memo.as_deref_mut(), replace, largs);
    match ts.get(t) {
        Tm::Var(_) | Tm::Meta(_) | Tm::Type(_) => t,
        Tm::IType | Tm::I0 | Tm::I1 | Tm::CofType | Tm::CofTop | Tm::CofBot | Tm::Prf => t,
        Tm::Def(d, ls) => match largs(ts, ls) {
            Some(ls) => ts.add(Tm::Def(d, ls)),
            None => t,
        },
        Tm::DataTy(s, ls) => match largs(ts, ls) {
            Some(ls) => ts.add(Tm::DataTy(s, ls)),
            None => t,
        },
        Tm::Elim(s, ls) => match largs(ts, ls) {
            Some(ls) => ts.add(Tm::Elim(s, ls)),
            None => t,
        },
        Tm::RecordTy(r, ls) => match largs(ts, ls) {
            Some(ls) => ts.add(Tm::RecordTy(r, ls)),
            None => t,
        },
        Tm::PathCon(c, ls) => match largs(ts, ls) {
            Some(ls) => ts.add(Tm::PathCon(c, ls)),
            None => t,
        },
        Tm::Let(x, a, d, u) => {
            let (a2, d2, u2) = (go(a), go(d), go(u));
            if (a2, d2, u2) == (a, d, u) {
                t
            } else {
                ts.add(Tm::Let(x, a2, d2, u2))
            }
        }
        Tm::The(a, u) => {
            let (a2, u2) = (go(a), go(u));
            if (a2, u2) == (a, u) {
                t
            } else {
                ts.add(Tm::The(a2, u2))
            }
        }
        Tm::Pi(x, a, b) => {
            let (a2, b2) = (go(a), go(b));
            if (a2, b2) == (a, b) {
                t
            } else {
                ts.add(Tm::Pi(x, a2, b2))
            }
        }
        Tm::Lam(x, b) => {
            let b2 = go(b);
            if b2 == b { t } else { ts.add(Tm::Lam(x, b2)) }
        }
        Tm::App(f, u) => {
            let (f2, u2) = (go(f), go(u));
            if (f2, u2) == (f, u) {
                t
            } else {
                ts.add(Tm::App(f2, u2))
            }
        }
        Tm::RecTy(fs) => {
            let old: Vec<_> = (0..fs.len()).map(|k| ts.field(fs, k)).collect();
            let new: Vec<_> = old.iter().map(|&(f, a)| (f, go(a))).collect();
            if new == old {
                t
            } else {
                ts.add(Tm::RecTy(ts.fields(&new)))
            }
        }
        Tm::Rec(fs) => {
            let old: Vec<_> = (0..fs.len()).map(|k| ts.field(fs, k)).collect();
            let new: Vec<_> = old.iter().map(|&(f, a)| (f, go(a))).collect();
            if new == old {
                t
            } else {
                ts.add(Tm::Rec(ts.fields(&new)))
            }
        }
        Tm::Proj(u, f) => {
            let u2 = go(u);
            if u2 == u { t } else { ts.add(Tm::Proj(u2, f)) }
        }
        Tm::Con(c, args) => {
            let old: Vec<_> = (0..args.len()).map(|k| ts.arg(args, k)).collect();
            let new: Vec<_> = old.iter().map(|&a| go(a)).collect();
            if new == old {
                t
            } else {
                ts.add(Tm::Con(c, ts.args(&new)))
            }
        }
        // the cubical fragment: the kernel's generic rebuild over the node's shape (it allocates
        // the node anew; its children are shared when unchanged)
        _ => ts
            .map_shape(t, &mut |c, _binders| go(c))
            .expect("every remaining form is a cubical-fragment form with a shape"),
    }
}

/// Whether `b` is `a`, node for node, but for the names of binders and for what `b` has passed over: an empty system `[]` in `b` stands for
/// whatever `a` has there.
pub(crate) fn alike_where_read<S: Steps>(ts: &Terms, s: &mut S, a: TmId, b: TmId) -> bool {
    let empty = |t: TmId| matches!(ts.get(t), Tm::Sys(faces) if faces.is_empty());
    let mut seen: crate::hash::Set<(TmId, TmId)> = crate::hash::Set::default();
    let mut pairs = vec![(a, b)];
    while let Some((x, y)) = pairs.pop() {
        if x == y || empty(y) || !seen.insert((x, y)) {
            continue;
        }
        s.step();
        let (xs, ys) = (ts.children(x), ts.children(y));
        if !of_one_kind(ts, x, y) || xs.len() != ys.len() {
            return false;
        }
        // (an extension type with no face has an empty system that was not passed over)
        if matches!(ts.get(y), Tm::ExtBody(..)) && empty(xs[1]) != empty(ys[1]) {
            return false;
        }
        pairs.extend(xs.into_iter().zip(ys));
    }
    true
}

/// The level of the variable `ix`, met beneath `under` binders of a term whose context has `depth` entries. `None`: one of those binders binds it.
pub(crate) fn level_if_free(depth: u32, under: u32, ix: Ix) -> Option<u32> {
    // (this test comes first: in an empty context `depth - 1` overflows)
    let free = ix.0.checked_sub(under)?;
    Some(depth - 1 - free)
}

/// `t` with every variable occurrence rewritten by `f(under, ix)` — `under` being how many of
/// `t`'s own binders enclose the occurrence — through every form (`data::rescope`'s traversal,
/// with the arithmetic left to `f`). `f` returns the replacement TERM for the occurrence, or
/// `None` to leave it as it is (a bound occurrence, `ix < under`, usually) — so that a subterm
/// in which no occurrence changes is shared, not copied (up to the first cubical-fragment node
/// above it: the kernel's generic rebuild of those allocates anew).
pub(crate) fn map_vars<S: Steps>(
    ts: &Terms,
    s: &mut S,
    t: TmId,
    under: u32,
    f: &mut dyn FnMut(&mut S, u32, Ix) -> Option<TmId>,
) -> TmId {
    map_vars_with(ts, s, t, under, true, f)
}

/// [`map_vars`], choosing whether a β-redex the rewrite creates is contracted (`contract`, what a
/// term for the kernel needs) or left standing (what a term for display wants: the caller
/// reduces under its own budget).
pub(crate) fn map_vars_with<S: Steps>(
    ts: &Terms,
    s: &mut S,
    t: TmId,
    under: u32,
    contract: bool,
    f: &mut dyn FnMut(&mut S, u32, Ix) -> Option<TmId>,
) -> TmId {
    map_nodes(
        ts,
        s,
        t,
        under,
        contract,
        &mut |s, under, t| match ts.get(t) {
            Tm::Var(i) => f(s, under, i),
            _ => None,
        },
    )
}

/// [`map_vars_with`] for a rewrite of whole subterms: `f(under, node)` is asked at every node on the way down (but a cubical form's bare
/// binder: at its body), and a node it answers for is replaced by the answer and not entered.
pub(crate) fn map_nodes<S: Steps>(
    ts: &Terms,
    s: &mut S,
    t: TmId,
    under: u32,
    contract: bool,
    f: &mut dyn FnMut(&mut S, u32, TmId) -> Option<TmId>,
) -> TmId {
    map_nodes_remembering(ts, s, t, under, contract, f, None)
}

/// [`map_vars`] of a term that is a graph: a node that is met again under as
/// many binders is answered as it was, for one step. So the pass is linear in the graph, and what it builds is as shared.
pub(crate) fn map_vars_of_a_graph<S: Steps>(
    ts: &Terms,
    s: &mut S,
    t: TmId,
    f: &mut dyn FnMut(&mut S, u32, Ix) -> Option<TmId>,
) -> TmId {
    map_nodes_remembering(
        ts,
        s,
        t,
        0,
        true,
        &mut |s, under, t| match ts.get(t) {
            Tm::Var(i) => f(s, under, i),
            _ => None,
        },
        Some(&mut Default::default()),
    )
}

/// [`map_nodes`] of a term that is a graph, as [`map_vars_of_a_graph`]: `f` is asked once of a node under so many binders.
pub(crate) fn map_nodes_of_a_graph<S: Steps>(
    ts: &Terms,
    s: &mut S,
    t: TmId,
    contract: bool,
    f: &mut dyn FnMut(&mut S, u32, TmId) -> Option<TmId>,
) -> TmId {
    map_nodes_remembering(ts, s, t, 0, contract, f, Some(&mut Default::default()))
}

/// [`map_nodes_of_a_graph`] of a term that stands under `under` binders of a larger one: `f` is told those too.
pub(crate) fn map_nodes_of_a_graph_under<S: Steps>(
    ts: &Terms,
    s: &mut S,
    t: TmId,
    under: u32,
    f: &mut dyn FnMut(&mut S, u32, TmId) -> Option<TmId>,
) -> TmId {
    map_nodes_remembering(ts, s, t, under, false, f, Some(&mut Default::default()))
}

/// [`shift`] of a term that is a graph, as [`map_vars_of_a_graph`].
pub(crate) fn shift_a_graph<S: Steps>(ts: &Terms, s: &mut S, t: TmId, by: u32) -> TmId {
    if by == 0 {
        return t;
    }
    map_vars_of_a_graph(ts, s, t, &mut |_, under, i| {
        (i.0 >= under).then(|| ts.add(Tm::Var(Ix(i.0 + by))))
    })
}

/// `Terms::shift` that keeps what is shared: the terms that the core tells are graphs.
pub(crate) fn shifted(ts: &Terms, t: TmId, above: u32, by: u32) -> TmId {
    if by == 0 {
        return t;
    }
    let Ok(t) = ts.rebuild_free_vars(t, &mut |ts, _, i, under| {
        let index = i + under + if i < above { 0 } else { by };
        Ok::<_, std::convert::Infallible>(ts.add(Tm::Var(Ix(index))))
    });
    t
}

/// What [`map_nodes`] has answered for a node under so many binders.
pub(crate) type Answered = crate::hash::Map<(TmId, u32), TmId>;

/// [`instantiate`] of a `body` that is a graph: a node that is met again under as many binders is answered as it was, for one step. `answered` holds what earlier calls
/// with EQUAL `args` have answered, whatever body they were given, and is added to: what is written for a node turns on the node, the binders above it and the arguments
/// alone. So a node that several bodies share is written once for those arguments, and stands as one node in what is built. A variable that is put in for itself leaves
/// its node as it is, so that a part in which nothing else changes is shared with `body`, and not copied.
pub(crate) fn instantiate_a_graph<S: Steps>(
    ts: &Terms,
    s: &mut S,
    body: TmId,
    args: &[TmId],
    answered: &mut Answered,
) -> TmId {
    let k = args.len() as u32;
    map_nodes_remembering(
        ts,
        s,
        body,
        0,
        true,
        &mut |s, under, node| match ts.get(node) {
            Tm::Var(i) if i.0 >= under => {
                let j = i.0 - under; // 0 is xₖ, k-1 is x₁
                assert!(j < k, "a closed solution mentions only its own binders");
                let arg = args[(k - 1 - j) as usize];
                Some(match ts.get(arg) {
                    Tm::Var(a) if a.0 + under == i.0 => node,
                    _ => shift_a_graph(ts, s, arg, under),
                })
            }
            _ => None,
        },
        Some(answered),
    )
}

/// [`map_nodes`]; with `answered`, a node that is met again under as many binders is answered from it.
fn map_nodes_remembering<S: Steps>(
    ts: &Terms,
    s: &mut S,
    t: TmId,
    under: u32,
    contract: bool,
    f: &mut dyn FnMut(&mut S, u32, TmId) -> Option<TmId>,
    mut answered: Option<&mut Answered>,
) -> TmId {
    s.step();
    if let Some(answered) = &answered
        && let Some(&r) = answered.get(&(t, under))
    {
        return r;
    }
    let r = map_a_node(ts, s, t, under, contract, f, answered.as_deref_mut());
    if let Some(answered) = answered {
        answered.insert((t, under), r);
    }
    r
}

/// [`map_nodes_remembering`] of a node that is not answered yet.
fn map_a_node<S: Steps>(
    ts: &Terms,
    s: &mut S,
    t: TmId,
    under: u32,
    contract: bool,
    f: &mut dyn FnMut(&mut S, u32, TmId) -> Option<TmId>,
    mut answered: Option<&mut Answered>,
) -> TmId {
    if let Some(r) = f(s, under, t) {
        return r;
    }
    let mut g = |c: TmId, k: u32, f: &mut dyn FnMut(&mut S, u32, TmId) -> Option<TmId>| {
        map_nodes_remembering(ts, s, c, under + k, contract, f, answered.as_deref_mut())
    };
    match ts.get(t) {
        Tm::Var(_) => t,
        Tm::Def(..)
        | Tm::Type(_)
        | Tm::Meta(_)
        | Tm::DataTy(..)
        | Tm::Elim(..)
        | Tm::PathCon(..)
        | Tm::RecordTy(..) => t,
        Tm::IType | Tm::I0 | Tm::I1 | Tm::CofType | Tm::CofTop | Tm::CofBot | Tm::Prf => t,
        Tm::Let(x, a, d, u) => {
            let (a2, d2, u2) = (g(a, 0, f), g(d, 0, f), g(u, 1, f));
            if (a2, d2, u2) == (a, d, u) {
                t
            } else {
                ts.add(Tm::Let(x, a2, d2, u2))
            }
        }
        Tm::The(a, u) => {
            let (a2, u2) = (g(a, 0, f), g(u, 0, f));
            if (a2, u2) == (a, u) {
                t
            } else {
                ts.add(Tm::The(a2, u2))
            }
        }
        Tm::Pi(x, a, b) => {
            let (a2, b2) = (g(a, 0, f), g(b, 1, f));
            if (a2, b2) == (a, b) {
                t
            } else {
                ts.add(Tm::Pi(x, a2, b2))
            }
        }
        Tm::Lam(x, b) => {
            let b2 = g(b, 1, f);
            if b2 == b { t } else { ts.add(Tm::Lam(x, b2)) }
        }
        Tm::App(h, u) => {
            let (h2, u2) = (g(h, 0, f), g(u, 0, f));
            if (h2, u2) == (h, u) {
                return t;
            }
            // β: the rewrite put an abstraction where a variable stood in head position
            // (`instantiate`/`subst0` on a body that applies its parameter,
            // the parameter now a λ). The kernel infers an application's head and a λ is
            // checkable only, so the redex must go — hereditarily: `subst0` comes back here.
            // (Any rebuilt application with an abstraction for its head is reduced, so a
            // redex already written whose argument changed goes too — β-equal, and the terms
            // that come through here are read back from values or built by the elaborator,
            // neither of which writes a redex; an unchanged one is returned as it was above.)
            // The abstraction may stand under the leading `let`s of an inlined lifted
            // definition (`under_lets`): reduced beneath them.
            let (lets, core) = under_lets(ts, h2);
            if contract
                && let Tm::Lam(_, b) | Tm::ILam(_, b) | Tm::CLam(_, b) | Tm::LamP(_, b) =
                    ts.get(core)
            {
                let a = shift(ts, s, u2, lets.len() as u32);
                let r = subst0(ts, s, b, a);
                rewrap_lets(ts, lets, r)
            } else {
                ts.add(Tm::App(h2, u2))
            }
        }
        Tm::RecTy(fs) => {
            let old: Vec<_> = (0..fs.len()).map(|k| ts.field(fs, k)).collect();
            let new: Vec<_> = old
                .iter()
                .enumerate()
                .map(|(k, &(n, a))| (n, g(a, k as u32, f)))
                .collect();
            if new == old {
                t
            } else {
                ts.add(Tm::RecTy(ts.fields(&new)))
