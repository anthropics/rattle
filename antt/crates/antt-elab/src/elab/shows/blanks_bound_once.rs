// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An open metavariable that a goal shows at two places or more, or that an `elim` eliminates, is bound ONCE by a typed `let` (spec §7.2, "A blank is
//! bound once").
//!
//! antt prints an open metavariable as `?N x̄` and reads that text as `_`. So one blank that is shown at two places
//! is read as two blanks, which nothing holds together, and `elim (?N x̄) as …` is refused as `elim _ as …` is. Bound by a `let`, the
//! blank stands once, at a place where its type is written: `let b : T = ?N x̄ in G[b]`. That adds nothing to what antt reads.
//!
//! THE RULE ([`MetaCxt::blanks_bound_once`]).
//! - A BLANK is an open metavariable with its whole spine of arguments, path applications and projections, since that is what antt's reader takes for one `_`:
//!   `?0 k n` and `?0 k (suc n)` are two blanks, and so are `(?0 k).0` and `(?0 k).1`. What a blank is applied to is not looked into.
//! - It is bound if it stands at two places or more, or is what an `elim` eliminates. A projection from a blank that also stands by itself counts as a place
//!   of that one, and is written `b.0`. The places are the term's, also those in a part that the print leaves out.
//! - The `let` stands at the outermost place where all that the blank is applied to is in scope, but above a hypothesis `[ φ ] →` only outside the binders of all its variables: at the term's root,
//!   under the binder of a function type or a `let`, under the last λ of a run of λs, or at a field's type in a record type or a `×`. Two places are places of one blank if they are
//!   one tree there. Where a blank ends in different variables of the term's own binders, the blank without them has a place there too: if it has two, it is bound, as a
//!   function, and they are written `b x`. So `?0 k x` in two fields after `x` is one blank.
//! - `T` is what the metavariable's closed type ends in, along the spine. The blanks that `T` holds are bound first, each at its own outermost place, and `T` names
//!   their variables. `T` is left to antt, `_`, if one of them stands nowhere else or cannot be bound, or if `T` names a variable that no text can write there or does not read
//!   bare; but not for a variable that is projected from or eliminated, which needs its type.
//! - A blank that cannot be bound is printed as it is, `?N x̄`, at each of its places. That is so where `T` cannot be had (it is too large; beyond the
//!   metavariable's context it does not unfold to a function type, an extension type, a subtype or a record type), has a face, or is needed and cannot be written; and where no
//!   place lies between the blank and a binder that it names otherwise (a cubical form's).
//! - What the printer makes of a term is not seen here: it leaves an implicit argument out, marks an item that cannot be named, knows an `elim` by its
//!   shape. It leaves out each `let` whose variable it does not show, and writes `_` for a `T` that holds a mark and is not needed (`antt_text::show`). The term without the `let`s is kept beside the one with them, and where
//!   they are printed the text with the `let`s is taken only if it is no worse to paste than the other ([`super::Bound`]).
//!
//! FOR PRINT ALONE, as [`MetaCxt::zonk_to_show`] is: it is applied when the task ends, to the terms of a goal's record that are printed again (the goal, each line's type and value,
//! each face's value). No term that is put to the kernel, no verdict and no hash moves.
//!
//! WHAT IT COSTS. A term is a graph whose tree can be far larger, and what is large in it may be printed short. A term whose tree has at most
//! [`super::SHOWN_STEPS`] nodes is gone through whole. Of a larger one each walk may enter that many nodes, and a walk that would enter more binds nothing. What is asked of
//! a node alone is asked once ([`Kept`]). The first walk enters only parts in which an open metavariable stands, and counts no step. The types of the `let`s may
//! have together, as trees, what the term's tree leaves of the bound, or what the first walk leaves if the tree is past it. Of a term past the bound, all that goes into a type
//! is measured before the type is built. Only a term in which something is bound is walked again and built anew, at a step for each node that is visited. A part that holds no
//! open metavariable is gone over as a graph, each node once for each number of binders that it is met under, and is not entered at all if it names nothing from outside the
//! `let`s. A part that holds one is gone over as a tree if it has a place for a `let`, and else twice at most. All that the rule spends in one task on terms past the bound comes out of one grant ([`Kept::granted`]).

use super::meta::MetaCxt;
use super::termmap::{self, Steps};
use super::unify::ByNumber;
use crate::elab::shows::kcx::*;
use crate::fillings::tree::{TreeDigest, Walk, unrenamed};
use crate::hash::Map;
use antt_terms::quote::LEFT_OUT;
use antt_terms::syntax::{Ix, MetaId, SortRef, Terms, Tm, TmId};

/// The rule's bound: how many nodes a tree may have that is gone through whole, and how many each walk may enter of a larger one ([`Binding::left`]).
fn most_entered() -> u64 {
    #[cfg(test)]
    if let Some(most) = MOST_ENTERED.get() {
        return most;
    }
    super::SHOWN_STEPS
}

/// What this module has worked out of single nodes. It holds good from one shown term to the next while nothing is solved, so one serves for all the
/// records of a task's goals.
pub(crate) struct Kept<'t> {
    /// [`MetaCxt::zonked_size`]'s
    pub(crate) sizes: Map<TmId, (u64, bool)>,
    facts: Map<TmId, Facts>,
    trees: Walk<'t>,
    /// What the rule may still spend, in this task, on the terms whose trees are past its bound: steps, and the nodes that a walk without steps enters. Once it is spent
    /// such a term is left as it is, at no cost. So what those terms can add to a declaration's steps is bounded, however many its goals are.
    granted: u64,
}

impl<'t> Kept<'t> {
    pub(crate) fn over(ts: &'t Terms) -> Kept<'t> {
        Kept {
            sizes: Map::default(),
            facts: Map::default(),
            trees: Walk::over(ts, &ByNumber, &unrenamed),
            granted: 4 * most_entered(),
        }
    }
}

/// What is asked of a node alone, wherever it stands.
#[derive(Clone, Copy, Default)]
struct Facts {
    /// an open metavariable stands in it
    open: bool,
    /// Something stands in it that the rule does not treat: a metavariable that is solved, so the term was not filled in, or the mark of a part that a
    /// read-back left out.
    unfit: bool,
    /// It is plainly a type with a face: a proof's type, a cubical subtype, a function type with one of them on either side, or a `let` around one.
    with_a_face: bool,
    /// it is an open metavariable under applications, path applications, projections and `out_s` alone: which, and under how many applications
    spine: Option<(MetaId, u32)>,
    /// a place where a `let` may stand lies in it
    has_a_place: bool,
    /// one more than its greatest free index; 0: it has no free variable
    free: u32,
}

/// What the rule is told of the context that a shown term stands over.
#[derive(Clone, Copy)]
pub(crate) struct Context<'a> {
    /// Whether a term whose tree is past the rule's bound is gone into, at the cost of the task's grant ([`Kept::granted`]). Not a line's value: one value is a line of every goal
    /// beneath it, and would spend at each what the goals' own types need.
    pub(crate) past_the_bound: bool,
    /// how many variables it has
    pub(crate) depth: u32,
    /// whether no text can write the variable at a level (`antt_text::copy::Variables::cannot_be_written`)
    pub(crate) cannot_be_written: &'a dyn Fn(u32) -> bool,
    /// whether a term, scoped at the depth that is handed over, printed bare reads as the display would show it (`Elab::reads_bare`)
    pub(crate) reads_bare: &'a dyn Fn(TmId, u32) -> bool,
    /// of a definition that unfolds everywhere or a declared record, which is listed as read, if it binds so many arguments: its body under them, or its fields as a record type
    pub(crate) under_its_binders: &'a dyn Fn(TmId, usize) -> Option<TmId>,
    /// how many arguments a data type's eliminator takes before what it eliminates
    pub(crate) eliminated_after: &'a dyn Fn(SortRef) -> Option<usize>,
}

/// A place of the shown term where a `let` may stand.
struct Place {
    /// how many binders of the term stand around it
    under: u32,
    /// the nearest such place around it
    around: Option<usize>,
    /// it is the `A` of `[ φ ] → A`: `φ`
    assumes: Option<TmId>,
    /// the blanks that are bound here, in the order of their `let`s
    lets: Vec<usize>,
}

struct Blank {
    m: MetaId,
    /// the place where its `let` would stand
    home: usize,
    /// the blank as a term of that place
    there: TmId,
    /// at how many places of the shown term it stands; a longer blank that is this one at variables of the term's own binders counts as one
    places: u32,
    /// it is eliminated at one of them
    eliminated: bool,
    /// a longer blank is a projection from it
    projected: bool,
    /// a longer blank is this one at such variables
    applied: bool,
    /// the shorter blanks that may be bound in its place ([`Binding::shorter`])
    from: Vec<usize>,
    /// whether it can be bound, once that has been looked into. (While it is looked into: no, so a type that comes back to its own blank cannot.)
    can_be_bound: Option<bool>,
    /// its type as a term of that place, with a mark for each blank in it ([`MARK`])
    ty: Option<TmId>,
    /// the blanks that its type holds
    needs: Vec<usize>,
    /// its `let` is entered at its place
    entered: bool,
    /// while the term is built anew inside its `let`: which entry of [`Binding::laid`], and which of that entry's `let`s
    laid: Option<(usize, u32)>,
}

impl Blank {
    /// Whether its variable stands only at places that tell its type.
    fn is_told(&self) -> bool {
        !(self.eliminated || self.projected || self.applied)
    }
}

/// In a blank's type, the variable of index `MARK + b` stands for the blank `b`, under however many binders: no term has so many variables.
const MARK: u32 = u32::MAX / 2;

/// The `let`s that stand at one place around the part that is being built.
struct Laid {
    /// [`Place::under`]
    under: u32,
    /// how many have been written so far
    count: u32,
}

/// One application of the rule to one shown term. The term is walked twice by the same functions, so that its places get the same numbers: first to find
/// the blanks, then, if some are bound, to build it anew (`building`).
struct Binding<'a, 'k, 't> {
    metas: &'a MetaCxt,
    ts: &'t Terms,
    kept: &'k mut Kept<'t>,
    over: &'a Context<'a>,
    places: Vec<Place>,
    blanks: Vec<Blank>,
    /// a blank by its place and its tree there
    found: Map<(usize, TreeDigest), usize>,
    /// the shown term's tree has more nodes than the bound
    past_the_bound: bool,
    /// for such a term, after the first walk: the task's count of steps at which its grant is spent ([`Kept::granted`])
    until: Option<u64>,
    /// how many nodes the walk in hand may still enter
    left: u64,
    /// A walk would have entered more than it may. From then on it enters nothing, what it gives is not used, and nothing is bound.
    gave_out: bool,
    /// How many nodes the types of the `let`s may still have. At first: what the term's tree leaves of the bound, or for a term whose tree is past it, what the first
    /// walk has left.
    room: u64,
    building: bool,
    /// how many places this walk has met
    met: usize,
    /// the places around the part in hand, outermost first, each with [`Place::under`]
    path: Vec<(usize, u32)>,
    /// of those, the ones with `let`s
    laid: Vec<Laid>,
    /// of those, the ones that assume a cofibration, by their positions in `path`
    assuming: Vec<usize>,
    /// the levels of the term's own `let`s around the part in hand
    defined: Vec<u32>,
    /// Of a node with no place in it, by the binders and the place around it: how often the first walk has entered it, and what the second has made of it.
    again: Map<(TmId, u32, usize), (u8, Option<TmId>)>,
}

impl MetaCxt {
    /// [`Facts`] of `t`. Each node of its graph is looked at once, in stack that does not grow with the term, and no step is counted.
    fn facts(&self, ts: &Terms, known: &mut Map<TmId, Facts>, t: TmId) -> Facts {
        let mut work = vec![(t, false)];
        while let Some((node, parts_done)) = work.pop() {
            if known.contains_key(&node) {
                continue;
            }
            let parts = ts.children_under(node);
            if !parts_done {
                work.push((node, true));
                work.extend(parts.into_iter().map(|(part, _)| (part, false)));
                continue;
            }
            let of = |part: TmId| known.get(&part).copied().unwrap_or_default();
            let mut all = Facts::default();
            for (part, binds) in parts {
                all.open |= of(part).open;
                all.unfit |= of(part).unfit;
                all.has_a_place |= of(part).has_a_place && of(part).open;
                all.free = all.free.max(of(part).free.saturating_sub(binds));
            }
            match ts.get(node) {
                Tm::Var(i) => all.free = i.0.saturating_add(1),
                Tm::Meta(m) if self.stays_in_a_zonk(m) => {
                    (all.open, all.spine) = (true, Some((m, 0)))
                }
                Tm::Meta(_) => all.unfit = true,
                Tm::App(head, _) => all.spine = of(head).spine.map(|(m, n)| (m, n + 1)),
                Tm::ExtApp(args) => all.spine = of(ts.arg(args, 0)).spine,
                Tm::Proj(whole, _) | Tm::OutS(whole) => all.spine = of(whole).spine,
                Tm::PrfType(_) | Tm::SubTy(..) => all.with_a_face = true,
                Tm::Pi(_, domain, codomain) => {
                    all.with_a_face = of(domain).with_a_face || of(codomain).with_a_face
                }
                Tm::Let(_, _, _, body) => all.with_a_face = of(body).with_a_face,
                _ => {}
            }
            all.has_a_place |= matches!(
                ts.get(node),
                Tm::Pi(..) | Tm::Let(..) | Tm::Lam(..) | Tm::ILam(..) | Tm::RecTy(_)
            );
            crate::hash::room_in_map(known);
            known.insert(node, all);
        }
        known[&t]
    }

    /// Whether a zonk leaves `m` as it is.
    fn stays_in_a_zonk(&self, m: MetaId) -> bool {
        m != LEFT_OUT && !self.is_solved(m)
    }

    /// The metavariable of `t`, if `t` is a blank: an open metavariable applied to its own context at least.
    fn blank(&self, ts: &Terms, kept: &mut Kept<'_>, t: TmId) -> Option<MetaId> {
        let (m, applied) = self.facts(ts, &mut kept.facts, t).spine?;
        (self.entry(m).arity <= applied).then_some(m)
    }

    /// The module's rule, applied to `t`, a term of a goal's record over the context `over`, with what is solved filled in.
    /// `None`: nothing is bound, and `t` is printed as it is.
    pub(crate) fn blanks_bound_once<'t>(
        &self,
        ts: &'t Terms,
        st: &mut Reader<'_, '_>,
        kept: &mut Kept<'t>,
        t: TmId,
        over: &Context<'_>,
    ) -> Option<TmId> {
        let facts = self.facts(ts, &mut kept.facts, t);
        if !facts.open || facts.unfit {
            return None;
        }
        // A term whose tree is within the bound is gone through whatever the walks enter: they look at a blank's own nodes more than once.
        let (most, size) = (most_entered(), self.zonked_size(ts, &mut kept.sizes, t));
        let past_the_bound = size > most;
        let (granted, before) = (kept.granted, st.steps());
        if past_the_bound && (granted == 0 || !over.past_the_bound) {
            return None;
        }
        let may_enter = if past_the_bound {
            most.min(granted)
        } else {
            u64::MAX
        };
        let mut on = Binding {
            metas: self,
            ts,
            kept: &mut *kept,
            over,
            places: Vec::new(),
            blanks: Vec::new(),
            found: Map::default(),
            past_the_bound,
            until: None,
            left: may_enter,
            gave_out: false,
            room: 0,
            building: false,
            met: 0,
            path: Vec::new(),
            laid: Vec::new(),
            assuming: Vec::new(),
            defined: Vec::new(),
            again: Map::default(),
        };
        // (bounded by the tree's size, if that is within the bound, and else by `left`)
        on.place(&mut termmap::Uncounted::in_a_task(self.stack), t, 0, None);
        let entered = may_enter - on.left;
        on.room = most.checked_sub(size).unwrap_or(on.left);
        on.until = past_the_bound.then(|| before + (granted - entered));
        let bound = on.bound(st, t, most);
        if past_the_bound {
            kept.granted = granted.saturating_sub(entered + (st.steps() - before));
        }
        bound
    }

    /// The type of the blank `blank`, a term on the open `m`: what the closed type of `m` ends in below its telescope, or below as much of it as the blank has arguments for, filled in, with the blank's
    /// first arguments for the telescope's variables; then, for each argument beyond them, the codomain at it, for a path application the family at its dimensions, for a
    /// projection the field's type, and for an `out_s` the base. `None`: it may have more than `room` nodes, or it is not written so, nor unfolds to that. The first is looked at before each pass
    /// that builds something. For what lies beyond the first arguments that is so only if `past_the_bound`, that is, if the shown term's tree is past the rule's bound.
    fn type_of_a_blank(
        &self,
        ts: &Terms,
        st: &mut Reader<'_, '_>,
        sizes: &mut Map<TmId, (u64, bool)>,
        m: MetaId,
        blank: TmId,
        room: u64,
        (past_the_bound, over): (bool, &Context<'_>),
    ) -> Option<TmId> {
        let entry = self.entry(m);
        // (the nodes of its spine, the last first)
        let mut spine: Vec<TmId> = std::iter::successors(Some(blank), |at| head(ts, *at)).collect();
        spine.pop();
        let beyond = spine.len().saturating_sub(entry.arity as usize);
        let mut ends_in = entry.ty_tm();
        for _ in beyond..spine.len() {
            let Tm::Pi(_, _, under) = ts.get(ends_in) else {
                return None;
            };
            ends_in = under;
        }
        let argument = |node| match ts.get(node) {
            Tm::App(_, argument) => Some(argument),
            _ => None,
        };
        let own: Vec<TmId> = (spine.drain(beyond..).rev().map(argument)).collect::<Option<_>>()?;
        // (the type may repeat an argument at each of its nodes)
        let widest = (own.iter().map(|a| self.zonked_size(ts, sizes, *a))).max();
        let most = (self.zonked_size(ts, sizes, ends_in)).saturating_mul(widest.unwrap_or(1));
        if most > room {
            return None;
        }
        let ends_in = self.zonk_to_show(ts, st, ends_in);
        let mut ty = termmap::instantiate(ts, st, ends_in, &own);
        for node in spine.into_iter().rev() {
            // (This pass goes by the tree too. Within the bound it is not measured: the guard on the shown term's tree, of which what is put in is a part, is all that limits it.)
            if past_the_bound {
                let mut most = self.zonked_size(ts, sizes, ty);
                for (part, _) in ts.children_under(node) {
                    most = most.saturating_mul(self.zonked_size(ts, sizes, part));
                }
                if most > room {
                    return None;
                }
            }
            while self.zonked_size(ts, sizes, ty) <= room
                && let Some(meant) = opened(ts, st, ty, over)
            {
                ty = meant;
            }
            // (the type under binders, and what is put in for them, the outermost first)
            let (mut under, put_in) = match (ts.get(node), ts.get(ty)) {
                (Tm::App(_, argument), Tm::Pi(_, _, codomain)) => (codomain, vec![argument]),
                (Tm::ExtApp(run), Tm::Ext(..)) => {
                    let (mut family, dimensions) = (ty, ts.ext_app_parts(run).1);
                    for _ in &dimensions {
                        let Tm::Ext(_, under) = ts.get(family) else {
                            return None;
                        };
                        family = under;
                    }
                    let Tm::ExtBody(family, _) = ts.get(family) else {
                        return None;
                    };
                    (family, dimensions)
                }
                (Tm::OutS(_), Tm::SubTy(base, ..)) => (base, Vec::new()),
                (Tm::Proj(whole, label), Tm::RecTy(fields)) => {
                    let at = (0..fields.len()).find(|k| ts.field(fields, *k).0 == label)?;
                    let earlier = (0..at).map(|k| ts.add(Tm::Proj(whole, ts.field(fields, k).0)));
                    (ts.field(fields, at).1, earlier.collect())
                }
                _ => return None,
            };
            // (the last is the innermost binder's; what is put in stands under the binders that are left)
            for (left, part) in put_in.into_iter().enumerate().rev() {
                let part = termmap::shift(ts, st, part, left as u32);
                under = termmap::subst0(ts, st, under, part);
            }
            ty = under;
        }
        Some(ty)
    }
}

/// What `t` applies, projects from or takes out of a subtype, if it is such a form.
fn head(ts: &Terms, t: TmId) -> Option<TmId> {
    match ts.get(t) {
        Tm::App(head, _) | Tm::Proj(head, _) | Tm::OutS(head) => Some(head),
        Tm::ExtApp(run) => Some(ts.arg(run, 0)),
        _ => None,
    }
}

/// Whether `f` is an eliminator that is applied up to what it eliminates.
fn eliminates_next(ts: &Terms, mut f: TmId, over: &Context<'_>) -> bool {
    let mut given = 0;
    while let Tm::App(head, _) = ts.get(f) {
        (f, given) = (head, given + 1);
    }
    matches!(ts.get(f), Tm::Elim(sort, _) if (over.eliminated_after)(sort) == Some(given))
}

/// What `ty` stands for, if it is a definition that unfolds everywhere or a declared record, at its arguments: the body, or the record type with no name that has the fields.
fn opened(ts: &Terms, st: &mut Reader<'_, '_>, ty: TmId, over: &Context<'_>) -> Option<TmId> {
    let (mut at, mut given) = (ty, Vec::new());
    while let Tm::App(head, argument) = ts.get(at) {
        given.insert(0, argument);
        at = head;
    }
    let (Tm::Def(_, levels) | Tm::RecordTy(_, levels)) = ts.get(at) else {
        return None;
    };
    let under = (over.under_its_binders)(at, given.len())?;
    let levels: Vec<_> = (0..levels.len()).map(|k| ts.level_arg(levels, k)).collect();
    let under = termmap::at_levels(ts, st, under, &levels);
    Some(termmap::instantiate(ts, st, under, &given))
}

impl Binding<'_, '_, '_> {
    /// The rule's work on `t` after the first walk.
    fn bound(&mut self, st: &mut Reader<'_, '_>, t: TmId, most: u64) -> Option<TmId> {
        for b in 0..self.blanks.len() {
            // (a projection from a blank that is bound is written as one from its variable)
            let from = self.blanks[b].from.clone();
            if !from.into_iter().any(|whole| self.is_bound(st, whole)) && self.is_bound(st, b) {
                self.enter(st, b);
            }
        }
        // (a term that does not read bare keeps its first text, which showed what its stand-ins stand for)
        if self.is_spent(st)
            || self.places.iter().all(|place| place.lets.is_empty())
            || !(self.over.reads_bare)(t, self.over.depth)
        {
            return None;
        }
        let may_enter = if self.past_the_bound { most } else { u64::MAX };
        (self.building, self.met, self.left) = (true, 0, may_enter);
        let built = self.place(st, t, 0, None);
        (!self.gave_out).then_some(built)
    }

    /// Whether the rule asks for `b` to be bound, and it can be.
    fn is_bound(&mut self, st: &mut Reader<'_, '_>, b: usize) -> bool {
        let it = &self.blanks[b];
        let asked = it.eliminated || it.places + u32::from(it.projected) >= 2;
        asked && !self.gave_out && self.can_be_bound(st, b)
    }

    /// Whether a walk has given out, or the task's grant for terms past the bound is spent ([`Kept::granted`]), which counts as that.
    fn is_spent(&mut self, st: &Reader<'_, '_>) -> bool {
        self.gave_out |= self.until.is_some_and(|until| st.steps() >= until);
        self.gave_out
    }

    fn facts(&mut self, t: TmId) -> Facts {
        self.metas.facts(self.ts, &mut self.kept.facts, t)
    }

