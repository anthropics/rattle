

















                    ty: q.ty,
                    value: to[k],
                .collect(),
                .map(|k| Some(place.then(PatStep::Con(decl.con, k))))
                entry: st.told_of(entry.var),
                index: k,
                later_fields: Vec::new(),
                level: index_levels[k],
                not_before: Box::new(no.told(st)),
                path: Vec::new(),
                place: Some(TargetPlace::index(k)),
                position: k,
                put_by: node,
                scrutinee: Typed {
                target: targets[k],
                ty: q.ty,
                },
            ..
            .collect(),
            .filter_map(Entry::as_cube)
            .iter()
            .map(|cube| cube.dims[0].0)
            // 4.
            // `Id` is formed at no pretype (15.5 (b)), and no declaration has an index at one.
            // Λ has no cube with a face: the faces are no part of the statement (13.4, 7).
            at,
            bound: q.q,
            bound: z,
            break;
            brought_in: None,
            c.faces.clear();
            cons,
            continue;
            continue;
            copied_by: None,
            dims: dims.clone(),
            entry: st.told_of(entry.var),
            Entry::Cube(c) => c.places.first().and_then(Option::as_ref),
            Entry::Variable(v) => v.place.as_ref(),
            explicit,
            faces: Vec::new(),
            head,
            indices,
            let first = c.places.first().and_then(Option::as_ref);
            let why = Why::StaysOver {
            levels,
            matches!(c.origin, CubeOrigin::Goal) && first.is_some_and(|p| p.column == k)
            name: Some(name),
            named,
            None => return Ok(End::NoInstance),
            not_before: Box::new(no.told(&st)),
            open(s, &mut st, &mut one, b, pattern_at)?;
            open(s, &mut st, &mut one, w, at)?;
            origin: CubeOrigin::Constructor(decl.con),
            pattern: at,
            place: None,
            place: Some(place.then(PatStep::Con(decl.con, k))),
            places: positions
            ps,
            return Err(st.broken(s, Invariant::Slots, at).into());
            return Err(st.refused(s, why, at).into());
            return Ok(End::TooLong(st.delta.len()));
            role: Role::Equation(Box::new(Equation {
            role: Role::Field {
            scrutinee: bound.typed(),
            Some(st) => st,
            sort,
            sort,
            sort: SortOf::Kan(index_levels[k]),
            SortOf::Kan(level) => index_levels.push(level),
            SortOf::Pretype => return Err(st.broken(s, Invariant::Telescope, at).into()),
            x: Some(st.tell(&st.delta[position])),
            })),
            },
            };
        .chain(dims.iter().map(|i| i.1))
        .collect();
        .collect();
        .collect();
        .expect("the clause is one of the function's");
        .filter(|e| of_c(e))
        .find(|a| a.clause == clause)
        .flat_map(|slot| one.open_at(slot))
        .into_iter()
        .into_iter()
        .map(Entry::key)
        // "a dimension that stands before the binder of the pattern in hand" stays (13.4, 3).
        // (a pattern at a dimension is refused by the tree: 15.5 (a))
        // 2. The order is the tree's.
        // 3.
        // 5. A pattern at a place whose value is no live binder: 4.7, applied as the tree applies it at each node.
        // Met from right to left, k columns give 2^(k+1) − 2 binders (13.4): a walk that grows so is given up.
        // The tree has taken every pattern of a clause that has come to its leaf; and 4.7 has left direct slots alone.
        _ => Hint::Nothing,
        _ if k < decl.fields.len() => Hint::Field(decl.con, k),
        _,
        at,
        at,
        clause: one,
        columns.push(together.map_or(Applied::Plainly, |_| Applied::Together(n)));
        columns: Vec::new(),
        con,
        cubes_before: st.delta[..position]
        declared: declared.clone(),
        dims = s.fresh_dims(&hints);
        Err((entry, no)) => {
        fields.push(z);
        fields: fields.iter().map(|z| FieldNow::Unsolved(z.var)).collect(),
        first.is_some_and(|p| p.path.len() > place.path.len() && begins_with(p, &place))
        Formed::Data {
        if let Entry::Cube(c) = entry {
        if let Some((w, at)) = to_open {
        if st.delta.len() > LONGEST {
        if tuple {
        k += n;
        kind: NodeKind::Split,
        let (slot, tuple, pattern_at) = (next.0, tree::is_tuple(&next.1), next.1.at());
        let (Some(_), Some(b)) = (rank(&next.2), st.label.row(slot).own) else {
        let first = match entry {
        let hints: Vec<Hint<S::T>> = positions.clone().map(hint).collect();
        let mut alone = vec![one];
        let n = together.map_or(1, |c| c.dims.len());
        let positions = decl.fields.len()..decl.fields.len() + decl.dims;
        let rank = |place: &PatPlace<S::T>| met.iter().position(|m| same_place(m, place));
        let Some(next) = (one.open.iter()).min_by_key(|(.., place)| rank(place)) else {
        let sort = s.sort(ty);
        let sort = st.asked(sort, s, by(Premise::EntrySort), &[Typed::a_type(ty)], at)?;
        let to_open = tree::indirect(s, f, &mut st, &mut alone)?;
        let together = (st.delta.iter().filter_map(Entry::as_cube)).find(|c| {
        let ty = s.tele_type(&tele.fields, &values);
        let ty = st.asked(ty, s, carrying, &[], at)?;
        let why = Why::NotData {
        let why = Why::StaysOver {
        let z = Bound::fresh(s, ty, hint(k));
        level,
        levels,
        match st.asked(s.sort(e.ty), s, by(Premise::EntrySort), &[*e], at)? {
        node,
        not_data(s, &st, HeadKind::Stuck)
        Ok(stays) => stays,
        one = alone.pop().expect("only a copy is dropped");
        one.hand_on_the_parts(&st.label, slot);
        Outcome::Refuted { .. } => return Ok(None),
        Outcome::Yes { state, .. } => *state,
        Pat::Con {
        Pat::Variable { name, at }
        place,
        ps,
        return Err(not_data(s, &st, kind).into());
        return Err(st.broken(s, Invariant::Slots, at).into());
        return Err(st.broken(s, Invariant::Slots, at).into());
        return Err(st.broken(s, Invariant::Slots, at).into());
        return Err(st.broken(s, Invariant::Slots, at).into());
        return Err(st.broken(s, Invariant::Slots, at).into());
        return Err(st.broken(s, Invariant::Slots, at).into());
        return Err(st.broken(s, Invariant::Slots, at).into());
        return Err(st.refused(s, why, at).into());
        sort,
        SortOf::Kan(level),
        st = match constructor_pattern(s, f, st, &mut one, slot, b, pattern_at)? {
        st.asked(declared, s, by(Premise::Declared), &[bound.typed()], at)?;
        st.delta.push(Entry::Cube(Cube {
        st.delta.push(Entry::Variable(Variable {
        st.delta.push(Entry::Variable(Variable {
        st.refused(s, why, at)
        state: st,
        telescope: Vec::new(),
        values.push(z.value);
        | Pat::Dimension {
        }
        }
        }
        }
        }
        }
        } => Hint::Pattern(*at, one.clause, *name),
        }));
        }));
        }));
        });
        },
        },
        };
        };
        };
        };
        };
        };
    ) = (head, variable.sort)
    )) = taken
    *one = sorted;
    // (4.6). The slot of the pattern holds `c` at the fields from now on, at c's target, as a tree's does (3.9,
    // (iii)), and so that value is carried too; b is still its own variable, and stays live.
    // (The steps name the node that put an equation. Nothing is kept at it: no call is served from a statement.)
    // **The pattern itself is a solution:** `b' ≔ c` at the fields, b' being the binder that now stands for the place.
    // 1. One binder for each column, in order, at Θ's types; then Λᵍ. It is 3.8's rule, and the tree's columns. (The sorts
    // 13.4: section 7's steps, in section 7's order. Nothing is emitted: the steps' records are dropped.
    // 15.2's premise, as at an opening: the type of each entry after b' that stays lives before b'. Such an entry gets no
    // A's head form is `X ps ē`; c is a constructor of X, written with its fields (4.6, 18.7).
    // are never solved.
    // Binders for c's fields, at c's telescope at ps, are appended; a path constructor's dimensions are binders that
    // copy, so one that is typed over b' would go on spelling the dead binder, and the question would be ill typed: that
    // is the statement's inability, and must not be heard as the kernel's "no".
    // It is 13.4's item 5, with all of c's fields left out of the copying.
    // that the rule asks were asked at the tree's root.)
    // The equations `ū ≃ ē`, sides and order as section 5 has them.
    // The parts' slots are made before the equations are taken, so that their values are carried through the steps
    /// An equation was refuted: the clause states nothing.
    /// applied together, by that type's application.
    /// One column: an argument, a dimension argument too, by the plain application.
    /// The clause over it: each name's slot, and each place's.
    /// The state, with no equation in it. Its label's columns are the left side's arguments (p̄σ), and its goal is their
    /// This many columns: the dimensions of an extension type in the declared type itself (14.1 (b)), which are
    /// type (`T[p̄σ]`; T' where 3.8's rider brought binders in).
    /// Λ and σ.
    /// Λ has grown to this many binders, past [`LONGEST`]: the walk is given up.
    Asked, At, Bound, Declared, Hint, Premise, Rule, Sem, SortOf, Typed, Types, V, Var,
    Asked::new(Rule::Statement, premise)
    at: At<S>,
    at: At<S>,
    b: Var<S>,
    CaseInHand, Cube, CubeOrigin, Entry, Equation, FieldNow, NodeKind, NodeRecord, Role, RootSorts,
    clause: ClauseId,
    columns
    else {
    else {
    f: &Function<S::T>,
    f: &Function<S::T>,
    for (k, q) in put.iter().enumerate() {
    for e in &indices {
    for entry in &mut st.delta {
    for k in 0..decl.fields.len() {
    if decl.dims > 0 {
    if let Err((entry, no)) = st.asked(stays, s, by(Premise::Stays), &[], at)? {
    if let Some(slot) = slot {
    let (
    let (head, _) = st.formed(s, bound.ty, asked, at, |s| {
    let (mut columns, mut k) = (Vec::new(), 0);
    let (Some(position), Some(variable)) = (st.position(b), st.variable(b).cloned()) else {
    let (whole, _) = st.carried(st.label.read(s, slot), s, at)?;
    let again = st.bind_again(s, vec![(b, whole)], &[b], &xi, carrying);
    let alone = slice::from_ref(one);
    let asked = (by(Premise::TypeHead), at);
    let asked = by(Premise::TypeHead);
    let at = tree::clause(f, clause).at;
    let at_the_target = family.at(s, &from);
    let bound = variable.bound;
    let carrying = by(Premise::Carrying);
    let data = DataHead {
    let declared = s.declared(sort, at);
    let declared: Rc<Declared<S::T>> =
    let family = carry::Family::new(&data, &index_levels, &declared.rests_on);
    let from = st.copy_from(b, None, &left_out);
    let from = st.copy_from(x, None, &[]);
    let from: Vec<V<S>> = targets.iter().map(|t| t.value).collect();
    let here = tree::sort(s, &mut st, slot, decl, &fields, &dims, slice::from_ref(one))?;
    let hint = |k: usize| match &written[k] {
    let kind = HeadKind::from(&head);
    let left_out: Vec<Var<S>> = (st.delta[position..].iter())
    let mut dims: Vec<(Var<S>, V<S>)> = Vec::new();
    let mut fields: Vec<Bound<S::T>> = Vec::with_capacity(decl.fields.len());
    let mut index_levels = Vec::with_capacity(indices.len());
    let mut one = tree::at_the_root(&st, f)
    let mut st = match unify::equations(s, st)? {
    let mut st = State::initial_knowing(s, Form::Statement, f, root)?;
    let mut values: Vec<V<S>> = Vec::with_capacity(decl.fields.len());
    let node = st.record_node(record);
    let not_data = |s: &mut S, st: &State<S::T>, head| {
    let of_c = |entry: &Entry<S::T>| {
    let place = place.clone();
    let ps_values: Vec<V<S>> = ps.iter().map(|p| p.value).collect();
    let put = carry::equations(s, &family, &from, &to);
    let put = st.asked(put, s, carrying, &[], at)?;
    let record = NodeRecord {
    let slot = st.label.slot_of(x);
    let Some((
    let Some((nth, con, decl)) = declared.pick(cons) else {
    let Some(b) = st.label.row(slot).own else {
    let Some(position) = st.position(b) else {
    let Some(sorted) = here.into_iter().next() else {
    let Some(variable) = st.variable(x) else {
    let stays = judge::what_stays(s, &st, b, by(Premise::Stays), &from);
    let stays = judge::what_stays(s, st, x, by(Premise::Stays), &from);
    let stays = match st.asked(stays, s, by(Premise::Stays), &[x_typed], at)? {
    let taken = (one.open.iter()).find(|(at_slot, ..)| *at_slot == slot);
    let targets = s.con_target(&tele, &values);
    let targets = st.asked(targets, s, carrying, &[], at)?;
    let tele = s.con_tele(decl.con, &levels, &ps_values);
    let tele = st.asked(tele, s, carrying, &[], at)?;
    let to: Vec<V<S>> = indices.iter().map(|e| e.value).collect();
    let whole = s.con(decl.con, &levels, &ps_values, &with_dims);
    let with_dims: Vec<V<S>> = (values.iter().copied())
    let written = slot
    let written = tree::spread(s, &st.label, decl, nth, explicit, named, at)?;
    let x_typed = variable.bound.typed();
    let xi = st.movable_after(position, &left_out);
    loop {
    met: &[PatPlace<S::T>],
    mut st: State<S::T>,
    NoInstance,
    Ok(End::Yes(Box::new(ClauseOver {
    Ok(Some(st))
    one: &mut Alive<S::T>,
    one: &mut Alive<S::T>,
    Plainly,
    pub(super) clause: Alive<T>,
    pub(super) state: State<T>,
    root: Option<&Rc<RootSorts<S::T>>>,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    Slot, State, TargetPlace, Variable,
    slot: Slot,
    st.asked(again, s, carrying, &[], at)?;
    st.case = Some(CaseInHand {
    st.label.row_mut(slot).held = st.label.held_from_now(whole, Some(at_the_target));
    st: &mut State<S::T>,
    Together(usize),
    TooLong(usize),
    tree::held_to_the_declaration(s, f, &st, slot, sort, bound.ty, &declared, alone)?;
    tree::held_to_the_fields(s, st, (Some(x), x_typed), asked, written)?;
    unify::check_the_state(s, &st, Rule::Statement, at)?;
    unify::check_the_state(s, &st, Rule::Statement, at)?;
    unify::check_the_state(s, st, Rule::Statement, at)
    unify::open(s, st, x, stays, true, by(Premise::Carrying), at)?;
    while k < st.label.columns.len() {
    x: Var<S>,
    Yes(Box<ClauseOver<T>>),
    }
    }
    }
    }
    }
    }
    }
    }
    }
    })))
    });
    })?;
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
    };
    };
    };
    };
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
) -> Made<S, ()> {
) -> Made<S, End<S::T>> {
) -> Made<S, Option<State<S::T>>> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! ([`Alive::met`]). Recursion nodes do not figure: the statement has no reach, no hypothesis and no `H`.
//! ([`State::initial_knowing`]), 4.7 on the one clause ([`tree::indirect`]), 4.6's sorting of a pattern's parts ([`tree::sort`]),
//! **It takes one thing from the tree:** the order in which the clause's constructor and tuple patterns were met
//! differs: which pattern is taken next, how a constructor pattern's case starts, and the pattern's own solution.
//! section 7's steps ([`unify::equations`]) and 8.1's change of state ([`unify::open`]). What is written here is what
//! the tree asks, by the tree's own functions for what the two share to the letter: 3.8's start
//! The walk (13.3): a clause's patterns read against the declared type, in the tree's order; its outcomes (13.5).
//! The walk has its own reading of the patterns and its own state, Λ ([`super::lambda`]). It asks the judgments that
/// 13.3, 3: a constructor pattern `c p̄'` at a place whose value is the live binder `b : A`. None: an equation was
/// 13.3, 4, and 4.7's row 6 in the walk: the live binder x is opened. Binders for the fields are appended, and the
/// 13.5's outcomes, but for *stuck* and *a limit*, which end the walk as they end a tree.
/// A clause over a state: what a statement is made of. Either what a walk that ends in *yes* leaves, Λ and σ (13.5); or
/// called.
/// cube that the declared type's own extension type gave, or a copy of it, stands in the state with its columns' places.
/// How the function is applied to its columns (14.1): what the left side of a statement goes by.
/// How the function is applied to the columns of a state's label, from the left. A dimension is never solved, so each
/// pattern is a solution in the same way (section 8; 13.4, 6). `at` is the pattern on whose account it is opened. The
/// premises are 8.1's, in its order.
/// refuted.
/// the clause's own leaf (20.7).
/// The most binders that a walk's Λ may have. (In a math library a clause's Λ has 7.2 on average; no maximum has been counted.)
/// The walk of a clause (13.3). `met` is the tree's order; `root`, what 3.8 asked at the tree's root, if it ran there. The binders of Λ are made in the scope in which this is
const LONGEST: usize = 1 << 10;
fn by(premise: Premise) -> Asked {
fn constructor_pattern<S: Sem>(
fn open<S: Sem>(
pub(super) enum Applied {
pub(super) enum End<T: Types> {
pub(super) fn how_applied<T: Types>(st: &State<T>) -> Vec<Applied> {
pub(super) fn walk<S: Sem>(
pub(super) struct ClauseOver<T: Types> {
use crate::deriv::{DataHead, Outcome};
use crate::judge::{self, Formed};
use crate::lower::carry;
use crate::sem::{
use crate::state::{
use crate::text::{ClauseId, Form, Function, Pat, PatPlace, PatStep};
use crate::tree::{self, Alive};
use crate::unify;
use crate::why::{HeadKind, Invariant, Made, Why};
use std::rc::Rc;
use std::slice;
use super::lambda::{begins_with, same_place};
}
}
}
}
}
}
}
}
};
};
