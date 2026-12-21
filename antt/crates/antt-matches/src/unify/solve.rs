// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Field (7.5) and Binder (7.6): the two steps that solve a variable, both by 7.9; and the opening
//! of a record's variable where a component of it is the one solved (8.2).
//!
//! Which side is solved is told by a declaration (a bare place, 3.6), by the sides' head forms
//! ("IS the live variable w of Δ", 2.3) and by positions (7.6). Once it is told, every premise's
//! "no" is stuck: no other direction is tried (7.6).
//!
//! **Both are asked at any type, a record type too** (7.0): a variable at a record type is solved whole, by one J. There a
//! premise's "no" that holds at every instance is not stuck, and passes on to Record: [`Said::Apart`].

use std::cmp::Ordering;

use super::{
    InHand, Sides, case_of, open_knowing, put_by_a_rec_node, put_the_witnesses,
    put_the_witnesses_of_what_stays, stuck, what_stays,
};
use crate::depend;
use crate::deriv::{Apart, Frame, Solution, SolvedBy, Step};
use crate::judge::{self, AllStay, Formed, Head, LivesBefore};
use crate::sem::{Asked, Client, Premise, Rule, Segment, Sem, Side, Subject, Typed, Types, V, Var};
use crate::state::{EquationAt, FieldNow, NodeId, Part, Role, State};
use crate::why::{EntryKind, Invariant, Made, Near, StuckAt, Why, WhyEntry};

/// A live variable of Δ, or a component of one: the variable, and a path of projections on it, which
/// is empty for the variable itself (2.3, 8.2).
struct Spot<T: Types> {
    of: T::Var,
    path: Vec<T::Field>,
}

impl<T: Types> Spot<T> {
    /// What a side IS, if its head form is `var` or `comp` (2.3).
    fn of_head(st: &State<T>, head: &Head<T>) -> Option<Spot<T>> {
        let spot = match head {
            Head::Variable(x) => Spot {
                of: *x,
                path: Vec::new(),
            },
            Head::Component { of, path } => Spot {
                of: *of,
                path: path.clone(),
            },
            _ => return None,
        };
        st.position(spot.of).map(|_| spot)
    }

    fn is(&self, other: &Spot<T>) -> bool {
        self.of == other.of && self.path == other.path
    }

    /// Whether its variable is an unsolved field of the case in hand, or a component of one (3.7).
    fn is_of_a_field(&self, st: &State<T>, q: &EquationAt<T>) -> bool {
        case_of(st, q).is_some_and(|case| case.fields.iter().any(|f| f.holds(self.of)))
    }
}

/// What Field or Binder says of the equation in hand.
pub(super) enum Said<T: Types> {
    /// The guard's no, or Field's case 1: the next step is asked.
    No,
    /// w is solved.
    Solved,
    /// At a record type, a premise has said a no that holds at every instance: Record takes the equation, as it then
    /// stands, and no step between is asked (7.5, 7.6).
    Apart(Apart<T>),
}

/// Whether a side with this head form IS an unsolved field of the case in hand, or a component of one (3.7).
pub(super) fn is_a_field_of_the_case<T: Types>(
    st: &State<T>,
    q: &EquationAt<T>,
    head: &Head<T>,
) -> bool {
    Spot::of_head(st, head).is_some_and(|spot| spot.is_of_a_field(st, q))
}

/// Where a stands to b: by "its variable's \[position\], then π in field order" (7.6). The order of a
/// record's fields is read from the head forms of the variable's type, down the path that the two
/// share.
fn order<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    hand: &InHand<S>,
    rule: Rule,
    a: &Spot<S::T>,
    b: &Spot<S::T>,
) -> Made<S, Ordering> {
    if a.of != b.of {
        return Ok(st.position(a.of).cmp(&st.position(b.of)));
    }
    let asked = Asked::new(rule, Premise::Guard);
    let bound = st.variable(a.of).expect("a side IS a live variable").bound;
    let (mut value, mut ty) = (bound.value, bound.ty);
    for (fa, fb) in a.path.iter().zip(&b.path) {
        // (A side IS a component of the variable, so down the path each type is a record type.)
        let no_record = |s: &mut S| st.broken(s, Invariant::Telescope, hand.at);
        let Formed::Record { fields, tele, .. } = st.formed(s, ty, asked, hand.at, no_record)?.0
        else {
            return Err(no_record(s).into());
        };
        let place = |f| fields.iter().position(|g| g == f);
        let (Some(at_a), Some(at_b)) = (place(fa), place(fb)) else {
            return Err(st.broken(s, Invariant::Telescope, hand.at).into());
        };
        if fa != fb {
            return Ok(at_a.cmp(&at_b));
        }
        let earlier = at_a;
        let next = (|| {
            let mut values = Vec::new();
            for g in &fields[..earlier] {
                values.push(s.project(value, *g)?);
            }
            Ok((s.project(value, *fa)?, s.tele_type(&tele, &values)?))
        })();
        (value, ty) = st.asked(next, s, asked, &[Typed::a_type(ty)], hand.at)?;
    }
    Ok(a.path.len().cmp(&b.path.len()))
}

// ---------------------------------------------------------------------------------------------
// 7.5
// ---------------------------------------------------------------------------------------------

/// Field's guard (7.5): v's place is bare (3.6), and the field, or the component of a field, that it
/// holds is unsolved or spared. Then v IS that field, or that component; v itself is not read.
fn the_bare_field<T: Types>(st: &State<T>, q: &EquationAt<T>) -> Option<Spot<T>> {
    let case = case_of(st, q)?;
    let held = case.declared.cons[case.con].at_place(q.equation.place.as_ref()?);
    let (position, path) = held.bare()?;
    match case.fields[position].reach(path) {
        (FieldNow::Unsolved(x) | FieldNow::Spared(x), rest) => Some(Spot {
            of: *x,
            path: rest.to_vec(),
        }),
        // Solved; or opened, and then T is a record type, and Record has taken the equation at once (7.2a).
        (FieldNow::Solved | FieldNow::Opened(_), _) => None,
    }
}

/// Field (7.5). A "no" is the guard's, or case 1, which passes to Binder.
pub(super) fn field<S: Sem>(
    s: &mut S,
    st: &mut State<S::T>,
    hand: &mut InHand<S>,
    sides: &mut Sides<S::T>,
    steps: &mut Vec<Step<S::T>>,
) -> Made<S, Said<S::T>> {
    const RULE: Rule = Rule::Field;
    let Some(f) = the_bare_field(st, &hand.q) else {
        return Ok(Said::No);
    };
    // Case 1: u IS a live variable of Δ, a field of this case or not, or a component of one, and it
    // stands after f.
    let u = sides.head(s, st, hand, Side::Scrutinee, RULE)?;
    let u = Spot::of_head(st, &u);
    if let Some(u) = &u
        && order(s, st, hand, RULE, u, &f)? == Ordering::Greater
    {
        return Ok(Said::No);
    }
    // For a refusal's words: u IS f itself, which is deletion (7.10); nothing is to be moved (18.3).
    let near = u.is_some_and(|u| u.is(&f)).then_some(Near::TheSidesAreOne);
    // Case 2: f ≔ u. In the own case of a node with a reach Σ° is left out, always (6.3 (a)).
    let solving = Solving {
        by: SolvedBy::Field,
        side: Side::Target,
        spot: f,
        copies_of: Some(hand.q.equation.put_by),
        near,
    };
    solve(s, st, hand, steps, solving)
}

// ---------------------------------------------------------------------------------------------
// 7.6
// ---------------------------------------------------------------------------------------------

/// Binder (7.6). A "no" is the guard's.
pub(super) fn binder<S: Sem>(
    s: &mut S,
    st: &mut State<S::T>,
    hand: &mut InHand<S>,
    sides: &mut Sides<S::T>,
    steps: &mut Vec<Step<S::T>>,
) -> Made<S, Said<S::T>> {
    const RULE: Rule = Rule::Binder;
    let v = sides.head(s, st, hand, Side::Target, RULE)?;
    let u = sides.head(s, st, hand, Side::Scrutinee, RULE)?;
    let (v, u) = (Spot::of_head(st, &v), Spot::of_head(st, &u));
    // For a refusal's words: the two sides are one variable, or one component of one (18.3).
    let near = match (&v, &u) {
        (Some(v), Some(u)) if v.is(u) => Some(Near::TheSidesAreOne),
        _ => None,
    };
    // A candidate is a side that IS a live variable that is no unsolved field of this case, or a
    // component of such a one; and the scrutinee's side, if it IS an unsolved field of this case, or
    // a component of one. A field on the target's side is never a candidate.
    let v = v.filter(|v| !v.is_of_a_field(st, &hand.q));
    let (side, spot) = match (v, u) {
        (None, None) => return Ok(Said::No),
        (Some(v), None) => (Side::Target, v),
        (None, Some(u)) => (Side::Scrutinee, u),
        // If both are, w is the later. Where the two are one, premise 4 says no whichever is taken; on
        // the target's side nothing is left out, so no premise on a block comes before it.
        (Some(v), Some(u)) => match order(s, st, hand, RULE, &v, &u)? {
            Ordering::Less => (Side::Scrutinee, u),
            _ => (Side::Target, v),
        },
    };
    // 6.3 (b): at an equation that a `rec` node has put, or a part of one, where w is that node's
    // index variable ȳₖ, or a component of it, the node's own Σ° is left out as well.
    let node = hand.q.equation.put_by;
    let is_its_index = matches!(
        st.variable(spot.of).map(|w| &w.role),
        Some(Role::Index { node: of, .. }) if *of == node
    );
    let solving = Solving {
        by: SolvedBy::Binder,
        side,
        spot,
        copies_of: (is_its_index && put_by_a_rec_node(st, &hand.q)).then_some(node),
        near,
    };
    solve(s, st, hand, steps, solving)
}

// ---------------------------------------------------------------------------------------------
// The premises of both, in 7.5's and 7.6's order; 8.2; 7.9
// ---------------------------------------------------------------------------------------------

/// What Field or Binder has said of who is solved.
struct Solving<T: Types> {
    by: SolvedBy,
    /// The side on which w stands.
    side: Side,
    /// w, or the component that will be w once its variable is opened.
    spot: Spot<T>,
    /// The node whose own copies Σ° this step leaves out (6.3), if it leaves any.
    copies_of: Option<NodeId>,
    /// For the refusal at the premise on the other side.
    near: Option<Near>,
}

/// Solves w for Field or Binder: the wall (14.4 (b)); where w is a component, the opening of its
/// variable p along π (8.2); the premises of 7.5 and 7.6, in their order; and the solution (7.9). A
/// premise's "no" is stuck, but for one that passes on to Record ([`at_a_no`]). It never says [`Said::No`].
fn solve<S: Sem>(
    s: &mut S,
    st: &mut State<S::T>,
    hand: &mut InHand<S>,
    steps: &mut Vec<Step<S::T>>,
    solving: Solving<S::T>,
) -> Made<S, Said<S::T>> {
    let Solving {
        by,
        side,
        spot,
        copies_of,
        near,
    } = solving;
    let rule = match by {
        SolvedBy::Field => Rule::Field,
        SolvedBy::Binder => Rule::Binder,
    };
    let carrying = Asked::new(rule, Premise::Carrying);
    let mut w = spot.of;
    if !spot.path.is_empty() {
        hand.opening = Some(spot.path.clone());
    }
    let asks = Asks { rule, side };
    // The wall (14.4 (b)); for a component it is asked of its variable p (8.2, 1).
    the_wall(s, st, hand, w)?;
    if !spot.path.is_empty() {
        // 8.2, 1: for Binder alone, premises 1 and 2 of 7.6, with ρ from p on.
        if by == SolvedBy::Binder {
            let left = depend::left_out(st, &hand.q.equation, side, w, None);
            let from = st.copy_from(w, Some(hand.var()), &left);
            what_stays(s, st, hand, w, rule, &from, Some(w))?;
            if let Err(no) = what_is_left_out(s, st, hand, rule, w, &left)? {
                return at_a_no(s, st, hand, &asks, w, no);
            }
        }
        // 8.2, 2: p is opened where it stands; if π is longer, the component just born is opened in
        // turn; nothing off the path is opened. The opening's own Ξ is all that stands after p, so
        // its own premise on what stays (8.1; 15.2's table) is asked under the copy of all of that.
        for f in &spot.path {
            let from = st.copy_from(w, None, &[]);
            let stays = what_stays(s, st, hand, w, rule, &from, Some(w))?;
            let level = hand.goal_level(s, st, rule)?;
            let slots = false;
            let opening = open_knowing(s, st, w, stays, slots, carrying, hand.at, level)?;
            let parts = opening.parts();
            let Some(k) = parts.fields.iter().position(|g| g == f) else {
                return Err(st.broken(s, Invariant::Telescope, hand.at).into());
            };
            w = parts.components[k].var;
            steps.push(Step::Opening(opening));
        }
        // The opening has bound q again, and has put ⟨c̄⟩ for p in its sides.
        hand.q = st
            .equation_in_hand()
            .expect("the opening takes no equation out");
    }

    // 8.2, 3: what follows is asked at the new telescope, of the variable c_π.
    let q = hand.var();
    let a = hand.side(side.other());
    let copies = copies_of.map_or_else(Vec::new, |node| st.copies_of(node));
    let mut left = depend::left_out(st, &hand.q.equation, side, w, copies_of);
    let mut before = match before_the_other_side(s, st, hand, by, w, &left)? {
        Ok(before) => before,
        Err(no) => return at_a_no(s, st, hand, &asks, w, no),
    };
    let asked = Asked::new(rule, Premise::OtherSide);
    let answer = if !copies.is_empty() {
        let from = before.stays.from();
        depend::lives_before_but_for(s, st, a, w, asked, from, &copies, hand.at)
    } else {
        // The premise on the other side, asked first as a guard asks: where no Σ° is left out its "no" is not yet the step's.
        let holds = judge::holds_before(s, a, w, &before.stays);
        match st.asked(holds, s, asked, &[a], hand.at)? {
            Some(yes) => Ok(Ok(yes)),
            None => {
                // At a record type: **a "no" that passes on,** to Record.
                let not_before = (Subject::Value(a), before.stays.from());
