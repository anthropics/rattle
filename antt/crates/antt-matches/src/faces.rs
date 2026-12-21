// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Path constructors and faces (section 14).
//!
//! Section 14 adds to sections 3, 5, 7 and 11 one kind of entry, the cube ([`Cube`]), two premises,
//! one check, and one way of eliminating where every clause is absurd. This module has the code that
//! DECIDES and the check; the terms are [`crate::lower`]'s, whose `Π Ξ` binds a cube by its extension
//! type (14.3, section 14's `B`).
//!
//! | rule | here | called by |
//! |---|---|---|
//! | 14.2, the cube of a path constructor's case | [`case_cube`], [`apply_the_case_cube`] | `split::case` |
//! | 14.4 (a), a split inside a cube | [`out_of_the_cube`]; [`inside_a_cube`] | `tree::make` and `tree::with_its_recursion_node`; the latter and `split::premises` |
//! | 14.5, the face check | [`check`], and [`steps`] for the copies that a step's Ξ makes | whoever has bound a cube, or bound one again |
//! | 16.6 (b), what rests on an owed face check | [`stood_for`] | [`check`], [`check_each`], [`steps`] |
//! | 14.6, an absurd subtree | [`absurd_subtree`], [`applied`] | `tree::make` |
//!
//! Elsewhere: a cube's standing and the wall are positions ([`State::standing`],
//! [`State::wall_between`]; 14.4 (b) is asked in [`crate::unify`]); 14.7's "no path constructor" stands
//! in the guards of Refute and Heads; 14.8 and 11.3's pool are [`crate::rec`]'s; 15.2's premise is
//! [`judge::what_stays`]; 15.3's rider is `standing`'s second clause; 15.4's rider is
//! [`State::initial`]'s; 15.5 (a) is the tree's. 14.9's visits are the elaborator's: it joins them, and compares them
//! where two faces overlap, by its own rule for a system.

use crate::depend;
use crate::deriv::Step;
use crate::judge::{self, Formed};
use crate::lower;
use crate::sem::{
    Ask, Asked, At, Client, ConDecl, ExtAt, FaceKind, Hint, Premise, Rule, Sem, SortOf, Subject,
    Tm, Typed, Types, V, Var,
};
use crate::state::{
    Cube, CubeOrigin, Entry, EquationAt, Face, Label, Role, State, Trail, Variable,
};
use crate::stop::{Asking, settle};
use crate::unify;

use crate::text::{Body, ClauseId, Function};
use crate::why::{Ended, EntryKind, FaceAt, Fault, Invariant, Made, Why, WhyEntry};

/// A value of type `B(entries ; …)`, applied to the entries (section 14's Notation): to a variable for a
/// variable; at ī, all together, for a cube, which B binds by its extension type.
fn apply_value_over<S: Sem>(s: &mut S, f: V<S>, entries: &[Entry<S::T>]) -> Ask<V<S>> {
    let mut value = f;
    for entry in entries {
        value = match entry {
            Entry::Variable(v) => s.apply(value, v.bound.value)?,
            Entry::Cube(c) => {
                let dims: Vec<V<S>> = c.dims.iter().map(|dim| dim.1).collect();
                s.ext_apply(value, &dims)?
            }
        };
    }
    Ok(value)
}

fn has_a_face<T: Types>(entry: &Entry<T>) -> bool {
    entry.as_cube().is_some_and(|cube| !cube.faces.is_empty())
}

/// Whether a cube with a face is among these entries: whether [`check_each`], or [`steps`] of a copy, may have something to ask,
/// and so will want the state at which the subtree beneath them begins.
pub fn any_has_a_face<T: Types>(entries: &[Entry<T>]) -> bool {
    entries.iter().any(has_a_face)
}

// ---------------------------------------------------------------------------------------------
// 14.2: a path constructor's case
// ---------------------------------------------------------------------------------------------

/// What [`case_cube`] reads off a path constructor's method type.
pub struct CaseCube<T: Types> {
    /// `(ī ; φₖ ↦ mₖᴰ)`. **The values are not yet applied:** each is mₖᴰ, at the type `family`.
    /// [`apply_the_case_cube`] makes them what the state holds.
    pub cube: Cube<T>,
    /// `P ū (c Δc ī)`: what the method's type is at ī, which is `B(Σ° q̄ Δ₂[x̂] ; G[x̂])`.
    pub family: T::V,
}

/// The cube of a path constructor's case (14.2). **The method's type is read, not built:** `rest` is
/// the eliminator's own type for c's method, at ps, the motive and the methods already emitted, after
/// c's fields and hypotheses. Its head form is `(ī : 𝕀) → P ū (c Δc ī) [ φₖ ↦ mₖᴰ ]`. The compiler never
/// makes an mₖᴰ.
///
/// The dimensions are made in the scope in which this is called, one for each of `hints`. The kind of
/// each face is the declaration's, fixed here, and a copy keeps it (14.1). They stand at no place yet.
pub fn case_cube<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    decl: &ConDecl<S::T>,
    rest: V<S>,
    hints: &[Hint<S::T>],
    rule: Rule,
    at: At<S>,
) -> Made<S, CaseCube<S::T>> {
    let about = [Typed::a_type(rest)];
    let broken = |s: &mut S| {
        let fault = Fault::StateBroken {
            invariant: Invariant::Telescope,
            state: st.told(),
        };
        st.refused(s, Why::Internal(fault), at)
    };
    let by = Asked::new(rule, Premise::TypeHead);
    match st.formed(s, rest, by, at, broken)?.0 {
        Formed::Ext { dims } if dims == decl.dims && dims == hints.len() => {}
        _ => return Err(broken(s).into()),
    }
    let opened = judge::opened(s, rest, hints);
    let (dims, ExtAt { family, faces }) = st.asked(opened, s, by, &about, at)?;
    if faces.len() != decl.faces.len() {
        return Err(broken(s).into());
    }
    let faces = faces
        .into_iter()
        .zip(&decl.faces)
        .map(|((face, value), kind)| Face {
            face,
            value,
            kind: *kind,
        })
        .collect();
    let places = vec![None; dims.len()];
    let cube = Cube {
        dims,
        faces,
        origin: CubeOrigin::Constructor(decl.con),
        copied_by: None,
        places,
        brought_in: None,
    };
    Ok(CaseCube { cube, family })
}

/// The state of a path constructor's case has `(ī ; φₖ ↦ mₖᴰ Σ° q̄ Δ₂)` (14.2): **the value at a face is
/// held applied** (3.3), to what the method binds after the cube, in the order in which it binds it.
/// `key` names the cube, which stands in Δ with its values as [`case_cube`] read them; the three lists
/// are what 5.2's change of state has made: Σ°, q̄, and Δ₂'s movable entries under their new binders.
pub fn apply_the_case_cube<S: Sem>(
    s: &mut S,
    st: &mut State<S::T>,
    key: Var<S>,
    copies: &[Entry<S::T>],
    equations: &[EquationAt<S::T>],
    after: &[Entry<S::T>],
) -> Ask<()> {
    let Some(Entry::Cube(cube)) = st.position(key).map(|p| &mut st.delta[p]) else {
        unreachable!("5.2's change of state has put the case's cube in Δ under `key`")
    };
    for face in &mut cube.faces {
        face.change(s, |s, value| {
            let mut value = apply_value_over(s, value, copies)?;
            for q in equations {
                value = s.apply(value, q.q.value)?;
            }
            apply_value_over(s, value, after)
        })?;
    }
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// 14.4 (a)
// ---------------------------------------------------------------------------------------------

/// The position of the first cube with a face that is no neighbor's.
pub fn first_that_bars<T: Types>(entries: &[Entry<T>]) -> Option<usize> {
    let of_another_kind = |face: &Face<T>| !matches!(face.kind, FaceKind::Neighbor(_));
    let bars = |cube: &Cube<T>| cube.faces.iter().any(of_another_kind);
    entries.iter().position(|e| e.as_cube().is_some_and(bars))
}

/// Where a cube of Δ₁ has a face that is no neighbor's, x is moved in front of the first such cube, and with it the variables between the two on which
/// its type hangs, if their types live before the cube. A node on x then binds the cube again (14.3). If not, x stays behind the cube, and [`inside_a_cube`] refuses.
pub fn out_of_the_cube<S: Sem>(
    s: &mut S,
    st: &mut State<S::T>,
    x: Var<S>,
    at: At<S>,
) -> Made<S, ()> {
    let position = st.position(x).expect("x is live (3.4)");
    let Some(first) = first_that_bars(&st.delta[..position]) else {
        return Ok(());
    };
    let (kappa, by) = (
        st.delta[first].key(),
        Asked::new(Rule::InsideACube, Premise::Stays),
    );
    let between: Vec<Var<S>> = (st.delta[first..position].iter())
        .filter_map(|entry| Some(entry.as_variable()?.bound.var))
        .collect();
    let type_of = |st: &State<S::T>, y| st.variable(y).expect("a live variable").bound.ty;
    let ty = type_of(st, x);
    let hung_on = depend::those_it_hangs_on(s, st, Subject::Type(ty), between.clone(), &[]);
    let hung_on = st.asked(hung_on, s, by, &[Typed::a_type(ty)], at)?;
    let to_move = between.into_iter().filter(|y| hung_on.contains(y));
    for (moved, y) in to_move.chain([x]).enumerate() {
        let ty = type_of(st, y);
        let lives = judge::type_lives_before(s, ty, kappa, by, &judge::whole_from(st, kappa));
        let Ok(yes) = st.asked(lives, s, by, &[Typed::a_type(ty)], at)? else {
            break;
        };
        unify::put_the_witnesses(s, st, at, &[y], &[yes], Client::LeftOut, by.rule)?;
        st.leaves_before(kappa, &[y]);
        let entry = st.delta.remove(st.position(y).expect("it is live"));
        st.delta.insert(first + moved, entry);
    }
    Ok(())
}

/// The premise that section 14 adds to 5.1's split of x.
///
/// **14.4 (a):** every face of every cube of Δ₁ is a neighbor's. At a face of another kind the value is
/// a variable applied, a composition or the goal's own boundary, and the emitted term there is an
/// eliminator stuck on x: 14.5 would refuse that term. It is asked once [`out_of_the_cube`] has done what it can. It reads declarations and the origin of a cube, and its "no" only refuses. It is
/// not asked in an absurd subtree (14.6), and need not be told one: [`absurd_subtree`] has acted first,
/// and has left no face before x.
pub fn inside_a_cube<S: Sem>(s: &mut S, st: &State<S::T>, x: Var<S>, at: At<S>) -> Made<S, ()> {
    let position = st.position(x).expect("x is live (3.4)");
    let of_another_kind = st.delta[..position]
        .iter()
        .filter_map(Entry::as_cube)
        .flat_map(|cube| cube.faces.iter().map(move |face| (cube, face)))
        .find(|(_, face)| !matches!(face.kind, FaceKind::Neighbor(_)));
    if let Some((cube, face)) = of_another_kind {
        let why = Why::SplitInsideACube {
            x: st.told_of(x),
            cube: cube.origin,
            face: face.face,
            kind: face.kind,
        };
        return Err(st.refused(s, why, at).into());
    }
    Ok(())
}

// ---------------------------------------------------------------------------------------------
// 14.5: the face check
// ---------------------------------------------------------------------------------------------

/// The face check (14.5). When the subtree beneath a cube, or beneath a copy of one, has been compiled
/// to `body`, then for each face `λ Δ'. body ≡ λ Δ'. nₖ` is asked, by conversion under φₖ.
///
/// `st` is the state at which that subtree BEGAN, and `cube` the cube as it stands there; `body` is
/// the subtree's term, at that state's G. The state holds nₖ applied, over the very binders of Δ' that
/// `body` is stated over, and those are alive here: so the question is asked applied, `body ≡ nₖ : G`,
/// which is what a type-directed conversion makes of the two λs. `at` is the span of the case's first
/// clause.
///
/// **It is owed at every cube and at every copy:** a path constructor's own cube (14.2); a goal's
/// boundary; a cube bound again by a split (14.3), by a recursion node, by an opening or by a step's Ξ
/// ([`steps`]). It leaves the state as it is. A "waits" makes the whole match wait (16.3). The kernel asks the same
/// again when it types the abstraction.
///
/// **What comes back is the term with which the tree goes on:** `body`, but in a sketch in which a face is owed
/// ([`stood_for`]).
pub fn check<S: Sem>(
    s: &mut S,
    st: &State<S::T>,
    cube: &Cube<S::T>,
    body: Tm<S>,
    at: At<S>,
) -> Made<S, Tm<S>> {
    let (met, owed) = s.the_faces_of_a_node(|s| check_one(s, st, cube, &body, at));
    met?;
    match owed {
        true => {
            let xi = from_the_cube_on(st, cube);
            stood_for(s, &st.label, &st.live(), &xi, st.goal, body, at)
        }
        false => Ok(body),
    }
}

/// Ξ for [`stood_for`]: `cube`, and every movable entry of the state after it.
fn from_the_cube_on<T: Types>(st: &State<T>, cube: &Cube<T>) -> Vec<Entry<T>> {
    let position = (st.position(cube.dims[0].0))
        .expect("the cube stands in the state at which the subtree beneath it began");
    let after = st.movable_after(position, &[]);
    (st.delta[position..].iter().enumerate())
        .filter(|(i, entry)| *i == 0 || after.contains(&entry.key()))
        .map(|(_, entry)| entry.clone())
        .collect()
}

/// 16.6 (b): "What rests on an owed face check is stood for. Where a face of a cube is owed, the tree goes on beneath that
/// cube not with the subtree's term M but with `c @ ī`, c a stand-in at the cube's extension type, which `⟨ī⟩ M` solves
/// once every comparison that is owed for that cube has held."
///
/// `xi` is Ξ: the first cube of which a face is owed, and what the node binds after it; `goal` is G, and `body` M. Whoever
/// called will abstract what comes back over Ξ, at `B(Ξ ; G)`. M has the type G whatever its faces are; `λ Ξ. M` has `B(Ξ ; G)`
/// only if they are met, and it is a side of the face checks of every cube further out. `c Ξ` IS nₖ on φₖ, by the
/// boundary of c's type: so those sides are well typed. `above`: [`Sem::stands_for_what_is_owed`]'s.
fn stood_for<S: Sem>(
    s: &mut S,
    label: &Label<S::T>,
    above: &[Var<S>],
    xi: &[Entry<S::T>],
    goal: V<S>,
    body: Tm<S>,
    at: At<S>,
) -> Made<S, Tm<S>> {
    let emission = Asked::new(Rule::Face, Premise::Emission);
    let ty = lower::pi_over(s, Vec::new(), xi, goal);
    let ty = label.asked(ty, s, emission, &[], at)?;
    let whole = lower::lam_over(s, xi, body);
    let stand_in = s.stands_for_what_is_owed(whole, ty, (above, &label.trail), at);
