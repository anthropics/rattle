





























                            kind: EntryKind::Cube,
                            slot: label.slot_of(copy.dims[0].0),
                            ty: None,
                            var: copy.dims[0].0,
                        .chain(again.flat_map(|entry| entry.binders()))
                        .collect();
                        now.label.trail.clone_from(trail);
                        vec![WhyEntry {
                        }]
                    // (above the subtree of step k: what stood above the steps, and what the steps up to k have bound again)
                    copy_of: cube.copied_by,
                    cube: cube.origin,
                    Ended::Refused(now.told_here(failed))
                    face: face.face,
                    if k + 1 == steps.len() {
                    judge::a_face_check_stopped(s, stop, face.face, value, face.value, goal, at)
                    kind: face.kind,
                    let above: Vec<Var<S>> = (before.iter().flat_map(|before| before.0.live()))
                    let again = steps[..=k].iter().flat_map(|step| step.rebound());
                    let entries = || {
                    let mut now = bound_again_by(before, &steps[..=k]);
                    met(s, label, goal, copy, &body, entries, at)
                    stood_for(s, label, &above, &rebound[first..], goal, body, at)?
                    }
                    };
                && !entry.as_variable().is_some_and(used)
                (ended, _) => ended,
                (Ended::Refused(failed), Some((before, trail))) => {
                (rebound.iter().filter_map(Entry::as_cube)).try_for_each(|copy| {
                (true, Some(first)) => {
                .and_then(|position| start.delta[position].as_cube())
                .expect("the cube stands in the state at which the subtree beneath it began")
                // 16.6 (b): in a declaration in whose text a hole is written, a face check that waits is noted as owed,
                // and the tree goes on; but where the two differ whatever fills the hole, the face is not met. Which
                // it is, is the implementation's to say.
                _ => body,
                at: FaceAt {
                differs,
                entries: entries(),
                Err(stop) => {
                let dims: Vec<V<S>> = c.dims.iter().map(|dim| dim.1).collect();
                Ok(answer) => Ok(answer.err()),
                return Ok(None);
                s.ext_apply(value, &dims)?
                value = s.apply(value, q.q.value)?;
                }
                }
                }
                })
                },
            !again.iter().any(|old| old.key() == entry.key())
            (now.delta).retain(|entry| !entry.as_variable().is_some_and(gone));
            (start.position(entry.key()))
            ..Asking::of(by, vec![demanded])
            .any(|c| c.id == *id && matches!(c.body, Body::ElimOfNoCase(_)))
            .collect()
            .filter(of_the_case)
            .iter()
            .iter()
            .map(|e| st.tell(e))
            // (16.6 (b): from the first copy with a face on)
            // A face that cannot hold here owes nothing: nothing is asked under it.
            // The body's value first, being the text's (19.3).
            all_met.map_err(|ended| match (ended, before) {
            apply_value_over(s, value, after)
            break;
            cube.faces.clear();
            cube: cube.origin,
            entry: st.told_of(entry.var),
            Entry::Cube(c) => {
            Entry::Variable(v) => s.apply(value, v.bound.value)?,
            face,
            face: face.face,
            for q in equations {
            goal: st.goal,
            if !s.assume(face.face)? {
            invariant: Invariant::Telescope,
            kind: *kind,
            kind: face.kind,
            let (all_met, owed) = s.the_faces_of_a_node(|s| {
            let gone = |v: &Variable<T>| v.bound.var == solution.parts().w && v.place.is_none();
            let mut value = apply_value_over(s, value, copies)?;
            let rebound = step.rebound();
            let value = s.eval(body)?;
            let why = Why::FaceNotMet {
            let xi = from_the_cube_on(st, cube);
            let xi = from_the_cube_on(start, first);
            match judge::converts(s, value, face.value, goal) {
            node: by,
            not_before: Box::new(no.told(st)),
            return Err(label.refused(s, why, at).into());
            state: st.told(),
            stood_for(s, &st.label, &st.live(), &xi, st.goal, body, at)
            stood_for(s, &start.label, &start.live(), &xi, start.goal, body, at)
            term = Some(match (owed, rebound.iter().position(has_a_face)) {
            ty: goal,
            under: Some(face.face),
            value,
            value: face.value,
            x: st.told_of(x),
            }
            }
            }
            }
            });
            });
            })?;
            };
        (cubes.iter()).try_for_each(|cube| check_one(s, start, cube, &body, at))
        (now.delta).retain(|entry| {
        (Some(Role::Field { .. }), Some(_)) => true,
        (Some(Role::Hypothesis { node, .. }), Some(case)) => *node == case.node,
        (true, Some(first)) => {
        .collect()
        .collect();
        .collect();
        .collect();
        .expect("the cube stands in the state at which the subtree beneath it began");
        .filter(|(i, entry)| *i == 0 || after.contains(&entry.key()))
        .filter_map(Entry::as_cube)
        .filter_map(|entry| Some(entry.as_variable()?.bound.var))
        .find(|(_, face)| !matches!(face.kind, FaceKind::Neighbor(_)));
        .flat_map(|cube| cube.faces.iter().map(move |face| (cube, face)))
        .into_iter()
        .iter()
        .map(|((face, value), kind)| Face {
        .map(|(_, entry)| entry.clone())
        .map(|entry| {
        .zip(&decl.faces)
        _ => entry.binds(cube.dims[0].0),
        _ => Ok(body),
        _ => return Err(broken(s).into()),
        Asked::new(Rule::InsideACube, Premise::Stays),
        brought_in: None,
        copied_by: None,
        dims,
        Ended::Refused(failed) => Ended::Refused(st.told_here(failed)),
        f.clauses
        face.change(s, |s, value| {
        faces,
        false => Ok(body),
        Formed::Ext { dims } if dims == decl.dims && dims == hints.len() => {}
        goal = Some(step.frame().goal);
        if let (Some(body), Some(goal)) = (term.take(), goal) {
        if let Entry::Cube(cube) = entry {
        if let Some(differs) = settle(answer, s, asking, label, at)? {
        if let Step::Solution(solution) = step {
        let again = &step.frame().xi;
        let answer = s.scope(|s| {
        let asking = || Asking {
        let demanded = Typed {
        let entry = st.delta.remove(st.position(y).expect("it is live"));
        let fault = Fault::StateBroken {
        let lives = judge::type_lives_before(s, ty, kappa, by, &judge::whole_from(st, kappa));
        let Ok(yes) = st.asked(lives, s, by, &[Typed::a_type(ty)], at)? else {
        let ty = type_of(st, y);
        let used = |v: &Variable<T>| matches!(v.role, Role::Equation(_));
        let why = Why::GoalIsAPretype {
        let why = Why::SplitInsideACube {
        let why = Why::StaysOver {
        let wrapped = lower::step(s, step, term, at);
        None => (None, None),
        now.delta.extend(step.rebound().iter().cloned());
        origin: CubeOrigin::Constructor(decl.con),
        places,
        return Err(broken(s).into());
        return Err(st.refused(s, why, at).into());
        return Err(st.refused(s, why, at).into());
        return Err(st.refused(s, why, at).into());
        return Ok(());
        return Ok(None);
        return Ok(None);
        Some((term, goal)) => (Some(term), Some(goal)),
        st.delta
        st.delta.insert(first + moved, entry);
        st.delta[first].key(),
        st.leaves_before(kappa, &[y]);
        st.refused(s, Why::Internal(fault), at)
        stopped @ Ended::Stopped(_) => stopped,
        term = Some(label.asked(wrapped, s, emission, &[], at)?);
        true => {
        unify::put_the_witnesses(s, st, at, &[y], &[yes], Client::LeftOut, by.rule)?;
        unreachable!("5.2's change of state has put the case's cube in Δ under `key`")
        value = match entry {
        }
        }
        }
        }
        }
        }
        })
        })
        });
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
    (st.delta[position..].iter().enumerate())
    );
    // (With the state in hand a refusal is told among Δ's own binders.)
    // `Δc⁺ , ī`, for a refusal: the fields and hypotheses of the case in hand, and the cube.
    /// [`apply_the_case_cube`] makes them what the state holds.
    /// `(ī ; φₖ ↦ mₖᴰ)`. **The values are not yet applied:** each is mₖᴰ, at the type `family`.
    /// `P ū (c Δc ī)`: what the method's type is at ī, which is `B(Σ° q̄ Δ₂[x̂] ; G[x̂])`.
    /// κ and the movable entries of Δ', as they stood where the subtree began.
    above: &[Var<S>],
    after: &[Entry<S::T>],
    alive: &[ClauseId],
    applied_to: Vec<Entry<T>>,
    Ask, Asked, At, Client, ConDecl, ExtAt, FaceKind, Hint, Premise, Rule, Sem, SortOf, Subject,
    at: At<S>,
    at: At<S>,
    at: At<S>,
    at: At<S>,
    at: At<S>,
    at: At<S>,
    at: At<S>,
    at: At<S>,
    at: At<S>,
    before: Option<(&State<S::T>, &Trail<S::T>)>,
    body: &Tm<S>,
    body: &Tm<S>,
    body: Tm<S>,
    body: Tm<S>,
    body: Tm<S>,
    bound: &[Entry<S::T>],
    const RULE: Rule = Rule::AbsurdSubtree;
    copies: &[Entry<S::T>],
    Cube, CubeOrigin, Entry, EquationAt, Face, Label, Role, State, Trail, Variable,
    cube: &Cube<S::T>,
    cube: &Cube<S::T>,
    cube: &Cube<S::T>,
    decl: &ConDecl<S::T>,
    entries.iter().any(has_a_face)
    entries.iter().position(|e| e.as_cube().is_some_and(bars))
    entries: impl Fn() -> Vec<WhyEntry<S::T>>,
    entry.as_cube().is_some_and(|cube| !cube.faces.is_empty())
    equations: &[EquationAt<S::T>],
    f: &Function<S::T>,
    for (k, step) in steps.iter().enumerate().rev() {
    for (moved, y) in to_move.chain([x]).enumerate() {
    for entry in &mut st.delta[first..] {
    for entry in entries {
    for face in &cube.faces {
    for face in &mut cube.faces {
    for step in steps {
    goal: V<S>,
    goal: V<S>,
    hints: &[Hint<S::T>],
    if !alive.iter().all(is_absurd) {
    if faces.len() != decl.faces.len() {
    if let Err((entry, no)) = st.asked(stays, s, by, &[], at)? {
    if let Some((cube, face)) = of_another_kind {
    if let SortOf::Pretype = st.asked(sort, s, by, &[Typed::a_type(st.goal)], at)? {
    key: Var<S>,
    keys.extend(st.movable_after(first, &[]));
    label: &Label<S::T>,
    label: &Label<S::T>,
    label: &Label<S::T>,
    let (dims, ExtAt { family, faces }) = st.asked(opened, s, by, &about, at)?;
    let (kappa, by) = (
    let (met, owed) = s.the_faces_of_a_node(|s| check_one(s, st, cube, &body, at));
    let (met, owed) = s.the_faces_of_a_node(|s| {
    let (mut term, mut goal) = match rest {
    let about = [Typed::a_type(rest)];
    let after = st.movable_after(position, &[]);
    let applied_to = st.entries(&keys);
    let bars = |cube: &Cube<T>| cube.faces.iter().any(of_another_kind);
    let between: Vec<Var<S>> = (st.delta[first..position].iter())
    let broken = |s: &mut S| {
    let by = Asked::new(RULE, Premise::Emission);
    let by = Asked::new(RULE, Premise::GoalSort);
    let by = Asked::new(RULE, Premise::Stays);
    let by = Asked::new(rule, Premise::TypeHead);
    let by = Asked::new(Rule::Face, Premise::Conversion);
    let cube = Cube {
    let cubes: Vec<&Cube<S::T>> = (bound.iter().filter(|entry| has_a_face(entry)))
    let emission = Asked::new(Rule::Face, Premise::Emission);
    let emission = Asked::new(Rule::Lowering, Premise::Emission);
    let entries = || {
    let faces = faces
    let from = st.copy_from(kappa, None, &[]);
    let goal = st.goal;
    let hung_on = depend::those_it_hangs_on(s, st, Subject::Type(ty), between.clone(), &[]);
    let hung_on = st.asked(hung_on, s, by, &[Typed::a_type(ty)], at)?;
    let is_absurd = |id: &ClauseId| {
    let kappa = st.delta[first].key();
    let mut keys = vec![kappa];
    let mut now = before.clone();
    let mut value = f;
    let of_another_kind = st.delta[..position]
    let of_another_kind = |face: &Face<T>| !matches!(face.kind, FaceKind::Neighbor(_));
    let of_the_case = |entry: &&Entry<S::T>| match (entry.as_variable().map(|v| &v.role), &st.case)
    let opened = judge::opened(s, rest, hints);
    let places = vec![None; dims.len()];
    let position = (st.position(cube.dims[0].0))
    let position = st.position(x).expect("x is live (3.4)");
    let position = st.position(x).expect("x is live (3.4)");
    let position = st.position(x).expect("x is live (3.4)");
    let Some(Entry::Cube(cube)) = st.position(key).map(|p| &mut st.delta[p]) else {
    let Some(first) = first_that_bars(&st.delta[..position]) else {
    let Some(first) = st.delta[..position].iter().position(has_a_face) else {
    let sort = s.sort(st.goal);
    let stand_in = label.asked(stand_in, s, emission, &[], at)?;
    let stand_in = s.stands_for_what_is_owed(whole, ty, (above, &label.trail), at);
    let stays = judge::what_stays(s, st, kappa, by, &from);
    let to_move = between.into_iter().filter(|y| hung_on.contains(y));
    let ty = label.asked(ty, s, emission, &[], at)?;
    let ty = lower::pi_over(s, Vec::new(), &applied_to, goal).and_then(|ty| s.eval(&ty));
    let ty = lower::pi_over(s, Vec::new(), xi, goal);
    let ty = type_of(st, x);
    let type_of = |st: &State<S::T>, y| st.variable(y).expect("a live variable").bound.ty;
    let whole = lower::lam_over(s, xi, body);
    lower::apply_over(s, m, Vec::new(), &into.applied_to)
    match (owed, cubes.first()) {
    match owed {
    match st.formed(s, rest, by, at, broken)?.0 {
    met(s, &st.label, st.goal, cube, body, entries, at).map_err(|ended| match ended {
    met?;
    met?;
    now
    Ok(())
    Ok(())
    Ok(())
    Ok(())
    Ok(CaseCube { cube, family })
    Ok(lower::apply_over(s, stand_in, Vec::new(), xi))
    Ok(Some(IntoTheCubes { applied_to }))
    Ok(term.expect("no step and no rest: a case that is neither refuted nor has a subtree (5.3)"))
    Ok(value)
    pub cube: Cube<T>,
    pub family: T::V,
    rest: Option<(Tm<S>, V<S>)>,
    rest: V<S>,
    rule: Rule,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    st.goal = st.asked(ty, s, by, &[Typed::a_type(goal)], at)?;
    st: &mut State<S::T>,
    st: &mut State<S::T>,
    st: &mut State<S::T>,
    st: &State<S::T>,
    st: &State<S::T>,
    st: &State<S::T>,
    start: &State<S::T>,
    steps: &[Step<S::T>],
    Tm, Typed, Types, V, Var,
    x: Var<S>,
    x: Var<S>,
    xi: &[Entry<S::T>],
    {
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
    }
    }
    }
    }
    })
    });
    };
    };
    };
    };
    };
    };
    };
    };
    };
#[cfg(test)]
#[cfg(test)]
) -> Ask<()> {
) -> Made<S, ()> {
) -> Made<S, ()> {
) -> Made<S, ()> {
) -> Made<S, CaseCube<S::T>> {
) -> Made<S, Option<IntoTheCubes<S::T>>> {
) -> Made<S, Tm<S>> {
) -> Made<S, Tm<S>> {
) -> Made<S, Tm<S>> {
) -> Made<S, Tm<S>> {
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// 14.2: a path constructor's case
// 14.4 (a)
// 14.5: the face check
// 14.6: an absurd subtree eliminates into the cubes' type
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//! [`judge::what_stays`]; 15.3's rider is `standing`'s second clause; 15.4's rider is
//! [`State::initial`]'s; 15.5 (a) is the tree's. 14.9's visits are the elaborator's: it joins them, and compares them
//! [`State::wall_between`]; 14.4 (b) is asked in [`crate::unify`]); 14.7's "no path constructor" stands
//! DECIDES and the check; the terms are [`crate::lower`]'s, whose `Π Ξ` binds a cube by its extension
//! Elsewhere: a cube's standing and the wall are positions ([`State::standing`],
//! in the guards of Refute and Heads; 14.8 and 11.3's pool are [`crate::rec`]'s; 15.2's premise is
//! one check, and one way of eliminating where every clause is absurd. This module has the code that
//! Path constructors and faces (section 14).
//! Section 14 adds to sections 3, 5, 7 and 11 one kind of entry, the cube ([`Cube`]), two premises,
//! type (14.3, section 14's `B`).
//! where two faces overlap, by its own rule for a system.
//! | 14.2, the cube of a path constructor's case | [`case_cube`], [`apply_the_case_cube`] | `split::case` |
//! | 14.4 (a), a split inside a cube | [`out_of_the_cube`]; [`inside_a_cube`] | `tree::make` and `tree::with_its_recursion_node`; the latter and `split::premises` |
//! | 14.5, the face check | [`check`], and [`steps`] for the copies that a step's Ξ makes | whoever has bound a cube, or bound one again |
//! | 14.6, an absurd subtree | [`absurd_subtree`], [`applied`] | `tree::make` |
//! | 16.6 (b), what rests on an owed face check | [`stood_for`] | [`check`], [`check_each`], [`steps`] |
//! | rule | here | called by |
//! |---|---|---|
///
///
///
///
///
///
///
///
///
///
///
/// ([`steps`]). It leaves the state as it is. A "waits" makes the whole match wait (16.3). The kernel asks the same
/// ([`stood_for`]).
/// (`u (merid true i) z = elim z [ ]`, `u (merid false i) z = elim z [ ]` first splits the field, which stands before
/// **14.4 (a):** every face of every cube of Δ₁ is a neighbor's. At a face of another kind the value is
/// **In the state that comes back the cubes from κ on have no face.** T has taken the faces with their
/// **It is owed at every cube and at every copy:** a path constructor's own cube (14.2); a goal's
/// **What comes back is the term with which the tree goes on:** `body`, but in a sketch in which a face is owed
/// 14.6's `M κ Δ'`: the absurd subtree's term, applied to the entries present where the subtree began.
/// 14.6. To be called at a node that splits x, before anything else is made of the node, a recursion
/// 16.6 (b): "What rests on an owed face check is stood for. Where a face of a cube is owed, the tree goes on beneath that
/// [`check`] of each cube with a face among `bound`, the entries that whoever calls has just bound or bound again,
/// [`check`]'s questions, of one cube.
/// [`check`], of a cube, a goal and a label from wherever they come.
/// `before`, with each entry that `steps` have bound again under its newest binder. For a refusal's words alone, so that they call a variable as the text does. A variable that a
/// `before`: the state before the first step. Its live binders all stand above the steps' term, and a refusal is told among them ([`bound_again_by`]).
/// `body` is stated over, and those are alive here: so the question is asked applied, `body ≡ nₖ : G`,
/// `elim y [ ]`), which is read from the text: every clause alive at its root is one.
/// `key` names the cube, which stands in Δ with its values as [`case_cube`] read them; the three lists
/// `st` is the state at which that subtree BEGAN, and `cube` the cube as it stands there; `body` is
/// `xi` is Ξ: the first cube of which a face is owed, and what the node binds after it; `goal` is G, and `body` M. Whoever
/// A subtree is *absurd* if every leaf of it is an absurd clause (4.8: the clause's whole body is
/// A value of type `B(entries ; …)`, applied to the entries (section 14's Notation): to a variable for a
/// a variable applied, a composition or the goal's own boundary, and the emitted term there is an
/// again when it types the abstraction.
/// and `None` comes back: the split binds again the cubes after x, and the rule is asked anew at each split
/// and has left no face before x.
/// and so will want the state at which the subtree beneath them begins.
/// are what 5.2's change of state has made: Σ°, q̄, and Δ₂'s movable entries under their new binders.
/// beneath, where a copy stands before the split variable, not once at the first split of the maximal absurd subtree.
/// boundary of c's type: so those sides are well typed. `above`: [`Sem::stands_for_what_is_owed`]'s.
/// boundary; a cube bound again by a split (14.3), by a recursion node, by an opening or by a step's Ξ
/// by which a refusal at that step shows a hypothesis as its call.
/// c's fields and hypotheses. Its head form is `(ī : 𝕀) → P ū (c Δc ī) [ φₖ ↦ mₖᴰ ]`. The compiler never
/// called will abstract what comes back over Ξ, at `B(Ξ ; G)`. M has the type G whatever its faces are; `λ Ξ. M` has `B(Ξ ; G)`
/// cannot become a neighbor's value; at type T, applied at ī, it IS nₖ on φₖ, by the boundary rule.
/// clause.
/// comes with `rest`. `rest` is `None` exactly where the last step refutes; a step that refutes binds
/// copy: of a cube bound again … by a step's Ξ, when the subtree beneath the copy has been compiled to
/// cube not with the subtree's term M but with `c @ ī`, c a stand-in at the cube's extension type, which `⟨ī⟩ M` solves
/// each face is the declaration's, fixed here, and a copy keeps it (14.1). They stand at no place yet.
/// eliminator stuck on x: 14.5 would refuse that term. It is asked once [`out_of_the_cube`] has done what it can. It reads declarations and the origin of a cube, and its "no" only refuses. It is
/// entries after it, cube within cube, as Δ stands. The subtree is compiled there by the ordinary
/// every copy of a cube that a step's Ξ has made, the face check (14.5: "The same is asked of every
/// goes into the copy's type is admitted.) It does not act twice on one cube,
/// has the goal's type whatever its faces are. What comes back is the term with which the tree goes on, as from [`check`]:
/// held applied** (3.3), to what the method binds after the cube, in the order in which it binds it.
/// in which they all stand; `at` is the text by which a refusal is placed. Every face is asked of `body` itself, which
/// It is read only where a step has bound a cube with a face again, so whoever calls may give none where that state holds no such cube. With it comes the trail after the last step,
/// its type hangs, if their types live before the cube. A node on x then binds the cube again (14.3). If not, x stays behind the cube, and [`inside_a_cube`] refuses.
/// Let κ be the first cube WITH A FACE that stands before x. If there is none, 14.3 serves AT THIS SPLIT,
/// M, at the copy's own dimensions").
/// makes an mₖᴰ.
/// node above it too. `alive` are the clauses alive there.
/// not asked in an absurd subtree (14.6), and need not be told one: [`absurd_subtree`] has acted first,
/// nothing again, and owes nothing: its term stands at `B(Ξ ; G)`, applied to Ξ, and IS nₖ on a face.
/// once every comparison that is owed for that cube has held."
/// once the subtree beneath them has been compiled to `body`. `start` is the state at which that subtree began,
/// only if they are met, and it is a side of the face checks of every cube further out. `c Ξ` IS nₖ on φₖ, by the
/// rules, and [`applied`] applies its term to κ Δ'. A stuck eliminator with no method that computes
/// since it leaves no face behind. Otherwise, *premise:* the type of each entry after κ that stays lives before κ (15.2).
/// step has solved stays if it stands in the patterns, since the refusal's label, which is `before`'s, shows it; an equation that a step has used goes. Nothing else that the steps did is in it.
/// steps round *rest*. Its goal is the goal before step k + 1, and after the last step the goal that
/// T binds each cube by its extension type, so a cube's dimensions go in one application of that kind.
/// That an absurd subtree is compiled at `T = B(κ Δ' ; G)` (14.6): what its term is applied to.
/// The cube of a path constructor's case (14.2). **The method's type is read, not built:** `rest` is
/// the cube; the term that then splits z at the plain goal beneath the copy is refused by the kernel, and the one that
/// The dimensions are made in the scope in which this is called, one for each of `hints`. The kind of
/// the eliminator's own type for c's method, at ps, the motive and the methods already emitted, after
/// The face check (14.5). When the subtree beneath a cube, or beneath a copy of one, has been compiled
/// The position of the first cube with a face that is no neighbor's.
/// The premise that section 14 adds to 5.1's split of x.
/// The state comes back with the goal `T = B(κ Δ' ; G)`: the outermost cube's extension type over the
/// The state of a path constructor's case has `(ī ; φₖ ↦ mₖᴰ Σ° q̄ Δ₂)` (14.2): **the value at a face is
/// The steps wrapped round *rest*, the last step innermost, as [`lower::steps()`] wraps them; and of
/// The subtree beneath the copies of step k is the term of the state that step k leaves: the later
/// the subtree's term, at that state's G. The state holds nₖ applied, over the very binders of Δ' that
/// to `body`, then for each face `λ Δ'. body ≡ λ Δ'. nₖ` is asked, by conversion under φₖ.
/// values; those values stand at G, and nothing of type T is owed on a face.
/// variable; at ī, all together, for a cube, which B binds by its extension type.
/// What [`case_cube`] reads off a path constructor's method type.
/// Where a cube of Δ₁ has a face that is no neighbor's, x is moved in front of the first such cube, and with it the variables between the two on which
/// where a face is owed, what stands for `body` from the first of those cubes on.
/// Whether a cube with a face is among these entries: whether [`check_each`], or [`steps`] of a copy, may have something to ask,
/// which is what a type-directed conversion makes of the two λs. `at` is the span of the case's first
/// Ξ for [`stood_for`]: `cube`, and every movable entry of the state after it.
fn apply_value_over<S: Sem>(s: &mut S, f: V<S>, entries: &[Entry<S::T>]) -> Ask<V<S>> {
fn bound_again_by<T: Types>(before: &State<T>, steps: &[Step<T>]) -> State<T> {
fn check_one<S: Sem>(
fn from_the_cube_on<T: Types>(st: &State<T>, cube: &Cube<T>) -> Vec<Entry<T>> {
fn has_a_face<T: Types>(entry: &Entry<T>) -> bool {
fn met<S: Sem>(
fn stood_for<S: Sem>(
mod fixtures;
mod laws;
pub fn absurd_subtree<S: Sem>(
pub fn any_has_a_face<T: Types>(entries: &[Entry<T>]) -> bool {
pub fn applied<S: Sem>(s: &mut S, into: &IntoTheCubes<S::T>, m: Tm<S>) -> Tm<S> {
pub fn apply_the_case_cube<S: Sem>(
pub fn case_cube<S: Sem>(
pub fn check<S: Sem>(
pub fn check_each<S: Sem>(
pub fn first_that_bars<T: Types>(entries: &[Entry<T>]) -> Option<usize> {
pub fn inside_a_cube<S: Sem>(s: &mut S, st: &State<S::T>, x: Var<S>, at: At<S>) -> Made<S, ()> {
pub fn out_of_the_cube<S: Sem>(
pub fn steps<S: Sem>(
pub struct CaseCube<T: Types> {
pub struct IntoTheCubes<T: Types> {
use crate::depend;
use crate::deriv::Step;
use crate::judge::{self, Formed};
use crate::lower;
use crate::sem::{
use crate::state::{
use crate::stop::{Asking, settle};
use crate::text::{Body, ClauseId, Function};
use crate::unify;
use crate::why::{Ended, EntryKind, FaceAt, Fault, Invariant, Made, Why, WhyEntry};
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
};
