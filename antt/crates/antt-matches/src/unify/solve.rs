






























                        Err(no) => return at_a_no(s, st, hand, &asks, w, no),
                        Ok(before) => before,
                    // **The one place where questions are asked twice at one state** (2.10): what stays, what is left out
                    // and T have said yes under the wider copy, and are asked again under the narrower, because a yes is a
                    // answer of the first round is read again, and none of them can turn: a yes under a wider copy gives one
                    // token that carries its copy, and 7.9's record and the witnesses take what they need out of the tokens. No
                    // under a narrower (6.3). What is new is 6.3's premise on the members of D.
                    before = match before_the_other_side(s, st, hand, by, w, &left)? {
                    entry: st.told_of(x),
                    left.extend(hangs_on);
                    left.sort_by_key(|x| st.position(*x));
                    near: None,
                    not_before,
                    not_before: Box::new(no.told(st)),
                    return Ok(Said::Apart(apart));
                    what_the_other_side_hangs_on(s, st, hand, rule, w, a, &left, &before)?;
                    };
                // 7.6, 4 (and 7.5's last premise): **a "no" that passes on,** to the same step with D left out as well: what
                // At a record type: **a "no" that passes on,** to Record.
                // earlier at every σ: D is not empty, so by Lemma H a does not live before w at any σ. Where D is empty the no
                // no carries the refusal's words (19.4); it is one question, so the answer is the same.
                // stands.
                // the other side hangs on at every instance (6.3). 2.10 allows it, since the later form's premises exclude the
                // With D: a lives before w with D left out. With none: the guard's question once more, as a premise, whose
                at: StuckAt::LeftOut {
                if !hangs_on.is_empty() {
                if let Some(apart) = passes_on(s, st, hand, &asks, w, not_before)? {
                judge::lives_before(s, a, w, asked, &before.stays)
                kind: EntryKind::Variable,
                let hangs_on =
                let not_before = (Subject::Value(a), before.stays.from());
                not_before: (Subject::Type(ty.bound.ty), copied),
                of: *of,
                of: *x,
                path: path.clone(),
                path: Vec::new(),
                return at_a_no(s, st, hand, &asks, w, no);
                return Err(st.broken(s, Invariant::Telescope, hand.at).into());
                slot: None,
                SolvedBy::Binder => StuckAt::BinderCrossing { not_before, near },
                SolvedBy::Binder => StuckAt::BinderType { not_before },
                SolvedBy::Field => StuckAt::Field {
                SolvedBy::Field => StuckAt::Field { not_before, near },
                ty,
                values.push(s.project(value, *g)?);
                var: present.was,
                }
                }
                },
                },
            (before || copies.contains(x)) && !ahead.contains(x) && st.variable(**x).is_some()
            .equation_in_hand()
            .expect("the opening takes no equation out");
            // (the copy under which x's type was asked leaves out the earlier ones alone)
            _ => (Side::Target, v),
            _ => return None,
            ahead.extend(depend::spelled_among(s, st, a.value, among));
            ahead.extend(st.block(&hand.q.equation, Some(w)));
            Err(fault) => return Err(st.refused(s, Why::Internal(fault), hand.at).into()),
            Err(SaidNo {
            false => split.into_iter().chain([variable]).collect(),
            for g in &fields[..earlier] {
            Head::Component { of, path } => Spot {
            Head::Variable(x) => Spot {
            if let Err(no) = what_is_left_out(s, st, hand, rule, w, &left)? {
            let (_, ty) = st.carried(held, s, hand.at)?;
            let at = match by {
            let at = match by {
            let before = st.position(**x).is_some_and(|it| it < position);
            let copied = st.copy_from(w, Some(hand.var()), &left[..earlier]);
            let earlier = left.iter().position(|y| *y == x).expect("x is left out");
            let from = st.copy_from(w, None, &[]);
            let from = st.copy_from(w, Some(hand.var()), &left);
            let held = present.held.read(s, &st.label.trail);
            let left = depend::left_out(st, &hand.q.equation, side, w, None);
            let level = hand.goal_level(s, st, rule)?;
            let mut values = Vec::new();
            let not_before = Box::new(no.told(st));
            let not_before = Box::new(no.told(st));
            let opening = open_knowing(s, st, w, stays, slots, carrying, hand.at, level)?;
            let parts = opening.parts();
            let slots = false;
            let Some(k) = parts.fields.iter().position(|g| g == f) else {
            let stays = what_stays(s, st, hand, w, rule, &from, Some(w))?;
            let ty = st.variable(x).expect("what is left out is a variable");
            None => {
            of: *x,
            Ok((s.project(value, *fa)?, s.tele_type(&tele, &values)?))
            Ok(witnessed) => witnessed,
            Ordering::Less => (Side::Scrutinee, u),
            path: rest.to_vec(),
            return Err(no_record(s).into());
            return Err(st.broken(s, Invariant::Telescope, hand.at).into());
            return Err(stuck(s, st, hand, Some(w), at));
            return Err(stuck(s, st, hand, Some(w), at));
            return Ok(at_a.cmp(&at_b));
            Some(WhyEntry {
            Some(yes) => Ok(Ok(yes)),
            steps.push(Step::Opening(opening));
            true => Vec::new(),
            w = parts.components[k].var;
            what_stays(s, st, hand, w, rule, &from, Some(w))?;
            }
            }
            }
            })
            })
            },
            },
            };
            };
            };
        && order(s, st, hand, RULE, u, &f)? == Ordering::Greater
        (FieldNow::Solved | FieldNow::Opened(_), _) => None,
        (FieldNow::Unsolved(x) | FieldNow::Spared(x), rest) => Some(Spot {
        (None, None) => return Ok(Said::No),
        (None, Some(u)) => (Side::Scrutinee, u),
        (Some(v), None) => (Side::Target, v),
        (Some(v), Some(u)) => match order(s, st, hand, RULE, &v, &u)? {
        (Some(v), Some(u)) if v.is(u) => Some(Near::TheSidesAreOne),
        (value, ty) = st.asked(next, s, asked, &[Typed::a_type(ty)], hand.at)?;
        .find(|present| present.part == Part::InHand);
        // (A side IS a component of the variable, so down the path each type is a record type.)
        // 8.2, 1: for Binder alone, premises 1 and 2 of 7.6, with ρ from p on.
        // 8.2, 2: p is opened where it stands; if π is longer, the component just born is opened in
        // If both are, w is the later. Where the two are one, premise 4 says no whichever is taken; on
        // its own premise on what stays (8.1; 15.2's table) is asked under the copy of all of that.
        // Solved; or opened, and then T is a record type, and Record has taken the equation at once (7.2a).
        // The opening has bound q again, and has put ⟨c̄⟩ for p in its sides.
        // The premise on the other side, asked first as a guard asks: where no Σ° is left out its "no" is not yet the step's.
        // the target's side nothing is left out, so no premise on a block comes before it.
        // turn; nothing off the path is opened. The opening's own Ξ is all that stands after p, so
        // What the step would leave out if no recursion had bound an argument again: the block, and for D what the other side spells of all that would stand after w.
        _ => None,
        again.new,
        by,
        by,
        by: SolvedBy::Binder,
        by: SolvedBy::Field,
        case.node == hand.q.equation.put_by && !case.cubes_before.contains(&cube.dims[0].0)
        case_of(st, q).is_some_and(|case| case.fields.iter().any(|f| f.holds(self.of)))
        copies_of,
        copies_of: (is_its_index && put_by_a_rec_node(st, &hand.q)).then_some(node),
        copies_of: Some(hand.q.equation.put_by),
        cube: cube.origin,
        depend::lives_before_but_for(s, st, a, w, asked, from, &copies, hand.at)
        else {
        Err((x, no)) => {
        Err(_) => None,
        Err(no) => return at_a_no(s, st, hand, &asks, w, no),
        Err(no) => return Ok(Err(no)),
        Err(no) => {
        Err(no) => {
        for f in &spot.path {
        frame,
        goal,
        goal_level,
        hand.opening = Some(spot.path.clone());
        hand.q = st
        hand.q.clone(),
        hand.solved_whole.push(st.told_of(w));
        if by == SolvedBy::Binder {
        if fa != fb {
        if side == Side::Scrutinee {
        if st.label.reached {
        judge::as_it_stands(st, other_yes)
        left_witnessed,
        left_yeses,
        left_yeses,
        let (Some(at_a), Some(at_b)) = (place(fa), place(fb)) else {
        let among = Vec::from_iter(st.label.plain[at..].iter().filter(moved).copied());
        let answer = judge::witness(s, other_yes, Client::Solution);
        let asked = Asked::new(rule, Premise::Witness);
        let earlier = at_a;
        let Formed::Record { fields, tele, .. } = st.formed(s, ty, asked, hand.at, no_record)?.0
        let from = before.stays.from();
        let holds = judge::holds_before(s, a, w, &before.stays);
        let moved = |x: &&Var<S>| {
        let mut ahead = Vec::from_iter(left.iter().filter(|x| !copies.contains(x)).copied());
        let next = (|| {
        let no_record = |s: &mut S| st.broken(s, Invariant::Telescope, hand.at);
        let place = |f| fields.iter().position(|g| g == f);
        let spot = match head {
        match st.asked(answer, s, asked, &[a], hand.at)? {
        match st.asked(holds, s, asked, &[a], hand.at)? {
        near,
        near,
        near,
        None => Err(stuck(s, st, hand, Some(w), no.at)),
        None => None,
        Ok(before) => before,
        Ok(shut) => Some(Apart::PassedOn { hangs, shut }),
        Ok(yes) => yes,
        Ok(yes) => yes,
        Ok(yeses) => Ok(yeses),
        Ok(yeses) => yeses,
        other,
        put_the_witnesses(s, st, hand.at, &left, &left_yeses, Client::LeftOut, rule)?;
        return Ok(());
        return Ok(());
        return Ok(None);
        return Ok(None);
        return Ok(Said::No);
        return Ok(Said::No);
        return Ok(st.position(a.of).cmp(&st.position(b.of)));
        return Ok(Vec::new());
        self.of == other.of && self.path == other.path
        side,
        side,
        side,
        side: Side::Target,
        SolvedBy::Binder => Rule::Binder,
        SolvedBy::Binder => Rule::Binder,
        SolvedBy::Field => Rule::Field,
        SolvedBy::Field => Rule::Field,
        Some(apart) => Ok(Said::Apart(apart)),
        Some(present) => {
        Some(Role::Index { node: of, .. }) if *of == node
        spot,
        spot,
        spot: f,
        st.leaves_before(w, &ahead);
        st.position(spot.of).map(|_| spot)
        st.variable(spot.of).map(|w| &w.role),
        stays,
        stays,
        stays,
        to_move: match own {
        ty_yes,
        ty_yes,
        ty_yes,
        unreachable!("w and q are live (3.4)")
        variable,
        xi: again.old,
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
        })();
        }),
        },
        },
        };
        };
        };
        };
    (x, copied): (Subject<V<S>>, &Segment<S::T>),
    )));
    );
    // (for a later refusal's advice alone)
    // 14.4's remedies: to declare the split argument before the cube's, or w's after it.
    // 6.3 (b): at an equation that a `rec` node has put, or a part of one, where w is that node's
    // 7.9. Every premise has said yes; the witnesses decide nothing (17.2).
    // 8.2, 3: what follows is asked at the new telescope, of the variable c_π.
    // A candidate is a side that IS a live variable that is no unsolved field of this case, or a
    // a component of one. A field on the target's side is never a candidate.
    // arguments takes it from between them.
    // Case 1: u IS a live variable of Δ, a field of this case or not, or a component of one, and it
    // Case 2: f ≔ u. In the own case of a node with a reach Σ° is left out, always (6.3 (a)).
    // component of such a one; and the scrutinee's side, if it IS an unsolved field of this case, or
    // For a refusal's words: the two sides are one variable, or one component of one (18.3).
    // For a refusal's words: u IS f itself, which is deletion (7.10); nothing is to be moved (18.3).
    // In a statement it is not asked: Λ has no cube with a face, and the tree has asked it (13.4, 7).
    // In a statement w's place means a as it stands, even if a spells w (13.4, 5 and 8).
    // index variable ȳₖ, or a component of it, the node's own Σ° is left out as well.
    // stands after f.
    // The cube of the very case in which the equation was put: the split that put q made it, and no order of the
    // The wall (14.4 (b)); for a component it is asked of its variable p (8.2, 1).
    // Ξ is 7.0's, with q left out: the J binds q by itself.
    /// At a record type, a premise has said a no that holds at every instance: Record takes the equation, as it then
    /// For the refusal at the premise on the other side.
    /// stands, and no step between is asked (7.5, 7.6).
    /// The guard's no, or Field's case 1: the next step is asked.
    /// The node whose own copies Σ° this step leaves out (6.3), if it leaves any.
    /// The side on which w stands.
    /// w is solved.
    /// w's side.
    /// w, or the component that will be w once its variable is opened.
    /// What a side IS, if its head form is `var` or `comp` (2.3).
    /// What does not live before w, and the copy under which that was asked.
    /// Whether its variable is an unsolved field of the case in hand, or a component of one (3.7).
    a: &Spot<S::T>,
    a: Typed<V<S>>,
    Apart(Apart<T>),
    asks: &Asks,
    asks: &Asks,
    at: StuckAt<T>,
    b: &Spot<S::T>,
    before: &BeforeTheOtherSide<S::T>,
    by: SolvedBy,
    by: SolvedBy,
    const RULE: Rule = Rule::Binder;
    const RULE: Rule = Rule::Field;
    copies_of: Option<NodeId>,
    Err(stuck(s, st, hand, Some(w), at))
    fn is(&self, other: &Spot<T>) -> bool {
    fn is_of_a_field(&self, st: &State<T>, q: &EquationAt<T>) -> bool {
    fn of_head(st: &State<T>, head: &Head<T>) -> Option<Spot<T>> {
    for (fa, fb) in a.path.iter().zip(&b.path) {
    hand: &InHand<S>,
    hand: &InHand<S>,
    hand: &InHand<S>,
    hand: &InHand<S>,
    hand: &InHand<S>,
    hand: &InHand<S>,
    hand: &mut InHand<S>,
    hand: &mut InHand<S>,
    hand: &mut InHand<S>,
    head: &Head<T>,
    if !hand.at_a_record {
    if !spot.path.is_empty() {
    if !spot.path.is_empty() {
    if a.of != b.of {
    if hand.at_a_record {
    if let Some(at) = st.label.plain.iter().position(|x| *x == w) {
    if let Some(u) = &u
    if st.nothing_leaves() {
    InHand, Sides, case_of, open_knowing, put_by_a_rec_node, put_the_witnesses,
    left: &[Var<S>],
    left: &[Var<S>],
    left: &[Var<S>],
    left_yeses: Vec<LivesBefore<T>>,
    let (mut value, mut ty) = (bound.value, bound.ty);
    let (position, path) = held.bare()?;
    let (side, spot) = match (v, u) {
    let (Some(at_w), Some(at_q)) = (st.position(w), st.position(hand.var())) else {
    let (v, u) = (Spot::of_head(st, &v), Spot::of_head(st, &u));
    let (x, copied) = &no.not_before;
    let a = hand.side(asks.side.other());
    let a = hand.side(side.other());
    let again = st.asked(again, s, carrying, &[], hand.at)?;
    let again = st.bind_again(s, puts, &[w, q], &xi, carrying);
    let answer = depend::types_live_before(s, st, w, hand.var(), left, asked);
    let answer = if !copies.is_empty() {
    let answer = judge::type_lives_before(s, ty, w, asked, &stays);
    let asked = Asked::new(asks.rule, Premise::OtherSide);
    let asked = Asked::new(rule, Premise::Guard);
    let asked = Asked::new(rule, Premise::LeftOut);
    let asked = Asked::new(rule, Premise::OtherSide);
    let asked = Asked::new(rule, Premise::OtherSide);
    let asked = Asked::new(rule, Premise::Type);
    let asks = Asks { rule, side };
    let at = StuckAt::CrossesACube {
    let BeforeTheOtherSide {
    let bound = st.variable(a.of).expect("a side IS a live variable").bound;
    let carrying = Asked::new(rule, Premise::Carrying);
    let case = case_of(st, q)?;
    let copies = copies_of.map_or_else(Vec::new, |node| st.copies_of(node));
    let frame = Frame {
    let from = st.copy_from(w, Some(hand.var()), left);
    let goal = st.goal;
    let goal_level = hand.goal_level(s, st, rule)?;
    let hangs = depend::hangs_past(s, st, x, w, hand.var(), copied);
    let hangs_on = depend::hung_on(s, st, a.value, &no_eta, w, hand.var(), left, &before.stays);
    let held = case.declared.cons[case.con].at_place(q.equation.place.as_ref()?);
    let in_hand = (st.node(hand.q.equation.put_by).telescope.iter())
    let is_its_index = matches!(
    let left_witnessed =
    let left_yeses = match what_is_left_out(s, st, hand, rule, w, left)? {
    let mut before = match before_the_other_side(s, st, hand, by, w, &left)? {
    let mut left = depend::left_out(st, &hand.q.equation, side, w, copies_of);
    let mut not_in_xi = left;
    let mut w = spot.of;
    let near = match (&v, &u) {
    let near = u.is_some_and(|u| u.is(&f)).then_some(Near::TheSidesAreOne);
    let no_eta = judge::no_eta(s, ty);
    let node = hand.q.equation.put_by;
    let other = if st.nothing_leaves() {
    let other_yes = match st.asked(answer, s, asked, &[a], hand.at)? {
    let own = st.case.as_ref().is_some_and(|case| {
    let position = st.position(w).expect("w is live (3.4)");
    let puts = vec![(w, other.witness()), (q, refl)];
    let q = hand.var();
    let refl = s.refl_at(ty, other.witness());
    let rule = match by {
    let rule = match by {
    let shut = depend::shut(s, st, a);
    let solving = Solving {
    let solving = Solving {
    let Solving {
    let Some(cube) = st.wall_between(at_w, at_q) else {
    let Some(f) = the_bare_field(st, &hand.q) else {
    let Some(hangs) = st.asked(hangs, s, asked, &[a], hand.at)? else {
    let Some(no_eta) = st.asked(no_eta, s, asked, &[Typed::a_type(ty)], hand.at)? else {
    let split = match in_hand {
    let stays = what_stays(s, st, hand, w, rule, &from, Some(w))?;
    let ty = hand.q.equation.ty;
    let ty = hand.q.equation.ty;
    let ty = hand.q.equation.ty;
    let ty_yes = match st.asked(answer, s, asked, &[Typed::a_type(ty)], hand.at)? {
    let u = sides.head(s, st, hand, Side::Scrutinee, RULE)?;
    let u = sides.head(s, st, hand, Side::Scrutinee, RULE)?;
    let u = Spot::of_head(st, &u);
    let v = sides.head(s, st, hand, Side::Target, RULE)?;
    let v = v.filter(|v| !v.is_of_a_field(st, &hand.q));
    let variable = st.told_of(w);
    let xi = st.movable_after(position, &not_in_xi);
    match case.fields[position].reach(path) {
    match passes_on(s, st, hand, asks, w, (*x, copied))? {
    near: Option<Near>,
    No,
    no: SaidNo<S::T>,
    not_before: (Subject<T::V>, Segment<T>),
    not_in_xi.push(q);
    of: T::Var,
    Ok(a.path.len().cmp(&b.path.len()))
    Ok(match st.asked(answer, s, asked, &[], hand.at)? {
    Ok(match st.asked(shut, s, asked, &[a], hand.at)? {
    Ok(Ok(BeforeTheOtherSide {
    Ok(Said::Solved)
    Ok(st.asked(hangs_on, s, asked, &[a], hand.at)?)
    path: Vec<T::Field>,
    put_the_witnesses_of_what_stays(s, st, hand.at, &stays, rule)?;
    put_the_witnesses_of_what_stays, stuck, what_stays,
    q: &EquationAt<T>,
    rule: Rule,
    rule: Rule,
    rule: Rule,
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
    side: Side,
    side: Side,
    sides: &mut Sides<S::T>,
    sides: &mut Sides<S::T>,
    solve(s, st, hand, steps, solving)
    solve(s, st, hand, steps, solving)
    Solved,
    solving: Solving<S::T>,
    spot: Spot<T>,
    Spot::of_head(st, head).is_some_and(|spot| spot.is_of_a_field(st, q))
    st: &mut State<S::T>,
    st: &mut State<S::T>,
    st: &mut State<S::T>,
    st: &State<S::T>,
    st: &State<S::T>,
    st: &State<S::T>,
    st: &State<S::T>,
    st: &State<S::T>,
    st: &State<S::T>,
    st: &State<T>,
    stays: AllStay<T>,
    steps.push(Step::Solution(Solution::new(
    steps: &mut Vec<Step<S::T>>,
    steps: &mut Vec<Step<S::T>>,
    steps: &mut Vec<Step<S::T>>,
    the_wall(s, st, hand, w)?;
    ty_yes: LivesBefore<T>,
    w: Var<S>,
    w: Var<S>,
    w: Var<S>,
    w: Var<S>,
    w: Var<S>,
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
    } = before;
    } = solving;
    } else {
    } else {
    })
    })
    }))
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
) -> bool {
) -> Made<S, Option<Apart<S::T>>> {
) -> Made<S, Ordering> {
) -> Made<S, Result<BeforeTheOtherSide<S::T>, SaidNo<S::T>>> {
) -> Made<S, Result<Vec<LivesBefore<S::T>>, SaidNo<S::T>>> {
) -> Made<S, Said<S::T>> {
) -> Made<S, Said<S::T>> {
) -> Made<S, Said<S::T>> {
) -> Made<S, Said<S::T>> {
) -> Made<S, Vec<Var<S>>> {
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// 7.5
// 7.6
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The premises of both, in 7.5's and 7.6's order; 8.2; 7.9
//!
//!
//! "no" is stuck: no other direction is tried (7.6).
//! ("IS the live variable w of Δ", 2.3) and by positions (7.6). Once it is told, every premise's
//! **Both are asked at any type, a record type too** (7.0): a variable at a record type is solved whole, by one J. There a
//! Field (7.5) and Binder (7.6): the two steps that solve a variable, both by 7.9; and the opening
//! of a record's variable where a component of it is the one solved (8.2).
//! premise's "no" that holds at every instance is not stuck, and passes on to Record: [`Said::Apart`].
//! Which side is solved is told by a declaration (a bare place, 3.6), by the sides' head forms
///
///
///   `base`, there is none; so the one would go by Record and the other by one J, and the face would not be met (14.4).
/// ([`depend::hangs_past`]), so that it is a no at every instance, and **the other side is shut** (2.3e). None: it stands, and is
/// - **T lives before w:** T converts with the type of w, which does.
/// - **the wall.** σ keeps it, but a face does not: in the case of `loop i` the cube stands between, and in its neighbor's,
/// - **what stays** (15.2): it stands at a pretype (3.4), where R stops. **"But for Σ°"** (6.3): R does not explain its no.
/// 2.10 allows it, since at every σ the same step passes on at the same premise. The premises before said yes, and a yes is
/// 6.3's premise on what is left out.
/// 7.5 and 7.6 **at a record type:** the no of a premise "x lives before w" passes on to Record if **x hangs past w**
/// 7.5's and 7.6's premises between the wall and the other side, in their order, under the copy that leaves `left` out: what
/// 8.2 has made by now stays.
/// A live variable of Δ, or a component of one: the variable, and a path of projections on it, which
/// A premise has said no: it passes on to Record ([`passes_on`]), or is stuck.
/// A premise's "no": the refusal that it makes if it is stuck, and what it was asked of.
/// at which a part's type gets one element are 1.4's.
/// Binder (7.6). A "no" is the guard's.
/// D (6.3), where the premise on the other side has said no and no Σ° is left out. **It is read only where T, the
/// equation's type, has no η at any instance** (2.3d): at a Π type a crossing stays refused, and at a record type one that does
/// Field (7.5). A "no" is the guard's, or case 1, which passes to Binder.
/// Field's guard (7.5): v's place is bare (3.6), and the field, or the component of a field, that it
/// holds is unsolved or spared. Then v IS that field, or that component; v itself is not read.
/// is empty for the variable itself (2.3, 8.2).
/// kept. This one says no at σ: what x hangs on is copied (Lemma H, with its rider for parts). And w stays the variable in
/// not pass on to Record. Empty: the no stands.
/// premise's "no" is stuck, but for one that passes on to Record ([`at_a_no`]). It never says [`Said::No`].
/// question: the other side is shut, so at σ it is no second candidate, and no variable after a field (Lemma S). The instances
/// record's fields is read from the head forms of the variable's type, down the path that the two
/// share.
/// Solves w for Field or Binder: the wall (14.4 (b)); where w is a component, the opening of its
/// stays (15.2); what is left out (6.3), whose "no" comes back; T lives before w. The others' "no" is stuck.
/// Stuck as at any type, and not asked here:
/// stuck. x is the type of an entry that is left out, or the other side. The premises after it are not asked; an opening that
/// the step solves or opens. It is a matter of positions.
/// The wall (14.4 (b)): no cube with a face stands between the equation in hand and the variable that
/// The yeses of the premises that come before the one on the other side, all under one copy.
/// variable p along π (8.2); the premises of 7.5 and 7.6, in their order; and the solution (7.9). A
/// What Field or Binder has said of who is solved.
/// What Field or Binder says of the equation in hand.
/// Where a stands to b: by "its variable's \[position\], then π in field order" (7.6). The order of a
/// Whether a side with this head form IS an unsolved field of the case in hand, or a component of one (3.7).
/// Who asks a premise: what [`at_a_no`] wants to know of the step.
fn at_a_no<S: Sem>(
fn before_the_other_side<S: Sem>(
fn order<S: Sem>(
fn passes_on<S: Sem>(
fn solve<S: Sem>(
fn the_bare_field<T: Types>(st: &State<T>, q: &EquationAt<T>) -> Option<Spot<T>> {
fn the_wall<S: Sem>(s: &mut S, st: &State<S::T>, hand: &InHand<S>, w: Var<S>) -> Made<S, ()> {
fn what_is_left_out<S: Sem>(
fn what_the_other_side_hangs_on<S: Sem>(
impl<T: Types> Spot<T> {
pub(super) enum Said<T: Types> {
pub(super) fn binder<S: Sem>(
pub(super) fn field<S: Sem>(
pub(super) fn is_a_field_of_the_case<T: Types>(
struct Asks {
struct BeforeTheOtherSide<T: Types> {
struct SaidNo<T: Types> {
struct Solving<T: Types> {
struct Spot<T: Types> {
use crate::depend;
use crate::deriv::{Apart, Frame, Solution, SolvedBy, Step};
use crate::judge::{self, AllStay, Formed, Head, LivesBefore};
use crate::sem::{Asked, Client, Premise, Rule, Segment, Sem, Side, Subject, Typed, Types, V, Var};
use crate::state::{EquationAt, FieldNow, NodeId, Part, Role, State};
use crate::why::{EntryKind, Invariant, Made, Near, StuckAt, Why, WhyEntry};
use std::cmp::Ordering;
use super::{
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
