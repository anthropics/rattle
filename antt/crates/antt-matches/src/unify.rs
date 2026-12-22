






































                    let anew = judge::type_head_or_none(s, ty.value);
                    let asked = Asked::new(Rule::Record, Premise::TypeHead);
                    let ty = Typed::a_type(hand.q.equation.ty);
                    st.asked(anew, s, asked, &[ty], hand.at)?.0
                .collect(),
                .copied()
                .iter()
                .zip(bounds.iter().map(part))
                entry: st.told_of(entry.var),
                goal,
                goal: st.goal,
                goal_level,
                node: by,
                None => head,
                not_before: Box::new(no.told(st)),
                path: path.iter().chain([f]).copied().collect(),
                position: *position,
                return Ok(Went::On);
                Some(_) => {
                steps.push(step);
                xi: again.old,
                }
            && let Role::Field { .. } = v.role
            .collect());
            .collect();
            .expect("the entry keeps its place (6.3, 15.2)");
            .iter()
            .map(|c| (st.label).add_whole(c.value, Some(c.ty), Some(c.var), false))
            .map(|yes| judge::as_it_stands(st, yes))
            .position(*x)
            // Where an opening has gone before, it has bound q again, and T's head form is read anew, at the new telescope.
            _ => Role::Component,
            at,
            at,
            at_a_record: false,
            bound: Bound::fresh(s, ty, Hint::Component(*f)),
            components: bounds,
            Err(fault) => return Err(st.refused(s, Why::Internal(fault), at).into()),
            Err(more) => more,
            Err(st.refused(s, why, at).into())
            Err(stuck(s, st, hand, chosen, at))
            false => FieldNow::Unsolved(c.var),
            fields
            fields,
            Form::Clauses => Arose::Split,
            Form::LocalElim => Arose::LocalElim,
            Form::Statement => Arose::Statement,
            frame: Frame {
            known_goal_level: Cell::new(goal_level),
            let at = StuckAt::Stays {
            let head = match hand.opening {
            let why = Why::GoalIsAPretype {
            None => st.node(q.equation.put_by).at,
            Ok(step) => {
            Ok(witnessed) => witnessed,
            opening: None,
            place: (opened.place.as_ref()).map(|p| p.then(PatStep::Tuple(k, s.label_of(*f, k)))),
            q,
            rebound: again.new,
            return Err(st.refused(s, Why::Internal(fault), at).into());
            return Ok(head.clone());
            return Ok(level);
            return Ok(Outcome::Refuted { steps });
            return Ok(Some(Near::HeadsAtAnIndexedFamily));
            return Ok(Some(Near::HeadsAtPathConstructors));
            return Ok(Went::On);
            role @ (Role::Copy { .. } | Role::Index { .. }) => role.clone(),
            role,
            Role::Field { position, path } => Role::Field {
            scrutinee: None,
            Side::Scrutinee => &mut self.scrutinee,
            Side::Scrutinee => self.q.equation.scrutinee.value,
            Side::Target => &mut self.target,
            Side::Target => self.q.equation.target.value,
            solved_whole,
            Some(case) => case.at,
            sort: s.sort(ty)?,
            steps.push(discharge::record(s, st, hand, &head, by)?);
            target: None,
            true => FieldNow::Spared(c.var),
            ty: self.q.equation.ty,
            v.bound.ty = witnessed.witness();
            v.role = Role::Argument;
            value,
            x: opened.bound,
            }
            },
            },
            };
            };
            };
        && let (field, []) = case.fields[*position].reach_mut(path)
        && let (Head::Con { .. }, Head::Con { .. }) = (target, scrutinee)
        &mut self,
        (_, Head::Con { fields, .. }) => refute::holds(s, fields, v, more_than_one, LAYERS),
        (Head::Con { fields, .. }, _) => refute::holds(s, fields, u, more_than_one, LAYERS),
        );
        *field = FieldNow::Opened(
        *known = Some(head.clone());
        .as_ref()
        .asked(within, s, by, &[v, u], hand.at)?
        .clone();
        .collect();
        .expect("the variable in hand is live (3.4)");
        .expect("what is opened is a variable")
        .filter(|case| case.node == q.equation.put_by)
        .iter()
        .map(|b| b.var)
        .position(stays.before())
        .then_some(Near::ACycleAtNoLiveVariable))
        .variable(x)
        .variables_that_stay_after(position)
        _ => Ok(false),
        all.push(witnessed);
        arose,
        Arose::Opening(path.clone())
        Arose::RecNode
        at,
        at_a_record: hand.at_a_record,
        check_the_state(s, &st, Rule::Lowering, hand.at)?;
        chosen: chosen.map(|x| st.told_of(x)),
        components.into_iter().map(Entry::Variable).collect(),
        components.push(Variable {
        constructor: case_of(st, &hand.q).map(|case| case.declared.cons[case.con].con),
        Elements::MoreThanOne(more) => more,
        Elements::NotAsked(of) => match discharge::one_element(s, st, hand, of)? {
        equation: hand.q.equation.clone(),
        Err((entry, no)) => {
        false => all().map(|label| (label, at)).collect(),
        false => position,
        goal_level = hand.known_goal_level.get();
        goal_level: Option<Lv<S>>,
        hand: &InHand<S>,
        if declared.indices > 0 {
        if declared.paths_in_the_signature {
        if let Entry::Variable(v) = &mut st.delta[position] {
        if let Entry::Variable(v) = entry
        if let Err(fault) = st.asked(checked, s, by, &[], at)? {
        if let Some(head) = known {
        if let Some(level) = self.known_goal_level.get() {
        if let Went::Refuted = take(s, &mut st, &mut hand, &mut steps)? {
        InHand {
        let as_they_stand = yeses.iter().cloned();
        let at = match case_of(st, &q) {
        let by = Asked::new(rule, Premise::Invariant);
        let by = Asked::new(rule, Premise::ValueHead);
        let checked = st.check(s);
        let declared = s.declared(*sort, hand.at);
        let declared = st.asked(declared, s, by, &[], hand.at)?;
        let earlier: Vec<V<S>> = components.iter().map(|c| c.bound.value).collect();
        let head = judge::value_head(s, value.value, &self.at);
        let head = Rc::new(st.asked(head, s, by, &[value], hand.at)?);
        let known = match side {
        let level = goal_level(s, st, self.at, rule)?;
        let mut hand = InHand::new(&st, q, goal_level, solved_whole);
        let of = Typed::a_type(yes.subject().ty());
        let part = |c: &Bound<S::T>| match spared {
        let parts = bounds
        let position = st
        let role = match &opened.role {
        let spared = matches!(field, FieldNow::Spared(_));
        let ty = s.tele_type(tele, &earlier)?;
        let value = hand.side(side);
        let value = match side {
        let witnessed = judge::witness(s, yes.clone(), client);
        let witnessed = match st.asked(witnessed, s, by, &[of], at)? {
        match st.label.form {
        near,
        None
        None => s.sort(st.goal),
        Ok(all) => Ok(all),
        Ok(head)
        Ok(level)
        OpeningParts {
        position,
        q: EquationAt<S::T>,
        return Err(no_record(s).into());
        return Ok(as_they_stand
        return Ok(Some(Near::TheSidesConvert));
        return Ok(Went::On);
        return Ok(Went::On);
        return Ok(Went::On);
        return Ok(Went::Refuted);
        rule: Rule,
        s: &mut S,
        said => said,
        Said::Apart(by) => {
        Said::No => solve::binder(s, st, hand, &mut sides, steps)?,
        Said::No => {}
        Said::Solved => return Ok(Went::On),
        scrutinee_head: ValueKind::from(&*scrutinee),
        self.known_goal_level.set(Some(level));
        self.q.q.var
        side: Side,
        Sides {
        solved_whole = hand.solved_whole;
        solved_whole: hand.solved_whole.clone(),
        solved_whole: Vec<WhyEntry<S::T>>,
        Some(sort) => Ok(sort),
        SortOf::Kan(level) => Ok(level),
        SortOf::Pretype => {
        split: hand.at,
        st.label.row_mut(slot).parts = Parts::Tuple(parts, labels(s, &fields, at));
        st: &State<S::T>,
        st: &State<T>,
        state: Box::new(st),
        stays,
        steps,
        steps.push(discharge::record(s, st, hand, &head, by)?);
        steps.push(discharge::record(s, st, hand, &head, by)?);
        steps.push(step);
        steps.push(step);
        target_head: ValueKind::from(&*target),
        true => Labels::places(),
        true => st.delta.len() - again.new.len(),
        ty_head: HeadKind::from(head),
        Typed {
        what_is_near(s, st, hand, head, &sides.at, &target, &scrutinee)?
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
        });
        },
        },
        };
        };
        };
        };
        };
        };
    (xi, st.copy_from(hand.var(), None, &[]))
    ) -> InHand<S> {
    ) -> Made<S, Rc<Head<T>>> {
    ))
    );
    // 2.6 is not asked at a data type or a universe: it goes without η at an empty type, neither has another, and 7.11 relies on
    // 7.1's never firing there.
    // 7.2a; and the rest of a longer record, whose parent chose. Neither side is read.
    // 7.2b. At a record type its no is stuck.
    // Binder's guard has asked both.
    // In a statement nothing leaves, and "binders for the fields are appended" (13.4, 6): they stand after all that
    // In a statement there is no witness: every name that a value can spell is bound in Λ (13.4, 8).
    // on to the steps that read a side (2.2's named exception).
    // stood, the dead x among it, and in front of the copies that the opening has just made.
    // T has more than one element, so a side's head form may be asked (2.3).
    // T's head form picks among the steps, and nothing is split, opened or recursed on at T: at none the equation goes
    // What is near is for the words, and is sought in the second run alone (18.2, 18.3).
    // Whoever opens x has asked that its type is a record type (8.1; 8.2: x has a component).
    /// A side of the equation, at T: T is homogeneous once the equation is in hand (7.0).
    /// A step has acted, and the first equation that now stands in Δ is in hand.
    /// and a head form is kept.)
    /// at an opening (8, "What it refuses").
    /// each run of [`equations`], by the first step that comes to this premise.
    /// G's level, from the free [`goal_level`], kept once it is known. The steps change G by
    /// G's level, once a step of this case has asked for it.
    /// It decides nothing: a refusal tells it, for its advice.
    /// q's own binder.
    /// q, its sides, T and its place. An opening (8.2) binds q again, and then this is read anew.
    /// Refute has closed the case.
    /// substitution alone, and no substitution changes a sort (15.1): so it is asked at most once in
    /// T's head form is a record type with one field or more; false until it has been asked. (An opening puts `⟨c̄⟩` for p in T,
    /// T, which has more than one element.
    /// The component's path, from the moment when 8.2 is at work: a refusal then says that it arose
    /// The head form of a side; `rule` is the step whose guard asks.
    /// The span of the split, or of the recursion node, that put the equation.
    /// The variables at record types that this run's equations have solved whole so far, each as it stood when it was solved.
    Arose, Ended, HeadKind, Invariant, Made, Near, Stuck, StuckAt, ValueKind, Why, WhyEntry,
    Ask, Asked, At, Bound, Client, Field, Hint, Lv, Premise, Rule, Segment, Sem, Side, SortOf,
    at: At<S>,
    at: At<S>,
    at: At<S>,
    at: At<S>,
    at: At<S>,
    at: At<S>,
    at: MoreThanOne<T>,
    at: StuckAt<S::T>,
    at_a_record: bool,
    by: Asked,
    by: Asked,
    CaseInHand, Entry, EquationAt, FieldNow, NodeKind, Parts, Role, State, Variable,
    chosen: Option<Var<S>>,
    chosen: Option<Var<S>>,
    client: Client,
    const LAYERS: usize = 8;
    debug_assert!(entries.len() == yeses.len());
    else {
    entries: &[Var<S>],
    Err(no_step(s, st, hand, &head, &mut sides)?)
    fields: &[Field<S>],
    fn goal_level(&self, s: &mut S, st: &State<S::T>, rule: Rule) -> Made<S, Lv<S>> {
    fn head<S: Sem<T = T>>(
    fn new(
    fn side(&self, side: Side) -> Typed<V<S>> {
    fn unasked(at: MoreThanOne<T>) -> Sides<T> {
    fn var(&self) -> Var<S> {
    for (k, f) in fields.iter().enumerate() {
    for (x, yes) in entries.iter().zip(yeses) {
    for entry in &mut st.delta {
    from: &Segment<S::T>,
    goal_level: Lv<S>,
    hand.at_a_record = discharge::has_fields(&head);
    hand: &InHand<S>,
    hand: &InHand<S>,
    hand: &InHand<S>,
    hand: &InHand<S>,
    hand: &mut InHand<S>,
    head: &TypeHead<S::T>,
    head: &TypeHead<S::T>,
    if cfg!(debug_assertions) {
    if let (Role::Field { position, path }, Some(case)) = (&opened.role, &mut st.case)
    if let (true, Some(slot)) = (slots, slot) {
    if let Some(by) = discharge::apart_by_its_place(st, &hand.q, &head) {
    if let Some(by) = discharge::apart_by_the_sides(s, st, hand, &head, &mut sides)? {
    if let Some(step) = heads::heads(s, st, hand, &head, &mut sides)? {
    if let Some(step) = refute::refute(s, st, hand, &head, &mut sides)? {
    if let TypeHead::Data { sort, .. } = head
    if st.asked(same, s, by, &[v, u], hand.at)?.is_ok() {
    if st.nothing_leaves() {
    in_hand: Var<S>,
    known_goal_level: Cell<Option<Lv<S>>>,
    let (head, elements) = st.asked(head, s, by, &[Typed::a_type(ty)], hand.at)?;
    let (mut goal_level, mut solved_whole) = (None, Vec::new());
    let (v, u) = (hand.side(Side::Target), hand.side(Side::Scrutinee));
    let again = st.asked(again, s, by, &[ty], at)?;
    let again = st.bind_again(s, vec![(x, tuple)], &[x], &xi, by);
    let all = || (fields.iter().enumerate()).map(|(k, f)| s.label_of(*f, k));
    let answer = judge::what_stays(s, st, in_hand, by, from);
    let arose = if let Some(path) = &hand.opening {
    let asked = Asked::new(by.rule, Premise::TypeHead);
    let at = StuckAt::NoStep {
    let bounds: Vec<Bound<S::T>> = components.iter().map(|c| c.bound).collect();
    let by = Asked::new(rule, Premise::GoalSort);
    let by = Asked::new(rule, Premise::Stays);
    let by = Asked::new(rule, Premise::Witness);
    let by = Asked::new(Rule::Heads, Premise::Guard);
    let by = Asked::new(Rule::OneElement, Premise::TypeHead);
    let components = components(s, &opened, &fields, &tele);
    let components = st.asked(components, s, by, &[ty], at)?;
    let entries: Vec<Var<S>> = st
    let Formed::Record { fields, tele, .. } = st.formed(s, ty.value, asked, at, no_record)?.0
    let goal = st.goal;
    let head = judge::type_head_or_none(s, ty);
    let level = goal_level(s, st, at, by.rule)?;
    let more_than_one = match elements {
    let mut all = Vec::new();
    let mut components: Vec<Variable<S::T>> = Vec::new();
    let mut sides = Sides::unasked(more_than_one);
    let mut steps = Vec::new();
    let near = if s.seeking() {
    let no_record = |s: &mut S| st.broken(s, Invariant::Telescope, at);
    let opened = st
    let position = match st.nothing_leaves() {
    let position = st
    let position = st.position(hand.var()).expect("q is live (3.4)");
    let position = st.position(x).expect("x is live (3.4)");
    let said = match solve::field(s, st, hand, &mut sides, steps)? {
    let same = judge::converts(s, v.value, u.value, v.ty);
    let scrutinee = sides.head(s, st, hand, Side::Scrutinee, Rule::Heads)?;
    let slot = st.label.slot_of(x);
    let sort = match st.goal_sort_of_a_statement() {
    let target = sides.head(s, st, hand, Side::Target, Rule::Heads)?;
    let tuple = s.tuple(ty.value, &values);
    let ty = hand.q.equation.ty;
    let ty = Typed::a_type(opened.bound.ty);
    let values: Vec<V<S>> = bounds.iter().map(|c| c.value).collect();
    let why = Why::Stuck(Box::new(Stuck {
    let within = match (target, scrutinee) {
    let xi = st.movable_after(position, &[]);
    let xi = st.movable_after(position, &[]);
    match all().enumerate().all(|(k, it)| it == FieldLabel::Place(k)) {
    match said {
    match st.asked(answer, s, by, &[], hand.at)? {
    match st.asked(sort, s, by, &[Typed::a_type(st.goal)], at)? {
    matches!(st.node(q.equation.put_by).kind, NodeKind::Rec(_))
    more_than_one: &MoreThanOne<S::T>,
    Ok(())
    Ok(())
    Ok(all)
    Ok(components)
    Ok(Opening::new(
    Ok(Outcome::Yes {
    Ok(st
    Ok(stuck(s, st, hand, None, at))
    On,
    open_knowing(s, st, x, stays, slots, by, at, level)
    opened: &Variable<S::T>,
    opening: Option<Vec<Field<S>>>,
    put_the_witnesses(s, st, at, &entries, stays.yeses(), Client::Stays, rule)?;
    put_the_witnesses_of_what_stays(s, st, at, &stays, by.rule)?;
    q: EquationAt<S::T>,
    Refuted,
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
    s: &mut S,
    s: &mut S,
    scrutinee: &Head<S::T>,
    scrutinee: Option<Rc<Head<T>>>,
    sides: &mut Sides<S::T>,
    slots: bool,
    slots: bool,
    solved_whole: Vec<WhyEntry<S::T>>,
    st.case
    st.case = None;
    st.insert(
    st.leaves_before(x, &Vec::from_iter(bounds.iter().map(|c| c.var)));
    st.refused(s, why, hand.at).into()
    st: &mut State<S::T>,
    st: &mut State<S::T>,
    st: &mut State<S::T>,
    st: &mut State<S::T>,
    st: &mut State<S::T>,
    st: &State<S::T>,
    st: &State<S::T>,
    st: &State<S::T>,
    st: &State<S::T>,
    st: &State<S::T>,
    stays: &AllStay<S::T>,
    stays: AllStay<S::T>,
    stays: AllStay<S::T>,
    steps: &mut Vec<Step<S::T>>,
    take_the_case_down(&mut st);
    target: &Head<S::T>,
    target: Option<Rc<Head<T>>>,
    Tele, TypeHead, Typed, Types, V, Var,
    tele: &Tele<S::T>,
    while let Some(q) = st.equation_in_hand() {
    x: Var<S>,
    x: Var<S>,
    yeses: &[LivesBefore<S::T>],
    {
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
    }
    }
    }
    }
    }
    }
    }
    }
    }
    } else if put_by_a_rec_node(st, &hand.q) {
    } else {
    } else {
    })
    }));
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
) -> Ask<Vec<Variable<S::T>>> {
) -> EndedOf<S> {
) -> Made<S, ()> {
) -> Made<S, ()> {
) -> Made<S, AllStay<S::T>> {
) -> Made<S, EndedOf<S>> {
) -> Made<S, Opening<S::T>> {
) -> Made<S, Opening<S::T>> {
) -> Made<S, Option<Near>> {
) -> Made<S, Vec<Witnessed<S::T>>> {
) -> Made<S, Went> {
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// 7.8: no step's guard said yes
// Copyright 2026 Anthropic PBC
// Premises that every step shares
// SPDX-License-Identifier: Apache-2.0
// What every step has in hand
//!
//!
//!
//!
//!
//! (7.2), under two guards: so Field and Binder are reached at a record type, and a variable there is solved by one J, whatever
//! **A guard's "no" passes to the next step; a premise's "no" is stuck** (7.0): the match is refused,
//! **An equation at a record type is solved whole where it can be.** Record is one step, with one term and one change of state
//! [`equations`] takes the equations that stand in Δ strictly left to right (7.0). Of the one in hand
//! and no later step and no other direction is tried. 7.11 argues for every pair of steps that the
//! changes the state by [`State::bind_again`]: what it binds again, Ξ, stands last (3.9, (iv)).
//! Each step that fires is made as a record of [`crate::deriv`] from the tokens of its premises, and
//! falling through is no choice; so a guard here asks exactly what its rule's guard names. Nothing is
//! it asks the steps in one fixed order, and the first whose guard says yes acts:
//! one kind of "no" of a premise that passes on (7.5, 7.6).
//! passed over, and nothing is asked again.
//! The equations, step by step (section 7); the opening in the equations (8.2).
//! the number of the record's fields. It is taken apart only at an opened place; where each side is shut, and so can become no
//! variable at any instance (2.3e); and where what was to live before the variable hangs past it at every instance, which is the
//! | Binder | 7.6, with 7.9 and 8.2 | `solve` |
//! | Field | 7.5, with 7.9 and 8.2 | `solve` |
//! | Heads | 7.7 | `heads` |
//! | One element | 7.1 | `discharge` |
//! | Record at an opened place | 7.2a, with 7.2 | `discharge` |
//! | Record by the sides | 7.2b, with 7.2 | `discharge` |
//! | Refute: conflict, cycle | 7.4 | `refute` |
//! | step | rule | where |
//! | Stuck | 7.8 | here |
//! |---|---|---|
///
///
/// "G is a Kan type" (15.4), a premise of every step; its level goes into the step's motive (9.5).
/// *refuted* gives the steps; *stuck* is a refusal (5.3, 7.8).
/// 15.2's premise: the type of every variable that stays after the variable in hand lives before it.
/// 18.3's `Near`, at `NoStep`: a head constructor on each side where the guards of 7.4 and 7.7 are
/// 3.9: "A debug build checks (i) to (iii) after every step": after a step of section 7, and after the change of state
/// 7.0's order, asked of the equation in hand.
/// 7.8: the match is refused. `chosen` is w or f, if one was chosen.
/// [`open`], G's level being known.
/// [`put_the_witnesses`] for all that stays after the variable in hand.
/// [`State::case`] taken down and the case's [`Role::Field`] entries reset to [`Role::Argument`];
/// arity) and 15.2's premise, with x in hand and under the copy of ALL that is movable after x:
/// at a case's start and at a `rec` node. `rule` is whose change it was.
/// at an opened place, Refute, Field, Binder, Heads, Record by the sides, Stuck. The new binders are made in the scope in which this
/// closed by the declaration; sides that convert (7.10); a cycle at no live variable of Δ (7.4).
/// components stand where x stood; everything goes through `[⟨c̄⟩/x]`; Ξ, every movable entry after
/// c̄: a fresh variable for each field, at its type over the earlier ones.
/// entry after q; ρ_q copies q and Ξ.
/// equations have none (11.7).
/// How a part of the equations ends, if not with what it was to make.
/// is called, so the caller builds *rest* there. *Yes* gives the state with no equation left, with
/// is run once the step's premises have all said yes, and decides nothing (17.2).
/// It is asked before a step's own premises (7.0). A "no" is stuck.
/// nothing is left out of an opening. Here G is asked to be a Kan type (15.4). Then x leaves Δ; the
/// ONE opening (8.1): the change of state and the record, for a tuple pattern in the tree (`slots`:
/// other" (3.7). A hypothesis, a `Below` argument, a reach's copy and an index variable keep their
/// roles: sections 11 and 12 read them beneath the case.
/// stead, those of a reach's copy or of an index variable are what it was (3.7). No node is recorded.
/// Takes the equations that stand in Δ, left to right, strictly and at once (7.0): One element, Record
/// The caller has asked what the text owes (that T's head form is a record type of the pattern's
/// The case in hand, if the equation is one of its own, or a part of one (3.7). A recursion node's
/// the components get slots, as parts of x's) and for the equations (8.2, where no pattern is
/// The equation in hand (7.0), with what a refusal tells of it (7.8).
/// The labels of a record type's fields, read on account of the text `at`; a tuple's, if they are the places in order (8.1).
/// The new binders are made in the scope in which this is called. `by` is the rule that opens, `at`
/// the text on whose account it does.
/// The two sides' head forms (2.3), each asked when a guard first names it, and once.
/// The witness's second and third clients (17.3): the type of an entry that keeps its place, while
/// What a step with q in hand binds again, and what its copy takes (7.0, 6.3): Ξ is every movable
/// What came of the equation in hand, if it was not stuck.
/// what it may still spell leaves Δ or is bound again, is put in the state as its witness (15.2). It
/// When no equation is left the case is no longer in hand, and its fields "are variables like any
/// Whether a `rec` node has put the equation, or that of which it is a part (11.7).
/// written, and x's slot only turns indirect).
/// x, is bound again and stands last. The components of an opened field are fields of the case in its
enum Went {
fn after_the_equation<S: Sem>(st: &State<S::T>, hand: &InHand<S>) -> (Vec<Var<S>>, Segment<S::T>) {
fn case_of<'a, T: Types>(st: &'a State<T>, q: &EquationAt<T>) -> Option<&'a CaseInHand<T>> {
fn components<S: Sem>(
fn goal_level<S: Sem>(s: &mut S, st: &State<S::T>, at: At<S>, rule: Rule) -> Made<S, Lv<S>> {
fn no_step<S: Sem>(
fn open_knowing<S: Sem>(
fn put_by_a_rec_node<T: Types>(st: &State<T>, q: &EquationAt<T>) -> bool {
fn stuck<S: Sem>(
fn take<S: Sem>(
fn take_the_case_down<T: Types>(st: &mut State<T>) {
fn what_is_near<S: Sem>(
fn what_stays<S: Sem>(
impl<S: Sem> InHand<S> {
impl<T: Types> Sides<T> {
mod discharge;
mod heads;
mod refute;
mod solve;
mod tests;
pub fn equations<S: Sem>(s: &mut S, mut st: State<S::T>) -> Made<S, Outcome<S::T>> {
pub fn open<S: Sem>(
pub(crate) fn check_the_state<S: Sem>(
pub(crate) fn labels<S: Sem>(s: &S, fields: &[Field<S>], at: At<S>) -> Labels<S::T> {
pub(crate) fn put_the_witnesses<S: Sem>(
pub(crate) fn put_the_witnesses_of_what_stays<S: Sem>(
struct InHand<S: Sem> {
struct Sides<T: Types> {
type EndedOf<S> = Ended<<S as Sem>::T, <S as Sem>::Here>;
use crate::deriv::{Frame, Opening, OpeningParts, Outcome, Step};
use crate::judge::{self, AllStay, Elements, Formed, Head, LivesBefore, MoreThanOne, Witnessed};
use crate::sem::{
use crate::state::{
use crate::text::{FieldLabel, Form, Labels, PatStep};
use crate::why::{
use solve::Said;
use std::cell::Cell;
use std::rc::Rc;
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
}
}
}
};
};
};
