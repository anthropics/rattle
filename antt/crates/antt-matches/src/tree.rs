










































                    .chain(place.path.iter().copied())
                    .collect();
                    .into_iter()
                    .is_ok();
                    .scope(|s| make(s, f, st.clone(), next, none.0, none.1))
                    alive.constrain(slot, named.pat.clone(), place(slot));
                    let part = (labels.part_or_rest(parts, step)).expect("it fits the type (8.1)");
                    let part = part.cloned().unwrap_or(Pat::blank(*at));
                    self.constrain(component, part, place.then(step));
                    up = met[k].2;
                .clauses
                .collect(),
                .flat_map(|c| c.calls.iter().map(|call| call.id))
                .iter()
                // binder that some clause names.
                // The translation has refused a name that no binder has, and 3.8 has brought in every
                _ => (place, None),
                admitted = s
                alive.constrain(slot, pat.clone(), place(slot));
                faces::check_each(s, &start, &root, tree, at)?
                for (step, component) in label.row(slot).parts.steps() {
                if let Some(slot) = binder.and_then(column_of) {
                let at = f.clauses.first().map_or(f.at, |clause| clause.at);
                let beneath = over_the_root(s, &root[1..], tree);
                let binder = named.positions.first().copied().flatten();
                let column = columns.iter().position(|c| *c == slot);
                let dims: Vec<_> = c.dims.iter().map(|dim| dim.0).collect();
                let field = PatStep::Con(c, place.column);
                let mut up = Some(next);
                let next = Next::Absurd { y, at };
                let none = (Vec::new(), Unserved::default());
                met.push((place.then(step), part, Some(next)));
                name: Some(name), ..
                one.ends(s, (f, &st), &unserved, Rule::AbsurdSplit)?;
                Parts::Con(c, _) => (place, Some(c)),
                PatPlace::column(column.expect("the slot is a column's"))
                place.column = 0;
                place.path = [field]
                return;
                return;
                s.ext_lam(&dims, tree)
                s.is_empty(st.told_of(y));
                s.let_in(x.bound.var, ty, value, beneath)
                while let Some(k) = up.filter(|k| wanted.insert(*k)) {
                }
                }
                }
            "clause {} of an admitted match came to {ends} leaves",
            (Some((ty, value)), Some(Entry::Variable(x))) => {
            (Some(at), unserved)
            (st.root_bound_from, st.step_names) = (at_the_root, in_a_step);
            + size_of::<(PatPlace<T>, Slot)>() * self.places.len()
            + size_of::<(PatVar, Slot)>() * (self.names.len() + self.hypotheses.len())
            + size_of::<(Slot, Pat<T>, PatPlace<T>)>() * self.open.len()
            + size_of::<(T::At, Slot)>() * self.blanks.len()
            + size_of::<PatPlace<T>>() * self.met.len()
            + size_of::<Slot>() * self.copied.len()
            .chain(self.blanks.iter().map(|(_, slot)| *slot))
            .collect()
            .collect(),
            .collect();
            .collect();
            .collect();
            .copied()
            .extend(sent.into_iter().map(|(_, pat, place)| (own, pat, place)));
            .extend(taken.iter().map(|(.., place)| place.clone()));
            .filter(move |(at, ..)| *at == slot)
            .filter(|&slot| !st.label.row(slot).implicit)
            .filter(|(_, slot)| !placed.contains(slot))
            .filter(|(k, _)| wanted.contains(k))
            .filter(|call| !served(call))
            .find(|(above, slot)| self.copied.contains(slot) && rec::at_or_beneath(place, above));
            .into_iter()
            .into_iter()
            .into_iter()
            .iter()
            .iter()
            .map(|(_, (place, slot, _))| match label.row(slot).parts {
            .map(|(_, pat, _)| pat)
            .map(|(_, pat, place)| (pat, place))
            .map(|(k, slot)| (PatPlace::column(k), *slot));
            .map(|(place, slot)| (place, slot, None))
            .partition(|(at, pat, _)| *at == slot && is_con(pat));
            .partition(|(at, pat, _)| *at == slot && which(pat));
            // (a column's place is its number among the columns, implicit ones counted: 11.1)
            // (with no index there is no equation that could refute a case)
            // 13.3, 6: the clause is walked to its empty split, and states nothing.
            // dimension that the rider brought in, is a Π at 𝕀 (14.1 (c), 15.4).
            // own boundary is an extension type (14.1 (b)); a dimension argument, and a
            // The declared type says which of the two abstractions over a dimension it is: a goal's
            _ => over_the_root(s, &root[..bound_from.get()], tree),
            _ => self.case_of.map(|(c, _)| c),
            _ if !self.copied.contains(&slot) => None,
            alive
            blanks: Vec::new(),
            case_of: None,
            clause,
            column::first_match(s, f, &st, &mut alive)?;
            column::next(s, f, &st, &alive)?
            copied: Vec::new(),
            covers.extend((!written).then(|| (PatPlace::column(0), Some(c))));
            else {
            ends == 1 || copied,
            Entry::Cube(c) => c.dims.iter().rev().fold(tree, |t, dim| s.lam(dim.0, t)),
            Entry::Cube(c) if matches!(c.origin, CubeOrigin::Goal) => {
            Entry::Variable(v) => s.lam(v.bound.var, tree),
            field, hypothesis, ..
            finish(s, stop, asking, Label::empty(form), f.at).into()
            for (place, _) in &mut covers {
            for (slot, pat) in explicit().zip(&clause.explicit) {
            for (step, part) in parts.filter(|p| !placed.contains(&p.1)) {
            for named in &clause.named {
            for one in &alive {
            hypotheses: Vec::new(),
            if admitted {
            if indices.is_empty() && s.declared(sort, at).is_ok_and(|x| !x.cons.is_empty()) {
            if let Pat::Tuple { parts, labels, at } = &pat {
            if self.copied.contains(&slot) {
            let asking = Asking::of(Asked::new(Rule::Root, Premise::Guard), Vec::new());
            let at = clause.at;
            let clause = clause_at(f, one.clause);
            let mut admitted = false;
            let mut alive = Alive::new(clause.id);
            let Ok((TypeHead::Data { sort, indices, .. }, _)) = judge::type_head_or_none(s, ty)
            let parts = label.row(slot).parts.steps();
            let place = |slot: Slot| {
            let subtree = with_its_recursion_node(s, f, st, next, alive, unserved)?;
            let ty = st.variable(y).expect("a live variable").bound.ty;
            let unserved = less(unserved, &at);
            let unserved = less(unserved, &at);
            met: Vec::new(),
            names: Vec::new(),
            next += 1;
            None => node(s, f, st, alive, unserved)?,
            None => tree,
            one.clause.0
            open: Vec::new(),
            own: f
            Parts::Con(c, _) => Some(c),
            pat = (**field).clone();
            Pat::Blank { at, .. } => self.blanks.push((*at, slot)),
            Pat::Con { .. } | Pat::Tuple { .. } => self.open.push((slot, pat, place)),
            Pat::Dimension { name: None, .. } => {}
            Pat::Variable { name, .. }
            Pat::WithHypothesis { .. } => unreachable!("the loop has taken them off"),
            places: Vec::new(),
            pools: Vec::new(),
            return Err(Label::empty(form).refused(s, Why::CoversNothing { clause }, at));
            return Err(rec::left_at_a_leaf(s, f, st, unserved).into());
            return Ok(faces::applied(s, &into, subtree));
            return rec::node(s, f, st, y, at, alive, unserved);
            return Vec::new();
            s.in_a_trial(|s| {
            seek_the_empty_arguments(s, f, st, at);
            self.hypotheses.extend(hypothesis.map(|h| (h, slot)));
            Some(next) => make(s, f, st, next, alive, unserved)?,
            Some(start) => {
            split::split(s, f, st, x, at, ind, alive, unserved)
            split::split(s, f, st, y, at, ind, Vec::new(), unserved)
            st.root_bound_from = at_the_root;
            st.root_bound_from = Some(bound_from.clone());
            statement::absurd(s, f, &st, &alive)?;
            tally: Rc::default(),
            under_a_motive: None,
            | Pat::Dimension {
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
            } => self.names.push((*name, slot)),
            })
            });
            };
            };
        !self.copied.is_empty()
        &mut self,
        &self,
        (f, st): (&Function<T>, &State<T>),
        );
        .collect()
        .collect();
        .expect("a clause alive is one of the function's clauses")
        .filter(|y| !st.is_dead(*y) && st.label.slot_of(*y).is_some())
        .filter(|y| st.variable(*y).is_some())?;
        .filter_map(Entry::as_variable)
        .find(|c| c.id == id)
        .find(|pat| which(pat))
        .flat_map(|a| a.open_at(slot))
        .iter()
        .iter()
        .iter()
        .label
        .map(Pat::at)
        .map(|clause| {
        .map(|v| v.bound.var)
        .own
        .row(last)
        // (a case of an absurd split is written out: its author has said that no constructor fits, and one does)
        // (Not under a cube with a face: there the tree's term is held to the faces as it stands, over all of Δ.)
        // 11.3, 6: a call still in S is refused. Only `unserved.own` is tested: the calls
        // 11.3: "at the root, every call of the function".
        // 4.7, row 6: "w is opened along π (8.1, as a node of the tree)". One layer is opened here;
        // 4.8: "a split of y (5.1) with no case written". The absurd clause ends here.
        // 9.4: if the root's node is a split, it binds its eliminator by a `let`, and what stands from its reach on beneath that.
        // An `ind` node is N's own split (11.4), and the search was told that N is none.
        // each slot beneath those, with the position of the one above it
        // node leaves: 4.7, the column and the search are made anew there (11.3, 5).
        // of a pool (11.3) stand in other clauses too, and are refused at their own leaves.
        // the node beneath meets the constraint again, at the component or at a shorter path on it.
        // The node stands above this one. Beneath it [`node`] is called again, at the state that the
        _ => rec::place(s, f, &st, split_variable, &alive, &unserved)?,
        above.map_or(place, |(above, _)| above)
        absurd,
        Alive {
        assert!(
        at: clause(f, id).at,
        columns
        columns.get(binder - constraints).copied()
        covers
        Ended::Stopped(stop) => {
        every_clause_has_its_leaf(s, form, f, &clauses)?;
        faces::inside_a_cube(s, &st, y, at)?;
        faces::out_of_the_cube(s, &mut st, x, at)?;
        faces::out_of_the_cube(s, &mut st, y, at)?;
        false => unserved,
        for (pat, place) in self.take(slot, is_tuple) {
        id,
        if !absurd {
        if !self.is_a_copy() {
        if !unserved.own.is_empty() {
        if copied && ends == 0 {
        if form == Form::Clauses && !faces::any_has_a_face(&root) {
        if let Some((c, written)) = self.case_of {
        if let Some(into) = faces::absurd_subtree(s, f, &mut st, &clauses, x, at)? {
        let (ends, copied) = (one.tally.ends.get(), one.tally.was_copied.get());
        let (mut wanted, mut next) = (HashSet::new(), 0);
        let (sent, kept): (Vec<_>, Vec<_>) = std::mem::take(&mut self.open)
        let (taken, kept): (Vec<_>, Vec<_>) = std::mem::take(&mut self.open)
        let above = (self.places.iter())
        let alive = at_the_root(&st, f);
        let at = clause(f, self.clause).at;
        let bound_from = Rc::new(Cell::new(root.len()));
        let calls = elim::names_that_are_calls(s, f, st, self)?;
        let case = st.refused(s, why(), at);
        let clauses = alive.clone();
        let clauses: Vec<ClauseId> = alive.iter().map(|a| a.clause).collect();
        let constraints = constraints.filter(|p| **p == Plicity::Constraint).count();
        let constraints = f.binders.iter().take(binder);
        let covers = self.covers(&st.label);
        let mut covers: Vec<_> = (met.into_iter().enumerate())
        let mut met: Vec<(PatPlace<T>, Slot, Option<usize>)> = (written.chain(unwritten))
        let mut st = State::initial(s, form, f)?;
        let placed: HashSet<Slot> = self.places.iter().map(|(_, slot)| *slot).collect();
        let root = st.delta.clone();
        let solved: HashSet<Slot> = (self.names.iter().map(|(_, slot)| *slot))
        let start = faces::any_has_a_face(&root).then(|| st.copied(s));
        let takes = s.takes_the_case(self.clause, &covers);
        let tree = match no_case(&st, f) {
        let tree = match start {
        let unserved = Unserved {
        let unwritten = (label.columns.iter().enumerate())
        let written = (self.places.iter().filter(|(_, slot)| solved.contains(slot))).cloned();
        match &pat {
        match label.row(slot).parts {
        Next::Absurd { y, at } => {
        Next::Leaf(_) => Placed::Nothing,
        Next::Leaf(one) => leaf::leaf(s, f, st, &one, &unserved),
        Next::Open { .. } | Next::Leaf(_) => None,
        Next::Open { x, at } => open::open(s, f, st, x, at, alive, unserved),
        Next::Split { x, .. } | Next::Absurd { y: x, .. } => Some(*x),
        Next::Split { x, at } => {
        None => {
        Ok((calls, covers))
        Ok(match (first, root.first()) {
        own: (unserved.own.into_iter())
        placed = rec::place(s, f, &st, split_variable, &alive, &unserved)?;
        Placed::Ind(at) => {
        Placed::InsideACube(..) => unreachable!("the loop above has moved it"),
        Placed::Nothing => (None, unserved),
        Placed::Rec { y, at } => {
        pools: unserved.pools,
        refused => refused,
        rule: Rule,
        s.apart(|s| {
        s.is_missing(case);
        s: &mut S,
        self.copied.push(slot);
        self.met
        self.open
        self.open
        self.open = kept;
        self.open = kept;
        self.places.push((place.clone(), slot));
        self.tally = other.tally.clone();
        self.tally.ends.set(self.tally.ends.get() + 1);
        self.tally.was_copied.set(true);
        size_of::<Alive<T>>()
        slot: Slot,
        Some((x, at)) => Next::Open { x, at },
        st.asked(takes, s, Asked::new(rule, Premise::Body), &[], at)?;
        state: st.told(),
        taken
        tree = match entry {
        true => calls_beneath(f, &alive, &unserved),
        unserved: &Unserved,
        which: impl Fn(&Pat<T>) -> bool,
        while let Pat::WithHypothesis {
        while let Some((place, slot, _)) = met.get(next).cloned() {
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
        } = &pat
        })
        })
        });
        };
        };
        };
        };
    ) -> Made<S, (Vec<LeafName<T>>, Covers<T>)> {
    ) -> Vec<(Pat<T>, PatPlace<T>)> {
    // (a trial makes a node of the tree)
    // (each round takes a variable out from behind the cube)
    // (whatever this node is, no node beneath it is the root's)
    // 14.6: a split of an absurd subtree with a cube with a face before it is compiled at the
    // A `[φ]` binder is no column (3.8), so a binder's column is its position less those before it.
    // At a leaf, in the one clause alive no live variable's pattern holds a constructor, so none of its
    // call: a later candidate is never taken at a leaf (11.3, "Beneath a split at a higher inductive type").
    // calls descends at one (11.2), and they give no candidate to ask after (11.3, 1). Nor does a pool's
    // cubes' own type, and its term is applied to what stood there. That goes round the recursion
    // node too, if one is put above this node.
    // The tree goes as deep as the patterns nest.
    /// 4.7, row 5: the constructor patterns at `slot` go on to `own`, the own slot of the variable that
    /// 5 and 6 can send a second there (4.6).
    /// 8.1; 4.7, row 1: its tuples and record's patterns at `slot` hand their parts to the slots of the components.
    /// [`crate::sem::Leaf::covers`].
    /// [`crate::sem::LeafName::catches`], of the name at `slot`.
    /// `slot`'s value IS. They are not taken yet: the split of that variable takes them.
    /// A new constraint `slot /? pat` (4.2). One whose pattern is a variable or a blank is solved at
    /// About how many bytes a copy of it holds ([`Sem::holds`]). The patterns and the places' paths are shared.
    /// constraint on to another variable's slot.
    /// Every place of the clause's patterns that has been given a slot so far, a name's and a blank's
    /// field r (12.4). A function's clause has none (4.1).
    /// for all the cases of that constructor, in which a case notes [`Alive::met`] when it comes to its leaf. What is
    /// From now on it counts with `other`, the same clause in another tree.
    /// here, whatever its body is. Returns the names that are calls (12.4), and what the clause covers.
    /// How many leaves or absurd splits it has come to.
    /// Notes that the clause goes to every case of the split at `slot` (4.6).
    /// once: the variable's slot is `slot`. A `(r → h)` is taken off first: its h, if it names one, goes
    /// One for the clause on all paths. See [`every_clause_has_its_leaf`].
    /// p in the clause's own text (11.1). The slot does not tell that place: 4.7's rows 5 and 6 send a
    /// patterns, each with its place in the text. The tree has now met those places ([`Alive::met`]).
    /// stated of such a case is the constructor's method, once that is made (13.11).
    /// statement of a clause takes from the tree (13.3, 2).
    /// Takes out the unsolved constraints at `slot` whose pattern `which` picks, and gives their
    /// text has the pattern.
    /// The clause has come to its leaf, or to the absurd split that it asks for, at the state `st`. What its left side owes is asked
    /// The clause with no constraint yet.
    /// The hypotheses that a case of a local `elim` names, `(r → h)`: each h with the slot of its
    /// The patterns of the unsolved constraints at `slot`. Most often there is at most one; 4.7's rows
    /// The place at which a call of the clause is read for `place` (11.2): beneath a name at which the clause was copied, that name's.
    /// The places of the clause's constructor and tuple patterns, in the order in which the tree has taken
    /// The slots above at whose split the clause had no pattern, and went to every case (4.6).
    /// The solved ones that bind a name: each pattern variable with its slot (9.7 reads it there).
    /// The solved ones whose pattern is a blank: each blank's place with its slot. For [`crate::sem::Leaf::blanks`] alone.
    /// The unsolved constraints `s /? p`: a slot against a constructor or tuple pattern, with the place of
    /// them: at a split (4.6), at an opening (8.1), at 4.7's rows 1 and 3. It is the one thing that the
    /// to `hypotheses` with `slot`, and r is the pattern constrained (12.4). `place` is where the clause's
    /// too, with that slot (13.2): where the label has the place's present value. Section 13 reads it.
    /// Under a written motive: the constructor whose fields are the columns, and whether the case writes it.
    /// Where the clause is a case under a written motive (12.1), whose columns are its constructor's fields: the list, one
    /// Whether it has gone to every case of some split.
    /// Whether the clause may be alive on another path too. Then to be dropped here does not refuse it (4.9).
    /// Which clause.
    absurd: bool,
    alive
    alive: &[Alive<T>],
    alive: Vec<Alive<S::T>>,
    alive: Vec<Alive<S::T>>,
    at: crate::sem::At<S>,
    at: crate::sem::At<S>,
    blanks,
    CallId, Clause, ClauseId, Form, Function, Pat, PatPlace, PatStep, PatVar, Plicity, Unserved,
    case_of,
    clause,
    ClauseAt {
    column::without_the_copies_behind_a_match(&mut alive);
    copied,
    crate::rec::together(s, block)
    ends: Cell<u32>,
    f.clauses
    f.clauses
    f: &Function<S::T>,
    f: &Function<S::T>,
    f: &Function<S::T>,
    f: &Function<S::T>,
    f: &Function<S::T>,
    f: &Function<S::T>,
    f: &Function<S::T>,
    first: Option<(Tm<S>, Tm<S>)>,
    fn covers(&self, label: &Label<T>) -> Covers<T> {
    fn ends<S: Sem<T = T>>(
    for entry in root.iter().rev() {
    for one in root {
    for y in nameable {
    form: Form,
    form: Form,
    held_to_the_grammar(s, form, f)?;
    hypotheses,
    if let Next::Split { x, at } | Next::Absurd { y: x, at } = next {
    if s.seeking() {
    let (at_the_root, in_a_step) = (st.root_bound_from.take(), st.step_names.take());
    let (ind, unserved) = match placed {
    let before = alive.len();
    let column_of = |binder: usize| {
    let columns = &st.label.columns;
    let explicit = || {
    let last = *st.label.columns.last().filter(|_| f.clauses.is_empty())?;
    let made = s.scope(|s| {
    let mut placed = match &next {
    let nameable: Vec<_> = (st.delta.iter())
    let next = match indirect::indirect(s, f, &mut st, &mut alive)? {
    let served = |call: &CallId| served_among(&node.serves, *call).is_some();
    let split_variable = match &next {
    let unserved = match alive.len() < before {
    let why = || crate::why::Why::MissingCase {
    let y = st
    made.map_err(|ended| match ended {
    make(s, f, st, next, alive, unserved)
    match next {
    matches!(pat, Pat::Con { .. })
    matches!(pat, Pat::Tuple { .. })
    matches!(pat, Pat::Tuple { labels, .. } if labels.written().is_some())
    matches!(pat, Pat::Tuple { parts, .. } if parts.is_empty() && !is_labeled(pat))
    met,
    mut alive: Vec<Alive<S::T>>,
    mut st: State<S::T>,
    mut st: State<S::T>,
    mut st: State<S::T>,
    names,
    next: Next<S::T>,
    next: Next<S::T>,
    Ok(())
    open,
    places,
    pub blanks: Vec<(T::At, Slot)>,
    pub case_of: Option<(T::Con, bool)>,
    pub clause: ClauseId,
    pub copied: Vec<Slot>,
    pub fn constrain(&mut self, slot: Slot, mut pat: Pat<T>, place: PatPlace<T>) {
    pub fn new(clause: ClauseId) -> Alive<T> {
    pub fn open_at(&self, slot: Slot) -> impl Iterator<Item = &Pat<T>> {
    pub hypotheses: Vec<(PatVar, Slot)>,
    pub met: Vec<PatPlace<T>>,
    pub names: Vec<(PatVar, Slot)>,
    pub open: Vec<(Slot, Pat<T>, PatPlace<T>)>,
    pub places: Vec<(PatPlace<T>, Slot)>,
    pub under_a_motive: Option<Orders<T>>,
    pub(crate) fn catches(&self, label: &Label<T>, slot: Slot) -> Option<T::Con> {
    pub(crate) fn counts_with(&mut self, other: &Alive<T>) {
    pub(crate) fn hand_on_the_parts(&mut self, label: &Label<T>, slot: Slot) {
    pub(crate) fn is_a_copy(&self) -> bool {
    pub(crate) fn is_copied_at(&mut self, slot: Slot) {
    pub(crate) fn reads_at<'a>(&'a self, place: &'a PatPlace<T>) -> &'a PatPlace<T> {
    pub(crate) fn send_on(&mut self, slot: Slot, own: Slot) {
    pub(crate) fn take(
    pub(crate) fn weight(&self) -> usize {
    root: &[Alive<S::T>],
    s.probe_stack();
    s.probe_stack();
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    slot: Slot,
    Some(Next::Absurd { y, at: f.at })
    st.refused(s, why(), at)
    st: &State<S::T>,
    st: &State<S::T>,
    tally
    tally: Rc<Tally>,
    tree
    under_a_motive,
    Unserved {
    unserved: Unserved,
    unserved: Unserved,
    unserved: Unserved,
    was_copied: Cell<bool>,
    which: impl Fn(&Pat<T>) -> bool,
    while let Placed::InsideACube(y, at) = placed {
    whole(s, Form::Clauses, f)
    whole_at(s, form, f, None)
    with_its_recursion_node(s, f, st, next, alive, unserved)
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
#[cfg(test)]
#[cfg(test)]
#[derive(Default)]
) -> crate::why::FailedOf<S> {
) -> Made<S, Tm<S>> {
) -> Made<S, Tm<S>> {
) -> Made<S, Tm<S>> {
) -> Made<S, Tm<S>> {
) -> Option<T::At> {
) -> Result<(), FailedOf<S>> {
) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//!
//! **The order at a node** (11.3): 4.7 is applied to every constraint at an indirect slot; 4.4, 4.5
//! **The order of the clauses counts only where they overlap** (4.4, 4.5): there the first match wins. 4.7 and 4.5 go
//! **Who owns what.** A [`State`] goes by value down the recursion, and so does the list of clauses
//! `cases` (4.6, 18.7, 4.8's missing case, 4.9), `open` (8.1), `leaf` (9.7).
//! alive; a node hands each of its cases its own. Every function that makes a part of the tree gives
//! and 4.8 say what the node is; [`crate::rec::place`] says which recursion node stands above it, or
//! back the part's emitted term, as [`Made`]: the variables that it bound are alive only while it
//! Left-hand sides, splits, first match, coverage (section 4); a tuple pattern's opening (8.1); a leaf (9.7).
//! of the variable that the text has named (4.5, 5.1, 8.1), and the head form of a slot's value (4.7).
//! runs (19.4, `scope`), so there is no finished tree to emit from afterward.
//! slot by slot, in the order of columns, and treat at each slot all the clauses alive at once.
//! that it is one; then the node is made. There is one pass, and no answer starts another (4.10).
//! The files under `tree/`: `grammar` (4.1), `indirect` (4.7), `column` (4.4, 4.5, 4.8's absurd clause),
//! The tree's shape comes from the clauses' text. Two judgments are asked: the head form of the type
///
///
///
///
/// (12.3: `let x : T = e in N[x]`).
/// ([`Sem::in_a_trial`]): it ends at the first case that is not refuted, tells of none, and holds no trial itself.
/// **The rules make no such search** (4.8; 21.2.17), and nothing here reaches them. Each trial runs apart ([`Sem::apart`]):
/// 4.8's refusal of a case that no clause reaches, at the state `st`. In the second run of a refused declaration it is first
/// [`make`], at the goal at which the node is to be made.
/// [`Sem::seeking`]). `st` is the state at a case that no clause reaches, so the match is refused already. For each live
/// [`State::initial`], has the tree made by [`node`], and binds the root's telescope round it:
/// [`whole`]; with `first`, a type and a term of it, the root's first entry is bound by `let` at that term and not by a λ
/// `slot`: the text by which a node or a refusal at that slot is named.
/// `unserved` is 11.3's S.
/// `λ Δ. tree`, Δᵍ included (15.4).
/// `λ Δ. tree`: a root's telescope, as 3.8 made it, bound round the term of its tree, Δᵍ included (15.4).
/// A clause alive at a node, with its constraints (4.2).
/// A clause as a refusal names it.
/// A clause that was copied and came to no leaf or absurd split is refused (4.9).
/// A local `elim` with no case at all, `elim [ ]` or `elim e [ ]`: 12.2's rule is a split of x, the last
/// A node of the tree at a state (4.3): a leaf (4.4, 9.7), a split ([`crate::split::split`]), an
/// A record's pattern (8.1).
/// A stop that no rule beneath has settled is settled here, with the root for its rule (19.7).
/// and whatever drops it refuses the match. Another count is a fault of this crate's that nothing downstream would
/// Any other clause has come to exactly one: it goes to one case of a split (4.6) and into an opening's one case (8.1),
/// binder that the translation found for the name; an implicit that is not written is a blank (4.1).
/// case of which must be refuted (4.8). A function has at least one clause (4.1).
/// catch: the term would be well typed, and the clause's body never read. Hence a panic in every build.
/// column, whatever the cases are, and with none written it is a split "with no case written", every
/// explicit pattern stands at its explicit column, in order; `{x}` or `{x = p}` at the column of the
/// For each case that has come to its leaf, the places of its constructor and tuple patterns in the order in which the tree
/// For the words of 4.8's missing case alone, in the second run of a refused declaration (18.2; the caller has asked
/// is this section's too (4.7, 12.2, 12.5). It holds the text to 4.1, makes 3.8's state by
/// It gives back the term of the subtree, of type G over Γ , Δ.
/// node takes nothing out" of it, and what later nodes serve [`crate::rec`] takes out itself, from the nodes'
/// opening (8.1), an absurd split (4.8). The order of its steps is in the module's doc (11.3).
/// order.
/// records.
/// S less the calls that a node serves: "They leave S" (11.3, 4). A pool stays as it was made: "an earlier
/// so that the refusal can say the whole clause, `f zero i = elim i [ ]`.
/// split of it is tried, on a copy of the state, and one that is admitted is told to the implementation ([`Sem::is_empty`]),
/// That the match has lost no clause. It is asked of `root`, the clauses as they stood at the root, once the tree is made.
/// The clause of that number.
/// The clauses at the root (4.2): every clause is alive, with one constraint for each argument. An
/// The functions of a `mutual` block, compiled together (11.9): one term for each, in the block's
/// The node that `next` names, with the recursion node that 11.3 puts above it, if any.
/// The span of the first pattern that `which` picks among the clauses' unsolved constraints at
/// The tuple of no part (8.1).
/// The whole match (4.1 to 4.10): the crate's entry point for a function's clauses.
/// The whole match, of a function's clauses or of the cases of a local `elim`'s λ form, whose tree
/// told to the implementation, with what was sought for its words ([`seek_the_empty_arguments`], [`Sem::is_missing`]).
/// took them ([`Alive::under_a_motive`]).
/// variable that a clause could name (its slot is direct, 4.8) and whose type can be empty, in Δ's order, once: an absurd
/// What has become of a clause so far.
/// what stops in it does not stop the match (19.7), and nothing comes out of it. And it runs as a first run would
clone_struct!(Alive {
fn clause_at<T: Types>(f: &Function<T>, id: ClauseId) -> ClauseAt<T> {
fn first_at<T: Types>(
fn less<T: Types>(unserved: Unserved, node: &NodeAt<T>) -> Unserved {
fn make<S: Sem>(
fn missing<S: Sem>(
fn no_case<T: Types>(st: &State<T>, f: &Function<T>) -> Option<Next<T>> {
fn seek_the_empty_arguments<S: Sem>(
fn with_its_recursion_node<S: Sem>(
impl<T: Types> Alive<T> {
mod cases;
mod column;
mod grammar;
mod indirect;
mod leaf;
mod open;
mod tests;
mod texts;
pub fn at_the_root<T: Types>(st: &State<T>, f: &Function<T>) -> Vec<Alive<T>> {
pub fn compile<S: Sem>(s: &mut S, f: &Function<S::T>) -> Made<S, Tm<S>> {
pub fn compile_block<S: Sem>(s: &mut S, block: &[Function<S::T>]) -> Made<S, Vec<Tm<S>>> {
pub fn every_clause_has_its_leaf<S: Sem>(
pub fn node<S: Sem>(
pub fn over_the_root<S: Sem>(s: &mut S, root: &[Entry<S::T>], mut tree: Tm<S>) -> Tm<S> {
pub fn whole<S: Sem>(s: &mut S, form: Form, f: &Function<S::T>) -> Made<S, Tm<S>> {
pub fn whole_at<S: Sem>(
pub struct Alive<T: Types> {
pub struct Tally {
pub type Orders<T> = Rc<RefCell<Vec<(ClauseId, Vec<PatPlace<T>>)>>>;
pub use cases::{beneath, calls_beneath, sort, spread};
pub use grammar::held_to_the_grammar;
pub(crate) fn clause<T: Types>(f: &Function<T>, id: ClauseId) -> &Clause<T> {
pub(crate) fn has_no_part<T: Types>(pat: &Pat<T>) -> bool {
pub(crate) fn is_con<T: Types>(pat: &Pat<T>) -> bool {
pub(crate) fn is_labeled<T: Types>(pat: &Pat<T>) -> bool {
pub(crate) fn is_tuple<T: Types>(pat: &Pat<T>) -> bool {
pub(crate) use cases::held_to_the_declaration;
pub(crate) use indirect::indirect;
pub(crate) use open::held_to_the_fields;
use column::Next;
use crate::deriv::NodeAt;
use crate::elim;
use crate::faces;
use crate::judge;
use crate::rec::{self, Placed};
use crate::sem::{Asked, Covers, LeafName, Premise, Rule, Sem, Tm, TypeHead, Types};
use crate::split;
use crate::state::{CubeOrigin, Entry, Label, Parts, Slot, State, served_among};
use crate::statement;
use crate::stop::{Asking, finish};
use crate::text::{
use crate::why::{ClauseAt, Ended, FailedOf, Made, Why};
use std::cell::{Cell, RefCell};
use std::collections::HashSet;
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
}
});
};
