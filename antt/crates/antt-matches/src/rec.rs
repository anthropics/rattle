



















































                                false => Ok(false),
                                true => descent::keeps_by_some_candidate(s, r, p, c.call.at),
                            let keeps = match keeping {
                            let keeps = self.st.asked(keeps, s, TEXT, &[], c.call.at)?;
                            neither_at_every |= !keeps && self.is_alive(c);
                            Open::ClosedByShape(closed_by) => PassedWhy::NoBelow(closed_by),
                            Open::Open => continue,
                            };
                        continue;
                        Err(stopped) => return stopped,
                        false => {
                        left.push(c);
                        Ok(declared) => match declared.below {
                        true => descends_at_some = true,
                        }
                        },
                    call: call_at(*c),
                    closed_by,
                    column.barred_by = call;
                    continue;
                    continue;
                    continue;
                    depth: steps.len() as u32,
                    descent::pattern_at(s, f, c.clause, split, c.call.at)?
                    family: data.sort,
                    if part.is_none() && keeping && descent::keeps(&data.declared, r, p) {
                    left.push(c);
                    let declared = s.declared(sort, at);
                    let part = descent::a_part_by_some_candidate(s, r, p, c.call.at);
                    let part = descent::proper_part(s, &data.declared, r, p, c.call.at);
                    let part = self.st.asked(part, s, TEXT, &[], c.call.at)?;
                    match self.st.asked(part, s, TEXT, &[], c.call.at)? {
                    match st.asked(declared, s, text, &about, at) {
                    part
                    pattern: pattern.map_or(c.call.at, Pat::at),
                    }
                    }
                    }
                && !descent::writes(p, taken)
                && descent::is_a_constructors(p)
                && descent::writes(pattern, taken)
                && let Some(descent::Written::Pat(p)) =
                && let Some(p) = self.pattern(s, c.clause, place, c.call.at)?
                && let Some(taken) = taken_at(&st.label, split)
                && served_among(&recursion.serves, c.call.id).is_some()
                (&node.kind, place_in_hand(node))
                (c, descends_at) = (other, None);
                .as_ref()
                .collect(),
                .filter(|row| row.place.as_ref().is_some_and(|p| same_place(p, place)))
                .filter_map(|present| present.place.as_ref())
                .is_some_and(|above| at_or_beneath(place, above))
                .last();
                .place
                // Both: it is read as X's where by X's declaration it descends or repeats, and is not
                // None of X's: the constructor is another type's, and the call is not read at y.
                // Only X's: the call is read as X's.
                // read where by X's it does neither.
                barred_by: None,
                break;
                continue 'calls;
                continue 'calls;
                continue;
                does,
                Err(stopped) => return stopped,
                Err(stopped) => return stopped,
                Err(stopped) => return stopped,
                explicit, named, ..
                if !candidates.is_empty() && !candidates.iter().any(|con| is_xs(*con)) {
                kept.push(c.call.id);
                kind: EntryKind::Variable,
                let binders = (&r.index_variables[..], r.scrutinee, r.below);
                let candidates = descent::candidates(p);
                let is_xs = |con| data.declared.cons.iter().any(|decl| decl.con == con);
                let pattern = self.pattern(s, c.clause, place, c.call.at)?;
                let r = rec.parts();
                let why = Why::NoBelow {
                may_be_anothers = candidates.iter().any(|con| !is_xs(*con));
                None => return Ok(None),
                None if may_be_anothers => {}
                Ok((_, None)) => continue,
                Ok((TypeHead::Data { sort, .. }, _)) => {
                Ok((value, Some(ty))) => (value, ty),
                Ok(_) => PassedWhy::NoHeadForm,
                Ok(call) => {
                Ok(None) => {}
                place,
                Reads::Neither => neither_at_every |= self.is_alive(c),
                Reads::Neither => None,
                Reads::Other { r, p } => {
                Reads::Other { r, p } => {
                Reads::Repeats => {
                Reads::Repeats => {}
                return Err(st.refused(s, why, c.call.at).into());
                return Ok(true);
                slot: None,
                Some((steps, applied)) => served.push((c, steps, applied)),
                st.asked(written, s, by, &[], c.call.at)?
                step_admitted_once(s, &label, binders, &head, step, outside, span)?
                ty: Some(ty),
                var: row.was,
                }
                }
                }
                }
                }
                }
                };
            && !self.a_later_candidate_may_be_taken(s, &searched.later_than, place)?
            && row
            (_, Open::Open) => reach::Form::Rec,
            (None, _) if splits => reach::Form::Ind,
            (None, Open::ClosedByShape(_)) => return Ok(None),
            (recursion.block.as_ref()).map_or(&recursion.place, |block| &block[served.of].place);
            (Some((c, steps, _)), Open::ClosedByShape(closed_by)) => {
            .and_then(|y| Some((y, y.place.as_ref()?)))
            .as_variable()
            .filter(|(_, reads)| matches!(reads, Reads::Other { .. }));
            .filter(|present| matches!(present.part, Part::Reach | Part::After))
            .filter(|present| what_an_index_holds_too || !recursion.pinned.contains(&present.was));
            .iter()
            // (For the words of a refusal that is certain: nothing is split, opened or recursed on at this type.)
            // A pooled call whose clause writes at y's place a constructor of another data type is not read at
            // Not the split variable, and no `Below`: it was passed over above.
            // type is not in hand, so the name's candidates in the text decide.
            // y: a later entry's type can hang on N₀'s variable, and be another type in that call's case. That
            [one] => tree::clause(f, one.clause).at,
            _ => f.at,
            after: begun.after,
            at: f.at,
            at: span,
            at: split,
            below: front.below,
            beneath(s, f, st, &split, &front, (span, once), alive, unserved)?;
            beneath: searched.later_than,
            beneath: searched.later_than,
            bound: *bound,
            bound_again
            calls.push(c.call.id);
            calls.retain(|c| served_among(&recursion.serves, *c).is_none());
            calls: unserved.own.clone(),
            continue;
            continue;
            continue;
            continue;
            copies: begun.copies,
            declared: &data.declared,
            declared: &data.declared,
            equations: begun.equations,
            Err(stopped) => return stopped,
            Err(stopped) => return stopped,
            false => the_step_is_admitted_once.then_some(InAStep::AdmittedOnce),
            for_its_own_case |= st.asked(descends, s, by, &[], c.call.at)?;
            form,
            form: reach::Form::Ind,
            head: HeadKind::Stuck,
            if !self.is_alive(&c)
            if let (NodeKind::Split | NodeKind::Ind(_), Some(split)) =
            if let NodeKind::Ind(recursion) | NodeKind::Rec(recursion) = &node.kind
            if let Some(descent::Written::Pat(pattern)) =
            if pattern.is_some_and(descent::is_a_constructors) {
            index_variables: front.index_variables,
            indices: &data.indices,
            indices: &data.indices,
            invariant: Invariant::Telescope,
            later_than: Vec::new(),
            left,
            left: descent::calls(f, &searched.calls),
            let (value, ty) = match st.asked(held, s, carrying, &[], at) {
            let about = [Typed { value, ty }];
            let barred = barred_by(s, f, st, place);
            let by = Asked::new(Rule::Search, Premise::TypeHead);
            let candidate = WhyEntry {
            let carrying = Asked::new(Rule::Search, Premise::Carrying);
            let descends = descent::descends_beneath(s, f, c, x);
            let head = judge::type_head_or_none(s, ty);
            let held = row.held.read(s, &st.label.trail);
            let mut may_be_anothers = false;
            let part = match reads {
            let pattern = self.pattern(s, clause, place, clause.at)?;
            let place = &column.place;
            let reads = descent::reads(s, self.f, *c, read_at(self.alive, c, place));
            let rows = st.nodes.iter().flat_map(|node| &node.telescope);
            let Some(row) = stood else {
            let stood = rows
            let why = match st.asked(head, s, by, &about, at) {
            let written = descent::pattern_at(s, f, c.clause, split_at, c.call.at);
            match part {
            match reads {
            match st.asked(barred, s, text, &[], at) {
            None => &node.telescope,
            None => Searched::own(self.unserved),
            None => step,
            Ok(does) => columns.push(Column {
            Ok(None) => {
            Ok(Some(place)) => descends_at = descends_at.or(Some(place)),
            passed.push(Passed { candidate, why });
            Pat::Blank { .. } | Pat::Dimension { .. } | Pat::WithHypothesis { .. } => {}
            Pat::Con {
            Pat::Tuple { parts, .. } => todo.extend(parts),
            Pat::Variable { name, .. } => names.push(*name),
            pattern: at,
            place: None,
            places.push(place.clone());
            ps: &data.ps,
            ps: &data.ps,
            reach::Form::Ind => Placed::Ind(at),
            reach::Form::Rec => Placed::Rec { y: y.bound.var, at },
            read.push((*c, self.st.asked(reads, s, TEXT, &[], c.call.at)?));
            return None;
            return None;
            return Ok(false);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(None);
            return Ok(placed);
            return Ok(Placed::Nothing);
            return Ok(Placed::Nothing);
            return Ok(Placed::Nothing);
            return Ok(Some(call_at(c)));
            return Ok(Some(Placed::InsideACube(y.bound.var, span)));
            role: Role::Index { node, position: k },
            scrutinee: front.scrutinee,
            scrutinee: y,
            served,
            served: Vec::new(),
            Some(block) => &block.get(served.of)?.telescope,
            Some(descent::Written::Pat(p)) => Some(p),
            Some(descent::Written::Unwritten) | None => None,
            Some(outside) => {
            Some(place) => s_at(s, f, st, self.unserved, place)?,
            sort: SortOf::Kan(p.index_levels[k]),
            state: at_the_node.told(),
            true => Some(InAStep::Above(front.scrutinee.var, named.clone())),
            whole: None,
            whole: None,
            x: Some(st.tell(&Entry::Variable(candidate.clone()))),
            y: i,
            y: i,
            {
            {
            {
            {
            || unserved.pools.iter().any(another_pool)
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
            } => todo.extend(explicit.iter().chain(named.iter().map(|n| &n.pat))),
            }),
            };
            };
            };
            };
            };
        && let Some(placed) = search.at_the_candidate(s, i, true)?
        &[],
        &at_the_node.label,
        &mut st,
        &self,
        &self,
        &self,
        &self,
        &self,
        &steps,
        &targets,
        'a: 'f,
        )
        .collect();
        .expect("asked with a call of this function left in S");
        .filter(|pool| is_later(pool.node))
        .filter_map(|row| row.place.as_ref());
        .first()
        .first()
        .flat_map(|node| &node.telescope)
        .iter()
        .map(|pool| st.node(NodeId(pool.node)))
        .map_or(f.at, |c| c.call.at);
        .nodes
        // "A proper part at X" (11.2) wants X, but a text that is a proper part of the pattern at the data type of NO
        // "And one descends": at X, and among the calls that are read at y.
        // (in a block it is the callee's own telescope that step 2 goes by: 11.9.7)
        // (N's own variable has been moved already, if it can be)
        // (with one clause alive, this can be its absurd split, whose type nothing has asked yet)
        // 11.3, 3, its first half. It is asked before 11.3, 1 is through, for X.
        // 11.3, 3, its second half.
        // 11.3, 4, and 11.5.
        // 11.4.
        // A `rec` node and an opening restrict nothing. A split with a pool of its own restricts unless the
        // A dimension's pattern holds no constructor, so no call descends at one.
        // A variable at no place stands after no split's place that a record could tell: S is the node's own.
        // An earlier node takes nothing out and restricts nothing.
        // candidate is later than that split too.
        // candidate of the pattern's is one at no X. So where no call descends at any X, or a call alive here does
        // cycle can be.
        // here, "neither" is not final until X is known: [`Search::sorted_at`].)
        // Kept are the calls whose clause writes, at the place that was split, the constructor of the case taken.
        // neither at every X, the entry is no candidate, and its type is not asked. (Of a pooled call that is not alive
        // One side of each is a fresh variable, which no other side names: neither a conflict nor a
        // What a later node above N serves leaves S⁺(N).
        /// What 11.3 to 11.5 found for it.
        /// y.
        _ => None,
        alive,
        Asked::new(Rule::Rec, Premise::EntrySort),
        at: NodeAt<T>,
        at: T::At,
        below: Bound::fresh(s, ty, Hint::Below),
        below_sort,
        bound: front.below,
        bound: front.scrutinee,
        bound_by_a_local_elim: c.call.args.iter().any(descent::names_a_local),
        call: call_at(c),
        calls = kept;
        calls: &[InClause<'f, T>],
        carrying,
        clause: &'a Clause<T>,
        column: column.and_then(|x| st.position(x)),
        columns,
        data: &AtData<T>,
        declared,
        descent::column(f, clause, j)
        else {
        entries,
        entries.push(entry);
        Entry::Cube(cube) => cube.places.iter().flatten().collect(),
        Entry::Variable(v) => v.place.iter().collect::<Vec<_>>(),
        f,
        false,
        for (c, reads) in &read {
        for (c, reads) in read {
        for c in calls {
        for c in descent::calls(f, &calls) {
        for clause in self.f.clauses.iter().filter(is_alive) {
        for column in columns.iter_mut().filter(|c| c.does == Descent::Descends) {
        for node in st.nodes.iter().take(above) {
        for x in later_than.iter().filter_map(|n| place_in_hand(n)) {
        front.scrutinee.value,
        i: usize,
        if !faces.any(|face| matches!(face, FaceKind::Hypothesis)) {
        if !for_its_own_case {
        if !later_than.iter().all(|n| later(n, split_at)) {
        if !own.is_some_and(|own| later_than.iter().all(|n| later(n, own))) {
        if !places.iter().any(|seen| same_place(seen, place)) {
        if !searched.later_than.is_empty()
        if !splits && data.declared.below != Open::Open {
        if !splits && faces::first_that_bars(&st.delta[..i]).is_some() {
        if descent::does(s, f, c, place)? == Descent::Neither {
        if keeping && !s.a_call_may_keep() {
        if let NodeKind::Ind(recursion) | NodeKind::Rec(recursion) = &node.kind {
        if let Some(placed) = search.at_the_candidate(s, i, false)? {
        if matches!(node.kind, NodeKind::Rec(_) | NodeKind::Opening(_))
        index_variables,
        indices,
        indices,
        keeping: bool,
        keeping: bool,
        keeping: bool,
        later_than: &[&NodeRecord<T>],
        let (f, st) = (self.f, self.st);
        let (f, st) = (self.f, self.st);
        let (mut descends_at_some, mut neither_at_every) = (false, false);
        let (mut served, mut left) = (Vec::new(), Vec::new());
        let (NodeKind::Ind(recursion) | NodeKind::Rec(recursion)) = &node.kind else {
        let (NodeKind::Ind(recursion) | NodeKind::Rec(recursion)) = &node.kind else {
        let another_pool = |pool: &Pool| pool.node as usize == number && is_later(pool.node);
        let at = match self.alive {
        let at = reach::find(s, f, st, self.alive, node)?;
        let Beneath { begun, rest, named } =
        let bound_again = (telescope.iter())
        let calls = descent::calls(f, &searched.calls);
        let columns = (0..c.call.args.len()).filter(matched);
        let deep = served.iter().find(|(_, steps, _)| steps.len() > 1);
        let descends = descent::descends_somewhere(s, f, other);
        let does = descent::does(s, f, c, &place);
        let entry = Entry::Variable(Variable {
        let fault = Fault::StateBroken {
        let form = match (deep, data.declared.below) {
        let front = front(s, &st, &split, &head, span)?;
        let is_alive = |c: &&Clause<T>| self.alive.iter().any(|a| a.clause == c.id);
        let label = st.label.copied(s);
        let matched = |j: &usize| matches!(descent::column(f, c.clause, *j), Some(descent::Written::Pat(p)) if descent::is_a_constructors(p));
        let mut faces = data.declared.cons.iter().flat_map(|c| &c.faces);
        let mut for_its_own_case = false;
        let mut kept = Vec::new();
        let mut others = read
        let mut read = Vec::new();
        let node = reach::Node {
        let node = reach::Node {
        let own = (self.column).and_then(|x| self.st.delta[x].as_variable()?.place.as_ref());
        let pattern = descent::pattern_at(s, self.f, clause, place, at);
        let place =
        let rec = Rec::new(RecParts {
        let searched = match &x.place {
        let searched = s_at(s, f, st, self.unserved, place)?;
        let served = served_among(&recursion.serves, call)?;
        let served = served_among(&recursion.serves, call)?;
        let Some((i, x)) = (self.column).and_then(|i| Some((i, st.delta[i].as_variable()?))) else {
        let Some((read, span)) = self.by_the_text(s, &calls, place, keeping)? else {
        let Some((served, left)) = self.sorted_at(s, read, place, &data, keeping)? else {
        let Some((y, place)) = st.delta[i]
        let Some(data) = at_data(s, st, x, at)? else {
        let Some(data) = at_data(s, st, y, span)? else {
        let Some(span) = others.next().map(|(c, _)| c.call.at) else {
        let Some(split_at) = place_in_hand(node) else {
        let Some(taken) = taken_at(&st.label, split_at) else {
        let splits = Some(i) == self.column;
        let step = lower::named_above(s, named.into_iter().collect(), step);
        let step = lower::step_of(s, &rec, rest);
        let step = match &outside {
        let telescope = match &recursion.block {
        let term = lower::rec(s, &rec, &head, step, span);
        let why = Why::NotData {
        levels,
        levels,
        match p {
        match st.asked(descends, s, text, &[], other.call.at) {
        match st.asked(does, s, text, &[], at) {
        matches!(row.part, Part::Reach | Part::After)
        Ok((!served.is_empty()).then_some((served, left)))
        Ok((descends_at_some && !neither_at_every).then_some((read, span)))
        Ok(false)
        Ok(label.asked(term, s, EMISSION, &[], span)?)
        Ok(match self.st.asked(pattern, s, TEXT, &[], at)? {
        Ok(Placed::Ind(reach::find(s, f, st, self.alive, node)?))
        Ok(Some(match form {
        Parts::Con(c, _) => Some(*c),
        Parts::Whole | Parts::Tuple(..) => None,
        passed,
        Pat::Con { cons, explicit, .. } if cons.contains(c) => explicit.get(*k),
        place,
        place: &PatPlace<T>,
        place: &PatPlace<T>,
        place: &PatPlace<T>,
        place: &PatPlace<T>,
        place: None,
        places = columns.map(PatPlace::column).collect();
        ps,
        ps,
        read: Vec<(InClause<'f, T>, Reads<'f, T>)>,
        record.kind = NodeKind::Rec(recursion.clone());
        return Err(at_the_node.refused(s, Why::Internal(fault), span).into());
        return None;
        return None;
        return Ok(None);
        return Ok(None);
        return Ok(placed);
        return Ok(Searched::own(unserved));
        role: Role::Argument,
        role: Role::Below { node },
        rows.extend(split::present(&st.label, &entry, Part::Index(k)));
        s,
        s,
        s,
        s: &mut S,
        s: &mut S,
        s: &mut S,
        s: &mut S,
        s: &mut S,
        scrutinee,
        Searched {
        self.alive.iter().any(|a| a.clause == c.clause.id)
        slot = label.row(slot).parts.at(*step)?;
        Some(
        Some((&at_the_node, &trail)),
        Some((place, served.steps.as_slice(), served.applied))
        Some((rest, goal)),
        Some(front.scrutinee.var),
        sort,
        sort,
        sort,
        sort: front.below_sort,
        sort: SortOf::Kan(p.data.level),
        span,
        span,
        split,
        st,
        st.asked(made, s, Asked::new(Rule::Rec, Premise::Carrying), &[], span)?;
        st.refused(s, why, at)
        state.step_names = match front.index_variables.is_empty() {
        unserved,
        y: T::Var,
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
        }
        })
        }))
        });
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
        };
    'calls: for c in descent::all_calls(f).filter(|c| c.call.of == f.id) {
    (indices, scrutinee, below): (&[Bound<S::T>], Bound<S::T>, Bound<S::T>),
    (span, the_step_is_admitted_once): (At<S>, bool),
    ) -> Made<S, Option<Placed<T>>> {
    ) -> Result<bool, FailedOf<S>> {
    ) -> Result<Option<&'a Pat<T>>, FailedOf<S>> {
    ) -> Result<Option<(Vec<(InClause<'f, T>, Reads<'f, T>)>, T::At)>, FailedOf<S>> {
    ) -> Result<Option<Sorted<'f, T>>, FailedOf<S>>
    );
    )?;
    )?;
    // "Later" is told against every split with a pool that the candidate is later than, N₀ first.
    // "The node's equations are taken at the node, at once, by section 7." No case is in hand.
    // 11.3, 2: N's split variable, then Δ's order.
    // 14.5, "by a recursion node": a cube of Δ₂ that the node has bound again is a copy, and what stands
    // 9.8a: at a type with no index a split of y' binds again all that the step binds, so its eliminator can stand above the step. (Not under a cube with a face, as at the root.)
    // At the root the step is admitted once, over the entries that the node does not bind again, if each is a variable (9.8a).
    // at which the call descends, whether another call bars it, or what stood there was passed over.
    // beneath it must have at each face the value that is demanded there.
    // beneath such a split's column in its own clause: that one stays in its own case's S.
    // Every place on the path: those of the nodes' telescopes, from the root down, then the leaf's.
    // it was made.
    // S⁺ is the pool, which is S at N₀ less what N₀ itself serves, less each call that descends at a place
    // S⁺(N), together with the node's own.
    // The path is not that clause's: the columns at which it writes a constructor.
    // The refusal is certain. What follows is for its words, and is sought in the second run alone (18.2): at each place
    // The steps round it, with 14.5's check of every copy of a cube that a step has made.
    // The text on whose account the node stands: the first call that it serves.
    // What the step binds, and all that stands beneath it, in one scope: a binder ends with the scope in which
    // y' stands at y's place. It has no row of its own: y's row has it for its present value.
    // Σ° , q̄ : ȳ ≃ ē[ρ] , Δ₂[ρ, ŷ]. An equation that a recursion node puts has no place (3.6).
    /// 11.3, 1 to 4, 11.4 and 11.5 for the entry at position `i`. None: it is no candidate, or is passed over.
    /// 11.3, 1, as far as the text and the declarations say it, before any type is asked: what each call of S writes
    /// 11.3, 1, the rest, at X: every call of S descends or repeats at the place, and one descends. None: some call does
    /// 11.4, the last bullet: a split on a type one of whose declared faces names a recursive field is `ind`, calls or
    /// `keeping`: the second try, in which a call may keep the place.
    /// A `rec` node on this variable is to stand above N, on account of this text, and a cube bars it (14.4 (a)): the variable is to be moved, and
    /// A `rec` node stands above N (11.7); the search is then made again at N. What it serves leaves
    /// A later candidate is taken only at a tree node whose own variable is later, and only where a clause alive at N
    /// at the place, and the span of the first that writes there what is not the pattern again. None: the entry is no
    /// candidate.
    /// is later than no such split.
    /// N's own split is an `ind` node (11.6). What it serves leaves S.
    /// neither, or none descends.
    /// no calls. Another former's type is the split's own to refuse (5.1); a type with no head form is refused here,
    /// No recursion node stands at N.
    /// S for a candidate that is later than no N₀: the node's own.
    /// S.
    /// S: the node's own; for a later candidate, S⁺(N) together with the node's own.
    /// The eliminator of y', if `rest` names it by a variable: it is to be bound above the step's λs.
    /// The pattern that a clause writes at a place, if it writes one there.
    /// The position of N's split variable.
    /// The records of all the splits with a pool that the candidate is later than, N₀'s, the outermost's, first. Empty: it
    /// the search made again.
    /// The sort of H's type.
    /// The term beneath those binders: the node's steps round the subtree's.
    /// where it is asked (2.2).
    /// writes a constructor at the candidate's place (11.3, "Beneath a split at a higher inductive type").
    /// Σ° , q̄ , Δ₂[ρ, ŷ]: what the step's body binds.
    a.path.len() == b.path.len() && at_or_beneath(a, b)
    a: &CallArg<T>,
    alive: &'a [Alive<T>],
    alive: &'a [Alive<T>],
    alive: &[Alive<S::T>],
    alive: Vec<Alive<S::T>>,
    alive: Vec<Alive<S::T>>,
    Ask, Asked, At, Bound, Declared, ElimHead, FaceKind, Hint, Open, Premise, Rule, SegEntry, Sem,
    at: At<S>,
    at: NodeAt<S::T>,
    at: NodeAt<S::T>,
    begun: split::Begun<T>,
    below: Bound<T>,
    below_sort: SortOf<T::Lv>,
    binders.push(below);
    c: &InClause<'_, T>,
    call: CallId,
    call: CallId,
    call: CallId,
    CallAt, Column, Descent, EntryKind, FailedOf, Fault, HeadKind, Invariant, Made, Passed,
    CallAt::of(c.call)
    calls.extend(unserved.own.iter().filter(|c| !already.contains(c)));
    calls: Vec<CallId>,
    candidate: &Variable<S::T>,
    clause.map_or(place, |a| a.reads_at(place))
    clause: &'c Clause<T>,
    clause: &Clause<T>,
    clause: &Clause<T>,
    column: Option<usize>,
    column: Option<Var<S>>,
    declared: Rc<Declared<T>>,
    descent::column(f, clause, j).is_some_and(|p| descent::same(a, &p))
    Down, Entry, InAStep, Label, Named, NodeId, NodeKind, NodeRecord, Nodes, Part, Parts, Role,
    else {
    else {
    entries.push(entry);
    entries.push(Entry::Variable(Variable {
    f: &'a Function<T>,
    f: &Function<S::T>,
    f: &Function<S::T>,
    f: &Function<S::T>,
    f: &Function<S::T>,
    f: &Function<S::T>,
    f: &Function<S::T>,
    f: &Function<T>,
    f: &Function<T>,
    f: &Function<T>,
    fn a_later_candidate_may_be_taken<S: Sem<T = T>>(
    fn at_a_face_that_names_a_field<S: Sem<T = T>>(&self, s: &mut S) -> Made<S, Placed<T>> {
    fn at_the_candidate<S: Sem<T = T>>(
    fn by_the_text<'f, S: Sem<T = T>>(
    fn is_alive(&self, c: &InClause<'_, T>) -> bool {
    fn own(unserved: &Unserved) -> Self {
    fn pattern<S: Sem<T = T>>(
    fn sorted_at<'f, S: Sem<T = T>>(
    for (k, bound) in front.index_variables.iter().enumerate() {
    for (number, node) in st.nodes.iter().enumerate().skip(pool.node as usize + 1) {
    for c in descent::calls(f, &pool.calls) {
    for i in search.column.into_iter().chain(others) {
    for other in calls.into_iter().chain(others) {
    for place in places {
    for place in recorded.chain(live).chain(&descends_at) {
    for step in place.path.iter() {
    front: &Front<S::T>,
    head: &ElimHead<S::T>,
    head: &ElimHead<S::T>,
    if !faces::any_has_a_face(&state.delta) {
    if in_another_clause(&c) {
    if let NodeKind::Ind(recursion) = &record.kind {
    if let Some(i) = search.column
    if s.seeking() {
    in_hand.and_then(|row| row.place.as_ref())
    Ind(NodeAt<T>),
    index_variables: Vec<Bound<T>>,
    indices: Vec<Typed<T::V>>,
    InsideACube(T::Var, T::At),
    j: usize,
    j: usize,
    j: usize,
    label: &Label<S::T>,
    later_than: Vec<&'a NodeRecord<T>>,
    let (goal, trail) = (state.goal, state.label.trail.clone());
    let (head, _) = st.formed(s, y.ty, by, at, |s| {
    let (index_variables, scrutinee) =
    let (mut c, mut descends_at) = (first, None);
    let (mut entries, mut rows) = (Vec::new(), Vec::new());
    let (mut todo, mut names) = (vec![p], Vec::new());
    let (split, _) = split::premises(s, st, y, span, Some(at), Rule::Rec)?;
    let already: HashSet<CallId> = calls.iter().copied().collect();
    let at = c.call.at;
    let at_the_node = st.copied(s);
    let at_the_root = st.root_bound_from.take();
    let begun = split::begin(
    let begun = st.asked(begun, s, carrying, &[], span)?;
    let below_sort = st.asked(
    let by = Asked::new(Rule::Search, Premise::Declared);
    let by = Asked::new(Rule::Search, Premise::Declared);
    let by = Asked::new(Rule::Search, Premise::TypeHead);
    let calls = descent::calls(f, &unserved.own);
    let carrying = Asked::new(Rule::Rec, Premise::Carrying);
    let clause = alive.iter().find(|a| a.clause == c.clause.id);
    let declared = s.declared(sort, at);
    let declared = st.asked(declared, s, by, &[y], at)?;
    let descent::Written::Pat(whole) = descent::column(f, clause, j)? else {
    let entry = Entry::Variable(Variable {
    let first = *calls
    let Formed::Data {
    let head = lower::motive(s, &split);
    let head = st.asked(head, s, EMISSION, &[], span)?;
    let in_another_clause = |c: &InClause<'_, S::T>| c.clause.id != first.clause.id;
    let in_hand = node.telescope.iter().find(|row| row.part == Part::InHand);
    let is_later = |node: u32| later(st.node(NodeId(node)), place);
    let later_than: Vec<&NodeRecord<S::T>> = (unserved.pools.iter())
    let live = st.delta.iter().flat_map(|entry| match entry {
    let made = lower::indices_and_scrutinee(s, split);
    let mut binders: Vec<Bound<S::T>> = indices.iter().copied().chain([scrutinee]).collect();
    let mut calls = Vec::new();
    let mut columns = Vec::new();
    let mut in_hand = st.nodes.iter().map(|node| place_in_hand(node));
    let mut passed = Vec::new();
    let mut places: Vec<PatPlace<S::T>> = Vec::new();
    let mut slot = *label.columns.get(place.column)?;
    let named = named.take();
    let named = Rc::new(RefCell::new(None));
    let named = split::admitted_once(s, label, outside, step, ty, span)?;
    let node = p.node;
    let once = outside.is_some();
    let others = (0..st.delta.len()).filter(|&i| Some(i) != search.column);
    let others = descent::all_calls(f).filter(|c| c.call.of == f.id && in_another_clause(c));
    let Outcome::Yes { mut state, steps } = unify::equations(s, st)? else {
    let outside = at_the_root.and_then(|_| split::not_bound_again(&split, &st.delta));
    let p = split.parts();
    let place = st.variable(p.x.var).and_then(|y| y.place.clone());
    let record = st.node_mut(split.parts().node);
    let recorded = st
    let rest = faces::check_each(s, &at_the_node, &begun.after, rest, span)?;
    let rest = faces::steps(
    let rest = tree::node(s, f, *state, alive, unserved)?;
    let result = label.asked(result, s, EMISSION, &[], span)?;
    let result = split::motive_at(s, &head.motive, &binders);
    let search = Search {
    let served: Vec<CallId> = at.serves.iter().map(|served| served.call).collect();
    let Some(above) = in_hand.position(|p| p.is_some_and(|p| same_place(p, place))) else {
    let Some(descent::Written::Pat(p @ (Pat::Con { .. } | Pat::Tuple { .. }))) =
    let Some(pool) = unserved.pools.iter().find(|pool| is_later(pool.node)) else {
    let sort = s.sort(ty);
    let span = descent::calls(f, &served)
    let split = premises(s, &mut st, y, span, at)?;
    let targets: Vec<Typed<V<S>>> = front.index_variables.iter().map(Bound::typed).collect();
    let text = Asked::new(Rule::Search, Premise::Declared);
    let ty = label.asked(lower::pi_all(s, &binders, result), s, EMISSION, &[], span)?;
    let ty = lower::below_type(s, head, &values, scrutinee.value, span);
    let ty = st.asked(ty, s, EMISSION, &[], span)?;
    let values: Vec<V<S>> = index_variables.iter().map(|y| y.value).collect();
    let why = Why::NotStructural {
    let y = candidate.bound.typed();
    levels: Vec<T::Lv>,
    match &label.row(slot).parts {
    mut st: State<S::T>,
    mut st: State<S::T>,
    named: Option<Named<T>>,
    node.telescope.iter().any(|row| {
    nodes.list.iter().find_map(|node| {
    nodes.list.iter().find_map(|node| {
    nodes: &Nodes<T>,
    nodes: &Nodes<T>,
    nodes: &Nodes<T>,
    Nothing,
    Ok(Beneath { begun, rest, named })
    Ok(Front {
    Ok(None)
    Ok(Searched { calls, later_than })
    Ok(Some(AtData {
    Ok(split)
    Ok(split::at_its_binders(s, named, outside))
    outside: &[SegEntry<S::T>],
    PassedWhy, Why, WhyEntry,
    place.column == above.column && place.path.starts_with(&above.path)
    place: &'a PatPlace<T>,
    place: &PatPlace<S::T>,
    place: &PatPlace<S::T>,
    premise: Premise::Declared,
    premise: Premise::Emission,
    ps: Vec<Typed<T::V>>,
    Rec {
    rest: T::Tm,
    rows.extend(split::present(&st.label, &entry, Part::Below));
    rule: Rule::Lowering,
    rule: Rule::Search,
    s.scope(|s| {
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
    scrutinee: Bound<T>,
    search.at_a_face_that_names_a_field(s)
    Some(names)
    sort: T::Sort,
    SortOf, Tm, TypeHead, Typed, Types, V, Var,
    span: At<S>,
    span: At<S>,
    span: At<S>,
    split: &Split<S::T>,
    split: &Split<S::T>,
    st.node_mut(node).telescope.extend(rows);
    st.refused(s, why, at)
    st: &'a State<S::T>,
    st: &'a State<T>,
    st: &mut State<S::T>,
    st: &State<S::T>,
    st: &State<S::T>,
    st: &State<S::T>,
    st: &State<S::T>,
    st: &State<S::T>,
    State, Variable, served_among,
    step: Tm<S>,
    steps.iter().try_fold(whole, |p, (c, k)| match p {
    steps: &[(T::Con, usize)],
    taken(nodes, call, false)
    taken(nodes, call, true)
    unify::check_the_state(s, &st, Rule::Rec, span)?;
    unserved: &'a Unserved,
    unserved: &Unserved,
    unserved: &Unserved,
    unserved: &Unserved,
    unserved: Unserved,
    unserved: Unserved,
    Vec<(InClause<'f, T>, Vec<Down<T>>, usize)>,
    Vec<InClause<'f, T>>,
    what_an_index_holds_too: bool,
    where
    while let Some(p) = todo.pop() {
    y: Var<S>,
    y: Var<S>,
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
    } = head
    })
    })
    })
    })
    })
    })
    }))
    }));
    });
    });
    })?;
    },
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
#[cfg(test)]
) -> &'a PatPlace<T> {
) -> Ask<Option<CallAt<S::T>>> {
) -> bool {
) -> FailedOf<S> {
) -> Made<S, Beneath<S::T>> {
) -> Made<S, Front<S::T>> {
) -> Made<S, Option<AtData<S::T>>> {
) -> Made<S, Placed<S::T>> {
) -> Made<S, Searched<'a, S::T>> {
) -> Made<S, Split<S::T>> {
) -> Made<S, Tm<S>> {
) -> Made<S, Tm<S>> {
) -> Option<&'c Pat<T>> {
) -> Option<(&PatPlace<T>, &[Down<T>], usize)> {
) -> Option<Vec<&PatPlace<T>>> {
) -> Option<Vec<&PatPlace<T>>> {
) -> Option<Vec<PatVar>> {
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//! **Who calls what.** [`crate::tree::node`] asks [`place`] at every node, once 4.5 has named the
//! A split is a plain case analysis and gives no hypothesis. Recursion is a node of its own in the
//! column. On [`Placed::Ind`] it hands the [`NodeAt`] to [`crate::split::split`], which makes 11.6's
//! each takes and which earlier arguments each lets a call vary are read from the clauses' text and
//! elaborator calls [`serve()`] from inside a body, wherever it meets a call (11.8, 19.8).
//! from declarations; the judgments that are asked are premises, whose "no" refuses. 11.3's
//! Functions declared together (11.9) are [`together()`]'s.
//! node; on [`Placed::Rec`] it calls [`node`], which makes 11.7's and calls the tree back for what
//! Recursion (section 11).
//! stands beneath. At a leaf with a call still unserved it refuses by [`left_at_a_leaf`]. The
//! step 3 is the one that does otherwise, and the section's "Stability" says why it is harmless.
//! tree, on one variable y of the state at which it stands. Where the nodes stand, which of two forms
/// "With the same P" (11.7): a `rec` node's premises on T and on G are a split's, and so are its record and its
/// 11.3, 6: a call is still in S at a leaf. The refusal is of a call that descends at no place of its clause's patterns, which no
/// 11.7's state, from the state at the node and the step's binders; its equations, taken at once; and what
/// [`Alive::reads_at`], of the call's clause.
/// [`crate::text::Pool`] of the outermost such N₀, together with the node's own.
/// [`takes`], without the places at which the call has no choice: those of the entries that y's indices name, where 11.8, 5's
/// `None`: no node above the leaf serves the call.
/// `rec y` (11.7): makes the node's state and record, has its equations taken at once, builds what
/// `refl`s hold what the call has to the part's own index ([`crate::state::Recursion::pinned`]), as a column that is compared is
/// `step`, admitted once at `Π ȳ y' H. P ȳ y'` over `outside`, and named there. To compare two memos conversion compares the steps in each method of `below`: as calls of one definition
/// `unserved` is S less what the node serves.
/// A call that was in S where the path split `place`, and does neither there: so no node stood there (11.3, 1). For a refusal's words.
/// A call's id and span, as a refusal tells them.
/// are the clauses alive at N; `unserved` is S. It asks all of 11.5's premises and refuses there. It
/// arguments an infinitary part has; and those that repeat.
/// Beneath N₀, a split at a type that is declared with a path constructor, an entry is **later** if it
/// callee's recursion variable's), the steps from the caller's y to the part, and how
/// candidate is passed over. A type with no head form refuses where it is asked (2.2).
/// changes no state: [`crate::tree::node`] acts on the answer.
/// have made of them. Any other is **earlier**: what stood before, and a case's own fields (11.3, "Beneath a
/// held to the pattern. A datum about the derivation, as [`takes`] is.
/// is compared (11.8, 3) and then dropped. A datum about the derivation: it is read off the node's record, asks no
/// judgment, and decides nothing here. `None`: no node above the leaf serves the call.
/// many arguments t̄ the part `z t̄` of an infinitary field has, which [`serve()`] wants handed over.
/// motive. 11.5's premises have been asked, and `at` holds their yeses.
/// node can serve: the leaf's first, else the function's first. Where every call descends somewhere it is of the leaf's first call.
/// over, with what its node generalizes. `column` is N's split variable, if N is a split; `alive`
/// places. `node` is N₀'s record.
/// S for a candidate, with what the pool's rule wants known of it.
/// S, for a candidate that stands at `place` (11.3, "Beneath a split at a higher inductive type"). A candidate
/// split at a higher inductive type"). Later entries answer to each other across N₀'s cases by their
/// stands after the place where N₀'s variable stood: the reach's copies, Δ₂, and what splits and openings
/// stands beneath by [`crate::tree::node`], and emits. `at` is what [`place`] found for the node;
/// stands beneath, by [`crate::tree::node`].
/// stated: the node's own; in a block of functions declared together, the tuple's (11.9.6).
/// step 2 reads the call's value, for an entry that the serving node binds again. What the call has at any other place
/// that is later than no N₀ above has the node's own. One that is later has S⁺(N), made from the
/// The calls of S as a candidate sorts them (11.3, 1): those that descend, each with its steps and with how many
/// The constructor that the path has taken at a place that it has split: the label has it there.
/// The head form of a candidate's type at a data type (11.3, 3; 11.9.2, 1). None: it is another former's, and the
/// The head form of a variable's type at a data type, with the declaration.
/// The names in what `clause` writes at column j; none if it writes no constructor or tuple there (11.2a).
/// The part of what `clause` writes at column j to which `steps` lead, each a constructor and a position among its explicit arguments; none if the clause does not write them (11.2a).
/// The place of the variable that a node has in hand, if it stands at one.
/// The rule and premise under which the text and the declarations are read.
/// The search at a tree node N (11.3, 11.4, 11.5): the first recursion candidate that is not passed
/// The step's binders, made in the scope in which this is called. `head` has the motive at which H's type is
/// they are compared by their arguments, and not run.
/// What 11.3 says at a tree node N.
/// What [`place`] has in hand at N.
/// What stands beneath 11.7's step.
/// What the term that a call is served by takes of the call's own arguments, for the elaborator: the places at which 11.8's
/// Where a call descends, for the elaborator: the place at which the call writes the part (y's; in a block, the
/// Whether `a` is what `clause` writes at column j, written again; a blank inside `a` fits whatever the clause writes there (11.2).
/// Whether `place` is `above`, or lies beneath it.
/// ȳ , y' , H: what 11.7's step binds, in that order. H stands straight after y': the step's type forces it.
const EMISSION: Asked = Asked {
const TEXT: Asked = Asked {
fn at_data<S: Sem>(
fn barred_by<S: Sem>(
fn beneath<S: Sem>(
fn call_at<T: Types>(c: InClause<'_, T>) -> CallAt<T> {
fn front<S: Sem>(
fn later<T: Types>(node: &NodeRecord<T>, place: &PatPlace<T>) -> bool {
fn place_in_hand<T: Types>(node: &NodeRecord<T>) -> Option<&PatPlace<T>> {
fn premises<S: Sem>(
fn read_at<'a, T: Types>(
fn s_at<'a, S: Sem>(
fn step_admitted_once<S: Sem>(
fn taken<T: Types>(
fn taken_at<T: Types>(label: &Label<T>, place: &PatPlace<T>) -> Option<T::Con> {
impl<'a, T: Types> Search<'a, T> {
impl<T: Types> Searched<'_, T> {
mod fixtures;
mod from_text;
mod reach;
mod serve;
mod tests;
mod together;
pub enum Placed<T: Types> {
pub fn descends_at<T: Types>(
pub fn is_written_again<T: Types>(
pub fn left_at_a_leaf<S: Sem>(
pub fn names_beneath<T: Types>(
pub fn node<S: Sem>(
pub fn part_written<'c, T: Types>(
pub fn place<S: Sem>(
pub fn takes<T: Types>(nodes: &Nodes<T>, call: CallId) -> Option<Vec<&PatPlace<T>>> {
pub fn takes_by_the_calls_choice<T: Types>(
pub use serve::serve;
pub use together::together;
pub(crate) fn at_or_beneath<T: Types>(place: &PatPlace<T>, above: &PatPlace<T>) -> bool {
pub(crate) fn same_place<T: Types>(a: &PatPlace<T>, b: &PatPlace<T>) -> bool {
pub(crate) mod descent;
struct AtData<T: Types> {
struct Beneath<T: Types> {
struct Front<T: Types> {
struct Search<'a, T: Types> {
struct Searched<'a, T: Types> {
type Sorted<'f, T> = (
use crate::deriv::{NodeAt, Outcome, Rec, RecParts, Split};
use crate::judge::{self, Formed};
use crate::sem::{
use crate::state::{
use crate::text::{CallArg, CallId, Clause, Function, Pat, PatPlace, PatVar, Pool, Unserved};
use crate::tree::{self, Alive};
use crate::why::{
use crate::{faces, lower, split, unify};
use descent::{InClause, Reads};
use std::cell::RefCell;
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
};
};
