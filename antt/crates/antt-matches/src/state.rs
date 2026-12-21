










































































































































































                                    at,
                                    name: Some(name),
                                clause,
                                Pat::Dimension {
                                return Ok(());
                                ty: value,
                                value,
                                var,
                                | Pat::Variable { name, at },
                                }
                            )) => Hint::Pattern(*at, clause, *name),
                            .clauses
                            .collect(),
                            .iter()
                            .map(|c| ClauseAt { id: c.id, at: c.at })
                            _ => Hint::Nothing,
                            Bound {
                            Brought::Column { implicit: false }
                            if !s.assume(face.face)? {
                            s.debug_check(Subject::Value(value), gone)
                            side.ty = s.under_type(side.ty, rho)?;
                            side.value = s.under(side.value, rho)?;
                            Some((
                            taken += 1;
                            ty: self.goal,
                            value: face.value,
                            was.0,
                            }
                            },
                        (f.clauses.first()).map(|c| (c.id, &c.explicit[taken..taken + dims]));
                        ));
                        *dim = (new.var, new.value);
                        *f = FieldNow::Solved;
                        .and_then(|p| p.place.clone());
                        .any(|v| v.sort.is_pretype());
                        .collect();
                        .filter_map(Entry::as_variable)
                        .filter_map(|(d, place)| Some((d.0, place.clone()?))),
                        .find(of_the_field)
                        .iter()
                        .map(|k| match written.map(|(clause, pats)| (clause, &pats[k])) {
                        c.copied_by = Some(by);
                        clauses: f
                        dimensions: dims as u32,
                        e.ty = s.under_type(e.ty, rho)?;
                        equations = true;
                        face.through(s, rho)?;
                        for side in [&mut e.target, &mut e.scrutinee] {
                        left: goal,
                        let value = Typed {
                        renamed.push((
                        rho = rho.and(was.0, value);
                        s.debug_check(Subject::Value(e.scrutinee), gone)?;
                        s.debug_check(Subject::Value(e.target), gone)?;
                        s.scope(|s| {
                        Some(Plicity::Constraint) => Brought::Constraint,
                        Some(Plicity::Explicit) | None => {
                        Some(Plicity::Implicit) => Brought::Column { implicit: true },
                        ty: goal,
                        value: goal,
                        writes: (f.explicit - taken) as u32,
                        }
                        }
                        })
                        })?;
                        };
                    "every step brings the columns' own slots up to date"
                    && self.delta[i + 1..]
                    (c.dims.iter().zip(&c.places))
                    .as_ref()
                    .case
                    .clauses
                    .collect(),
                    .collect(),
                    .find(|(was, _)| *was == e.key())
                    .is_some_and(|case| case.cubes_before.contains(&c.dims[0].0));
                    .iter()
                    .iter()
                    .map(|c| ClauseAt { id: c.id, at: c.at })
                    .map(|v| v.sort)
                    .map_or(e.key(), |r| r.1.var)
                    .refused(s, Why::GoalIsAPretype { goal, node }, f.at)
                    // (An extension type hands out no binder to name a dimension after: each is named as the first
                    // clause names it, so that a refusal shows the text's own name.)
                    _ => EntryKind::Variable,
                    _ => {}
                    asked,
                    binders += 1;
                    binders += dims;
                    bound,
                    Brought::ByTheRider => Role::BroughtIn(nth),
                    Brought::Column { .. } | Brought::Constraint => Role::Argument,
                    brought_in: by_the_rider.then_some(nth),
                    copied_by: None,
                    dims: vec![(var, value)],
                    equation: (**e).clone(),
                    face.change(s, |s, value| s.apply(value, arg))?;
                    face.change(s, |s, value| s.ext_apply(value, &values))?;
                    face.change(s, |s, value| s.under(value, rho))?;
                    faces: Vec::new(),
                    FieldNow::Unsolved(x) | FieldNow::Spared(x) if *x == was => *x = new.var,
                    for (was, (var, value)) in c.dims.iter().zip(dims) {
                    for dim in c.dims.iter_mut().filter(|dim| dim.0 == was) {
                    for face in &c.faces {
                    for face in &mut c.faces {
                    held.is_owed_nothing(&self.label.trail),
                    here = &mut parts.make_mut()[k].1;
                    if f.holds(x) {
                    if let Role::Equation(e) = &mut v.role {
                    if let Role::Equation(e) = &v.role {
                    let (value, ty) = row.held.read(s, &self.label.trail)?;
                    let as_what = match f.binders.get(binders) {
                    let dims = s.fresh_dims(&hints);
                    let hints: Vec<Hint<T>> = (0..dims)
                    let hints: Vec<Hint<T>> = c.dims.iter().map(|d| Hint::Like(d.0)).collect();
                    let new = Bound::fresh(s, ty, Hint::Like(v.bound.var));
                    let of_the_field = |p: &&Present<T>| p.part == Part::Field(field);
                    let place = (self.node(node).telescope.iter())
                    let sort = of_the_next(&st);
                    let sort = s.sort(goal);
                    let ty = s.under_type(v.bound.ty, &rho)?;
                    let why = Why::TooFewDimensions {
                    let written =
                    None => s.sort(ty)?,
                    None => Walked::RanOut(here.names()),
                    Ok(ty.map(|ty| Subject::Value(Typed { value, ty })))
                    origin: CubeOrigin::Argument,
                    parts.iter().position(|(f, _)| f == first)
                    path = &path[1..];
                    place,
                    places: vec![place],
                    q: v.bound,
                    renamed.push((v.bound.var, new));
                    return Err(Failed::new(why, st.label.clone(), f.at, s.here()).into());
                    rho = rho.and(v.bound.var, new.value);
                    role,
                    Role::Equation(_) => EntryKind::Equation,
                    Role::Hypothesis { .. } | Role::Below { .. } => EntryKind::Hypothesis,
                    s.debug_check(Subject::Type(v.bound.ty), gone)?;
                    settle(sort, s, asking(goal, Premise::GoalSort), &st.label, f.at)?
                    Some((v.bound.var, HypothesisOf::Field(place)))
                    Some(place) => Walked::Has(place),
                    Some(sort) => sort,
                    sort,
                    st.bring_in(s, dom, cod, as_what, sort)
                    st.bring_in_the_boundary(s, &hints).map(|()| true)
                    taken += dims;
                    todo.extend(parts.iter().rev().copied());
                    todo.extend(parts.make_mut().iter_mut().rev().map(|(_, part)| part));
                    v.bound.ty = s.under_type(v.bound.ty, rho)?;
                    vec![Typed {
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    };
                    };
                    }],
                && *con == self.con
                && sort.is_pretype()
                (bound.var, bound.value, Some(ty))
                (FieldNow::Opened(parts), Some((first, _))) => {
                (FieldNow::Opened(parts), Some(k)) => {
                (here, _) => return (here, path),
                (None, parts) => todo.extend(parts.steps().map(|(step, p)| (place.then(step), p))),
                (Some(_), _) | (None, Parts::Whole) => solved.push(place),
                (Some(v.bound.ty), kind)
                (Some(x), _) if stands_at(x, &place) => {}
                (var, value, None)
                )
                ),
                );
                *ty = s.under_type(*ty, rho)?;
                *x = new.var;
                + 256,
                + size_of::<Equation<T>>()
                + size_of_val(rho.puts())
                ..
                .any(|x| self.delta[i + 1..].iter().any(|e| e.binds(*x)));
                .entries
                .extend(old.iter().map(Entry::in_a_segment));
                .iter()
                // (Every explicit pattern has its column; a clause names a binder further on, and what stands here
                // (some of a cube's dimensions and not all: an extension type's elements bind them all at once)
                // 2: a cube with no face, if an entry at a pretype stands after it (15.3).
                // 3: under the equations of a split of x, a cube that stood before x.
                // is no Π: an extension type, say, whose dimensions no clause takes. Nothing more is brought in.)
                _ => break,
                _ => None,
                _ => None,
                _ => None,
                _ => None,
                _ if taken < f.explicit => return Err(arity(&st, s, Some(taken as u32)).into()),
                arity(&st, s, Some(taken as u32))
                Asking::of(
                before: self.last.clone(),
                break walked.clone();
                break Walked::Has(self.target[place.index].clone());
                break;
                break;
                clauses: f
                ColumnThen { value, ty }
                counts: f.clauses.iter().map(|c| c.explicit.len() as u32).collect(),
                debug_assert!(
                declared: declared.map(|declared| (declared, st.goal)),
                entries: (st.delta.iter().filter_map(Entry::as_variable))
                entry: None,
                Entry::Cube(_) if !s.checks_what_computes() => {}
                Entry::Cube(c) => c.dims.iter().map(|d| d.0).collect(),
                Entry::Cube(c) => out.extend(
                Entry::Cube(c) => out.extend(c.dims.iter().map(|d| d.0)),
                Entry::Cube(c) => Some(&c.places[c.dims.iter().position(|dim| dim.0 == x)?]),
                Entry::Cube(c) => {
                Entry::Cube(c) => {
                Entry::Cube(c) => {
                Entry::Cube(c) => {
                Entry::Variable(_) => {}
                Entry::Variable(v) => (v.bound.var == x).then_some(&v.place),
                Entry::Variable(v) => out.extend(v.place.clone().map(|place| (v.bound.var, place))),
                Entry::Variable(v) => vec![v.bound.var],
                Entry::Variable(v) => {
                Entry::Variable(v) => {
                Entry::Variable(v) => {
                Entry::Variable(v) if v.bound.var == was => v.bound = new,
                Err(_) => None,
                face,
                field.for_each_var(&mut |f| match f {
                field.for_each_var(&mut |f| {
                field.unsolved_into(&mut block);
                field: *field,
                FieldNow::Opened(parts) => todo.extend(parts.iter().map(|(_, part)| part)),
                FieldNow::Opened(parts) => todo.extend(parts.iter().rev().map(|(_, part)| part)),
                FieldNow::Opened(parts) => {
                FieldNow::Solved => {}
                FieldNow::Solved | FieldNow::Spared(_) => {}
                FieldNow::Unsolved(_) | FieldNow::Spared(_) | FieldNow::Solved => {}
                FieldNow::Unsolved(x) => out.push(*x),
                FieldNow::Unsolved(y) | FieldNow::Spared(y) if *y == x => return true,
                fields.iter().find(|(g, _)| *g == f).map(|(_, p)| p.clone())
                finish(s, stop, asking, self.clone(), at)
                for face in &mut c.faces {
                for face in &mut c.faces {
                for face in &mut c.faces {
                Formed::Ext { dims } if taken + dims <= f.explicit => {
                Formed::Ext { dims } if taken < f.explicit => {
                Formed::Pi { dom, cod } => {
                goals,
                holds: Some(here),
                invariant,
                kept_by_the_rider || before_the_split
                kind: FaceKind::Goal,
                label: self.label.clone(),
                last: node.before.clone(),
                len: self.len - 1,
                let (value, ty) = held.as_held();
                let (var, value) = s.fresh_dims(&[Hint::Binder(cod)])[0];
                let asked = Asked::new(Rule::Root, premise);
                let asking = Asking::of(Asked::new(Rule::Lowering, Premise::Carrying), Vec::new());
                let before_the_split = self
                let bound = Bound::fresh(s, ty, Hint::Binder(cod));
                let held = &self.label.row(slot).held;
                let held = |s: &mut S| {
                let kept_by_the_rider = c.faces.is_empty()
                let kind = match v.role {
                let mut path = path.clone();
                let node = Asked::new(Rule::Root, Premise::GoalSort);
                let role = match as_what {
                let sort = match known {
                list: self.nodes.clone(),
                live => f(live),
                names: here.names(),
                names: names.clone(),
                node: *node,
                node: *node,
                None => {
                Ok(mut node) => node.before.take(),
                other => out.push(other.key()),
                Parts::Con(_, parts) | Parts::Tuple(parts, _) => {
                Parts::Whole => {}
                path.push(f);
                path: path.clone(),
                position: *position,
                position: *position,
                ran_out @ Walked::RanOut(_) => ran_out,
                renamed
                return Err(a_proof(&st, s).into());
                return Err(a_proof(&st, s).into());
                return Err(Invariant::NamesWhatHasLeft);
                return Err(Invariant::Telescope);
                return Err(Invariant::Telescope);
                role: Role::Equation(_),
                Role::Below { .. } => Some((v.bound.var, HypothesisOf::Below)),
                Role::BroughtIn(nth) => Some(nth),
                Role::Equation(e) => Some(EquationAt {
                Role::Hypothesis { node, field } => {
                row.own = None;
                s.debug_check_of(held, gone)?;
                self.apply_the_faces(s, bound.value)?;
                self.apply_the_faces(s, value)?;
                self.delta.push(Entry::Cube(Cube {
                self.delta.push(Entry::Variable(Variable {
                Some(Place::Field(*k, path))
                Some(sort) => *sort,
                sort,
                st.label
                state: self.told(),
                step,
                value,
                walked: RefCell::new(None),
                Walked::Has(here) => match Self::one_step_down(&here, node.step) {
                what: Undesigned::Proof,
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
                }));
                }));
                }),
                });
                });
                },
                };
                };
                };
                };
            && let Some((_, part)) = parts.iter().find(|(f, _)| f == first)
            (here, path) = (part, rest);
            (Parts::Con(c, slots), PatStep::Con(d, k)) if *c == d => slots.get(k).copied(),
            (Parts::Tuple(slots, labels), _) => labels.part(slots, step).copied(),
            (Place::Con(c, args), TargetStep::Con(named, i)) if *c == named => args.get(i).cloned(),
            (Place::Field(k, path), TargetStep::Field(f)) => {
            (Place::Other { names }, TargetStep::Field(_)) => Some(Place::Other {
            (Place::Record(fields), TargetStep::Field(f)) => {
            (self.plain.drain(at..)).partition(|y| these.contains(y));
            *node.walked.borrow_mut() = Some((self.con, walked.clone()));
            + size_of::<ColumnThen<T>>() * self.columns.len()
            + size_of::<Entry<T>>() * self.delta.len()
            + size_of::<Present<T>>() * self.telescope.len()
            + size_of::<Rc<NodeRecord<T>>>() * self.nodes.len();
            + size_of::<Rc<Rho<T>>>() * self.trail.len()
            + size_of::<Slot>() * self.columns.len()
            + size_of::<SlotRow<T>>() * self.rows.len()
            + size_of::<T::Var>() * self.plain.len()
            .among(self.live())
            .any(|x| self.position(x).is_none())
            .beneath(Nodes {
            .clauses
            .cloned()
            .cloned()
            .collect()
            .collect()
            .collect()
            .collect()
            .collect()
            .collect()
            .collect()
            .collect()
            .collect();
            .collect();
            .collect();
            .collect();
            .columns
            .delta
            .delta
            .delta
            .expect("the variable in hand is live (3.4)");
            .faces
            .filter(|&i| self.standing(i) == Standing::Movable)
            .filter(|&i| self.standing(i) == Standing::Stays)
            .filter(|e| keys.contains(&e.key()))
            .filter(|e| keys.contains(&e.key()))
            .filter(|e| xi.contains(&e.key()))
            .filter(|key| !left_out.contains(key))
            .filter(|row| row.own == Some(was))
            .filter(|v| matches!(v.role, Role::Copy { node: of } if of == node))
            .filter(|v| matches!(v.role, Role::Equation(_)))
            .filter(|v| matches!(v.role, Role::Hypothesis { .. } | Role::Below { .. }))
            .filter_map(Entry::as_cube)
            .filter_map(Entry::as_variable)
            .filter_map(Entry::as_variable)
            .filter_map(Entry::as_variable)
            .filter_map(Entry::as_variable)
            .filter_map(Entry::as_variable)
            .filter_map(Entry::as_variable)
            .filter_map(|i| self.delta[i].as_variable().map(|v| v.bound))
            .filter_map(|n| n.positions.first().copied().flatten())
            .filter_map(|row| row.own)
            .filter_map(|v| match v.role {
            .find(|c| !c.faces.is_empty())
            .find(|v| v.bound.var == x && !self.is_dead(x))
            .find_map(|v| match &v.role {
            .flat_map(|c| &c.named)
            .into_iter()
            .into_iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter_mut()
            .label
            .label
            .map(Entry::in_a_segment)
            .map(|&slot| {
            .map(|(face, value)| Face {
            .map(|e| {
            .map(|i| self.delta[i].key())
            .map(|k| Slot(k as u32))
            .map(|p| p + 1)
            .map(|v| (v.bound.var, v.bound.ty))
            .map(|v| v.bound.var)
            .map(|v| v.bound.var)
            .max()
            .partition(|e| keys.contains(&e.key()));
            .placed(self.places())
            .position(in_hand)
            .position(|e| xi.contains(&e.key()) || leave.iter().any(|x| e.binds(*x)))
            .position(|row| row.own == Some(x))
            .rows
            .rows
            .unwrap_or(0);
            .unwrap_or(self.delta.len());
            .with_equations(self.equations())
            .with_hypotheses(self.hypotheses())
            // 1: a variable at a pretype.
            // A cube has a dimension; no binder stands twice in Δ.
            // An equation's type is a Kan type (15.5 (b)).
            // Reading a slot's value brings it up to date, which is costly, so the read is handed over as a closure and is done only in a run that looks at it.
            _ => None,
            _ => None,
            _ => None,
            ahead.push(node);
            at,
            back = &node.before;
            brought_in: None,
            case.fields.iter().for_each(|f| f.unsolved_into(&mut live));
            case: None,
            columns: Vec::new(),
            copied_by: None,
            dead: Vec::new(),
            delta: Vec::new(),
            dims,
            Dom::Dimension => {
            Dom::Proof(..) => unreachable!("answered above"),
            Dom::Term(ty) | Dom::Cofibration(ty) => {
            Entry::Cube(_) => (None, EntryKind::Cube),
            Entry::Cube(_) => None,
            Entry::Cube(c) => c.brought_in,
            Entry::Cube(c) => c.dims.iter().any(|d| d.0 == x),
            Entry::Cube(c) => c.dims.iter().map(|d| d.0).collect(),
            Entry::Cube(c) => c.dims[0].0,
            Entry::Cube(c) => Entry::Cube(c.clone()),
            Entry::Cube(c) => SegEntry::Cube(c.dims.clone()),
            Entry::Cube(c) => Some(c),
            Entry::Cube(c) => {
            Entry::Variable(_) => None,
            Entry::Variable(v) => Entry::Variable(v.clone()),
            Entry::Variable(v) => match v.role {
            Entry::Variable(v) => SegEntry::Variable(v.bound),
            Entry::Variable(v) => Some(v),
            Entry::Variable(v) => v.bound.var == x,
            Entry::Variable(v) => v.bound.var,
            Entry::Variable(v) => v.sort.is_pretype(),
            Entry::Variable(v) => vec![v.bound.var],
            Entry::Variable(v) => {
            Err(stop) => {
            faces,
            Failed::new(why, st.label.clone(), f.at, s.here())
            Failed::new(why, st.label.clone(), f.at, s.here())
            false => Ok(value),
            field.let_go(&mut todo);
            FieldNow::Opened(parts) => FieldNow::Opened(parts.clone()),
            FieldNow::Solved => FieldNow::Solved,
            FieldNow::Spared(x) => FieldNow::Spared(*x),
            FieldNow::Unsolved(x) => FieldNow::Unsolved(*x),
            for field in &mut case.fields {
            for field in &mut case.fields {
            for row in &self.label.rows {
            for x in case.cubes_before.iter_mut().filter(|x| **x == was) {
            form,
            goal,
            goals.push(sort);
            gone: Segment::empty(),
            held,
            here = &node.before;
            here = match Rc::try_unwrap(node) {
            if !settle(brought, s, asking(goal, Premise::Carrying), &st.label, f.at)? {
            if !settle(brought, s, asking(goal, Premise::Carrying), &st.label, f.at)? {
            if !solving.is_some_and(|w| field.holds(w)) {
            if !sort.is_pretype() {
            if binders.is_empty() || twice {
            if let Entry::Cube(c) = entry {
            if let Entry::Cube(c) = entry {
            if let Entry::Cube(c) = entry {
            if let Entry::Variable(Variable {
            if let Some((con, walked)) = &*node.walked.borrow()
            if let Some(ty) = &mut ty {
            if live.iter().any(|x| self.position(*x).is_none()) {
            if row.own.is_some_and(|own| entry.binds(own)) {
            implicit,
            InAStep::Above(y, named) => InAStep::Above(*y, named.clone()),
            InAStep::AdmittedOnce => InAStep::AdmittedOnce,
            index,
            index: self.index,
            kind,
            known.and_then(|known| known.entries.get(so_far).copied())
            label: Label::empty(form),
            label: self.label.copied(s),
            last: Some(Rc::new(TargetPathNode {
            len: self.len + 1,
            let (head, _) = judge::formed(s, &st.label, goal, head_form, f.at, |s| {
            let (head, _) = judge::formed(s, &st.label, goal, head_form, f.at, |s| {
            let (value, ty) = row.held.read(s, &trail)?;
            let binders: Vec<T::Var> = match entry {
            let brought = match head {
            let brought = st.bring_in(s, dom, cod, Brought::ByTheRider, sort);
            let field = &case.fields[k];
            let Formed::Pi { dom, cod } = head else {
            let goal = st.goal;
            let goal = st.goal;
            let its = self.delta.iter().find_map(|entry| match entry {
            let mut live = Vec::new();
            let mut named = Vec::new();
            let next = match (&*here, path.split_first()) {
            let row = self.label.row(slot);
            let slot = self.label.add_whole(value, None, Some(var), false);
            let slot = self.label.add_whole(value, ty, Some(var), implicit);
            let so_far = st.delta.iter().filter_map(Entry::as_variable).count();
            let Some(node) = back else {
            let sort = match known.and_then(|known| known.goals.get(goals.len())) {
            let sort = of_the_next(&st);
            let twice = binders
            let why = Why::Arity {
            let why = Why::NotDesigned {
            list: self.nodes.clone(),
            match &self.row(slot).parts {
            match (here, next) {
            match (row.own, &row.parts) {
            match entry {
            match entry {
            match entry {
            match entry {
            match entry {
            match entry {
            match field {
            match field {
            match field {
            matches!(its, Some(Some(its)) if crate::rec::same_place(its, place))
            move || {
            NodeKind::Ind(r) => NodeKind::Ind(r.clone()),
            NodeKind::Opening(fields) => NodeKind::Opening(fields.clone()),
            NodeKind::Rec(r) => NodeKind::Rec(r.clone()),
            NodeKind::Split => NodeKind::Split,
            nodes: Vec::new(),
            None => Rc::new(RootSorts {
            None => TargetPath::empty(),
            Ok(label) => Failed::new(why, label, at, s.here()),
            order.push(slot);
            origin: CubeOrigin::Goal,
            own,
            parts.let_go(&mut named);
            parts: Parts::Whole,
            Parts::Con(_, slots) | Parts::Tuple(slots, _) => slots,
            Parts::Con(c, _) => (PatStep::Con(*c, k), *slot),
            Parts::Con(c, slots) => Parts::Con(*c, slots.clone()),
            Parts::Tuple(_, labels) => (labels.step(k), *slot),
            Parts::Tuple(slots, labels) => Parts::Tuple(slots.clone(), labels.clone()),
            Parts::Whole => &[][..],
            Parts::Whole => Parts::Whole,
            Parts::Whole => unreachable!("it has no part"),
            path: self.path.then(step),
            path: TargetPath::empty(),
            places,
            places.push(Some(PatPlace::column(self.label.columns.len())));
            plain: Vec::new(),
            reached: false,
            return crate::statement::lambda::bind_again(self, s, puts, leave, xi, by);
            return Err(arity(&st, s, None).into());
            return Err(Invariant::Slots);
            return None;
            return Ok(Err(Fault::StateBroken {
            return Ok(false);
            return Vec::new();
            return Vec::new();
            return;
            return;
            Role::Argument => Role::Argument,
            Role::Below { node } => Role::Below { node: *node },
            Role::BroughtIn(nth) => Role::BroughtIn(*nth),
            Role::Component => Role::Component,
            Role::Copy { node } => Role::Copy { node: *node },
            Role::Equation(e) => Role::Equation(e.clone()),
            Role::Field { position, path } => Role::Field {
            Role::Hypothesis { node, field } => Role::Hypothesis {
            Role::Index { node, position } => Role::Index {
            root: None,
            root_bound_from: None,
            row.held = Carried::new(value, ty, &label.trail);
            row.own = Some(new.var);
            rows: Vec::new(),
            s,
            s.carries_late();
            self.gone
            self.gone.entries.push(entry.in_a_segment());
            self.label.brought_up(s, self.label.columns[column])?;
            self.label.columns.push(slot);
            self.label.columns.push(slot);
            self.label.plain = self.live();
            self.label.row_mut(slot).own = Some(copy);
            self.rename(*was, *new, by);
            self.take_out(*x);
            size_of::<Entry<T>>() * (old.len() + new.len())
            slot: self.label.slot_of(entry.key()),
            Some(known) => known.clone(),
            Some(node) => TargetPath {
            Some(Place::Field(k, path)) => Some((*k, path)),
            Standing::Movable
            Standing::Stays
            step_names: None,
            steps.push(node.step);
            through: trail.len() as u32,
            through: u32::MAX,
            todo.extend(named.into_iter().map(|p| p.1));
            trail: Vec::new(),
            true => f(s, value),
            ty,
            ty,
            ty,
            value = s.under(value, rho)?;
            value,
            value,
            var: entry.key(),
            walked = match walked {
            Walked::Has(here) => Held {
            Walked::Has(place) => Walked::Has(place.clone()),
            Walked::RanOut(names) => Held { holds: None, names },
            Walked::RanOut(names) => Walked::RanOut(names.clone()),
            Why::Internal(Fault::StateBroken { invariant, state }),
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
            })
            })
            })
            })
            })
            }) = entry
            })),
            }));
            }),
            }),
            });
            })?;
            })?;
            },
            },
            },
            },
            },
            },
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
        &'a mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self.rows[slot.0 as usize]
        &self,
        &self,
        &self,
        &self,
        &self,
        &self.nodes[id.0 as usize]
        &self.rows[slot.0 as usize]
        (here, path)
        (in_hand + 1..self.delta.len())
        (in_hand + 1..self.delta.len())
        (self.delta.iter())
        (self.delta.iter())
        (self.delta.iter())
        (self.label.asked(answer, s, by, about, at)).map_err(|failed| self.told_here(failed))
        (self.plain.iter_mut().filter(|y| **y == x)).for_each(|y| *y = new);
        (self.value, &trail[through..])
        (self.value, self.ty)
        (slots.iter().enumerate()).map(move |(k, slot)| match self {
        )
        );
        *self = Carried { value, ty, through };
        // (iii) is said of every state in which no equation stands.
        // (one substitution, which grows: what the implementation prepares for it is not made anew for each entry)
        // (the old binder, the new one; a dimension's type is its own value, and is not read)
        // (the rider works at the root, where nothing of Δᵍ has left or been bound again)
        // (the sort of the next variable's type, if it is known)
        // (Under an assumed face a substitution gives the value as that face restricts it. The three places that assume one read
        // (where no clause wants a binder more, the goal's head form is not asked)
        // A direct slot's own variable is live (4.2).
        // an element of that type: it is applied at all the dimensions together (`p @ i`, which meets
        // An unsolved field of the case in hand is live (3.7).
        // Back from the place's last step to the nearest one down to which the walk is kept, and forward again from there.
        // nothing that is held so: [`crate::faces`]' check of a face, `lower::pi_over`, and [`State::check`].)
        // one past the last binder that some clause writes by name
        // p's own boundary; the plain `p i` is another term, and no application at all of a `⟨i⟩ t`).
        // The goal IS an extension type here, so the value at each face of a cube that stands already is
        // What the step's record keeps of this, and the trail; with a round figure for the record itself and its equation.
        /// Its position among the constructor's declared fields.
        /// k, from 0.
        /// The node.
        /// The node.
        /// The node.
        /// The node.
        /// The path from the field to this component; empty for the field itself.
        /// The position of its field z among the constructor's declared fields.
        /// Whether it is written `{x : A}`.
        about: &[Typed<T::V>],
        about: &[Typed<T::V>],
        answer: Ask<R>,
        answer: Ask<R>,
        as_what: Brought,
        at: T::At,
        at: T::At,
        at: T::At,
        at: T::At,
        at_none: impl FnOnce(&mut S) -> FailedOf<S>,
        block
        block.sort_by_key(|x| self.position(*x));
        by: Asked,
        by: Asked,
        by: Asked,
        by: Asked,
        Carried {
        Carried {
        Carried::as_it_stood(self.value, self.ty)
        Carried::new(value, ty, &self.trail)
        cod: T::Clo,
        dom: Dom<T>,
        f: &Function<T>,
        f: impl FnOnce(&mut S, T::V) -> Ask<T::V>,
        failed
        false
        field: usize,
        for &(var, value) in &dims {
        for (i, entry) in self.delta.iter().enumerate() {
        for (was, new) in &renamed {
        for column in 0..self.label.columns.len() {
        for entry in &mut self.delta {
        for entry in &mut self.delta {
        for entry in &mut self.delta {
        for entry in &mut self.delta[..from] {
        for entry in &mut self.delta[from..] {
        for entry in &old {
        for entry in &self.delta {
        for entry in self.delta.iter().filter(|e| !self.is_dead(e.key())) {
        for entry in self.delta.iter().filter(|e| !self.is_dead(e.key())) {
        for k in named.iter() {
        for node in ahead.into_iter().rev() {
        for rho in trail.iter().skip(self.through as usize) {
        for row in &mut label.rows {
        for row in &mut self.label.rows {
        for row in self
        for x in leave {
        form: Form,
        if !equations {
        if !matches!(self, FieldNow::Opened(_)) {
        if !self.is_owed_nothing(trail) {
        if case.node != equation.put_by {
        if cfg!(debug_assertions) {
        if cfg!(debug_assertions) {
        if f.clauses.iter().any(|c| c.explicit.len() != f.explicit) {
        if let Brought::Column { implicit } = as_what {
        if let Dom::Proof(..) = dom {
        if let Err(invariant) = self.check_the_shape() {
        if let FieldNow::Opened(parts) = self {
        if let Some(case) = &mut self.case {
        if let Some(case) = &mut self.case {
        if let Some(case) = &self.case {
        if let Some(slot) = slot {
        if self
        if self.is_dead(x) {
        if self.label.plain.is_empty() {
        if self.nothing_leaves() {
        if self.reached { &self.plain } else { &[] }
        if stays {
        implicit: bool,
        implicit: bool,
        judge::formed(s, &self.label, ty, by, at, at_none).map_err(|failed| self.told_here(failed))
        keys.extend(q);
        keys.push(self.delta[position].key());
        known: Option<&Rc<RootSorts<T>>>,
        known: Option<SortOf<T::Lv>>,
        Label {
        leave: &[T::Var],
        let (ahead, rest): (Vec<_>, Vec<_>) =
        let (dims, at) = judge::opened(s, self.goal, hints)?;
        let (low, high) = if from <= to { (from, to) } else { (to, from) };
        let (moved, kept): (Vec<_>, Vec<_>) = std::mem::take(&mut self.delta)
        let (mut ahead, mut back) = (Vec::new(), &place.path.last);
        let (mut here, mut path) = (self, path);
        let (mut here, mut path) = (self, path);
        let (mut taken, mut binders) = (0, 0);
        let (mut value, mut ty) = (self.value, self.ty);
        let (Some(case), Some(place)) = (&self.case, &equation.place) else {
        let (ty, kind) = match entry {
        let (value, ty) = self.read(s, trail)?;
        let (var, value, ty) = match dom {
        let a_proof = |st: &State<T>, s: &mut S| {
        let after = self.position(x).map_or(self.delta.len(), |at| at + 1);
        let arity = |st: &State<T>, s: &mut S, declared: Option<u32>| {
        let asking = |goal: T::V, premise| {
        let by = Asked::new(Rule::Lowering, Premise::Carrying);
        let by_the_rider = matches!(as_what, Brought::ByTheRider);
        let column = matches!(as_what, Brought::Column { .. });
        let columns = self.label.columns.iter().enumerate();
        let decl = &case.declared.cons[case.con];
        let entries = self
        let entry = self.delta.remove(self.position(x)?);
        let entry = self.take_out(x)?;
        let Face { face, value, .. } = *self;
        let faces = at
        let from = self
        let gone = &self.gone;
        let head_form = Asked::new(Rule::Root, Premise::TypeHead);
        let held = self.held_from_now(value, ty);
        let keys: Vec<T::Var> = old
        let left = Vec::from_iter(stay.chain(these.iter().copied()));
        let mut block = Vec::new();
        let mut equations = false;
        let mut goals = Vec::new();
        let mut here = &self.last;
        let mut here = self.before.take();
        let mut keys = self.movable_after(position, left_out);
        let mut label = self.clone();
        let mut order = Vec::with_capacity(self.rows.len());
        let mut out = Vec::new();
        let mut out = Vec::new();
        let mut places = Vec::new();
        let mut renamed: Vec<(T::Var, Bound<T>)> = Vec::new();
        let mut rho = s.bind(&puts);
        let mut solved = Vec::new();
        let mut st = State::empty(form, f.ty);
        let mut steps = Vec::with_capacity(self.len);
        let mut todo = vec![self];
        let mut todo = vec![self];
        let mut todo = vec![self];
        let mut todo = Vec::new();
        let mut todo: Vec<_> = (columns.map(|(j, slot)| (PatPlace::column(j), *slot))).collect();
        let mut todo: Vec<Slot> = self.columns.iter().rev().copied().collect();
        let mut walked = loop {
        let named = decl.at_place(place).names.closed_under(&decl.fields);
        let named_until = f
        let new = s.under_face(self.face, rho)?;
        let new = self.delta[self.delta.len() - keys.len()..].to_vec();
        let new = Vec::from_iter(these.iter().filter(|y| !self.plain.contains(y)).copied());
        let nth = self.delta.iter().filter_map(Entry::brought_in).count() as u32;
        let of_the_next = |st: &State<T>| {
        let old: Vec<Entry<T>> = self
        let own = size_of::<State<T>>()
        let place = column.then(|| PatPlace::column(self.label.columns.len()));
        let position = self
        let rho = Rc::new(rho);
        let root = self.root.as_ref().filter(|_| self.nothing_leaves())?;
        let slot = self.label.slot_of(x);
        let slots = match self {
        let Some(at) = self.plain.iter().position(|y| *y == x) else {
        let stands_at = |x: T::Var, place: &PatPlace<T>| {
        let state = self.told();
        let stay = (after..self.delta.len()).filter(|i| self.standing(*i) == Standing::Stays);
        let stay = stay.flat_map(|i| self.delta[i].binders());
        let stays = match &self.delta[i] {
        let through = (self.through as usize).min(trail.len());
        let through = self.through.max(trail.len() as u32);
        let trail = std::mem::take(&mut label.trail);
        let values: Vec<T::V> = dims.iter().map(|d| d.1).collect();
        loop {
        loop {
        match &self.holds {
        match &self.last {
        match (here, step) {
        match (self, step) {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self.settled(s) {
        match walked {
        node: NodeId,
        node: NodeId,
        node: NodeId,
        node: NodeId,
        NodeId((self.nodes.len() - 1) as u32)
        Nodes {
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok((value, ty))
        Ok((value, ty))
        Ok(BoundAgain { old, new, rho })
        Ok(label)
        Ok(Ok(()))
        Ok(st)
        Ok(true)
        order
        out
        out
        own: Option<T::Var>,
        path: &'p [T::Field],
        path: Vec<T::Field>,
        position: usize,
        position: usize,
        puts: Vec<(T::Var, T::V)>,
        Rc::make_mut(&mut self.nodes[id.0 as usize])
        read: Ask<R>,
        root.goals.last().copied()
        s.debug_check(Subject::Type(self.goal), gone)?;
        s.holds(
        s.holds(own + self.label.weight());
        s.holds(self.weight());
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
        Segment { entries }
        self.add(SlotRow {
        self.asked(read, s, by, &[], at)
        self.carried(self.label.settled(s), s, at)
        self.clone()
        self.clone()
        self.dead.contains(&x)
        self.delta
        self.delta
        self.delta
        self.delta
        self.delta = kept;
        self.delta.extend(moved);
        self.delta.iter().map(|e| self.tell(e)).collect()
        self.delta.iter().position(|e| e.binds(x))
        self.delta.push(Entry::Cube(Cube {
        self.delta.splice(at..at, entries);
        self.delta[low..high]
        self.face = new;
        self.goal = at.family;
        self.goal = s.inst(cod, value)?;
        self.goal = s.under_type(self.goal, rho)?;
        self.label
        self.label.form == Form::Statement
        self.label.is_bound_again(was, new.var);
        self.label.is_bound_again(x, copy);
        self.label.put_before(x, &left);
        self.label.trail.push(rho.clone());
        self.len
        self.len == 0
        self.let_go(&mut todo);
        self.move_to_the_end(&keys);
        self.nodes.push(Rc::new(record));
        self.plain.extend([ahead, new, rest].concat());
        self.refused(
        self.row(slot).held.read(s, &self.trail)
        self.rows
        self.rows.push(row);
        self.rows[slot.0 as usize].held.brought_up(s, &self.trail)
        self.segment(&keys)
        self.tell(&self.delta[self.position(x).expect("the entry is live (3.4)")])
        self.through as usize
        self.through as usize >= trail.len()
        self.through(s, &rho, from)?;
        self.told_here(self.label.refused(s, why, at))
        self.value = s.scope(|s| match s.assume(face)? {
        self.value = s.under_at_a_face(self.value, (self.face, new), rho)?;
        settle(answer, s, || Asking::of(by, about.to_vec()), self, at)
        size_of::<Label<T>>()
        size_of::<NodeRecord<T>>()
        Slot((self.rows.len() - 1) as u32)
        slot: Slot,
        solved
        Some(entry)
        Some(entry)
        st.root = Some(match known {
        State {
        State::initial_knowing(s, form, f, None)
        steps
        steps.reverse();
        TargetPath {
        TargetPath { last: None, len: 0 }
        TargetPlace {
        TargetPlace {
        trail: &[Rc<Rho<T>>],
        trail: &Trail<T>,
        ty: Option<T::V>,
        ty: T::V,
        value: T::V,
        while let (FieldNow::Opened(parts), Some((first, rest))) = (here, path.split_first())
        while let Some((place, slot)) = todo.pop() {
        while let Some(field) = todo.pop() {
        while let Some(field) = todo.pop() {
        while let Some(field) = todo.pop() {
        while let Some(mut field) = todo.pop() {
        while let Some(node) = here {
        while let Some(node) = here {
        while let Some(slot) = todo.pop() {
        while taken < f.explicit || binders < named_until {
        WhyEntry {
        xi: &[T::Var],
        {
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
        } else {
        })
        })
        }));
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
    ) -> (&'a mut FieldNow<T>, &'p [T::Field]) {
    ) -> Ask<()> {
    ) -> Ask<(T::V, Option<T::V>)> {
    ) -> Ask<(T::V, Option<T::V>)> {
    ) -> Ask<(T::V, Option<T::V>)> {
    ) -> Ask<bool> {
    ) -> Ask<BoundAgain<T>> {
    ) -> Made<S, State<T>> {
    ) -> Result<(Formed<T>, judge::Elements<T>), FailedOf<S>> {
    ) -> Result<R, FailedOf<S>> {
    ) -> Result<R, FailedOf<S>> {
    ) -> Result<R, FailedOf<S>> {
    ) -> Slot {
    ///
    ///
    ///
    ///
    ///
    ///
    ///
    ///    new binders made so far;
    /// "the type that P gives it there", which is this under θ. A dimension has none.
    /// (13.2), a cube's every dimension. There `delta` is all of Λ, live and dead, in Λ's order, with the
    /// (18.4, `StateBroken`), and refuses nothing of the user's.
    /// (3.7). It is unsolved: a solved field has left. **Whether a variable is a field "of this case"
    /// (3.7): what 6.3 leaves out at Field in the node's own case, and at Binder on a `rec` node's ȳₖ.
    /// ([`Carried`]), and a case that adds its own rows to its node's record gets a copy of that one.
    /// ([`crate::sem::Leaf::left_out`]).
    /// ([`crate::sem::Leaf::live`]).
    /// ([`Failed::among`]).
    /// ([`Failed::placed`]).
    /// ([`Failed::with_equations`]), and the nodes above ([`Failed::beneath`]).
    /// ([`Failed::with_equations`]).
    /// ([`Label::settled`]): whoever words it reads it when the scopes of the place have ended. A stop that is met on the
    /// ([`State::through`]). In a label that a STOP is told with, something may be owed: after a stop nothing can be
    /// (`f : (p : ℕ × ℕ) → [ i = 0 ] → ℕ ; f (a , b) = a`, which has an opening and no split). A function
    /// (a) A path constructor's case (14.2).
    /// (An opening sets [`FieldNow::Opened`] first. An entry of a reach, and the y of a `rec` node, go
    /// (b) A goal whose head form is an extension type, where the clauses write patterns for ī.
    /// (c) A dimension argument of the declared telescope.
    /// **In a statement** ([`State::nothing_leaves`]): (i) is held of every binder of Λ, the dead too: each stands at
    /// **In the statement of a clause alone** ([`State::nothing_leaves`]): the binders of Λ that are dead
    /// **indirect**, because its variable has been solved, split or opened, or because 4.7 made
    /// **What ρ_w copies** (6.1, 6.3): "w, the equation in hand and Ξ, and nothing else". This is the
    /// 1. each entry of `xi` (keys, in Δ's order) gets a new binder, at its type under `puts` and the
    /// 11.8's p̄. These are not carried: 11.8, 3 puts θ through them, which replaces every variable
    /// 14.1 (b): the goal is an extension type, and the clauses write patterns for its dimensions.
    /// 2. the entries listed in `leave` leave Δ;
    /// 3. the whole substitution goes through the state;
    /// 3.9's invariants, for a debug build to check after every step. A breach is antt's own fault
    /// 4. Ξ, under its new binders and with its roles kept, stands last, in order.
    /// [`Carried::read`], and the result is kept. For a state that its holder owns: it goes down by value into
    /// [`crate::unify::equations`] resets the roles at *yes*.
    /// [`FieldNow::reach`], to change what is reached: 8.2 sets [`FieldNow::Opened`] there.
    /// [`Function::explicit`], and the binders after it up to the last one that some clause writes by
    /// [`judge::formed`], at the state's label; a refusal is told among the state's live binders.
    /// [`Label::asked`], at the state's label; a refusal is told among the state's live binders
    /// [`Label::put_before`], of what stays after `x` and of `these`: a step at `x` does not bind them again. The first such step starts the list.
    /// [`Label::refused`], at the state's label, among its live binders ([`Failed::among`]).
    /// [`Label::settled`] has made, and of a column's own slot, which every step brings up to date
    /// [`NodeRecord::columns`] it is not carried: 11.8, 5's `ē[ρ ≔ s̄]` is `ē[θ]`, by [`Present::was`].
    /// [`State::bind_again`] appends copies where a tree's state binds again (13.4). It is a fact of the state's own
    /// [`State::bind_again`] is called for Δ₂.
    /// [`State::initial`], of a function at whose root it has run before: `known` has the sorts that it asked then.
    /// [`State::left_out`], each with what it is a hypothesis of: for a refusal's words ([`Failed::with_hypotheses`]).
    /// [`State::solved_places`], at the node.
    /// `(c', i)`: the i-th field of a constructor c', from 0.
    /// `(ī ; φₖ ↦ nₖ)`.
    /// `by` is the rule, which a cube that is bound again remembers (14.5).
    /// `f`: a record's field.
    /// `false`: **the binder is a proof's, `[φ]`. Then nothing is brought in, ever, and whoever asked
    /// `in_hand` is 15.2's table's variable in hand; `q` the equation in hand, where the rule has one
    /// `ind y` (11.6): it is a split too.
    /// `known`: the sort of the binder's type, where it has been asked before ([`RootSorts`]).
    /// `rec y` (11.7).
    /// `value`, and its type if it has one, as they stand after all of `trail`.
    /// `value`, and its type if it has one, which stand as they now are, to be held.
    /// `x : A`.
    /// A `[φ]` binder of the declared telescope: never written in a pattern, so no column.
    /// A `Below` argument H of a `rec` node (11.7).
    /// A binder of the declared telescope (3.8); and a field of a case whose equations are done: "in
    /// A binder that the clauses' patterns fill: it gets a slot, and is a column (3.8, 11.1).
    /// a binding again the new variable" (11.8); and the present type, of which a dimension has none.
    /// A component of an opened variable whose role does not pass to its components (8.1, 8.2).
    /// A component, by its position among the record's fields.
    /// A constructor's fields (4.6; 4.7, row 3), one slot for each declared field, then one for
    /// A copy of an entry of a node's reach, of Σ° (11.5), or a component of one, which is a copy
    /// A copy, counted ([`Sem::holds`]).
    /// A copy, counted ([`Sem::holds`]): for a case, or to be held to the faces when the subtree has been compiled.
    /// A datum of the derivation, read by [`crate::rec::takes_by_the_calls_choice`] alone. (At a node of a block these are binders of the function
    /// A field of the case in hand, or a component of one, which is a field in its field's stead
    /// A field of the case, by its declared position.
    /// A hypothesis `h_z` of an `ind` node (11.6). It is no field.
    /// A live entry, by its key, as a refusal tells it.
    /// A new slot that nothing has taken apart, at a value and a type that stand as they now are.
    /// A new slot. It is no column and no part until it is listed as one.
    /// A node above, by its number.
    /// A node above, to change its record.
    /// A part's place: its parent's followed by the step (7.2, 7.7).
    /// a position in this list. A record is shared with the states that come of this one: no step writes to it
    /// A record's components (8.1; 4.7, row 1), in the type's order.
    /// A refusal with what its words want of the state: the live binders ([`Failed::among`]), where they stand in the
    /// A refusal, made where the premise fails (18.2). It holds the label with every slot's value as it now stands
    /// A slot's value and type as they now stand. Nothing is kept ([`Carried::read`]).
    /// A slot's value and type as they now stand; they are kept ([`Carried::brought_up`]).
    /// A split (5.1), an absurd one among them (4.8).
    /// About how many bytes a copy of it holds.
    /// About how many bytes it holds ([`Sem::holds`]).
    /// after its cube included, and changes as the goal changes (3.3, 14.1); so a cube before `from`
    /// After the variable in hand, and it stays.
    /// After the variable in hand, and movable: bound again.
    /// all of that field's. An equation with no place, or of no case in hand, has an empty block.
    /// All of Δ as a refusal tells it: `state: Vec<Entry>` in 18.3's tables. In a statement it is all of Λ, the dead
    /// An answer passes; a stop becomes the refusal, told with who asked and about what (19.7). The answer
    /// An entry as a refusal tells it (18.2).
    /// An entry that is bound again is still itself (4.2, 7.9): its new binder takes the old one's
    /// An equation (3.6).
    /// An equation that the node put, by its index position.
    /// An index variable ȳₖ of a `rec` node (11.7), or a component of one.
    /// An index variable ȳₖ of a `rec` node.
    /// An opening (8.1); with its fields, if a record's pattern has asked for it at a declared record (5.4).
    /// and it is not `in_hand` itself; `left_out` what the step leaves out (the block, or Σ°). What
    /// and its type and is listed here, and so is the old binder of each entry that got a copy (13.4, 5).
    /// answer that σ turns (`[ i = 0 ]` at `i := 1`), and a rule that went on at it drew a flip of Law 2
    /// antt's own fault (18.4): the state, or what the implementation answers about it, is not what this
    /// Applies `f` to each unsolved or spared component of the field, in the components' order.
    /// asked. (A cube that stays has no type, and nothing is asked of it: 3.4.)
    /// At 7.2's q₂ where three fields or more were left: the record's own fields that q₂ has still to
    /// at `Π Δᵍ. G[θ]`, where the motive binds Δᵍ's dimensions as lines (15.4).
    /// At a node of a block of functions (11.9): the block's members. Nothing at a lone function's
    /// At an indexed family it names ȳ. It is admitted once, over what the split does not bind again.
    /// back once for each step, where one that waits for the leaf is read back once for each step at each leaf.
    /// before it (11.8, 4).
    /// Before the variable in hand and before the reach: left in place.
    /// binder stands in `delta` still, and is not live.
    /// binds each cube by one `ext`, so a served call applies the hypothesis to all the dimensions of
    /// binds.
    /// borrows `s` twice in turn and not at once.
    /// bound again, Ξ, stands last, in order" (3.9, (iv)).
    /// Brings the binder of the goal's Π into Δ, last, and makes the codomain the goal (3.8, 15.4).
    /// brought in below a boundary pushes the boundary inward (14.1, "Why nₖ is held applied").
    /// brought up to date at once: every leaf hands them over, and a value that is brought up step by step is read
    /// build alone.
    /// by [`State::take_out_to`].)
    /// by a shared reference may stand in a scope that has assumed a face, and what is computed there is not to
    /// By field.
    /// By what the entry is named in this crate: a variable by itself, a cube by its first
    /// c's position in it.
    /// c.
    /// cases have said who is solved"); `(Solved, _)` is solved.
    /// comes first among the arguments, as in [`settle`], so that `label.asked(s.sort(ty), s, …)`
    /// comes from this rule alone.**
    /// comes of it by substitution: no substitution changes a sort (15.1).
    /// computed, and the words show the slot as it last stood.
    /// constructor that a step names; the place holds nothing, and is not bare.
    /// dimension.
    /// direct slot's variable, an unsolved field) means in Λ and not dead.
    /// each dimension.
    /// Each part, with the step to it.
    /// Empty in every other form.
    /// end is explicit). Δ is the binders up to and including the a-th explicit one, a being
    /// entry that is bound again keeps it. A split puts what stays of Δ₂ before what it binds again, so
    /// equations of the pattern in hand at its end: a solved, split or opened binder keeps its place
    /// equations they stay (3.4, 3).
    /// Every binder of the entry: the variable's, or each dimension of the cube.
    /// every other cube.
    /// Every slot in the order of columns (4.2): by the argument that it descends from, then depth
    /// Every slot; a [`Slot`] is a position in this list.
    /// fields that are solved, and less a field that One element has left unsolved. A field that
    /// first, left to right. A slot comes before its parts.
    /// For a dimension, the key of its cube as it stood at the node (the cube's first dimension): P
    /// form, a yes that conversion and σ keep. Whether its face can hold is NOT asked: "it can" is an
    /// from now on ("the label's slots at Σ's places hold the copies"). The slot's VALUE follows when
    /// from position `from` on, the equations' sides, each face and the value there, the goal, every
    /// G **as it stood at the node**; never carried: 11.8, 4 puts θ through it. The served term is stated
    /// G, the goal: a type over Γ , Δ.
    /// goal, it does to this.
    /// H.
    /// has been opened counts as its unsolved components, less, where `solving` is one of them,
    /// has its values carried too, and keeps its dimensions and faces.
    /// How far a path of components leads into the field: the last point reached, and the path that
    /// How many arguments t̄ the part `z t̄` of an infinitary field is applied to; else none.
    /// How many steps it has.
    /// How much of the trail had been laid when it was last brought up to date.
    /// i: it is c's i-th recursive field, from 0.
    /// If the split is of this variable, y', the eliminator is left in the cell, to be bound above the step's λs.
    /// In [`Label::plain`], `these` come before `x`: those that stood after it, in that order, and then those that are new.
    /// In [`Label::plain`], `x` has the binder `new`.
    /// In the state at the root of a function by clauses alone, and there only until the root's node is made: the cell in
    /// In the state beneath a `rec` node's step alone, and there only until the next node is made.
    /// in the state may name (3.9, (ii)). It is read by the debug check alone, and is kept in a debug
    /// in whose tree the node stands. A call of another member goes by that member's own telescope, of whose indices nothing
    /// indirect (4.2); if it was an unsolved field of the case in hand, that field is solved (3.7).
    /// invariant of 3.9 says.
    /// is kept: there nothing is exempt.)
    /// is read from [`CaseInHand::fields`] alone;** the role is there for a reader and for a refusal.
    /// is still itself (4.2, 7.9).
    /// It has not: what it names at the last point of the path that it has.
    /// It has the whole path, and holds this there.
    /// It is neither copied (6.1) nor bound again (9.3).
    /// It stands here because a label goes wherever those are read: into a refusal, and to a leaf's [`Nodes`].
    /// Its columns' values as its label stood at the root.
    /// Its goal, as it stood at the root ([`Recursion::goal`]).
    /// Its kind, fixed when the cube is made (14.1).
    /// Its methods.
    /// its NUMBER in the order of the bringing in, from 0, cubes counted too ([`Cube::brought_in`]); an
    /// Its slot, whose parts are the fields'.
    /// Its type as it stood at the node, NOT carried: 11.8, 5 asks an argument with no place to have
    /// its type over the binders before it. (ii) holds emptily: nothing has left, and `gone` is empty; a value may
    /// Its type.
    /// Its type; a dimension has none, and is compared by [`Sem::dims_equal`].
    /// itself, beneath the `let` of its eliminator (9.4; [`crate::lower::split_at_the_root`]).
    /// j: which component of its sort's motive it is; nothing where its sort has one member.
    /// k: the field's declared position.
    /// listed in `left_out` (6.3; 7.9 leaves q out too).
    /// longer than one that has been asked about costs one step, and not the whole path again.
    /// look at a name ((i), (ii), (iii)) is handed to [`Sem::debug_check`], value by value; a breach
    /// makes of it" is still the variable itself (4.2): **its slot stays direct**, and holds the copy
    /// making, and no answer.
    /// motive is stated over (7.0).
    /// Moves the listed entries to the end of Δ, keeping their order among themselves: "what it
    /// name. A `[φ]` binder among them is refused ([`Undesigned::Proof`]; see [`State::bring_in`]). An extension type
    /// node. 11.8, 5's `refl`s hold what a call has at such an entry to the part's own index: the call has no choice there.
    /// node. It is never carried: [`State::through`] leaves it alone.
    /// None: the slot is whole.
    /// nₖ : G, under φₖ, over all of Δ. **It is held applied** (3.3): whatever a rule does to the
    /// nₖ becomes `f` of it, computed under φₖ, since nₖ is typed there alone. Where φₖ cannot hold nothing reads nₖ, and it stays.
    /// of one clause of names never comes to this crate, so `h n = k n` under a proof is not touched.
    /// of sorts and positions, and of the case in hand; nothing is asked.
    /// of that reach (3.7).
    /// of that telescope. So they are among the few things in a state that may name what has left Δ.
    /// Of the goal, each time that the rider asked (15.4). The last is the sort of the root's goal, and of every goal that
    /// Of the reach Σ: bound again, as a copy.
    /// Of the type of each variable that was brought into Δ.
    /// Of Δᵍ (15.4): after the variable in hand and bound again like the rest, but a call's d̄ stops
    /// Of Δᵍ (15.4): its number in the order in which 3.8's rider brought the entries in, from 0.
    /// Of Δᵍ: 3.8's rider brought it in from a pretype goal (15.4). No pattern, no slot.
    /// Of Δᵍ: a binder that 3.8's rider brought in from a pretype goal (15.4). No pattern, no slot. With
    /// Of Δᵍ: its number in the order of the bringing in ([`Role::BroughtIn`]); a copy keeps it. None at
    /// one cube at once, by one `ext_app` (11.8). Nothing for a variable.
    /// one home of that sentence: the `from` of every question of section 6 comes from here.
    /// Opened (8.2): it counts as its components.
    /// opened yet, which is the normal case at Field's guard (7.5: "nothing is opened before the two
    /// order in which the term binds, is a property of the emitting code and is not checked.
    /// outlive that scope.
    /// patterns ([`Failed::placed`]), which are hypotheses ([`Failed::with_hypotheses`]), which the proofs of equations
    /// place in Δ, in its slot, and in the case in hand.
    /// position (1.2, P3). The value at a face is another matter: it stands over all of Δ, the entries
    /// position; it keeps q's place, and the next part's place is q's followed by the first of
    /// Pushes the variable of each unsolved component onto `out`, in the components' order.
    /// Puts a substitution through the whole state, by evaluation (7.9): the type of every entry
    /// Puts entries into Δ, in order, so that the first stands at position `at`.
    /// q, at its emitted type.
    /// read, f₂ on. q₂ stands at L, "the × type", whose own fields are others and answer to these by
    /// Records a node (3.5), and gives its number.
    /// refuses** ([`Undesigned::Proof`]; 3.8, 15.6). That the binder is a proof is read off the type's head
    /// remains. `(Unsolved(x), rest)` with a path left is an unsolved component of x that nobody has
    /// signature's own list of how each binder is written ([`Function::binders`]; a binder beyond its
    /// slot's value and every present value. The TYPES of entries before `from` are left alone, by
    /// solution, as a rule. Such a value can name any entry (11.8).
    /// Solved by 7.5 or 7.6: it has left Δ.
    /// something that is no record value it is the projection.
    /// spell a dead binder, which is bound in Λ (13.4, 8). (iii) is as in a tree; "live" in what the shape shows (a
    /// stays is left out by [`State::movable_after`].
    /// substitution alone, and no substitution changes a sort (15.1). None in any other state: a tree's nodes give
    /// substitution, which joins the trail, and get it when they are read ([`Carried`]). The columns' own slots are
    /// T. It is homogeneous by the time that the equation comes in hand (7.0).
    /// Takes a variable out of Δ in favor of its copy: an original of a reach Σ, whose copy stands in
    /// Takes the entry that binds `x` out of Δ: x is solved, split or opened. Its slot becomes
    /// The argument positions, in order, implicit ones included (11.1: the columns).
    /// The binder as the emitted term now has it. An entry that is bound again gets a new one, and
    /// The binder that the entry had at the node: what θ replaces (11.8, 3).
    /// The binders of Δ, and some that have left it, in the order in which the term would bind them if no recursion bound an argument again (3.9, (v)). Empty until the first node.
    /// The block of an equation (3.7), in Δ's order: the fields that c's declared target names at
    /// The call.
    /// The calls that 11.3 gave it, each with what only the search knew of it.
    /// The case whose equations are being taken, if one is (3.7).
    /// The change of state that every step of sections 5, 7 and 8 shares (7.0, 7.9):
    /// The columns of Σ at which the call repeats: `CallsEquationFails`'s `to_write_out`.
    /// The columns' values **as the label then stood**, over the node's telescope as it then was:
    /// The columns' values as the label stands, for [`NodeRecord::columns`].
    /// The cube, if it is one.
    /// The cubes that stood before the place where x stood, each by its key: under this case's
    /// The data type of its recursion variable.
    /// The declared target followed down a place's path (3.6, 19.5). At a record's field of
    /// The eliminator's levels, parameters and motive.
    /// The entries of the reach that ē names (11.5, "By the indices", steps 2 to 4), by the binders that they had at the
    /// The entry as a [`Segment`] lists it.
    /// The entry is `(ī ; φₖ ↦ uₖ)`, each dimension a column, and the goal is the family.
    /// The equation in hand: the first one in Δ (7.0).
    /// the equation's place, closed under the fields that their declared types name; then less the
    /// The faces.
    /// The field, or the component of a field, that a *bare* place holds (3.6).
    /// The fields that the target names there (3.7), before any closure. Where the path runs past
    /// the goal is a pretype and a Π, its binder is brought in as well (15.4). **The root's goal
    /// The handle on the nodes above, for a leaf (19.8).
    /// The hypothesis of that field.
    /// The index position that it descends from, from 0.
    /// The index position. **From 0** here, where 3.6 counts from 1.
    /// The initial state (3.8). The declared type is read by head forms, one Π at a time, beside the
    /// The label and its slots (3.5).
    /// The label as it now stands, for a refusal's words ([`Label::settled`]).
    /// The label at the leaf.
    /// The label with each slot's value and type as they now stand, and nothing owed.
    /// The label with no column.
    /// The listed entries, in Δ's order, as a [`Segment`].
    /// The listed entries, in Δ's order, as they stand: a split's [`crate::deriv::Frame::xi`].
    /// The live copies of a node's reach, Σ°, in Δ's order, a component of an opened copy among them
    /// The live variable `x`.
    /// The member's root telescope as it stood; never carried.
    /// The nested positions that 4.6, 4.7 or 8.1 has made of it.
    /// The new binders are made in the scope in which this is called, so `rest` must be built there.
    /// the node's substitution goes through. A reach and y go out this way before
    /// The node's telescope, in Δ's order at the node; then, in a case, what the case has bound.
    /// The nodes above, from the root down, with their entries' present values (3.5). A [`NodeId`] is
    /// The part to which `step` leads.
    /// The path of no step.
    /// The path.
    /// The pattern place at which it stands, if it stands at one (11.1).
    /// The pattern place at which it stood, if at one.
    /// The pattern place of each dimension, where it stands at one (11.1).
    /// The pattern place of each live binder that stands at one (11.1), in Δ's order: for a refusal's words
    /// The place (k) of 5.2's q_k.
    /// The place of its recursion variable.
    /// The place of v. An equation that a recursion node puts has none.
    /// The places at which the label holds neither a constructor or tuple of its parts nor an entry that stands at that place: a
    /// The plain order (3.9, (v)); empty where it is the order in which the term does bind.
    /// The position in Δ of the entry that binds `x`. `None`: x is not live (3.4); in a statement a dead
    /// The present value, over Γ , Δ, of what stands there, and its type; a dimension has none.
    /// The record's place.
    /// The records; a [`NodeId`] is a position in this list.
    /// The rule in hand binds it again, unless the step leaves it out (6.3).
    /// The same, never to be carried from here on. It has just been made, so nothing is owed to it.
    /// the slot at a value. A variable that is bound again is still itself, under its new binder.
    /// The slot whose own variable is `x`.
    /// The slot's own variable, while it is live: the slot is **direct** (4.2). `None`: the slot is
    /// The sort of its type (15.1). No substitution changes it, so it is asked once.
    /// The sort of the goal of a STATEMENT's state, as 3.8 found it at the root: such a state's goal comes of the root's by
    /// The sorts that [`State::initial`] asked at this match's root; none in a state that it did not make.
    /// The split or the recursion node that put it, or whose equation it is a part of.
    /// The split's span.
    /// The split.
    /// The state with an empty Δ and this goal.
    /// The step's whole substitution: what the caller put, and each old binder of Ξ to its new one.
    /// The steps from y's place down to the part at which the call descends (11.8, 1).
    /// The steps, from the index down.
    /// the subtree beneath the case they are variables like any other" (3.7).
    /// The text on whose account it stands: the first pattern, or the first call, that asked for it.
    /// The two sides, T and the place.
    /// The value and its type as they are held: for what is owed nothing. That is so of every slot of a label that
    /// The value and its type as they stand after all of `trail`. Nothing is kept: a caller that holds the state
    /// The value as it is held, with the substitutions that it is still owed, in their order. For a print, which is made when no [`Sem`] is at hand (20.7a).
    /// The value.
    /// The variable in hand: x, or y.
    /// The variable, if it is one.
    /// The variable.
    /// The variables after position `in_hand` that stay: those of whose types 15.2's premise is
    /// The wall (14.4 (b)): the first cube with a face that stands between two positions.
    /// their cases goals of their own.
    /// there is a stop, so that this crate does not read the answer. (iv), that Δ's order is the
    /// these. Likewise at 7.3's equation between two free fields or more. Empty at every other equation.
    /// This path followed by a step.
    /// This path without its last step; the empty path's is itself.
    /// Those of [`State::live`] that are a hypothesis of an `ind` node or a `Below` argument of a `rec` node
    /// too; which of them are live is told by the list that [`State::refused`] gives the refusal ([`Failed::among`]).
    /// u, *the scrutinee's side*, typed at its own side.
    /// Unsolved, and held by a bare place whose equation One element discharged (7.1): it is a live
    /// Unsolved: a live variable.
    /// v, *the target's side*, typed at its own side.
    /// variable, and is out of later blocks.
    /// way ends the match as a stop at a step would have ended it: it is told, and not the refusal.
    /// What [`ConDecl::at_place`] found down to here, for the constructor that it was last asked of: so a place one step
    /// What a slot holds, to change it.
    /// What a slot holds.
    /// What can be told from the state's own shape is told here. What needs a typing judgment or a
    /// What has become of each declared field.
    /// What has left Δ, and the old binder of each entry that was bound again (9.8): what no value
    /// What is never carried: it is read as it stood.
    /// What it holds (3.6). `None`: the declared target does not have, along the path, the
    /// What it is. An entry that is bound again keeps its role (7.9).
    /// what the declared target has, what it names at the last point of the path that it has.
    /// What the node is.
    /// What the rules read at every step is evaluated here. A slot's value and a present value are owed the
    /// What the steps since have made of it: "a split puts `c Δc` for it, a solution its solution,
    /// What the steps so far have put through the state: what a slot's value, or a row of a node's record, is owed ([`Carried`]).
    /// What was read of a slot or of a record's row ([`Carried`]): a stop on the way is told as one at a step's carrying is.
    /// Whatever a rule does to the goal, it does to the value at each face (3.3): a binder that is
    /// whatever scope it is read in, so what is kept in it ends with that scope.
    /// Where it came from.
    /// Whether `x` is a dead binder of Λ ([`State::dead`]).
    /// Whether `x` is this field, or one of its components.
    /// Whether a recursion has bound an argument again.
    /// Whether all of `trail` has been put through it.
    /// Whether it has no step.
    /// Whether it is a copy, and which rule bound it again last (14.3, 14.5).
    /// Whether the entry at position `i` stays or is movable (3.4's three clauses). It is a matter
    /// Whether the entry binds `x`: as its variable, or as one of its dimensions.
    /// Whether the position is an implicit one.
    /// Whether this is the state of a clause's statement, Λ (section 13): nothing leaves it, and
    /// which a split that is that node says from which position of the root's telescope on it has bound the entries
    /// Which form of text the match is (18.2, `Of.form`).
    /// Which member of the block is called (11.9); 0 at a lone function.
    /// Which part of the node's telescope it is.
    /// whose dimensions the clauses have patterns for makes a cube (14.1 (b)). Then the rider: while
    /// X's declaration.
    /// X.
    /// y's place: where the calls that it serves descend.
    /// ē **as it stood at the node**, over the node's telescope as it then was. Like
    /// ē of its recursion variable's type, as it stood.
    /// ī: each dimension's binder, and itself as a value. Never empty.
    /// Δ's entries that are the proof of an index equation (3.6), each with its type: for a refusal's words
    /// Δ's live binders, in Δ's order: a variable's, an equation's, each dimension of a cube
    /// Δ's present order is not that order, and "the type that was left, Π Δᵍ. G" (15.4) goes by the number.
    /// Δ, in the order in which the emitted term binds (3.9, (iv)).
    /// Ξ (7.0): every movable entry after position `in_hand`, in order, by its key, less those
    /// Ξ as it stands after the step, entry for entry, under its new binders: what `λ Ξ. rest`
    /// Ξ as it stood before the step, in order: what the step's term is applied to, and what its
    /// Σ°, and the y of a `rec` node, which y' replaces (11.6, 11.7). "The copy that a recursion node
    /// φₖ and nₖ under `rho`.
    /// φₖ: a cofibration in the cube's dimensions, 0 and 1 alone.
    /// ℓ, where `T : Type ℓ`: `Id` and J carry it (9.5).
    Above(T::Var, Rc<RefCell<Option<Named<T>>>>),
    AdmittedOnce,
    After,
    applied,
    Argument,
    Argument,
    Ask, Asked, Bound, ConDecl, Declared, Dom, FaceKind, FieldRests, FieldSet, Hint, Place,
    at
    at,
    Before,
    before: Option<Rc<TargetPathNode<T>>>,
    Below {
    Below,
    block,
    bound,
    brought_in
    BroughtIn(u32),
    BroughtIn,
    ByTheRider,
    call,
    case,
    ClauseAt, EntryKind, Failed, FailedOf, Fault, Hypothesis, HypothesisOf, Invariant, Made,
    Column {
    columns
    columns,
    columns,
    component
    Component(usize),
    Component,
    Con(T::Con, usize),
    Con(T::Con, Vec<Slot>),
    con,
    Constraint,
    Constructor(T::Con),
    copied_by,
    Copy {
    Cube(Cube<T>),
    cube,
    cubes_before,
    dead,
    declared,
    delta,
    dims,
    Equation(Box<Equation<T>>),
    Equation(usize),
    faces,
    Field {
    Field(T::Field),
    Field(usize),
    fields,
    fn apply_the_faces<S: Sem<T = T>>(&mut self, s: &mut S, arg: T::V) -> Ask<()> {
    fn bring_in_the_boundary<S: Sem<T = T>>(&mut self, s: &mut S, hints: &[Hint<T>]) -> Ask<()> {
    fn check_the_shape(&self) -> Result<(), Invariant> {
    fn clone(&self) -> Self {
    fn clone(&self) -> Self {
    fn clone(&self) -> Self {
    fn clone(&self) -> Self {
    fn clone(&self) -> Self {
    fn clone(&self) -> Self {
    fn clone(&self) -> Self {
    fn drop(&mut self) {
    fn drop(&mut self) {
    fn let_go(&mut self, todo: &mut Vec<FieldNow<T>>) {
    fn one_step_down(here: &Place<T>, step: TargetStep<T>) -> Option<Place<T>> {
    fn rename(&mut self, was: T::Var, new: Bound<T>, by: Asked) {
    fn unsolved_into(&self, out: &mut Vec<T::Var>) {
    fn weight(&self) -> usize {
    form,
    Goal,
    goal,
    goal,
    goal,
    gone,
    Has(Place<T>),
    held
    held,
    Hypothesis {
    Hypothesis(usize),
    implicit,
    Ind(Recursion<T>),
    Index {
    Index(usize),
    index,
    indices,
    indices,
    InHand,
    k.ok().map(|k| &serves[k])
    kind,
    label,
    last: Option<Rc<TargetPathNode<T>>>,
    later_fields,
    len: usize,
    let k = serves.binary_search_by_key(&call, |served| served.call);
    level,
    Movable,
    node,
    nodes,
    of,
    Opened(Kids<(T::Field, FieldNow<T>)>),
    Opening(Option<Rc<Fields<T>>>),
    origin,
    own,
    part,
    parts
    pinned,
    place
    place,
    place,
    place,
    place,
    places,
    plain,
    Premise, Rho, Rule, SegEntry, Segment, Sem, SortOf, Subject, Typed, Types,
    pub applied: usize,
    pub at: T::At,
    pub at: T::At,
    pub block: Option<Rc<Vec<Member<T>>>>,
    pub bound: Bound<T>,
    pub brought_in: Option<u32>,
    pub call: CallId,
    pub case: Option<CaseInHand<T>>,
    pub columns: Vec<ColumnThen<T>>,
    pub columns: Vec<ColumnThen<T>>,
    pub columns: Vec<Slot>,
    pub component: Option<usize>,
    pub con: T::Con,
    pub con: usize,
    pub copied_by: Option<Asked>,
    pub cube: Option<T::Var>,
    pub cubes_before: Vec<T::Var>,
    pub dead: Vec<T::Var>,
    pub declared: Rc<Declared<T>>,
    pub delta: Vec<Entry<T>>,
    pub dims: Vec<(T::Var, T::V)>,
    pub e: T::Var,
    pub entries: Vec<SortOf<T::Lv>>,
    pub equation: Equation<T>,
    pub face: T::Cof,
    pub faces: Vec<Face<T>>,
    pub field: usize,
    pub fields: Vec<FieldNow<T>>,
    pub fn add(&mut self, row: SlotRow<T>) -> Slot {
    pub fn add_whole(
    pub fn as_cube(&self) -> Option<&Cube<T>> {
    pub fn as_held(&self) -> (T::V, Option<T::V>) {
    pub fn as_it_stood(value: T::V, ty: Option<T::V>) -> Carried<T> {
    pub fn as_variable(&self) -> Option<&Variable<T>> {
    pub fn asked<S: Sem<T = T>, R>(
    pub fn asked<S: Sem<T = T>, R>(
    pub fn at(&self, step: PatStep<T>) -> Option<Slot> {
    pub fn at_place(&self, place: &TargetPlace<T>) -> Held<T> {
    pub fn bare(&self) -> Option<(usize, &[T::Field])> {
    pub fn before(&self) -> TargetPath<T> {
    pub fn bind_again<S: Sem<T = T>>(
    pub fn binders(&self) -> Vec<T::Var> {
    pub fn binds(&self, x: T::Var) -> bool {
    pub fn block(&self, equation: &Equation<T>, solving: Option<T::Var>) -> Vec<T::Var> {
    pub fn bring_in<S: Sem<T = T>>(
    pub fn broken<S: Sem<T = T>>(&self, s: &mut S, invariant: Invariant, at: T::At) -> FailedOf<S> {
    pub fn brought_in(&self) -> Option<u32> {
    pub fn brought_up<S: Sem<T = T>>(
    pub fn brought_up<S: Sem<T = T>>(
    pub fn carried<S: Sem<T = T>, R>(
    pub fn check<S: Sem<T = T>>(&self, s: &mut S) -> Ask<Result<(), Fault<T>>> {
    pub fn columns_now(&self) -> Vec<ColumnThen<T>> {
    pub fn copied<S: Sem<T = T>>(&self, s: &mut S) -> Label<T> {
    pub fn copied<S: Sem<T = T>>(&self, s: &mut S) -> State<T> {
    pub fn copies_of(&self, node: NodeId) -> Vec<T::Var> {
    pub fn copy_from(&self, in_hand: T::Var, q: Option<T::Var>, left_out: &[T::Var]) -> Segment<T> {
    pub fn empty() -> TargetPath<T> {
    pub fn empty(form: Form) -> Label<T> {
    pub fn empty(form: Form, goal: T::V) -> State<T> {
    pub fn entries(&self, keys: &[T::Var]) -> Vec<Entry<T>> {
    pub fn equation_in_hand(&self) -> Option<EquationAt<T>> {
    pub fn equations(&self) -> Vec<(T::Var, T::V)> {
    pub fn formed<S: Sem<T = T>>(
    pub fn goal_sort_of_a_statement(&self) -> Option<SortOf<T::Lv>> {
    pub fn handle<S: Sem<T = T>>(&self, s: &mut S) -> Nodes<T> {
    pub fn held_from_now(&self, value: T::V, ty: Option<T::V>) -> Carried<T> {
    pub fn holds(&self, x: T::Var) -> bool {
    pub fn hypotheses(&self) -> Vec<Hypothesis<T>> {
    pub fn in_a_segment(&self) -> SegEntry<T> {
    pub fn in_order(&self) -> Vec<Slot> {
    pub fn index(index: usize) -> TargetPlace<T> {
    pub fn initial<S: Sem<T = T>>(s: &mut S, form: Form, f: &Function<T>) -> Made<S, State<T>> {
    pub fn initial_knowing<S: Sem<T = T>>(
    pub fn insert(&mut self, at: usize, entries: Vec<Entry<T>>) {
    pub fn is_dead(&self, x: T::Var) -> bool {
    pub fn is_empty(&self) -> bool {
    pub fn is_owed_nothing(&self, trail: &[Rc<Rho<T>>]) -> bool {
    pub fn kept_as_it_stands(self) -> Carried<T> {
    pub fn key(&self) -> T::Var {
    pub fn label_now<S: Sem<T = T>>(&self, s: &mut S, at: T::At) -> Result<Label<T>, FailedOf<S>> {
    pub fn left_out(&self) -> Vec<T::Var> {
    pub fn len(&self) -> usize {
    pub fn live(&self) -> Vec<T::Var> {
    pub fn made_after(&self) -> usize {
    pub fn movable_after(&self, in_hand: usize, left_out: &[T::Var]) -> Vec<T::Var> {
    pub fn move_to_the_end(&mut self, keys: &[T::Var]) {
    pub fn new(value: T::V, ty: Option<T::V>, trail: &Trail<T>) -> Carried<T> {
    pub fn node(&self, id: NodeId) -> &NodeRecord<T> {
    pub fn node_mut(&mut self, id: NodeId) -> &mut NodeRecord<T> {
    pub fn nothing_leaves(&self) -> bool {
    pub fn owed<'t>(&self, trail: &'t Trail<T>) -> (T::V, &'t [Rc<Rho<T>>]) {
    pub fn places(&self) -> Vec<(T::Var, PatPlace<T>)> {
    pub fn plain_order(&self) -> &[T::Var] {
    pub fn position(&self, x: T::Var) -> Option<usize> {
    pub fn reach<'a, 'p>(&'a self, path: &'p [T::Field]) -> (&'a FieldNow<T>, &'p [T::Field]) {
    pub fn reach_mut<'a, 'p>(
    pub fn read<S: Sem<T = T>>(
    pub fn read<S: Sem<T = T>>(&self, s: &mut S, slot: Slot) -> Ask<(T::V, Option<T::V>)> {
    pub fn record_node(&mut self, record: NodeRecord<T>) -> NodeId {
    pub fn refused<S: Sem<T = T>>(&self, s: &mut S, why: Why<T>, at: T::At) -> FailedOf<S> {
    pub fn refused<S: Sem<T = T>>(&self, s: &mut S, why: Why<T>, at: T::At) -> FailedOf<S> {
    pub fn row(&self, slot: Slot) -> &SlotRow<T> {
    pub fn row_mut(&mut self, slot: Slot) -> &mut SlotRow<T> {
    pub fn segment(&self, keys: &[T::Var]) -> Segment<T> {
    pub fn settled<S: Sem<T = T>>(&self, s: &mut S) -> Ask<Label<T>> {
    pub fn slot_of(&self, x: T::Var) -> Option<Slot> {
    pub fn solved_places(&self) -> Vec<PatPlace<T>> {
    pub fn standing(&self, i: usize) -> Standing {
    pub fn steps(&self) -> impl DoubleEndedIterator<Item = (PatStep<T>, Slot)> + '_ {
    pub fn steps(&self) -> Vec<TargetStep<T>> {
    pub fn take_out(&mut self, x: T::Var) -> Option<Entry<T>> {
    pub fn take_out_to(&mut self, x: T::Var, copy: T::Var) -> Option<Entry<T>> {
    pub fn tell(&self, entry: &Entry<T>) -> WhyEntry<T> {
    pub fn then(&self, step: TargetStep<T>) -> TargetPath<T> {
    pub fn then(&self, step: TargetStep<T>) -> TargetPlace<T> {
    pub fn through<S: Sem<T = T>>(&mut self, s: &mut S, rho: &Rc<Rho<T>>, from: usize) -> Ask<()> {
    pub fn told(&self) -> Vec<WhyEntry<T>> {
    pub fn told_here<H>(&self, failed: Failed<T, H>) -> Failed<T, H> {
    pub fn told_of(&self, x: T::Var) -> WhyEntry<T> {
    pub fn variable(&self, x: T::Var) -> Option<&Variable<T>> {
    pub fn variables_that_stay_after(&self, in_hand: usize) -> Vec<Bound<T>> {
    pub fn wall_between(&self, from: usize, to: usize) -> Option<&Cube<T>> {
    pub fn weight(&self) -> usize {
    pub form: Form,
    pub goal: T::V,
    pub goal: T::V,
    pub goal: T::V,
    pub goals: Vec<SortOf<T::Lv>>,
    pub gone: Segment<T>,
    pub head: crate::sem::ElimHead<T>,
    pub held: Carried<T>,
    pub held: Carried<T>,
    pub holds: Option<Place<T>>,
    pub implicit: bool,
    pub index: usize,
    pub index: usize,
    pub indices: Vec<Typed<T::V>>,
    pub indices: Vec<Typed<T::V>>,
    pub kind: FaceKind<T>,
    pub kind: NodeKind<T>,
    pub label: Label<T>,
    pub label: Label<T>,
    pub later_fields: Vec<TargetStep<T>>,
    pub level: T::Lv,
    pub list: Vec<Rc<NodeRecord<T>>>,
    pub methods: Vec<T::Tm>,
    pub names: FieldSet,
    pub new: Vec<Entry<T>>,
    pub node: NodeId,
    pub nodes: Vec<Rc<NodeRecord<T>>>,
    pub nth: usize,
    pub of: usize,
    pub old: Vec<Entry<T>>,
    pub origin: CubeOrigin<T>,
    pub own: Option<T::Var>,
    pub part: Part,
    pub parts: Parts<T>,
    pub path: TargetPath<T>,
    pub pinned: Vec<T::Var>,
    pub place: Option<PatPlace<T>>,
    pub place: Option<PatPlace<T>>,
    pub place: Option<TargetPlace<T>>,
    pub place: PatPlace<T>,
    pub place: PatPlace<T>,
    pub place: PatPlace<T>,
    pub places: Vec<Option<PatPlace<T>>>,
    pub put_by: NodeId,
    pub q: Bound<T>,
    pub repeats: Vec<u32>,
    pub rest_on: Vec<FieldRests>,
    pub rho: Rc<Rho<T>>,
    pub role: Role<T>,
    pub root: Option<Rc<RootSorts<T>>>,
    pub root_bound_from: Option<Rc<Cell<usize>>>,
    pub rows: Vec<SlotRow<T>>,
    pub scrutinee: Typed<T::V>,
    pub serves: Vec<Served<T>>,
    pub slot: Slot,
    pub solved: Vec<PatPlace<T>>,
    pub sort: SortOf<T::Lv>,
    pub sort: T::Sort,
    pub sort: T::Sort,
    pub step_names: Option<InAStep<T>>,
    pub steps: Vec<Down<T>>,
    pub target: Typed<T::V>,
    pub telescope: Vec<Present<T>>,
    pub telescope: Vec<Present<T>>,
    pub trail: Trail<T>,
    pub ty: Option<T::V>,
    pub ty: T::Tm,
    pub ty: T::V,
    pub value: T::V,
    pub value: T::V,
    pub was: T::Var,
    pub was_ty: Option<T::V>,
    pub(crate) fn change<S: Sem<T = T>>(
    pub(crate) fn for_each_var(&mut self, f: &mut impl FnMut(&mut FieldNow<T>)) {
    pub(crate) fn is_bound_again(&mut self, x: T::Var, new: T::Var) {
    pub(crate) fn leaves_before(&mut self, x: T::Var, these: &[T::Var]) {
    pub(crate) fn put_before(&mut self, x: T::Var, these: &[T::Var]) {
    pub(crate) fn through<S: Sem<T = T>>(&mut self, s: &mut S, rho: &Rho<T>) -> Ask<()> {
    pub(crate) plain: Vec<T::Var>,
    pub(crate) reached: bool,
    put_by
    RanOut(FieldSet),
    Reach,
    reached
    Rec(Recursion<T>),
    repeats
    role,
    root,
    root_bound_from,
    rows,
    scrutinee,
    serves,
    solved
    Solved,
    sort,
    sort,
    sort,
    Spared(T::Var),
    Split,
    Stays,
    Stays,
    step: TargetStep<T>,
    step_names
    steps,
    target,
    telescope,
    telescope,
    through: u32,
    trail,
    Tuple(Vec<Slot>, Labels<T>),
    ty,
    ty: Option<T::V>,
    Undesigned, Why, WhyEntry,
    Unsolved(T::Var),
    value: T::V,
    Variable(Variable<T>),
    walked: RefCell<Option<(T::Con, Walked<T>)>>,
    was,
    was_ty,
    Whole,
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
    },
    },
    },
    },
    },
    },
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// ---------------------------------------------------------------------------------------------
// 3.1: the state
// 3.3: entries
// 3.5, 7.9: what is carried when it is read
// 3.5: the label, slots, present values
// 3.6: equations and target places
// 3.7: fields and the block
// 3.8: the initial state
// 3.9: the invariants
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! A [`State`] goes by value down the recursion: a node hands each of its cases a clone.
//! nothing of it stands here: no rule solves, opens or binds again a variable of Γ. Δ is the
//! ordered list of what the declaration itself has bound (3.3), **in the order in which the emitted
//! term binds** (3.9, (iv), which has one exception). Every type, side and present value is held as a value (2.1).
//! The state (section 3): `Γ ; Δ ⊢ G` with a label.
//! Γ is everything bound outside the declaration (3.2). It is the implementation's context, and
///
/// (3.5), and that of a row of a node's record. It is "carried through every later step" (3.5) when it is read:
/// ([`Kids`]).
/// [`crate::rec::serve`] (19.8): the nodes above the leaf, from the root down, each with its telescope's
/// [`State::handle`].
/// `call`'s entry among the calls that a node serves, which stand in the order of their numbers: whoever makes such a list
/// `Γ ; Δ ⊢ G`, with a label (3.1).
/// A call that a node serves (11.3, 4), with what 11.8 needs and only the search, which compared the
/// A column's value as the label stood at a node.
/// A cube (3.3, 14.1): one or more dimensions, with, for each face, the value that the tree must
/// A face of a cube, with the value there.
/// A member of a block of functions, as a node of the block keeps it for its calls (11.9, 11.8).
/// A node of the tree, in the order in which the path from the root made them.
/// A slot (3.5): a position of the written patterns. It is a row of the [`Label`].
/// A step `c.k` down to a part (11.8, 1).
/// A step of a target place.
/// A target place of a constructor (3.6): an index position followed by a path of steps.
/// A value with its type that a state holds to be LOOKED UP, and that no rule reads at every step: a slot's
/// A variable of Δ (3.3).
/// again, on binders of its own, and these questions are not asked again.
/// An eliminator that a term names by the variable `e`, with what [`Sem::let_eliminator`] wants to bind it.
/// An entry of a node's telescope with its present value (3.5, 11.8).
/// An entry of Δ (3.3). There is no entry with a value: a solved variable leaves (7.9).
/// An equation with its binder: what a step has in hand (7.0, 19.3).
/// and the label as it then stood", with each entry's present value, "carried through every later
/// As what a binder of the goal's Π is brought into Δ ([`State::bring_in`]).
/// call's text with its clause's patterns, could tell.
/// chain of n such steps holds n nodes, where a separate list for each path would hold the square of that.
/// columns are its roots, and a slot that a split, an opening or 4.7 has taken apart lists its
/// Each goes down by a loop: record types nest in a field's type as deep as the declarations make them
/// Freed by a loop ([`Kids`]).
/// Freed by a loop: the drop glue that rustc writes would recurse once for each step of the path. A node that is freed takes
/// have there. A dimension argument is a cube with no face.
/// How an entry after the variable in hand stands to it (3.4).
/// How far a declared target goes along a path.
/// it notes how many of the trail's substitutions it has been put through, and a reader puts the rest
/// out what stands before it, and goes back along the path for as long as it is the last holder.
/// parts. A refusal takes a clone of it (18.2).
/// present values (3.5), and the label at the leaf, for a call's refusal (18.2). Made by
/// sorts it ([`crate::rec`]). By bisection: every call of a body asks, at the leaf and when it is served, and a search from
/// start until no equation of it is left; beneath, its fields "are variables like any other".
/// step as a slot's is".
/// step gives its parts' equations the place one step longer (7.2, 7.7), and every step's record keeps its equation. So a
/// step, the rows of the records alone cost the cube of a path's length in calls.)
/// The case whose equations are being taken (5.2, 3.7). It stands in the state from the case's
/// The fields are private: there is no way to the value but [`Carried::read`] and [`Carried::brought_up`].
/// The fields of a declared record that a record's pattern has opened (5.4).
/// the front for each costs the square of their number, which no step counts.
/// The handle that a leaf gives the elaborator, and the elaborator gives back to
/// The label (3.5): the function's left-hand side as it stands, `f p̄`. It is a table of slots; the
/// The nested positions of a slot (3.5).
/// The path of a target place. A place shares with the places beneath it what they have in common: each Heads or Record
/// the same declared type by the same rule (13.3, 1), so they serve it too ([`State::initial_knowing`]): the rule is run
/// The sorts that 3.8 asks at a match's root, in the order in which it asks them. The statement of each clause starts from
/// The substitutions that the steps of a path have put through its state, in their order (7.9). Each is shared
/// The three origins of a cube (14.1).
/// through, in their order, by the same [`Sem::under`] that a step would have called. So a reader gets
/// What [`State::bind_again`] did: Ξ as it stood, and as it stands.
/// What a node is (4.3).
/// What a recursion node keeps for its calls (11.3, 11.8).
/// What a slot holds (3.5).
/// What a target place holds and names, as declared ([`ConDecl::at_place`]).
/// What a variable of Δ is (3.3, 3.7).
/// What becomes of the eliminator of the first split beneath a `rec` node's step (9.8a).
/// What has become of a field of the case in hand (3.7).
/// what it would get if every step carried everything, and what nobody reads costs nothing. (Carried at every
/// What the state keeps of an equation `q : Id T v u` beside its entry's type (3.6).
/// What the state records at a split, an opening or a recursion node (3.5): "that node's telescope
/// Which part of a node's telescope an entry is (5.1, 11.5 to 11.7).
/// with every state that comes of the one that it was put through.
clone_struct!(CaseInHand {
clone_struct!(Cube {
clone_struct!(Equation {
clone_struct!(EquationAt { q, equation });
clone_struct!(Label {
clone_struct!(Member {
clone_struct!(NodeRecord {
clone_struct!(Nodes { list, label });
clone_struct!(Present {
clone_struct!(Recursion {
clone_struct!(Served {
clone_struct!(SlotRow {
clone_struct!(State {
clone_struct!(TargetPath { last, len });
clone_struct!(TargetPlace { index, path });
clone_struct!(Variable {
copy_type!(Carried);
copy_type!(ColumnThen);
copy_type!(CubeOrigin);
copy_type!(Down);
copy_type!(Face);
copy_type!(TargetStep);
enum Walked<T: Types> {
impl<T: Types> Carried<T> {
impl<T: Types> Clone for Entry<T> {
impl<T: Types> Clone for FieldNow<T> {
impl<T: Types> Clone for InAStep<T> {
impl<T: Types> Clone for NodeKind<T> {
impl<T: Types> Clone for Parts<T> {
impl<T: Types> Clone for Role<T> {
impl<T: Types> Clone for Walked<T> {
impl<T: Types> ConDecl<T> {
impl<T: Types> Drop for FieldNow<T> {
impl<T: Types> Drop for TargetPathNode<T> {
impl<T: Types> Entry<T> {
impl<T: Types> Face<T> {
impl<T: Types> FieldNow<T> {
impl<T: Types> Held<T> {
impl<T: Types> Label<T> {
impl<T: Types> NodeRecord<T> {
impl<T: Types> Parts<T> {
impl<T: Types> State<T> {
impl<T: Types> State<T> {
impl<T: Types> State<T> {
impl<T: Types> TargetPath<T> {
impl<T: Types> TargetPlace<T> {
pub enum Brought {
pub enum CubeOrigin<T: Types> {
pub enum Entry<T: Types> {
pub enum FieldNow<T: Types> {
pub enum InAStep<T: Types> {
pub enum NodeKind<T: Types> {
pub enum Part {
pub enum Parts<T: Types> {
pub enum Role<T: Types> {
pub enum Standing {
pub enum TargetStep<T: Types> {
pub fn served_among<T: Types>(serves: &[Served<T>], call: CallId) -> Option<&Served<T>> {
pub struct BoundAgain<T: Types> {
pub struct Carried<T: Types> {
pub struct CaseInHand<T: Types> {
pub struct ColumnThen<T: Types> {
pub struct Cube<T: Types> {
pub struct Down<T: Types> {
pub struct Equation<T: Types> {
pub struct EquationAt<T: Types> {
pub struct Face<T: Types> {
pub struct Fields<T: Types> {
pub struct Held<T: Types> {
pub struct Label<T: Types> {
pub struct Member<T: Types> {
pub struct Named<T: Types> {
pub struct NodeId(pub u32);
pub struct NodeRecord<T: Types> {
pub struct Nodes<T: Types> {
pub struct Present<T: Types> {
pub struct Recursion<T: Types> {
pub struct RootSorts<T: Types> {
pub struct Served<T: Types> {
pub struct Slot(pub u32);
pub struct SlotRow<T: Types> {
pub struct State<T: Types> {
pub struct TargetPath<T: Types> {
pub struct TargetPlace<T: Types> {
pub struct Variable<T: Types> {
pub type Trail<T> = Vec<Rc<Rho<T>>>;
struct TargetPathNode<T: Types> {
use crate::judge::{self, Formed};
use crate::sem::{
use crate::stop::{Asking, finish, settle};
use crate::text::{CallId, Form, Function, Kids, Labels, Pat, PatPlace, PatStep, Plicity};
use crate::why::{
use std::cell::{Cell, RefCell};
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
});
});
});
});
});
});
});
});
});
});
});
});
};
};
