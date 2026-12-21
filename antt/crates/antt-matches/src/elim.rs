

















































                                    .into_iter()
                                    .map(|(p, a)| Values(p, a)),
                                    .zip(its_fields)
                                con: other,
                                fields
                                fields: its_fields,
                                ty: s.tele_type(&its_tele, &its_earlier)?,
                                ty: s.tele_type(&tele, &earlier)?,
                                value: s.project(a.value, f)?,
                                value: s.project(p.value, f)?,
                            && con == other
                            && fields.len() == its_fields.len()
                            && let Head::Con {
                            );
                            ..
                            .map(|(p, a)| Values(p, a)),
                            call: CallAt::of(call),
                            column: column as u32,
                            continue;
                            continue;
                            earlier.push(ours.value);
                            field: part,
                            fields: its_fields,
                            found[k].get_or_insert(a);
                            its_earlier.push(its.value);
                            let its = Typed {
                            let ours = Typed {
                            parts.extend(
                            parts.push(Values(ours, its));
                            tele: its_tele,
                            wanted: pattern,
                            } = judge::value_head(s, a.value, &its)?
                            };
                            };
                        && declared.signature.get(recursive.member) != Some(&head.sort) =>
                        ..
                        ..
                        ..
                        ..
                        // The other side's head form, by the same judgment, at its own type.
                        after: n.after,
                        declared: Some((x, ps)),
                        declared: Some((y, its_ps)),
                        dom: Dom::Term(a), ..
                        dom: Dom::Term(p), ..
                        else {
                        Err(more) => more,
                        field: field(),
                        for f in fields {
                        if fields != its_fields {
                        if let Err(its) = judge::elements(s, a.ty)?
                        if let Some(k) = blanks.iter().position(|z| z.var == x) {
                        indices,
                        indices: its_indices,
                        let (mut earlier, mut its_earlier) = (Vec::new(), Vec::new());
                        let TypeHead::Record {
                        let why = Why::HypothesisBlank {
                        name_at: n.name_at,
                        named,
                        named: *named,
                        Ok(_) => continue,
                        ours.zip(its_ps.into_iter().chain(its_indices))
                        passed_over: n.passed_over,
                        pat: n.pat.clone(),
                        pattern: field.at(),
                        positions: vec![n.positions.get(nth).copied().flatten()],
                        ps,
                        ps: its_ps,
                        return Err(refused(s, why).into());
                        sort: x,
                        sort: y,
                        {
                        }
                        }
                        }
                        }
                        } = judge::type_head_or_none(s, a.ty)?.0
                        };
                        };
                    && !matches!(**field, Pat::Variable { .. } | Pat::Blank { .. }) =>
                    (Head::Component { .. } | Head::Other, _) => {}
                    (Head::Con { con, fields }, _) => {
                    (Head::Other, TypeHead::Record { fields, tele, .. }) => {
                    (Head::Other, TypeHead::Universe) => parts.push(Types(p.value, a.value)),
                    (Head::Variable(x), _) => {
                    (Some(p), Some(a)) => Values(p, a),
                    );
                    ..
                    ..case.clone()
                    .collect(),
                    .iter()
                    .map(|n| Named {
                    // (A domain can itself BE one of z̄: so it goes as a value.)
                    _ => Types(p, a),
                    at,
                    continue;
                    Dom::Cofibration(_) => NoArgument::Cofibration,
                    Dom::Dimension => NoArgument::Dimension,
                    Dom::Proof(..) => NoArgument::Proof,
                    Dom::Term(_) => unreachable!("the arm above"),
                    Elements::MoreThanOne(more) => more,
                    Elements::NotAsked(of) => match judge::one_element(s, of)? {
                    entry.expect("the case's fields are live at its start")
                    Err(_) => {
                    Err(differs) => return Err(refused(s, fails(differs)).into()),
                    explicit,
                    field,
                    field: field(),
                    hypothesis: Some(h),
                    hypothesis: Some(named),
                    if head.siblings.is_empty()
                    let (candidates, place) = ([first.con, decl.con], pattern.at());
                    let entry = st.position(fields[k].var).map(|i| st.tell(&st.delta[i]));
                    let ours = ps.into_iter().chain(indices);
                    let why = Why::ConstructorOfTwoTypes { candidates, place };
                    let why = Why::HypothesisOnANestedPattern {
                    named,
                    Ok(_) => found.value,
                    Ok(_) => the_one_element(s, dom, at)?,
                    parts.extend(
                    parts.extend(ps.into_iter().zip(its_ps).map(|(p, a)| Values(p, a)));
                    return Err(refused(s, *at, why));
                    return Err(refused(s, place, why).into());
                    TypeHead::Data {
                    TypeHead::Data {
                    TypeHead::Pi {
                    TypeHead::Pi {
                    TypeHead::Record {
                    TypeHead::Record {
                    Why::HypothesisWhereNoMotiveIsWritten {
                    }
                    }
                    }
                    }
                    }
                    })
                    },
                    },
                    },
                    },
                    },
                    },
                    },
                    };
                && *written == r
                (
                (
                (
                (&values[..], &methods[..]),
                (*member, &**declared, position),
                (None, Some(cube)) => a_dimension(cube.dims[k - fields.len()].0),
                ) => parts.push(match (at_its_universe(s, p)?, at_its_universe(s, a)?) {
                ) if x == y && ps.len() == its_ps.len() && indices.len() == its_indices.len() => {
                ) if x == y && ps.len() == its_ps.len() => {
                *applied = recursive.binders;
                ..
                ..
                ..
                ..
                ..
                .among(live.chain(blanks.iter().map(|z| z.var)).collect())
                .placed(form.st.places())
                // A clause's name has one position, among the function's binders.
                // A declared record type is nominal, as a data type is.
                // Asked first, so that a literal is not walked to its end against itself. It changes no answer.
                // for z, so that nothing ill typed is made.
                // No type says which of the two is meant.
                // What the match found stands at the other side's type: that this is z's is asked before it is put
                _ => None,
                _ => {
                _ => {}
                at,
                at: case.at,
                body: case.body,
                bound,
                bound: *z,
                calls: case.calls.clone(),
                candidates: candidates.to_vec(),
                cod,
                cons,
                cons,
                dom: Dom::Term(dom),
                explicit,
                explicit,
                explicit, named, ..
                explicit: explicit.to_vec(),
                family: sort,
                field,
                field: pattern,
                hypothesis: None,
                hypothesis: Some(_),
                hypothesis: Some(named),
                id: case.id,
                if judge::holds_before(s, p, blanks[0].var, all)?.is_some() {
                if let Some((_, _, first)) = picked {
                judge::type_head_or_none(s, a)?.0,
                judge::type_head_or_none(s, p)?.0,
                let (head, elements) = judge::type_head_or_none(s, p.ty)?;
                let args = lower::quote_all(s, args.iter().map(|arg| arg.value))?;
                let dims = (0..decl.dims).map(|_| Pat::Dimension { name: None, at });
                let explicit = fields.map(|_| Pat::blank(at)).chain(dims).collect();
                let fields = decl.fields.iter().filter(|f| !f.implicit);
                let more_than_one = match elements {
                levels: levels.clone(),
                lower::apply(s, function, args)
                match (judge::value_head(s, p.value, &more_than_one)?, head) {
                match dom {
                named,
                named,
                named: named
                None => match judge::elements(s, dom)? {
                None => Why::HypothesisOfNoRecursiveField {
                other => other,
                Pat::WithHypothesis {
                Pat::WithHypothesis { field, .. } => &**field,
                picked = Some((nth, before + position, decl));
                place: None,
                place: None,
                place: pattern.at(),
                ps: values.clone(),
                return Err(nested(s, found, inner.at()));
                return Err(nested(s, found, pattern.at()));
                return None;
                return Some(Clause {
                role: Role::Argument,
                role: Role::Hypothesis { node, field: k },
                s,
                Some(_) => continue,
                Some(found) => match judge::types_convert(s, found.ty, dom)? {
                Some(recursive)
                Some(Written::Pat(Pat::WithHypothesis {
                sort,
                sort,
                sort: s.sort(z.ty)?,
                ty: s.inst(cod, w.value)?,
                ty: scrutinee.ty,
                value: s.apply(part.value, w.value)?,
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
                } if !motive_written
                })) => Some((k, *h)),
                }),
                });
                },
                },
                },
                },
                };
            (st.label).add_whole(bound.value, Some(bound.ty), Some(bound.var), field.implicit);
            ) {
            )),
            );
            ..
            .collect(),
            .find(|(k, _)| of_xs_own_sort(*k) != Some(true));
            .find(|field| field.1 == slot)
            .flat_map(|(_, declared)| declared.cons.iter())
            .into_iter()
            .iter()
            .map(|case| with_each_name_applied(case, &declared, x))
            .map(|field| field.0);
            // A served call's value: it has no binder.
            // The case's own pattern is no constructor's: a name in it stands on no field.
            _ => Err(no_pi(s, kind)),
            a.names.push((*name, slot));
            Asked::new(LOCAL, Premise::GoalHead),
            at_them = s.apply(at_them, y.value)?;
            before += declared.cons.len();
            bind(s, i)?;
            blanks.push(z);
            bound,
            bound.push(w);
            bound: z,
            call: CallAt::of(call),
            catches: None,
            catches: None,
            catches: None,
            cod,
            cod,
            computing.push((member, asked(its, s, at, Premise::Declared, &[scrutinee])?));
            cons,
            continue;
            continue;
            continue;
            continue;
            continue;
            continue;
            continue;
            continue;
            continue;
            continue;
            cube: mut read,
            differs,
            dom: Dom::Term(dom),
            dom: Dom::Term(dom),
            else {
            Err(fault) => Err(refused(s, at, Why::Internal(fault)).into()),
            expected,
            explicit,
            explicit, named, ..
            failed
            false => no_argument(s, NoArgument::None { rest: ty, head }),
            family,
            family: sort,
            field.recursive,
            field_of_a_pattern(decl, nth, explicit, named, k),
            Formed::Pi {
            Formed::Pi { dom, .. } => Err(no_argument(
            fresh.push(y.value);
            goal: motive.ty,
            has_a_case.fill(true);
            hypotheses.push((k, bound));
            hypothesis: true,
            hypothesis: true,
            hypothesis: true,
            if let Some((nth, position, decl)) = declared.pick(candidates) {
            if let Some(at) = takes_the_rest(case).map(Pat::at) {
            if let Some(CallArg::Variable(written, applied @ 0)) = call.args.get_mut(x)
            if let Some(found) = first_name(inner) {
            if let Some(found) = first_name(pattern) {
            kind: EntryKind::Variable,
            Label::empty(Form::LocalElim),
            left_out,
            len: indices.len(),
            let (bound, sort) = next(s, Hint::Hypothesis(bound.var))?;
            let (dom, cod) = a_binder(s, part.ty, call.at)?;
            let (dom, cod) = a_binder(s, rest, at)?;
            let (dom, cod) = a_binder(s, rest, at)?;
            let (of, so_far) = (
            let bound = Bound::fresh(s, ty, Hint::Field(decl.con, i));
            let entry = Entry::Variable(Variable {
            let failed = form.nodes.label.refused(s, why, at);
            let field = a_dimension(s.fresh_dims(&[Hint::Nothing])[0].0);
            let field = || match (fields.get(k), &cube) {
            let inner = match field {
            let its = s.declared(member, at);
            let live = form.st.live().into_iter();
            let method = s.scope(|s| method(s, (cases, &in_each), of, &head, so_far))?;
            let nth = declared.picks(position, cons)?;
            let recursive = decl.fields.get(k)?.recursive?;
            let row = (form.telescope.iter()).find(|row| row.part == Part::Hypothesis(k))?;
            let rows = split::present(&st.label, &entry, Part::Hypothesis(k));
            let slot = st.label.add_whole(dim.1, None, Some(dim.0), false);
            let Some(Pat::Con {
            let ty = asked(ty, s, case.at, Premise::Carrying, &[])?;
            let ty = s.tele_type(&tele, &fresh)?;
            let ty = s.tele_type(&tele.fields, &values);
            let value = match found {
            let w = Bound::fresh(s, dom, Hint::Binder(cod));
            let why = match decl.fields.get(k).and_then(|field| field.recursive) {
            let why = Why::HypothesisOfNoRecursiveField { named, field };
            let why = Why::WrongConstructor {
            let y = Bound::fresh(s, ty, Hint::Index(sort, k));
            let z = Bound::fresh(s, dom, Hint::Binder(cod));
            methods.push(method);
            motive,
            name,
            name,
            name,
            named,
            node: Asked::new(LOCAL, Premise::GoalSort),
            None => rec::serve(s, form.nodes, call, &args, &applied)??,
            None => Why::HypothesisOfNoRecursiveField { named, field },
            of: TeleOf::Indices {
            Ok(bound)
            Ok(witnessed) => Ok(witnessed.witness()),
            others,
            over.delta.push(Entry::Variable(Variable {
            own: None,
            own: None,
            own: own.map(|v| v.bound.var),
            part = Typed {
            Pat::Con {
            Pat::Con {
            Pat::Tuple { parts, .. } => to_read.extend(parts.iter().rev()),
            Pat::Variable { .. } | Pat::Blank { .. } | Pat::Dimension { .. } => {}
            Pat::WithHypothesis {
            Pat::WithHypothesis {
            Pat::WithHypothesis { .. }
            place: None,
            place: Some(PatPlace::column(k)),
            Plicity::Explicit
            Plicity::Implicit
            position: 0,
            read.places[j] = Some(PatPlace::column(decl.fields.len() + j));
            rest = s.inst(cod, value)?;
            rest = s.inst(cod, z.value)?;
            return Err(broken(s, at).into());
            return Err(broken(s, at).into());
            return Err(broken(s, at).into());
            return Err(broken(s, case.at).into());
            return Err(refused(s, case.at, why).into());
            return Err(refused(s, fails(differs)).into());
            return Err(refused(s, pattern.at(), why).into());
            return Err(st.refused(s, why, clause.at).into());
            role: Role::Argument,
            role: Role::Argument,
            scrutinee,
            scrutinee,
            slot: None,
            Some((k, row))
            Some(_) => Why::HypothesisWhereNoMotiveIsWritten { named, field },
            Some(Clause {
            Some(declared.signature.get(recursive.member) == Some(&sort))
            Some(function) => {
            Some(recursive),
            Some(Written::Pat(Pat::WithHypothesis {
            sort,
            sort: s.sort(ty)?,
            st.delta.push(entry);
            st.label.columns.push(slot);
            st.node_mut(node).telescope.extend(rows);
            to_write_out: Vec::new(),
            true => no_function(s, head),
            ty,
            ty: Some(field.ty),
            ty: Some(ty),
            ty: Some(ty),
            type_at: None,
            Types(p, a) => match (
            value,
            value: asked(value, s, call.at, Premise::Emission, &[field])?,
            value: asked(value, s, call.at, Premise::Emission, &[field])?,
            Values(p, a) => {
            values.push(bound.value);
            values.push(Typed { value, ty: dom });
            var: field.var,
            {
            | Pat::Blank { .. }
            | Pat::Dimension { .. } => (&[][..], &[][..], &[][..]),
            | Pat::Tuple { .. }
            | Pat::Variable { .. }
            |call| matches!(call.args.last(), Some(CallArg::Variable(x, _)) if Some(*x) == r),
            |k| match field_of_a_pattern(decl, nth, explicit, named, k) {
            }
            }
            }
            }
            }
            }
            }
            } => (&cons[..], &explicit[..], &named[..]),
            } => Ok((dom, cod)),
            } => return Some((*named, *at)),
            } => to_read.extend(explicit.iter().chain(named.iter().map(|n| &n.pat)).rev()),
            } => to_read.push(field),
            })
            }) = case.explicit.first()
            })),
            }));
            });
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
        (a.under_a_motive, a.case_of) = (Some(orders.clone()), Some((decl.con, whole.is_none())));
        (None, _) => rec::descends_at(form.nodes, call.id).map_or(0, |(_, _, applied)| applied),
        (Some(_), _) => 0,
        (Some(_), Some(CallArg::Variable(_, applied))) => *applied,
        )
        )
        ) = (
        );
        );
        ..
        .chain(std::iter::repeat_n(Plicity::Explicit, decl.dims))
        .clauses
        .collect()
        .collect();
        .collect();
        .collect();
        .collect();
        .filter(|(_, has)| !**has)
        .filter(|case| takes_the_rest(case).is_some())
        .filter_map(
        .filter_map(|case| {
        .iter()
        .map(|(decl, _)| decl.con)
        .map(|case| Alive::new(case.id))
        // (a statement has no node: the number stands in the call's text: `with_each_name_applied`)
        // 12.2: z̄, and then x.
        // 4.6: the case's constructor is the form's own split, which no split of the tree holds to its
        // A constructor that is none of X's is the split's to refuse (18.7).
        // A refusal is told among the leaf's live binders, and z̄, which `pattern` names.
        // declaration.
        // G again, at what was found.
        // Its binder as it is bound now: a later step may have bound the hypothesis again.
        // Its name stands for `c Δc`, at a slot that is no column.
        // No blank: whether the part is an instance of T is 11.8's to ask, equation by equation.
        // r, by the name that the case gives the field.
        // z̄ as a telescope of their own: "this names nothing of z̄" is "it lives before the first of them".
        /// At a `mutual` family, where a motive is written for each type of the signature: the OTHER types'
        /// e.
        /// e.
        /// G.
        /// G.
        /// motives, in the signature's order, each checked as P is, at the same κ. Empty where one motive is
        /// P.
        /// written: at the other types nothing is then computed.
        _ => Err(broken(s, at).into()),
        a.counts_with(whole);
        a.is_copied_at(slot);
        after: Vec::new(),
        alone.delta.push(Entry::Variable(Variable {
        args.push(part);
        at,
        at: cases.at,
        at: cases.at,
        at_indices.push(asked(e, s, at, Premise::Emission, &[])?);
        binders,
        binders: binders.to_vec(),
        clauses,
        clauses: (cases.clauses.iter())
        columns: Vec::new(),
        computing
        computing.push((sort, declared.clone()));
        con: decl.con,
        cons,
        copies: Vec::new(),
        cube = Some(read);
        cube,
        else {
        else {
        else {
        else {
        equations: Vec::new(),
        expected: Option<V>,
        expected: Option<V>,
        explicit,
        explicit: 1,
        explicit: binders.iter().filter(|b| **b == Plicity::Explicit).count(),
        fields,
        fields.push(bound);
        for &member in &declared.signature {
        for (_, declared) in &computing {
        for (column, found) in found.into_iter().enumerate() {
        for (j, dim) in read.dims.iter().enumerate() {
        for (k, named) in named_fields(decl, 0, &clause.explicit, &clause.named) {
        for _ in 0..binders {
        for _ in 0..form.opens {
        for call in &mut case.calls {
        for field in explicit.iter().chain(named.iter().map(|n| &n.pat)) {
        for i in 0..k {
        for k in 0..tele.len {
        for position in 0..declared.cons.len() {
        for z in &blanks {
        Formed::Pi {
        goal: f.ty,
        goal: f.ty,
        has_a_case[position] = true;
        head,
        hypotheses,
        id: cases.id,
        id: cases.id,
        if field.recursive.is_some() {
        if implicit {
        if k >= decl.fields.len() {
        if let Err(differs) = judge::types_convert(s, part.ty, wanted)? {
        if let Some(Pat::Variable { name, .. }) = takes_the_rest(tree::clause(cases, a.clause)) {
        if others.len() + 1 != declared.signature.len() {
        if takes_the_rest(case).is_some() {
        indices,
        invariant: Invariant::Telescope,
        kept: Vec::new(),
        kind: EntryKind::Cube,
        kind: NodeKind::Split,
        let (
        let (bound, sort) = next(s, Hint::Field(decl.con, k))?;
        let (candidates, explicit, named) = match pattern {
        let (dom, cod) = (s.quote_type(scrutinee.ty)?, s.quote_type(goal)?);
        let (dom, cod) = a_pi(s, rest)?;
        let (head, _) = judge::formed(s, &label, ty, by, at, |s| no_pi(s, HeadKind::Stuck))?;
        let (label, by) = (
        let (mut args, result) = the_blanks(s, form, call, part)?;
        let (mut at_them, mut fresh) = (motive.value, Vec::new());
        let (mut before, mut picked) = (0, None::<(_, _, &ConDecl<S::T>)>);
        let (mut part, mut bound) = (field, Vec::new());
        let (mut rest, mut blanks) = (form.goal, Vec::new());
        let (mut rest, mut values) = (form.goal, Vec::new());
        let (pattern, _) = a_binder(s, rest, at)?;
        let (Some(ty), Some(call)) = (ty, call) else {
        let (term, ty) = asked(made, s, call.at, Premise::Conversion, &[field])??;
        let (term, ty) = asked(served, s, call.at, Premise::Conversion, &[field])??;
        let (value, ty) = asked(held, s, case.at, Premise::Carrying, &[])?;
        let (value, ty) = row.held.read(s, &st.label.trail)?;
        let (wanted, result) = a_binder(s, rest, at)?;
        let about = [Typed::a_type(rest)];
        let all = judge::whole_from(&over, blanks[0].var);
        let applied: Vec<Typed<V<S>>> = bound.iter().map(Bound::typed).collect();
        let arrow = s.pi(x.var, dom.clone(), cod);
        let bound = Bound::fresh(s, dom, hint);
        let call = (case.calls.iter()).find(
        let CaseCube {
        let codomain = s.inst(cod, bound.value);
        let codomain = s.inst(cod, z.value);
        let column = st.label.columns.iter().position(|column| *column == slot);
        let dims = cube.iter().flat_map(|cube| cube.dims.iter().map(|i| i.1));
        let e = s.quote(e.value);
        let entry = Entry::Variable(Variable {
        let fails = |differs| Why::CallsEquationFails {
        let field = bind(s, k)?;
        let field = WhyEntry {
        let Formed::Pi {
        let found = matched(s, &blanks, &all, pattern, part.ty)?;
        let held = st.label.read(s, slot);
        let hints = vec![Hint::Nothing; decl.dims];
        let is_it = |v: &&Variable<S::T>| matches!(v.role, Role::Hypothesis { node, field } if node.0 == 0 && field == k);
        let kind = HeadKind::from(&head);
        let label = Label::empty(Form::LocalElim);
        let made = as_asked(with_its_type(s, &form, call, field, Some(opaque)));
        let mut alone = State::empty(Form::LocalElim, ty);
        let mut bind = |s: &mut S, i| -> Result<Bound<S::T>, FailedOf<S>> {
        let mut over = State::empty(Form::LocalElim, pattern);
        let mut parts = Vec::new();
        let mut values = Vec::new();
        let no_pi = |s: &mut S, head| match whole {
        let of_xs_own_sort = |k: usize| {
        let on_no_such_field = named_fields(decl, nth, explicit, named)
        let opaque = s.the_function(f.id);
        let own = st.delta.iter().filter_map(Entry::as_variable).find(is_it);
        let p = s.quote(*p);
        let Pat::Con {
        let Pat::Variable { name: r, .. } = **pattern else {
        let r = (one.names.iter())
        let refused = |s: &mut S, why| {
        let result = s.apply(at_them, x.value)?;
        let result = s.inst(result, part.value)?;
        let result = s.quote(result)?;
        let row = column.and_then(|k| {
        let rows = split::present(&st.label, &entry, Part::Field(k));
        let served = as_asked(with_its_type(s, &form, call, field, None));
        let served = match opaque {
        let slot =
        let slot = st.label.add_whole(value, Some(ty), None, false);
        let Some((k, named)) = on_no_such_field else {
        let Some((k, row)) = row else {
        let Some((nth, _, decl)) = declared.pick(cons) else {
        let Some((nth, position, decl)) = picked else {
        let Some(Pat::Con {
        let Some(pattern) = case.explicit.first() else {
        let Some(whole) = whole else {
        let Some(yes) = judge::holds_before(s, z.typed(), z.var, &whole)? else {
        let sort = asked(sort, s, at, Premise::EntrySort, &about)?;
        let sort = s.sort(dom);
        let targets = asked(s.con_target(&tele, &values), s, at, Premise::Carrying, &[])?;
        let targets: Vec<V<S>> = targets.iter().map(|u| u.value).collect();
        let tele = asked(tele, s, at, Premise::Carrying, &[])?;
        let tele = asked(tele, s, case.at, Premise::Carrying, &[])?;
        let tele = s.con_tele(decl.con, &head.levels, ps);
        let tele = s.con_tele(decl.con, levels, ps);
        let tele = Tele {
        let term = s.quote(other.value);
        let ty = lower::pi_all(s, &bound, result)?;
        let ty = s.data_type(member, &head.levels, ps, &targets);
        let ty = s.data_type(sort, &levels, &values, &fresh);
        let value = s.con(decl.con, &head.levels, ps, &with_dims);
        let value = s.eval(&term);
        let value = s.eval(&term);
        let values: Vec<V<S>> = fields.iter().map(|z| z.value).collect();
        let whole = in_each.iter().find(|whole| whole.clause == a.clause);
        let whole = judge::whole_from(&alone, z.var);
        let whole = std::mem::replace(&mut at_the_goal, false);
        let why = match of_xs_own_sort(k) {
        let why = Why::CaseLeftOut {
        let why = Why::GoalHasNoArgument { goal, lacks };
        let why = Why::GoalIsAPretype {
        let why = Why::GoalIsNoFunction { goal, head };
        let with_dims: Vec<V<S>> = values.iter().copied().chain(dims).collect();
        let x = Bound::fresh(s, scrutinee.ty, Hint::Nothing);
        let x = Bound::fresh(s, ty, Hint::Nothing);
        let z = Bound::fresh(s, dom, Hint::Binder(cod));
        let z = Bound::fresh(s, ty, Hint::Nothing);
        levels,
        levels,
        LocalForm::Lambda { expected } => lambda(s, expected, &cases.binders, cases, None),
        LocalForm::Motive {
        LocalForm::NoMotive {
        match head {
        match judge::witness(s, yes, Client::Solution)? {
        match next {
        match p {
        motive: Typed<V>,
        motive: written,
        motive_level,
        named,
        names.push((name, call, Typed { value, ty }));
        names.push(LeafName {
        names.push(LeafName {
        names.push(LeafName {
        nodes: &lambda.handle(s),
        nodes: &st.handle(s),
        None => body,
        not_data(s, scrutinee, at, HeadKind::Stuck)
        not_data(s, scrutinee, at, HeadKind::Stuck)
        Ok((bound, sort))
        Ok((dom, s.eval(&arrow)?))
        Ok((lower::lam_all(s, bound.iter().map(|w| w.var), served), ty))
        Ok((values, result))
        opens: f.binders.len().saturating_sub(1),
        opens: f.binders.len().saturating_sub(1),
        others: Vec<Typed<V>>,
        pattern: at,
        ps,
        ps: quoted,
        quoted.push(asked(p, s, at, Premise::Emission, &[])?);
        refused(s, at, why)
        refused(s, at, why)
        refused(s, at, Why::HypothesisOnANestedPattern { named, pattern })
        rest = asked(codomain, s, at, Premise::Carrying, &[Typed::a_type(rest)])?;
        rest = asked(codomain, s, at, Premise::Carrying, &about)?;
        rest = family;
        return case;
        return case;
        return Err(broken(s, cases.at).into());
        return Err(no_data(s, kind).into());
        return Err(not_data(s, scrutinee, at, HeadKind::from(&head)).into());
        return Err(not_data(s, scrutinee, at, kind).into());
        return Err(refused(s, at, why).into());
        return Err(refused(s, at, why).into());
        return Err(refused(s, at, Why::NoExpectedType).into());
        return Err(refused(s, case.at, why).into());
        return Err(refused(s, cases.at, Why::NoExpectedType).into());
        return Ok((Vec::new(), a_binder(s, form.goal, at)?.1));
        return Ok(None);
        return Ok(Vec::new());
        return Ok(Vec::new());
        s.sort(result)
        scrutinee,
        scrutinee: Typed<V>,
        scrutinee: Typed<V>,
        siblings,
        siblings.push((*member, asked(term, s, at, Premise::Emission, &[*other])?));
        slot: None,
        Some((began, cube)) => faces::check(s, &began, cube, body, at)?,
        sort,
        sort,
        sort, levels, ps, ..
        st,
        st.delta.push(entry);
        st.delta.push(Entry::Cube(read.clone()));
        st.label.columns.push(slot);
        st.node_mut(node).telescope.extend(rows);
        st: lambda,
        state: Vec::new(),
        telescope: Vec::new(),
        to_do.extend(parts.into_iter().rev());
        tree::spread(s, &label, decl, nth, explicit, named, pattern.at())?;
        ty,
        ty: goal,
        ty: None,
        ty: s.eval(&universe)?,
        value: ty,
        var,
        x: None,
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } = faces::case_cube(s, &st, decl, rest, &hints, LOCAL, at)?;
        } = formed(s, rest, at, |s| broken(s, at))?
        } = pattern
        } => no_motive(s, scrutinee, expected, cases),
        } => Ok((dom, cod)),
        } => with_a_motive(s, scrutinee, motive, &others, cases),
        } else {
        })
        }) = case.explicit.first()
        }));
        });
        });
        });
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
        };
        };
        };
        };
    (0..decl.fields.len() + decl.dims)
    (case.explicit.first()).filter(|p| matches!(p, Pat::Variable { .. } | Pat::Blank { .. }))
    (cases, in_each): (&Function<S::T>, &[Alive<S::T>]),
    (member, declared, position): (Sort<S>, &Declared<S::T>, usize),
    (ps, earlier): (&[V<S>], &[Tm<S>]),
    // "At a `mutual` family it takes one motive, or one for each type of the signature." With one, the cases are
    // (whether it is G itself that is read: G is no function; or what is left of it further along: G is one, and lacks the argument)
    // 12.2's premise on T, told of the scrutinee that the text has and not of an arrow that it has not.
    // 12.4: a name stands on a recursive field, of a sort that has a written motive. With ONE motive at a `mutual` family
    // 12.5: the tree is section 4's. A flat case is a leaf at once, and the term is the kernel's method.
    // 13.11: of a case with a nested pattern the method is stated, now that it is made.
    // 14.5: the case has at each face the value that the method's type demands there.
    // [c's cube] (14.2): what is left of the method's type is an extension type, whose faces are read and
    // A path constructor's dimensions are written last among its explicit arguments (11.1).
    // constructor's dimensions count as its last fields (11.1): here, as the last columns.
    // Every constructor has a case. None can be left out: the scrutinee's indices state no equation, so
    // none refutes a case.
    // not built. Nothing is bound after the cube, so its values stand applied as they are. A path
    // nothing is computed at the other sorts: the kernel's hypothesis there is at `Unit`, which no writer can mean.
    // T ↓ X ps ē.
    // The methods, in the signature's declared order, each with the earlier ones in hand (9.4).
    // The next to be matched is last.
    // there is a case for each constructor of each type. The types that compute, in the signature's order:
    // X's alone, and the implementation pads the other types (`Unit {κ}`, and its one value). With one for each,
    // x's column is the last: z̄ stand before it. A form with no binder at all is not what the elaborator owes.
    // κ: the sort of P's result, read at fresh ȳ and x', so that it is there with no constructor too.
    /// `elim [ … ]` (12.2), checked against the expected type, if there is one.
    /// `elim e [ … ]` (12.3).
    /// `elim e as P [ … ]` (12.1): the scrutinee, and the motive with its type, which the elaborator has
    /// checked to be `(ȳ : I[ps]) → X ps ȳ → Type κ`.
    /// G: `{z̄ : Z} → (x : T) → B`.
    /// How many z̄ are.
    /// The leaf's state, among whose live binders a refusal is told.
    against: V<S>,
    all: &AllStay<S::T>,
    answer: Ask<R>,
    as_asked,
    Ask, Asked, At, Bound, Client, Clo, ConDecl, Declared, Dom, ElimHead, Hint, LeafName, Premise,
    at: At<S>,
    at: At<S>,
    at_none: impl FnOnce(&mut S) -> FailedOf<S>,
    binders: &[Plicity],
    binders: &[Plicity],
    blanks: &[Bound<S::T>],
    Call, CallArg, Clause, Form, Function, Named, Pat, PatPlace, PatVar, Plicity, Unserved,
    call: &Call<S::T>,
    call: &Call<S::T>,
    CallAt, EntryKind, FailedOf, Fault, HeadKind, Invariant, Made, NoArgument, Why, WhyEntry,
    case
    case: &Clause<T>,
    cases: &Function<S::T>,
    cases: &Function<S::T>,
    cases: &Function<S::T>,
    cases: &Function<S::T>,
    cases: &Function<S::T>,
    cases: &Function<S::T>,
    cases: &Function<T>,
    decl: &ConDecl<T>,
    declared: &Declared<S::T>,
    declared: &Declared<T>,
    declared: &Declared<T>,
    else {
    else {
    else {
    expected: Option<V<S>>,
    expected: Option<V<S>>,
    explicit: &[Pat<T>],
    f: &'f Function<S::T>,
    f: &Function<S::T>,
    f: &Function<S::T>,
    field: Typed<V<S>>,
    first: Option<(Tm<S>, Tm<S>)>,
    for &(name, slot) in &one.hypotheses {
    for &(name, slot) in one.hypotheses.iter().filter(|h| !is_a_column(h.1)) {
    for (k, field) in decl.fields.iter().enumerate() {
    for (k, field) in decl.fields.iter().enumerate() {
    for (member, declared) in &computing {
    for (member, other) in other_sorts.zip(others) {
    for (name, call, field) in the_names_calls(s, f, lambda, one)? {
    for (name, call, field) in the_names_calls(s, f, st, one)? {
    for _ in 0..opened {
    for a in &mut alive {
    for case in &cases.clauses {
    for case in &cases.clauses {
    for clause in &f.clauses {
    for e in &indices {
    for p in &values {
    for pattern in cases.clauses.iter().flat_map(|c| &c.explicit) {
    form: &TheForm<'_, S::T>,
    form: &TheForm<'_, S::T>,
    Function {
    goal: T::V,
    goal: V<S>,
    head: &ElimHead<S::T>,
    if !left_out.is_empty() {
    if !matches!(head, Formed::Data { .. }) {
    if decl.dims > 0 {
    if form.opens == 0 {
    if others.is_empty() {
    judge::formed(s, &Label::empty(Form::LocalElim), ty, by, at, at_none).map(|(head, _)| head)
    Label::empty(Form::LocalElim).asked(answer, s, Asked::new(LOCAL, premise), values, at)
    Label::empty(Form::LocalElim).refused(s, why, at)
    Lambda {
    lambda(s, Some(arrow), &[Plicity::Explicit], cases, Some((ty, e)))
    lambda: &State<S::T>,
    let (at, decl) = (cases.at, &declared.cons[position]);
    let (dom, _) = a_pi(s, rest)?;
    let (Form::LocalElim | Form::Statement, Some(case)) = (st.label.form, case) else {
    let (mut fields, mut hypotheses) = (Vec::new(), Vec::new());
    let (term, ty) = s.scope(|s| -> Made<S, (Tm<S>, Tm<S>)> {
    let (ty, arrow) = asked(arrow, s, at, Premise::Emission, &[scrutinee])?;
    let all_cons = || {
    let arrow = s.scope(|s| -> Ask<(Tm<S>, V<S>)> {
    let at = call.at;
    let at = cases.at;
    let at = cases.at;
    let at = cases.at;
    let began = cube.as_ref().map(|cube| (st.copied(s), cube));
    let binders = match (&opaque, call.args.last()) {
    let binders: Vec<Plicity> = (decl.fields.iter().map(|f| plicity(f.implicit)))
    let body = match began {
    let body = tree::node(s, &f, st, alive, Unserved::default())?;
    let by = Asked::new(LOCAL, Premise::TypeHead);
    let case = f.clauses.iter().find(|clause| clause.id == one.clause);
    let clauses = cases
    let columns = binders.iter().filter(|b| **b != Plicity::Constraint);
    let decl = &declared.cons[position];
    let declared = asked(declared, s, at, Premise::Declared, &[scrutinee])?;
    let declared = asked(declared, s, at, Premise::Declared, &[Typed::a_type(dom)])?;
    let declared = s.declared(sort, at);
    let declared = s.declared(sort, at);
    let declared = s.scope(|s| a_function_over_a_data_type(s, goal, binders, cases))?;
    let e = asked(e, s, at, Premise::Emission, &[scrutinee])?;
    let e = asked(e, s, at, Premise::Emission, &[scrutinee])?;
    let e = s.quote(scrutinee.value);
    let e = s.quote(scrutinee.value);
    let f = cases_of(cases, declared, position, rest);
    let f = Function {
    let fault = Fault::StateBroken {
    let form = TheForm {
    let form = TheForm {
    let Formed::Data {
    let Formed::Data {
    let head = ElimHead {
    let head = formed(s, scrutinee.ty, at, |s| {
    let head = formed(s, scrutinee.ty, at, |s| {
    let in_each: Vec<Alive<S::T>> = (cases.clauses.iter())
    let is_a_column = |slot| st.label.columns.contains(&slot);
    let kind = HeadKind::from(&head);
    let kind = HeadKind::from(&of_the_argument);
    let left_out: Vec<_> = (all_cons().zip(&has_a_case))
    let method = asked(method, s, at, Premise::Emission, &[])?;
    let method = lower::method(s, &start, body);
    let method_type = asked(ty, s, at, Premise::Carrying, &[])?;
    let motive_written = matches!(form, LocalForm::Motive { .. });
    let mut a_pi = |s: &mut S, ty: V<S>| -> Result<_, FailedOf<S>> {
    let mut alive = tree::at_the_root(&st, &f);
    let mut at_indices = Vec::new();
    let mut at_the_goal = true;
    let mut case = case.clone();
    let mut computing: Vec<(Sort<S>, Rc<Declared<S::T>>)> = Vec::new();
    let mut cube = None;
    let mut found = vec![None; blanks.len()];
    let mut has_a_case = vec![false; all_cons().count()];
    let mut methods = Vec::new();
    let mut names = Vec::new();
    let mut names = Vec::new();
    let mut names = Vec::new();
    let mut names = Vec::new();
    let mut next = |s: &mut S, hint| -> Made<S, (Bound<S::T>, SortOf<_>)> {
    let mut quoted = Vec::new();
    let mut rest = goal;
    let mut rest = method_type;
    let mut siblings = Vec::new();
    let mut st = State::empty(Form::LocalElim, rest);
    let mut to_do: Vec<ToMatch<S::T>> = vec![Types(pattern, against)];
    let mut to_read = vec![p];
    let nested = |s: &mut S, (named, at): (PatVar, At<S>), pattern: At<S>| {
    let no_argument = |s: &mut S, lacks| {
    let no_data = |s: &mut S, head| no_argument(s, NoArgument::AtNoDataType { ty: dom, head });
    let no_function = |s: &mut S, head| {
    let node = st.record_node(record);
    let of_the_argument = formed(s, dom, at, |s| no_data(s, HeadKind::Stuck))?;
    let opened = binders.iter().filter(|b| **b != Plicity::Explicit).count();
    let orders = tree::Orders::default();
    let other_sorts = declared.signature.iter().filter(|member| **member != sort);
    let plicity = |implicit| {
    let ps: Vec<V<S>> = ps.iter().map(|p| p.value).collect();
    let record = NodeRecord {
    let result = s.scope(|s| -> Ask<SortOf<_>> {
    let root: Vec<Alive<S::T>> = alive.iter().filter(|a| !a.is_a_copy()).cloned().collect();
    let Some((nth, _, decl)) = declared.pick(cons) else {
    let Some(form) = st.nodes.first() else {
    let Some(goal) = expected else {
    let Some(goal) = expected else {
    let Some(Pat::Con {
    let Some(x) = columns.count().checked_sub(1) else {
    let SortOf::Kan(level) = s.sort(ty)? else {
    let SortOf::Kan(motive_level) = asked(result, s, at, Premise::GoalSort, &[motive])? else {
    let start = CaseStart {
    let ty = s.method_type(decl.con, head, earlier);
    let universe = s.universe(level);
    let values: Vec<V<S>> = ps.iter().map(|p| p.value).collect();
    let why = Why::NotData {
    let written = asked(written, s, at, Premise::Emission, &[motive])?;
    let written = s.quote(motive.value);
    levels: &[<S::T as Types>::Lv],
    match form {
    match judge::formed_unsettled(s, ty, |s| broken(s, at))??.0 {
    Motive {
    motive: Typed<V<S>>,
    motive_written: bool,
    named: &[Named<T>],
    names_stand_on_recursive_fields(s, cases, sort, &declared, &levels, &ps)?;
    names_stand_on_the_cases_own_fields(s, cases, motive_written)?;
    nodes: &'a Nodes<T>,
    NoMotive {
    None
    nth: usize,
    Ok(())
    Ok(())
    Ok((term, s.eval(&ty)?))
    Ok(declared)
    Ok(found)
    Ok(method)
    Ok(names)
    Ok(names)
    Ok(names)
    Ok(names)
    Ok(s.elim(&head, methods, at_indices, e))
    Ok(Some(Typed {
    one: &Alive<S::T>,
    one: &Alive<S::T>,
    one: &Alive<S::T>,
    one: &Alive<S::T>,
    opaque: Option<Tm<S>>,
    opens: usize,
    others: &[Typed<V<S>>],
    part: Typed<V<S>>,
    pattern: V<S>,
    position: usize,
    premise: Premise,
    ps: &[V<S>],
    refused(s, at, why)
    refused(s, at, Why::Internal(fault))
    Rule, Sem, Sort, SortOf, Tele, TeleOf, Tm, TypeHead, Typed, Types, V,
    s.scope(|s| {
    s.scope(|s| {
    s.turns_to_the_cases_of(decl.con);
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
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    s: &mut S,
    scrutinee: Typed<V<S>>,
    scrutinee: Typed<V<S>>,
    sort: Sort<S>,
    st.goal = rest;
    st: &'a State<T>,
    st: &State<S::T>,
    st: &State<S::T>,
    st: &State<S::T>,
    statement::of_a_method(s, &f, decl, method_type, &method, &orders.borrow());
    tree::every_clause_has_its_leaf(s, Form::LocalElim, &f, &root)?;
    tree::every_clause_has_its_leaf(s, Form::LocalElim, cases, &in_each)?;
    tree::held_to_the_grammar(s, Form::LocalElim, cases)?;
    tree::whole_at(s, Form::LocalElim, &f, first)
    ty: T::V,
    ty: V<S>,
    Types(T::V, T::V),
    use ToMatch::{Types, Values};
    Values(Typed<T::V>, Typed<T::V>),
    values: &[Typed<V<S>>],
    while let Some(next) = to_do.pop() {
    while let Some(p) = to_read.pop() {
    WhyEntry {
    x: usize,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    } = of_the_argument
    } else {
    })
    })
    }) = case.explicit.first()
    }))
    });
    });
    })?;
    })?;
    })?;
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
#[cfg(test)]
) -> Ask<Vec<LeafName<S::T>>> {
) -> Ask<Vec<Option<Typed<V<S>>>>> {
) -> Clause<T> {
) -> Function<T> {
) -> Made<S, ()> {
) -> Made<S, (Tm<S>, V<S>)> {
) -> Made<S, (Vec<Typed<V<S>>>, Clo<S>)> {
) -> Made<S, Rc<Declared<S::T>>> {
) -> Made<S, Tm<S>> {
) -> Made<S, Tm<S>> {
) -> Made<S, Tm<S>> {
) -> Made<S, Tm<S>> {
) -> Made<S, Vec<(PatVar, &'f Call<S::T>, Typed<V<S>>)>> {
) -> Made<S, Vec<LeafName<S::T>>> {
) -> Made<S, Vec<LeafName<S::T>>> {
) -> Result<(), FailedOf<S>> {
) -> Result<Formed<S::T>, FailedOf<S>> {
) -> Result<R, FailedOf<S>> {
) -> Vec<(usize, PatVar)> {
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
// 12.1: a written motive
// 12.2: the λ form
// 12.3: no motive
// 12.4: the blanks of a name's call
// 12.4: where a name may stand
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//! **A named hypothesis** `(r → h)` (12.4) is two things. With a written motive h is the kernel's
//! An `elim` expression is a match that stands inside a term. It has three forms of text, and each has
//! An absurd clause, whose whole body is `elim y [ ]` on a variable of its own Δ, is no local form: it
//! case's leaf, whether or not the body uses it: see [`names_that_are_calls`].
//! forms h is *the function that the form defines, at the field*: a call, `λ w̄. self {_ …} (r w̄)`, which
//! hypothesis, an entry of the case's state: [`hypotheses`] gives a leaf its value. In the other two
//! is a split of the function's own tree (4.8).
//! No test runs a path constructor's case under a written motive (14.2).
//! one way of being compiled. **Γ⁺** is all that is in scope where the expression stands; it is
//! split an `ind` node on its account (11.3). The name is served once, at the
//! taken as the state's Γ, so nothing in it is solved, split or bound again. The implementation starts
//! the elaborator lists among the case's calls ([`crate::text::Call`]). The search makes the form's
//! The local `elim` (section 12).
//! the match from inside a body, and answers for the outer match's binders as for Γ.
///
///
///
///
///
///   record type: the parameters; two Πs: the domains, each as a value at its universe;
/// (17.4, rules 2 and 3).
/// **12.4's match:** what `against` says of each of `blanks`, which stand in `pattern`: a value, at the type at which it
/// **12.4: what stands for each of z̄ in the call `self {_ …} (r w̄)`,** each with its type; and B, of `(x : T[s̄]) → B`.
/// **`(r → _)` is read as r,** wherever in a case it stands: a name that nobody can use binds nothing. (In a function's
/// **The term** is `let x : T = e in N[x]`, which converts with the rule's `N[e]` by ζ: an emitted term has no
/// **through positions that a substitution for Γ keeps rigid alone,** each read by a judgment:
/// - a value at a type with ONE ELEMENT: nothing is learned, and nothing is wanted there;
/// - a value at a universe: as a type; at a record type: field by field.
/// - a value that IS one of z̄ (2.3: up to η): the other side is its value; met again, it keeps the first;
/// - a value that names nothing of z̄ (it lives before them): nothing can be learned beneath it;
/// - a value with a head constructor, a literal's among them, where the other side has the same: the fields, pair by pair;
/// - two types with one data type for their head form: the parameters and the indices, pair by pair; with one declared
/// 12.1's and 12.3's premise has said no: T has no head form at a data type.
/// 12.1: `elim e as P [ c p̄ ↦ … ] ⇒ P ē e  ↝  elim_X {ℓ̄, κ} ps P m̄ ē e`.
/// 12.2's premise: `G ↓ {z̄ : Z} → (x : T) → B` and `T ↓ X ps ē`; and 12.4's, that a name stands on a
/// 12.2: `elim [ c p̄ ↦ … ] ⇐ G  ↝  λ {z̄} x. ‹the split's term›`. It is compiled alike wherever it stands.
/// 12.3: `elim e [ c p̄ ↦ … ] ⇐ G` has no rule of its own: it is 12.2's form at `T → G`, at e. The goal is
/// 12.4 says it is": `h ≔ λ w̄. N {s̄} (r w̄)`, N being the form's function as 13.6's opaque variable, and s̄ decided as at
/// 12.4, as far as the text alone says it: `(r → h)` stands on a field of the case's own constructor,
/// 12.4: `(r → h)` stands on a recursive field, and one of X's own sort: where no motive is written h is the form's own
/// 12.4: the name on a field r is the call `λ w̄. self {_ …} (r w̄)`, w̄ being the binders of r's own type: none
/// 13.11: the names of such a case in the case's STATEMENT. There "a named hypothesis `(r → h)` reads as the call that
/// [`LocalForm::Lambda`] alone: the implicit binders z̄ that the form itself opens, which are usually
/// `(x : A) → B`, x a term variable: A, and B. Of a type that the form's premises have held to be one (12.2), or that
/// `cases` has the form's cases as clauses of one explicit pattern, the case's constructor pattern.
/// `in_each`: the cases that write no constructor, which are alive in every method.
/// `k ?z ≡ k n` decides nothing, since at `k := λ _. zero` it would not. Nothing is split, opened or recursed on at a type
/// `r w̄` ([`matched`]). A z that the match gives no value, and whose own type has one element, stands by that
/// `Γ⁺ ; Δc with each hypothesis after its field ⊢ tree_c : P ū (c Δc)`. The method's type is read, one Π
/// a declaration says is one: anything else is antt's own fault.
/// a field of x's constructor, which is no column: it is a call, and has no row here.
/// A Kan type as a value, at `Type ℓ`. None at a pretype, which stands in no universe.
/// A local `elim`. The elaborator calls it where the expression stands.
/// A name's term, `λ w̄. ‹the call self {s̄} (r w̄), served›`, and its type, `(w̄ : B̄) → B[z̄ ≔ s̄ , x ≔ r w̄]` (12.4). w̄ are bound
/// A path constructor's dimension, as a refusal tells it.
/// among the answers. Whether the whole then fits is the caller's one conversion. A loop: a type is as deep as the text
/// An answer, or the refusal that its stop makes. The form has no left-hand side of its own to tell.
/// antt's own fault: a type is not of the form that it was declared or checked to have, the motives are not
/// at a time, and not built (14.2): so the hypotheses are the kernel's, and the goal is what is left.
/// At anything else, a type with no head form and a neutral of Γ's among them, it goes no further and learns nothing:
/// but at an infinitary field. How many they are is a fact of X's declaration, which the elaborator need
/// clause the form itself is refused, with a name or with a blank: 4.1, [`tree::held_to_the_grammar`].)
/// Each name `(r → h)` of a case where no motive is written: h; the call that the text lists for it, which has r at
/// element. Any other z with no value refuses the name. Then one conversion: T at those values is the type of `r w̄`.
/// function at r, and at another sort of a `mutual` family that function is not defined. The refusal tells the field
/// here, used or not. `f` is the form's function, `{z̄ : Z} → (x : T) → B`.
/// Its `ty` is read at no form: the type is the form's. Its `binders` are read at
/// Its dimensions count as its last fields (11.1).
/// its value, `λ w̄. h_r w̄ s̄ refl̄`, and its type, `(w̄ : B̄) → B[z̄ ≔ s̄ , x ≔ r w̄]`. A name that cannot be served is refused
/// makes it.
/// No metavariable and no unifier decides a blank. T, at fresh variables for z̄, is matched against the type of
/// none, and then the explicit one.
/// not know: it lists the call with r bare at x's column, and the number is put in here. `x` is that column.
/// not of a nested one. Where no motive is written h is a call of the form's own function at r, so
/// not refined: G stands in every case as it stands outside, whether or not it names e.
/// observer (19.6), so e cannot be put for x in it.
/// off the field's own type. As [`crate::rec::serve`], it settles nothing. With `opaque`, the form's function as a
/// one for each type of the signature, a name has no call listed for it, or its field's slot has no type.
/// pattern nests as deep as the text does.
/// recursive field, which wants X. What is bound here serves only these premises: the case tree binds its own.
/// stood on `against`'s side. It is first-order, and goes
/// that is looked at here, and a z of which less is learned can only be refused: so a head form is asked with *none*
/// The case of c under a written motive (12.1):
/// The cases of one constructor, as the clauses of a function whose columns are its fields (12.5).
/// the columns (12.5), and the first record is the form's own. In the other two forms a name stands on
/// The element of a type that has one (2.6), as a value that names no binder of this function's: a fresh variable of
/// The fields of the constructor `decl` on which a case's pattern writes a name, each with the index of the field and the name.
/// The first `(r → h)` in a pattern, at any depth, left to right: h, and its span. `(r → _)` is read as r. A loop: a
/// The form at a leaf, as the serving of a name reads it.
/// The head form of a type at which the form splits, or whose binder it opens (2.2): at none, `at_none` refuses.
/// the leaf. `lambda` is the statement's state, `one` the case over it.
/// The name or blank that a case has in a constructor's place (12.5).
/// the type lives before itself, since it converts with its copy, and its WITNESS is that element, written from the type
/// there r is a variable or a blank: a constructor's pattern or a tuple under the name is refused like a nested one.
/// variable, the call is not served: it is that variable applied (13.11).
/// What a leaf hands the elaborator for the hypotheses that its case names (9.7, 12.4).
/// What a leaf hands the elaborator for the names of a case where no motive is written (9.7, 12.4; asked at an absurd split too): each with
/// What is still to be matched: the first of each pair is the pattern's side, over z̄.
/// Which of the three forms of text a local `elim` is (12.1 to 12.3).
/// With a written motive h is the kernel's hypothesis, at its present value: there the case's fields are
/// with its type, so c's fields are bound up to it, for the refusal's sake alone.
/// x's column, the last; and r at its slot's value. None at a function's clauses, which name no hypothesis (4.1).
const LOCAL: Rule = Rule::LocalElim;
enum ToMatch<T: Types> {
fn a_binder<S: Sem>(s: &mut S, ty: V<S>, at: At<S>) -> Made<S, (V<S>, Clo<S>)> {
fn a_dimension<T: Types>(var: T::Var) -> WhyEntry<T> {
fn a_function_over_a_data_type<S: Sem>(
fn asked<S: Sem, R>(
fn at_its_universe<S: Sem>(s: &mut S, ty: V<S>) -> Ask<Option<Typed<V<S>>>> {
fn broken<S: Sem>(s: &mut S, at: At<S>) -> FailedOf<S> {
fn cases_of<T: Types>(
fn first_name<T: Types>(p: &Pat<T>) -> Option<(PatVar, T::At)> {
fn formed<S: Sem>(
fn lambda<S: Sem>(
fn matched<S: Sem>(
fn method<S: Sem>(
fn named_fields<T: Types>(
fn names_stand_on_recursive_fields<S: Sem>(
fn names_stand_on_the_cases_own_fields<S: Sem>(
fn no_motive<S: Sem>(
fn not_data<S: Sem>(s: &mut S, scrutinee: Typed<V<S>>, at: At<S>, head: HeadKind) -> FailedOf<S> {
fn refused<S: Sem>(s: &mut S, at: At<S>, why: Why<S::T>) -> FailedOf<S> {
fn takes_the_rest<T: Types>(case: &Clause<T>) -> Option<&Pat<T>> {
fn the_blanks<S: Sem>(
fn the_names_calls<'f, S: Sem>(
fn the_one_element<S: Sem>(s: &mut S, ty: V<S>, at: At<S>) -> Made<S, V<S>> {
fn with_a_motive<S: Sem>(
fn with_each_name_applied<T: Types>(
fn with_its_type<S: Sem>(
mod tests;
pub enum LocalForm<V> {
pub fn hypotheses<S: Sem>(
pub fn local<S: Sem>(s: &mut S, form: LocalForm<V<S>>, cases: &Function<S::T>) -> Made<S, Tm<S>> {
pub fn names_that_are_calls<S: Sem>(
pub(crate) fn names_in_a_statement<S: Sem>(
struct TheForm<'a, T: Types> {
use crate::deriv::CaseStart;
use crate::faces::{self, CaseCube};
use crate::judge::{self, AllStay, Elements, Formed, Head};
use crate::rec::descent::{Written, field_of_a_pattern};
use crate::sem::{
use crate::state::{Entry, Label, NodeKind, NodeRecord, Nodes, Part, Role, State, Variable};
use crate::text::{
use crate::tree::{self, Alive};
use crate::why::{
use crate::{lower, rec, split, statement};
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
