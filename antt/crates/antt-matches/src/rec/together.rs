





























































                            &unserved,
                            (&front, j),
                            ..row
                            alive,
                            case,
                            f,
                            held: row.held.kept_as_it_stands(),
                            s,
                            s.scope(|s| its_later_cases(s, at_work, con, &methods, &unserved));
                            st,
                        && !first.declared.path_constructors
                        && s.seeking() =>
                        (chosen[m], n) = (n % sizes[m], n / sizes[m]);
                        )?);
                        .collect(),
                        .into_iter()
                        .map(|row| Present {
                        at_work = m;
                        bar: column.bar?,
                        continue;
                        false => Descent::Neither,
                        let (case, alive) = (case_of(m, con, &methods), &m.root.alive);
                        let (f, st) = (m.root.f, m.root.st.clone());
                        let unserved = unserved_of(m);
                        place: column.place.clone(),
                        puts.push((*column, p.value));
                        repeats.push(n);
                        rests.push(split::case_beneath(
                        s.reading_no_body(|s| {
                        true => Descent::Repeats,
                        })
                        });
                    && !matches!(p, Pat::Variable { .. } | Pat::Blank { .. })
                    .find(|&&[m, a, k, b]| m == last && chosen[m] == a && chosen[k] == b)
                    .map(|it| it[2])
                    // (a member's rows are read at another member's leaf, whose steps are nothing to them)
                    barred_by: None,
                    blamed[member].extend((with < member).then_some(with));
                    calls: own.clone(),
                    cannot_be_shared,
                    chosen
                    chosen.pop();
                    closed_by,
                    columns: st.columns_now(),
                    columns: Vec::new(),
                    component: component(i),
                    data,
                    descends.push((n, to));
                    differs: m.root.f.id,
                    does: match alone.repeats.contains(&n) {
                    Does::Descends(..) => true,
                    Does::Neither => false,
                    Does::Repeats => i == k,
                    false => descent::reads_across(s, f, c, from.place, to),
                    false => others.push(column),
                    first: first.root.f.id,
                    for (j, m) in here.iter().enumerate() {
                    for m in (0..sizes.len()).rev() {
                    goal: st.goal,
                    if failed.is_a_missing_case()
                    if let Kind::Column(column) = kind {
                    in_every_clause,
                    indices: m.y.data.indices.clone(),
                    indices: y.data.indices.clone(),
                    let case = case_of(first, con, &methods);
                    let front = split::front(s, &first.root.st, &case, &first.root.alive)?;
                    let mut chosen = vec![0; sizes.len()];
                    let mut rests = Vec::new();
                    let part = descent::a_part_by_some_candidate(s, r, p, at);
                    let rho = s.bind(puts);
                    let tuple = s.tuple_tm(rests);
                    let unserved = unserved_of(at_work);
                    next += 1;
                    node: m.split.parts().node.0,
                    None => descent::a_part_by_some_candidate(s, r, p, at),
                    Ok(split::over_the_front(s, &front, tuple))
                    own,
                    own: m.left.clone(),
                    place,
                    place: column.place.clone(),
                    place: m.y.place.clone(),
                    pools: pools.into_iter().collect(),
                    pools: Vec::new(),
                    position,
                    position,
                    Reads::Neither => continue,
                    Reads::Other { r, p } => (r, p),
                    Reads::Repeats => {
                    return Err(failed.into());
                    return not_alike(s);
                    return not_alike(s);
                    return Ok(false);
                    root: None,
                    s.apart(|s| {
                    Some(Barred {
                    Some(x) => descent::proper_part(s, x, r, p, at).map(|part| part.is_some()),
                    sort: m.y.data.sort,
                    splits,
                    st.asked(part, s, TEXT, &[], at)?
                    st.asked(s.under(*witness, &rho), s, carrying, &[], at)?
                    stood: Vec::new(),
                    super::beneath(s, f, state, &m.split, &front, (f.at, true), alive, unserved)?;
                    telescope: split::telescope(st, m.y.position, &reach)
                    true => descent::reads(s, f, c, from.place),
                    true => first = Some(column),
                    unreachable!("each member adds as many columns here")
                    }
                    }
                    }
                    }
                    })
                    });
                    },
                && descent::is_a_constructors(p)
                && free.contains(&x)
                (clashes.iter())
                ..first.head.clone()
                ..was
                .collect(),
                .collect(),
                .collect(),
                .collect();
                .expect("a listed call is of a member of the block");
                .filter(|[m, a, k, b]| k < m || (k == m && a == b))
                .filter_map(|column| {
                .find(|chosen| (1..=chosen.len()).all(|upto| clash(&chosen[..upto]).is_none()));
                .get(k)
                .iter()
                .map(|(n, column)| Column {
                .map(|_| [below(members), below(3), below(members), below(3)].map(|n| n as usize))
                .map(|call| call.told(roots, &candidates))
                .map(|mut n| {
                // (over the block's binders the two values cannot be shown)
                // (the component is read at a path constructor alone)
                // As at any split at a type with a path constructor (11.3).
                // Only to word the refusal, as at any split: it lists every clause that this member wants.
                // λ Δc⁺. (rest₀ , …): Δc⁺ is bound once, and each member's part is compiled alone beneath it.
                1 => rests.remove(0),
                _ => return Ok(false),
                _ => s.tuple_tm(rests),
                across.push(st.asked(reads, s, TEXT, &[], at)?);
                answer.insert(match does(s, &roots[i], c, from, to, i == k)? {
                bar,
                break 'entries;
                break 'entries;
                call: CallAt::of(c.call),
                cannot_be_shared,
                closed_by,
                columns.push(x);
                continue;
                continue;
                declared,
                depend::those_it_hangs_on(s, st, Subject::Value(*p), free.clone(), &columns);
                depth: steps.len() as u32,
                dims: dims.clone(),
                Does::Descends(steps, _) if steps.len() == 1 => {}
                Does::Descends(steps, applied) => served.push((c, steps, applied)),
                Does::Repeats | Does::Neither => left.push(c),
                earlier.push(p.value);
                eliminators.extend(named);
                Entry::Cube(c) => dimensions && matches!(c.origin, CubeOrigin::Argument),
                Entry::Variable(_) => !dimensions,
                Entry::Variable(Variable { bound: *p, ..was })
                Err(Ended::Refused(failed))
                false => 0..c.call.args.len(),
                family: m.y.data.sort,
                for (puts, kind) in puts.iter_mut().zip(&here) {
                from: from.place.clone(),
                from_barred: from.bar,
                if here.iter().any(|kind| matches!(kind, Kind::Over(..))) {
                if let Some(descent::Written::Pat(p)) = written(place)?
                if st.asked(part, s, TEXT, &[], at)? {
                if st.asked(same, s, by, &[], at)?.is_err() {
                Kind::Column(_) => unreachable!("no member has a column here"),
                Kind::Fixed(witness) => *witness,
                Kind::Over(_, witness) => {
                kinds.push(Kind::Column(x));
                leave_out(place, Some(data.declared), Some(bar));
                let (case, alive) = (case_of(m, con, &methods), &m.root.alive);
                let (copies, equations, after) = (&begun.copies, &begun.equations, &begun.after);
                let (f, st) = (m.root.f, m.root.st.clone());
                let (f, state, alive) = (m.root.f, m.root.st.clone(), m.root.alive.clone());
                let (from, to) = (&columns[i][chosen[i]], &columns[k][chosen[k]]);
                let (r, p) = match st.asked(reads, s, TEXT, &[], at)? {
                let bar = Bar::NoBelow {
                let cannot_be_shared = true;
                let case = case_of(m, con, &methods);
                let column = Eligible {
                let front = split::front(s, &m.root.st, &case, alive)?;
                let Kind::Over(new, _) = kind else {
                let last = chosen.len() - 1;
                let own = m.left.clone();
                let p = *binder.get_or_insert_with(|| Bound::fresh(s, ty, Hint::Like(new[k].0)));
                let p = Bound::fresh(s, ty, Hint::Like(*column));
                let part = match from.declared {
                let pattern = descent::pattern_at(s, f, clause, place, clause.at);
                let pools = (m.declared.path_constructors).then(|| Pool {
                let reach = &st.delta[shared..m.y.position];
                let reach: Vec<Var<S>> = reach.iter().map(Entry::key).collect();
                let reads = descent::reads_across(s, f, c, place, column);
                let reads = match own {
                let rho = s.bind(puts);
                let same = judge::types_convert(s, p.ty, ty);
                let splits = first.is_none() && in_every_clause;
                let st = &m.root.st;
                let st = m.root.st.clone();
                let super::Beneath { begun, rest, named } =
                let ty = declared(s)?;
                let ty = st.asked(s.under_type(new[k].1, &rho), s, carrying, &[], at)?;
                let unserved = Unserved {
                let which = MutualWhy::ParameterKinds {
                let which = MutualWhy::Parameters(differs, m.root.f.id);
                m.head.motive = motive.clone();
                match splits {
                Member {
                members: made.iter().map(|m| m.root.f.id).collect(),
                method => method?,
                motive: motive_of_a_sort(s, &here)?,
                None => Does::Neither,
                None => next = 0,
                outer: Outer {
                pattern: c.clause.at,
                place,
                position,
                position,
                puts.push((new[k].0, p.value));
                Reads::Neither => false,
                Reads::Other { r, p } => {
                Reads::Repeats => true,
                rests.push(lower::beneath_the_front(s, copies, equations, after, rest));
                return Err(refused_as_a_block(s, members, which));
                return Err(refused_as_a_block(s, members, which));
                return of_no_kind;
                return Ok(false);
                return Ok(false);
                return Ok(Some(i.min(k)));
                return;
                root,
                s.scope(|s| -> Made<S, Tm<S>> {
                shared.push(SegEntry::Variable(p));
                Some((steps, applied)) => Does::Descends(steps, applied),
                Some(with) => {
                split::case(s, f, st, case, &m.root.alive, &unserved_of(m))
                split::case_beneath(s, m.root.f, st, case, (&front, 0), alive, unserved)
                split::motive_admitted_once(s, &st.label, &first.split, &head, shared, span)?;
                split::premises(s, &mut root.st, variable, span, Some(node), Rule::Ind)?.0
                st.asked(pattern, s, TEXT, &[], clause.at)
                to: to as u32,
                to_barred: bar_of_the_callees(to),
                true => from.place.column..from.place.column + 1,
                Unserved {
                variables: Vec::new(),
                which: MutualWhy::Universes {
                writing += 1;
                y,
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
                })
                })
                })
                })
                });
                });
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
            && let Open::ClosedByShape(closed_by) = m.y.data.declared.below
            (Entry::Cube(was), SegEntry::Cube(dims)) => Entry::Cube(Cube {
            (Entry::Variable(was), SegEntry::Variable(p)) => {
            (seed >> 33) % n
            .and_then(|y| Some((y, y.place.clone()?)))
            .as_variable()
            .collect()
            .collect(),
            .collect(),
            .collect();
            .expect("made above for each member's sort");
            .filter(|entry| !split::brought_in(entry))
            .filter(|entry| match entry {
            .filter(|x| !columns.contains(x))
            .filter_map(|p| p.as_variable()?.place.clone());
            .iter()
            .map(Entry::key)
            .map(|(i, m)| {
            .map(|m| m.root.st.tell(&m.root.st.delta[m.y.position]))
            .then(|| made[..i].iter().filter(at_its_sort).count());
            .then(|| members[..i].iter().filter(at_its_sort).count())
            // (b)
            // (b): the binder stands at X's declared type, and no type of the match is looked into.
            // (member, its number, an earlier member or the same, that one's number)
            // Every B_X names every method: each is admitted once, at the kernel's own type for it.
            // P_X, which every method's type and every B names.
            _ => unreachable!("a binder is of its column's kind"),
            across
            Across {
            alive: tree::at_the_root(&st, f),
            assert_eq!(got, wanted, "{sizes:?} {clashes:?}");
            at: m.root.f.at,
            barred: (candidates[i].iter())
            beneath: Vec::new(),
            bound_by_a_local_elim: alone.c.call.args.iter().any(descent::names_a_local),
            c,
            call: CallAt::of(alone.c.call),
            call: CallAt::of(self.c.call),
            called: others().any(|other| descent::all_calls(other.f).any(|c| c.call.of == member)),
            caller,
            caller: roots[self.caller].f.id,
            calls.push(Read::of(s, root, &candidates[caller], caller, c)?);
            calls: descent::all_calls(root.f).any(|c| c.call.of != member),
            calls: set
            calls[i.max(c.call.of.0 as usize)].push((i, c));
            candidate.map_or(Some(Bar::NoConstructor), |c| c.bar)
            Chosen {
            chosen.push(next);
            columns.push(x);
            columns: (candidates[alone.caller].iter().enumerate())
            continue;
            continue;
            continue;
            continue;
            continue;
            continue;
            continue;
            continue;
            continue;
            declared: &m.y.data.declared,
            declared: y.data.declared,
            descends,
            descends: self.descends.iter().map(across).collect(),
            Err(position) => {
            Err(refused_as_a_block(s, members, which))
            f,
            false => one_deep_at_the_first_match(s, &members)?,
            finish(s, stop, asking, Label::empty(Form::Clauses), first.at).into()
            for (puts, kind) in puts.iter_mut().zip(&here) {
            for column in 0..c.call.args.len() {
            for m in &here {
            for place in &columns {
            for to in columns {
            form,
            found = st.asked(hangs_on, s, parameters, &[*p], span)?;
            found[usize::from(got.is_some())] += 1;
            head,
            held_to_its_type(s, root, y, sort, &declared)?;
            if !matches!(written(&m.y.place)?, Some(descent::Written::Pat(p)) if descent::is_a_constructors(p))
            if !served[&asked] {
            if *sort == m.sort {
            if let Err(differs) = st.asked(same, s, by, &[], at)? {
            if let Err(Ended::Stopped(_)) = gone_through {
            if let hash_map::Entry::Vacant(answer) = served.entry(asked) {
            if let Head::Variable(x) = st.asked(head, s, by, &[*p], span)?
            if let Some(descent::Written::Pat(p)) = st.asked(pattern, s, TEXT, &[], clause.at)?
            if matches!(does, Does::Descends(steps, _) if steps.len() > 1) {
            if st.asked(same, s, by, &[], at)?.is_err() {
            indices: &m.y.data.indices,
            kept = without;
            Kind::Column(_) => None,
            Kind::Column(column) => {
            Kind::Fixed(_) => &[][..],
            Kind::Fixed(_) => Some(0),
            Kind::Over(new, _) => new,
            Kind::Over(new, _) => Some(new.len()),
            kinds.push(Kind::Fixed(witness_of(s, yes, *p)?));
            leave_out(place, None, None);
            leave_out(place, None, Some(Bar::NoDataType));
            left,
            left,
            left.push(LeftOut {
            let (members, density) = (sizes.len() as u64, 1 + below(24));
            let (mut rests, mut eliminators) = (Vec::new(), Vec::new());
            let (position, cannot_be_shared) = (position as u32, false);
            let (st, span) = (&first.root.st, first.root.f.at);
            let (st, span) = (&first.root.st, first.root.f.at);
            let (ty, rho) = (witness_in(s, &m.root, yes, x.typed())?, s.bind(puts));
            let asked = (c.call.id, chosen[i], chosen[k]);
            let asking = Asking::of(Asked::new(Rule::Root, Premise::Guard), Vec::new());
            let at = s.eval(&ty)?;
            let binders = (&front.index_variables[..], front.scrutinee, front.below);
            let binders = binders.chain([front.scrutinee.var, front.below.var]);
            let binders = front.index_variables.iter().map(|y| y.var);
            let body = match rests.len() {
            let by = Asked::new(Rule::Search, Premise::ValueHead);
            let callee = members
            let candidate = (candidates[self.callee()].iter()).find(|c| c.place.column == column);
            let clash = |chosen: &[usize]| {
            let clashes: Vec<[usize; 4]> = (0..density)
            let column = s.var(*column);
            let columns = match own {
            let columns: Vec<Var<S>> = puts.iter().map(|put| put.0).collect();
            let declared = s.declared(sort, at);
            let declared = st.asked(declared, s, TEXT, &about, at)?;
            let does = does(s, &m.root, c, &m.y, &members[k].y, i == k)?;
            let e = Bound::fresh(s, at, Hint::Eliminator).var;
            let from = &candidates[self.caller][from];
            let front = super::front(s, st, &first.split, &first.head, span)?;
            let gone_through = s.scope(|s| {
            let hangs_on =
            let head = ElimHead {
            let head = judge::value_head(s, p.value, &more_than_one);
            let itself = s.var(e);
            let k = c.call.of.0 as usize;
            let k = c.call.of.0 as usize;
            let k = c.call.of.0 as usize;
            let k = c.call.of.0 as usize;
            let lives = judge::type_lives_before(s, ty, first, parameters, &under);
            let lives = judge::type_lives_before(s, x.ty, under.before(), by, &under);
            let method = if let [m] = here[..] {
            let method = match method {
            let method = split::admitted_once(s, &st.label, shared, method, ty, span)?;
            let motive =
            let mut across = Vec::new();
            let mut at_work = *first;
            let mut binder: Option<Bound<S::T>> = None;
            let mut written = |place| {
            let Ok(got) = first_choice::<Infallible>(&sizes, |chosen, _| Ok(clash(chosen)));
            let Ok(yes) = st.asked(lives, s, by, &[], at)? else {
            let Ok(yes) = st.asked(lives, s, parameters, &[*p], span)? else {
            let part = descent::proper_part(s, &from.data.declared, r, p, at);
            let part = split::motive_at(s, &m.head.motive, &binders);
            let pattern = descent::pattern_at(s, f, clause, &place, clause.at);
            let same = judge::converts(s, values[0], *value, ty);
            let same = judge::types_convert(s, types[0], *ty);
            let sizes: Vec<usize> = (0..1 + below(6)).map(|_| 1 + below(3) as usize).collect();
            let stays = st.tell(&st.delta[i]);
            let step = lower::lam_all(s, binders, body);
            let step = lower::named_above(s, eliminators, step);
            let ty = s.method_type(first.declared.cons[con].con, &first.head, &methods);
            let ty = st.asked(s.quote(ty), s, super::EMISSION, &[], span)?;
            let ty = st.asked(ty, s, super::EMISSION, &[], span)?;
            let ty = st.variable(x).expect("a live variable").bound.ty;
            let under = judge::all_but(&m.root.st, &columns);
            let under = judge::all_but(st, &columns);
            let unserved_of = |m: &AtItsNode<'_, S::T>| {
            let wanted = (0..sizes.iter().product::<usize>())
            let which = MutualWhy::ParameterKinds {
            let why = Why::MutualBlock {
            let why = Why::NoBelow {
            let x = m.root.st.variable(its[k]).expect("a live variable").bound;
            let y = columns.swap_remove(nth);
            levels: data.levels.clone(),
            match clash(&chosen, gone_back)? {
            match does(s, &m.root, c, &m.y, &callee.y, i == k)? {
            match does(s, &m.root, c, &m.y, &members[k].y, i == k)? {
            match st.asked(part, s, TEXT, &[], at)? {
            may |= match reads {
            member,
            methods.push(split::at_its_binders(s, method, shared));
            motives.push((sort, motive));
            no_pattern_is_to_blame(s, root, left)?;
            Ok(kinds) => read.push(kinds),
            Ok(s.let_eliminator(e, ty.clone(), &m.head, methods.clone(), itself))
            Open::ClosedByShape(closed_by) if first.is_some() || !in_every_clause => {
            Open::Open | Open::ClosedByShape(_) => {
            outer,
            parts.push(st.asked(part, s, super::EMISSION, &[], span)?);
            passed: Vec::new(),
            ps: &m.y.data.ps,
            puts.push((its[k], dims[0].1));
            puts.push((its[k], p.value));
            puts.push((p, s.eval(&column)?));
            reach::Form::Ind => {
            reach::Form::Rec => super::premises(s, &mut root.st, variable, span, node)?,
            repeats,
            return Err(m.root.st.refused(s, why, c.call.at).into());
            return Err(m.root.st.refused(s, why, m.root.f.at).into());
            return Err(refused_as_a_block(s, members, MutualWhy::LevelArguments));
            return Err(refused_as_a_block(s, members, MutualWhy::Stays(stays)));
            return lower::member(s, &m.split, b, component, Some(&own));
            return not_alike(s);
            return of_no_kind;
            return Ok(false);
            return Ok(false);
            return Ok(false);
            return Ok(None);
            return Ok(Some(last));
            return;
            root,
            s.compares_with_a_copy(false);
            s.compares_with_a_copy(true);
            s.takes_steps(1 + at[last].len());
            s.takes_steps(1 + calls.len());
            seed = (seed.wrapping_mul(6364136223846793005)).wrapping_add(1442695040888963407);
            SegEntry::Cube(dims) => dims[0],
            SegEntry::Variable(p) => (p.var, p.value),
            served,
            shared.extend(binder.map(SegEntry::Variable));
            sort: data.sort,
            sort: y.data.sort,
            split,
            st,
            st.asked(made, s, Asked::new(Rule::Rec, Premise::Carrying), &[], span)?;
            st.asked(made, s, Asked::new(Rule::Rec, Premise::Carrying), &[], span)?;
            super::step_admitted_once(s, &st.label, binders, &first.head, step, shared, span)
            telescope: st.delta.clone(),
            true => members.iter().all(|m| m.y.splits) && every_call_is_one_deep(s, &members)?,
            types.push((x, witness_of(s, yes, *p)?));
            types.push(st.asked(s.under_type(ty, &rho), s, carrying, &[], at)?);
            values.push(match kind {
            vec![st.asked(descent::reads(s, f, c, place), s, TEXT, &[], at)?]
            whole: Some(shared),
            y: m.y.position,
            {
            {
            {
            |(n, column): &(usize, usize)| is_from(n) && to.is_none_or(|to| to == *column);
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            })
            }),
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
        (members.iter().enumerate())
        (members.iter().filter(at_its_sort).count() > 1)
        (stays.map(|i| &st.delta[i]))
        .collect())
        .collect();
        .expect("yᵢ is no parameter column");
        .filter(|_| !shared.is_empty())
        .find(|(_, old)| old.key() == y)
        .into())
        .iter_mut()
        .map(|((root, mut columns), nth)| {
        .map(|(eligible, left)| candidates(eligible, left))
        .refused(s, why, first.c.call.at)
        .st
        .zip(columns)
        // (a)
        // (applied to nothing, so that it is one value for all the calls at one p̄: 9.8a)
        // (At a type with one element the value is not read, and adds no column.)
        // (c). Each new column's type names columns alone, those before it in Δᵢ; then so does the value.
        // (c): the members' new columns answer to each other in the order in which they were found, and are bound in Δ₀'s.
        // (For the words of a refusal that is certain: nothing is split, opened or recursed on at this type.)
        // A stop that no rule beneath has settled is settled here, with the root for its rule (19.7).
        // of them, which takes over the blame on the others.
        // This member's numbers have run out, and will again until one of those that it blames has another. So back to the last
        [] => return Ok(Vec::new()),
        [alone] => return Ok(vec![tree::compile(s, alone)?]),
        [alone] if alone.descends.is_empty() => Why::NotStructural {
        [first, ..] => first,
        _ => Why::NoChoiceServes {
        after: &after,
        assert!(found.iter().all(|&n| n > 500), "{found:?}");
        at: m.root.f.at,
        at[call.callee()].push(call);
        at[call.caller].push(call);
        at_data(s, &m.root.st, &variable, span)?.expect("a head form is kept by a substitution");
        bar: column.bar,
        bar: None,
        blamed[back + 1..member].fill(BTreeSet::new());
        blamed[back].append(&mut others);
        c: InClause<'f, T>,
        caller: usize,
        candidates: &[Candidate<'_, T>],
        chosen.truncate(back);
        columns.push(eligible);
        con,
        declared: &m.declared,
        declared: column.declared.as_ref(),
        declared: Some(&column.data.declared),
        descent::reads(s, caller.f, c, &from.place)
        descent::reads_across(s, caller.f, c, &from.place, to.place.column)
        earlier,
        earlier.push(values[0]);
        eliminations.push((m.sort, (b, ty)));
        else {
        Ended::Stopped(stop) => {
        Err(fault) => Err(st.refused(s, Why::Internal(fault), span).into()),
        false => reach::Form::Rec,
        false => vec![Vec::new(); members.len()],
        firsts.push(first);
        for &(i, c) in calls {
        for ((m, its), puts) in members.iter().zip(&at_pretypes).zip(&puts) {
        for (n, from) in candidates.iter().enumerate() {
        for (p, column) in split::binders_of(shared).into_iter().zip(&m.outer.columns) {
        for (puts, its) in puts.iter_mut().zip(&at_pretypes) {
        for (puts, its) in puts.iter_mut().zip(&dimensions) {
        for (puts, kind) in puts.iter().zip(&here) {
        for (root, left) in roots.iter().zip(&left) {
        for (sort, motive) in &motives {
        for (value, m) in values.iter().zip(members).skip(1) {
        for _ in 0..3000 {
        for c in descent::all_calls(f) {
        for c in descent::all_calls(m.root.f) {
        for c in descent::all_calls(m.root.f) {
        for c in descent::all_calls(root.f) {
        for c in descent::all_calls(root.f) {
        for clause in &f.clauses {
        for clause in &f.clauses {
        for con in 0..first.declared.cons.len() {
        for k in in_order {
        for m in here {
        for reads in to {
        for ty in &types[1..] {
        for x in free.into_iter().filter(|x| found.contains(x)) {
        front.push(match (was.expect("a column is live"), p) {
        gone_back = true;
        head: &m.head,
        held_to_its_type(s, root, y, data.sort, &data.declared)?;
        if !(s.lv_absorbs(a, b)? && s.lv_absorbs(b, a)?) {
        if !every_call_may_descend_from(s, root, &place)? {
        if !m.root.st.asked(same, s, by, &[], block_at)? {
        if !m.root.st.asked(same, s, by, &[], first.root.f.at)? {
        if !m.y.data.indices.is_empty() {
        if !may {
        if !some_choice_serves(s, candidates, &without) {
        if candidates[last][chosen[last]].bar.is_some() {
        if con > failed {
        if eliminations.iter().any(|(sort, _)| *sort == m.sort) {
        if gone_back {
        if gone_back {
        if here.iter().any(|kind| adds(kind) != adds(here[0])) {
        if let (TypeHead::Data { sort, .. }, _) = st.asked(head, s, by, &about, at)? {
        if let Err(more_than_one) = st.asked(elements, s, parameters, &[*p], span)? {
        if let Some((c, steps, _)) = served.iter().find(|(_, steps, _)| steps.len() > 1)
        if let Some(first) = here.first() {
        if let Some(i) = stays.find(unshared) {
        if let Some(yes) = st.asked(fixed, s, parameters, &[*p], span)? {
        if next < sizes[member] {
        if shared.is_empty() {
        if writing == 0 {
        in_order.sort_by_key(|k| st.position(new[*k].0));
        indices: &m.outer.indices,
        its.retain(|x| puts.iter().all(|put| put.0 != *x));
        kinds.push(Kind::Over(types, witness_of(s, yes, *p)?));
        left.push(left_out);
        len: data.ps.len(),
        let (_, b) = (of_the_sorts.iter().find(|(sort, _)| *sort == m.sort))
        let (eligible, left_out) = eligible(s, root)?;
        let (f, st) = (m.root.f, &m.root.st);
        let (f, st, at) = (root.f, &root.st, c.call.at);
        let (mut descends, mut repeats) = (Vec::new(), Vec::new());
        let (mut served, mut left) = (Vec::new(), Vec::new());
        let (over_p, rho) = (s.eval(&ty)?, s.bind(&puts));
        let (root, member) = (&roots[i], roots[i].f.id);
        let (st, span) = (&first.root.st, first.root.f.at);
        let (st, span) = (&first.root.st, first.root.f.at);
        let (st, span) = (&m.root.st, m.root.f.at);
        let (ty, e) = (s.quote_type(at)?, Bound::fresh(s, at, Hint::Eliminator).var);
        let (var, value) = match p {
        let (ys, scrutinee) =
        let (ys, scrutinee) =
        let about = [y.bound.typed()];
        let across = |&(from, to): &(usize, usize)| {
        let adds = |kind: &Kind<S::T>| match kind {
        let at = c.call.at;
        let at = s.under_type(over_p, &rho)?;
        let at_its_sort = |m: &&Chosen<'_, S::T>| m.y.data.sort == members[i].y.data.sort;
        let at_its_sort = |other: &&AtItsNode<'_, S::T>| other.sort == m.sort;
        let b = lower::rec_below(s, &first.head, (step.clone(), &steps), span);
        let b = s.scope(|s| -> Ask<Tm<S>> {
        let b = split::admitted_once(s, &st.label, shared, b, ty.clone(), span)?;
        let b = split::admitted_once(s, &st.label, shared, b, ty.clone(), span)?;
        let b = st.asked(b, s, super::EMISSION, &[], span)?;
        let b = st.asked(b, s, super::EMISSION, &[], span)?;
        let bar_of_the_callees = |column: usize| {
        let before_y = st.delta[..m.y.position].iter();
        let binders: Vec<Bound<S::T>> = ys.into_iter().chain([scrutinee]).collect();
        let binders: Vec<Bound<S::T>> = ys.into_iter().chain([scrutinee]).collect();
        let by = Asked::new(Rule::Search, Premise::GoalSort);
        let by = Asked::new(Rule::Search, Premise::Parameters);
        let by = Asked::new(Rule::Search, Premise::TypeHead);
        let calls = &calls[chosen.len() - 1];
        let calls_left: Vec<_> = left.iter().map(|c| c.call.id).collect();
        let Chosen { mut root, y, outer } = m;
        let columns = st.delta[..m.y.position]
        let columns: Vec<PatPlace<S::T>> = columns.collect();
        let component = (made.iter().filter(at_its_sort).count() > 1)
        let declared = |s: &mut S| st.asked(s.tele_type(&tele, &earlier), s, carrying, &[], at);
        let descends =
        let dims = s.fresh_dims(&[Hint::Like(*i)]);
        let elements = judge::elements(s, p.ty);
        let fixed = judge::holds_before(s, *p, first, &whole);
        let free: Vec<Var<S>> = (before_y.filter_map(|e| Some(e.as_variable()?.bound.var)))
        let from = chosen.get(self.caller);
        let head = judge::type_head_or_none(s, y.bound.ty);
        let head = lower::motive(s, &split);
        let head = root.st.asked(head, s, super::EMISSION, &[], span)?;
        let here: Vec<&AtItsNode<'_, S::T>> = made.iter().filter(|m| m.sort == sort).collect();
        let here: Vec<&AtItsNode<'_, S::T>> = made.iter().filter(|m| m.sort == sort).collect();
        let here: Vec<&AtItsNode<'_, S::T>> = made.iter().filter(|m| m.sort == sort).collect();
        let here: Vec<&Kind<S::T>> = read.iter().map(|kinds| &kinds[position]).collect();
        let in_every_clause = writing == f.clauses.len();
        let is_from = |n: &usize| from.is_none_or(|from| from == n);
        let last = chosen.len() - 1;
        let lives = judge::holds_before(s, *p, first, &under);
        let made = lower::indices_and_scrutinee(s, &first.split);
        let made = lower::indices_and_scrutinee(s, &m.split);
        let member = chosen.len();
        let motive = motive_of_a_sort(s, &made.iter().collect::<Vec<_>>())?;
        let mut below = |n: u64| {
        let mut found = [0, 0];
        let mut found = Vec::new();
        let mut in_order: Vec<usize> = (0..new.len()).collect();
        let mut leave_out = |place, declared, bar| {
        let mut may = false;
        let mut node = reach::find(s, m.root.f, &m.root.st, &m.root.alive, node)?;
        let mut others = std::mem::take(&mut blamed[member]);
        let mut parts = Vec::new();
        let mut puts = Vec::new();
        let mut seed = 1u64;
        let mut stays = (0..st.delta.len()).filter(|&i| st.standing(i) == Standing::Stays);
        let mut types = Vec::new();
        let mut types = Vec::new();
        let mut values = Vec::new();
        let mut without = kept.clone();
        let mut writing = 0;
        let named = s.var(e);
        let new = match here[0] {
        let node = reach::Node {
        let not_alike = |s: &mut S| {
        let of_no_kind = Ok(Err(position as u32));
        let Ok(ty) = s.method_type(m.declared.cons[con].con, &m.head, &methods) else {
        let one = std::slice::from_ref(one);
        let others = motives.iter().filter(|(sort, _)| *sort != m.sort);
        let others = || roots.iter().filter(|other| other.f.id != member);
        let own = c.call.of == f.id;
        let p = Bound::fresh(s, types[0], Hint::Like(at_pretypes[0][k]));
        let product = s.product(parts);
        let result = split::motive_at(s, motive, &binders);
        let result = st.asked(result, s, super::EMISSION, &[], span)?;
        let same = one_list(s, &[first.head.motive_level], &[m.head.motive_level]);
        let same = one_list(s, &members[0].y.data.levels, &m.y.data.levels);
        let Some(&first) = here.first() else {
        let Some((y, place)) = entry
        let Some(back) = others.pop_last() else {
        let Some(data) = at_data(s, st, y, f.at)? else {
        let Some(first) = here.first() else {
        let Some(yes) = st.asked(lives, s, parameters, &[*p], span)? else {
        let span = root.f.at;
        let split = match form {
        let st = &m.root.st;
        let st = State::initial(s, Form::Clauses, f)?;
        let stands_in = Bound::fresh(s, ty, Hint::Nothing);
        let stays = (0..st.delta.len()).filter(|&i| st.standing(i) == Standing::Stays);
        let step = s.scope(|s| -> Made<S, Tm<S>> {
        let stood = self.stood.iter().find(|(new, _)| *new == entry.key());
        let term = lower::member(s, &m.split, named, component, Some(&own))?;
        let to = chosen.get(self.callee());
        let to = to.map(|&to| candidates[self.callee()][to].place.column);
        let to: Vec<Reads<'_, S::T>> = if c.call.of == f.id {
        let ty = declared(s)?;
        let ty = lower::pi_all(s, &binders, result);
        let ty = type_of_what_is_shared(s, first, &first.head.motive)?;
        let ty = type_of_what_is_shared(s, m, &m.head.motive)?;
        let under = judge::all_but(st, &columns);
        let unserved = (at[last].iter()).find(|call| !call.may_be_served(candidates, chosen));
        let unshared = |&i: &usize| !columns.contains(&st.delta[i].key());
        let variable = root.st.delta[y.position].key();
        let was = m.root.st.take_out_to(*column, var);
        let which = MutualWhy::Signature;
        let why = Why::NoRecursionVariable {
        let y = (st.delta[column.position].as_variable()).expect("a column is a variable");
        m.head.siblings = others.cloned().collect();
        m.outer.columns = columns;
        made.push(AtItsNode {
        made[0].head.motive = motive;
        match data.declared.below {
        match kinds(s, m, dimensions.clone())? {
        members: members.iter().map(|m| m.root.f.id).collect(),
        methods.push(s.var(stands_in.var));
        next = chosen[back] + 1;
        node.block = Some(shapes.clone());
        nodes.push((node, calls_left));
        of: TeleOf::Parameters {
        Ok(lower::lam_all(s, binders.iter().map(|x| x.var), product))
        Ok(None)
        Ok(Read {
        Ok(s.let_in(e, ty, b, term))
        Ok(st.asked(ty, s, super::EMISSION, &[], span)?)
        Ok(unserved.map(|call| call.caller.min(call.callee())))
        Ok(witnessed) => Ok(witnessed.witness()),
        place: &column.place,
        place: &column.place,
        Pulls {
        puts.push((*column, value));
        reach: &reach,
        reach::Form::Ind => by_the_eliminators(s, made, &signature, &shared),
        reach::Form::Rec => by_one_recursion(s, made, &signature, &shared),
        Reads::Neither => Does::Neither,
        Reads::Other { r, p } => {
        Reads::Repeats => Does::Repeats,
        recursions.push((first.sort, (b, ty)));
        refusal @ Ended::Refused(_) => refusal,
        return at_the_roots(s, roots);
        return Err(no_tuple(s, &roots, &columns, &left)?);
        return Err(refused_at_a_member(s, members, which, differs));
        return Ok(false);
        return Ok(first.head.motive.clone());
        return Ok(None);
        return Ok(root.st.refused(s, why, root.f.at).into());
        return vec![call];
        root: &Root<'_, T>,
        roots.push(Root {
        rule: Rule::Ind,
        s: &mut S,
        self.c.call.of.0 as usize
        self.descends.iter().any(descends) || self.repeats.iter().any(is_from)
        shared.push(SegEntry::Cube(dims));
        shared.push(SegEntry::Variable(p));
        split: &m.split,
        steps.push((sort, step));
        stood.map_or_else(|| entry.clone(), |(_, old)| old.clone())
        terms.push(the_members_term(s, m, b.clone(), shared, component)?);
        tree::held_to_the_declaration(s, f, st, slot, sort, y.ty, declared, one)?;
        tree::held_to_the_grammar(s, Form::Clauses, f)?;
        true => all,
        true => reach::Form::Ind,
        types.sort_by_key(|(x, _)| found.iter().position(|y| x == y));
        under_the_shared_binders(s, m, &shared)?;
        variables: (members.iter())
        which,
        with_every_root(s, block, roots)
        with_the_motives_of_their_sorts(s, &mut made, signature, shared)?;
        without.remove(n);
        y: y.map_or(p.x.var, |(_, old)| old.key()),
        {
        |entries: &[Entry<S::T>]| entries.iter().map(|e| m.outer.as_it_stood(e)).collect();
        || match declared.mutual() {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        });
        });
        });
        });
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
    #[test]
    'entries: for k in 0..at_pretypes.iter().map(Vec::len).min().unwrap_or(0) {
    (b, ty): (Tm<S>, Tm<S>),
    ) -> Made<S, Read<'f, T>> {
    );
    // (a tuple there is refused beneath the node, as a lone function's is)
    // (each call at both of its members)
    // (each call, with its caller, at the later of its two members)
    // (The term is written over the root's binders as they stood, so the check goes by the root's state as it stood.)
    // (told at the first member that recurses on another signature than the first member's)
    // 11.9.6: by `rec_below`, unless there is none, or every call goes one constructor down from what its member matches first: (i) at one data type, (ii) at the sorts of a `mutual` signature.
    // 1: one data type, or sorts of one signature.
    // 2: the Xᵢ stand at one list of level arguments. (Its other half, that the members DECLARE one list of level
    // 3: each parameter position is read alike in every member.
    // 4: a variable at a pretype is shared if its type names what is shared alone, and is the same in all the members.
    // 4: what else stays.
    // A member with nothing to choose from: there is no choice, and nothing is asked.
    // B_X, once for each sort that has a member: the elimination over ȳ , y'.
    // For each member its columns so far, each with the block's binder for it; and ps so far, over those binders.
    // For each member: the earlier ones whose present numbers have ruled out a number of its own.
    // hand (9.4, 14.2): an earlier one may be a sibling's.
    // Member i's index among the members at its sort, in declared order; where the sort has one member there is no tuple.
    // parameters, is a fact of their signatures' text, which this crate does not see: the elaborator holds it.)
    // The cases, in the SIGNATURE's declared order across the members, each with the methods already emitted in
    // The number to try next for the member after those chosen.
    // The recursion goes as deep as the block has members.
    /// (a) It lives before Δᵢ's first entry. With its WITNESS (17.3, 4), which names nothing of Δᵢ: the value as
    /// (b) It IS, up to η, this bare live variable of Δᵢ before yᵢ: a parameter column.
    /// (c) It is a term over parameter columns. With those that it adds, in the order in which they were found, each with the witness of its type; and
    /// 11.9.2, 2, of this call, under a choice of one candidate for each of the first members. While its caller or its callee has
    /// A member's call of itself repeats at these candidates.
    /// A member's call of itself repeats at yᵢ.
    /// An entry of the member's state, as the member's own term names it.
    /// By the text and the declarations, as [`does`] and [`every_call_may_descend_from`] read them.
    /// Each entry that the move bound again: its new key, and the entry as it stood.
    /// fewer choices of free columns than there are tuples, and what no such choice serves, no tuple serves.)
    /// It descends from this candidate of the caller's, by its number among them, to this column of the callee's.
    /// It descends from yᵢ to yₖ: by these steps, the part applied to so many arguments.
    /// It is the first at which every clause writes a constructor.
    /// Its position in Δᵢ.
    /// Its position in Δᵢ.
    /// none yet: whether some candidate there could still serve it, so that a choice that cannot is given up at once.
    /// not asked.
    /// Random clashes between pairs of members: the search finds what going through all the choices in order finds.
    /// spelled may (`u : ⊤` lives before u), and the shared term stands outside every member's binders.
    /// The call as [`Why::NoChoiceServes`] tells it.
    /// The member in whose clause it stands, by its number in the block.
    /// The member's own parameter columns, in p̄'s order.
    /// the pattern's name.
    /// The root's state as it stood before the columns were moved. None: the block has no column, and nothing moved.
    /// What bars it, whatever the calls do. None: a call in the member's own clauses cannot descend from it, and its type was
    /// What bars it, whatever the calls do. None: it is **free**. (A column whose type was not asked is free. So there are no
    /// What is left of its own calls: S beneath its root (11.9.8).
    /// What the member's own term hands to the shared term, where the block has a parameter column (11.9.6).
    /// with its own witness. The witnesses name columns alone.
    /// X's declaration, where it is in hand: "a proper part" is read at X there, and else at the data type of some candidate of
    /// X's declaration, where the type was asked and is a data type.
    /// ēᵢ as it stood over the member's own binders.
    /// Δᵢ as 3.8 made it: what the member's term binds.
    Across, Bar, Barred, CallAt, Column, Descent, Ended, Made, MutualWhy, Pulls, Why,
    alive: Vec<Alive<T>>,
    all
    all.sort_by_key(|column| column.place.column);
    Ask, Asked, Bound, Client, Declared, ElimHead, Hint, Lv, Open, Premise, Rule, SegEntry, Sem,
    bar: Option<Bar>,
    bar: Option<Bar>,
    block: &'f [Function<S::T>],
    c: InClause<'_, S::T>,
    c: InClause<'f, T>,
    caller: &Root<'_, S::T>,
    caller: usize,
    calls: &'r [Read<'f, S::T>],
    calls: &[&Read<'_, S::T>],
    candidates: &[Vec<Candidate<'_, S::T>>],
    candidates: &[Vec<Candidate<'_, S::T>>],
    Case {
    choice.is_some()
    closed(s, m, term)
    Column(T::Var),
    columns: &[Vec<Eligible<S::T>>],
    columns: &[Vec<Eligible<S::T>>],
    columns: Vec<T::Var>,
    component: Option<usize>,
    Cube, CubeOrigin, Down, Entry, Label, Member, Present, Standing, State, Variable,
    data: AtData<T>,
    declared: &Declared<S::T>,
    declared: Option<&'a Rc<Declared<T>>>,
    declared: Option<Rc<Declared<T>>>,
    declared: Rc<Declared<T>>,
    Descends(Vec<Down<T>>, usize),
    descends: Vec<(usize, usize)>,
    earlier: &[Tm<S>],
    eligible: &'a [Eligible<T>],
    f: &'f Function<T>,
    failed: usize,
    first_choice(&sizes, |chosen, gone_back| {
    Fixed(T::V),
    fn as_it_stood(&self, entry: &Entry<T>) -> Entry<T> {
    fn callee(&self) -> usize {
    fn may_be_served(&self, candidates: &[Vec<Candidate<'_, T>>], chosen: &[usize]) -> bool {
    fn of<S: Sem<T = T>>(
    fn the_first_choice_is_the_first_of_all_that_have_no_clash() {
    fn told(&self, roots: &[Root<'_, T>], candidates: &[Vec<Candidate<'_, T>>]) -> Pulls<T> {
    for &sort in signature {
    for &sort in signature {
    for &sort in signature {
    for (&a, &b) in a.iter().zip(b) {
    for (caller, root) in roots.iter().enumerate() {
    for (column, p) in m.outer.columns.iter().zip(shared) {
    for (first, (_, step)) in firsts.iter().zip(&steps) {
    for (i, m) in made.iter().enumerate() {
    for (i, m) in members.iter().enumerate() {
    for (i, m) in members.iter().enumerate() {
    for (i, m) in members.iter().enumerate() {
    for (i, root) in roots.iter().enumerate() {
    for (its, puts) in at_pretypes.iter_mut().zip(&puts) {
    for (k, i) in dimensions[0].iter().enumerate() {
    for (m, (node, left)) in members.into_iter().zip(nodes) {
    for (m, columns) in members
    for (m, columns) in members.iter().zip(&read.1) {
    for (m, dimensions) in members.iter().zip(&dimensions) {
    for (position, entry) in st.delta.iter().enumerate() {
    for (position, p) in m.y.data.ps.iter().enumerate() {
    for c in descent::all_calls(f) {
    for call in calls {
    for column in left.iter().filter(|column| column.bar.is_none()) {
    for con in failed..m.declared.cons.len() {
    for f in block {
    for m in &made {
    for m in &made[1..] {
    for m in &members[1..] {
    for m in made {
    for n in (0..kept.len()).rev() {
    for one in (root.alive.iter()).filter(|one| one.open_at(slot).all(tree::is_con)) {
    for position in 0..data.ps.len() {
    for root in &roots {
    form: reach::Form,
    form: reach::Form,
    from: &Eligible<S::T>,
    head: ElimHead<T>,
    if a.len() != b.len() {
    if here.len() == 1 {
    if let [_] = signature {
    if let Some(call) = alone.find(|call| !some_choice_serves(s, candidates, &[call])) {
    if let Some(differs) = (members.iter()).position(|m| m.y.data.declared.signature != *signature)
    if let Some(i) = candidates.iter().position(barred) {
    if sizes.contains(&0) {
    indices: Vec<Typed<T::V>>,
    kept
    left: &'a [LeftOut<T>],
    left: &[LeftOut<S::T>],
    left: &[Vec<LeftOut<S::T>>],
    left: Vec<CallId>,
    let (f, st) = (root.f, &root.st);
    let (f, st) = (root.f, &root.st);
    let (f, st, y) = (root.f, &root.st, y.bound);
    let (first, data) = (&members[0].root, &members[0].y.data);
    let (mut columns, mut left) = (Vec::new(), Vec::new());
    let (mut first, mut others, mut left) = (None, Vec::new(), Vec::new());
    let (mut firsts, mut steps) = (Vec::new(), Vec::new());
    let (mut puts, mut front) = (Vec::new(), Vec::new());
    let (mut shared, mut earlier) = (Vec::new(), Vec::new());
    let (reach, after): (Vec<_>, Vec<_>) = (as_they_stood(&p.reach), as_they_stood(&p.frame.xi));
    let (shared, columns) = premises_on_the_variables(s, &members)?;
    let (st, at) = (&caller.st, c.call.at);
    let (st, at) = (&first.st, first.f.at);
    let (st, at) = (&root.st, root.f.at);
    let (st, span) = (&first.root.st, first.root.f.at);
    let (st, span) = (&m.root.st, m.root.f.at);
    let (st, span) = (&m.root.st, m.root.f.at);
    let (st, span) = (&root.st, root.f.at);
    let (y, _) = (m.outer.stood.iter())
    let again = m.root.st.asked(again, s, by, &[], span)?;
    let again = m.root.st.bind_again(s, puts, &[], &rest, by);
    let all: Vec<Vec<T::Var>> = members.iter().map(|m| of(&m.root.st)).collect();
    let as_they_stood =
    let b = lower::apply(s, b, columns);
    let barred = |of: &Vec<Candidate<'_, S::T>>| of.iter().all(|column| column.bar.is_some());
    let block_at = members[0].root.f.at;
    let by = Asked::new(Rule::Search, Premise::Carrying);
    let by = Asked::new(Rule::Search, Premise::Parameters);
    let by = Asked::new(Rule::Search, Premise::Witness);
    let by_hypotheses = declared.below != Open::Open
    let candidates: Vec<Vec<Candidate<'_, S::T>>> = (columns.iter().zip(left))
    let carrying = Asked::new(Rule::Search, Premise::Carrying);
    let columns = m.outer.columns.iter().map(|x| s.var(*x)).collect();
    let columns = |puts: Vec<(Var<S>, V<S>)>| puts.into_iter().map(|(x, _)| x).collect();
    let component = |i: usize| {
    let declared = &members[0].y.data.declared;
    let dimensions = columns_that_stay(members, true);
    let eligible = eligible.iter().map(|column| Candidate {
    let first = &made[0];
    let first = *set.first().expect("no choice serves all the calls");
    let first = here[0];
    let first = match block {
    let first = st.delta[0].key();
    let form = match by_hypotheses {
    let left = left.iter().map(|column| Candidate {
    let made = at_their_nodes(s, members, nodes, form)?;
    let member = &members[stands_at].root;
    let mut all: Vec<Candidate<'a, T>> = eligible.chain(left).collect();
    let mut alone = calls.iter();
    let mut at = vec![Vec::new(); candidates.len()];
    let mut at_pretypes = columns_that_stay(members, false);
    let mut blamed = vec![BTreeSet::new(); sizes.len()];
    let mut calls = vec![Vec::new(); roots.len()];
    let mut calls = Vec::new();
    let mut chosen: Vec<usize> = Vec::new();
    let mut eliminations: Vec<(Sort<S>, (Tm<S>, Tm<S>))> = Vec::new();
    let mut gone_back = false;
    let mut kept: Vec<&Read<'f, S::T>> = calls.iter().collect();
    let mut kinds = Vec::new();
    let mut made: Vec<AtItsNode<'_, S::T>> = Vec::new();
    let mut members = choose(s, roots)?;
    let mut methods = earlier.to_vec();
    let mut methods = Vec::new();
    let mut motives: Vec<(Sort<S>, Tm<S>)> = Vec::new();
    let mut next = 0;
    let mut nodes = Vec::new();
    let mut puts: Vec<Vec<(Var<S>, V<S>)>> = vec![Vec::new(); members.len()];
    let mut read = Vec::new();
    let mut recursions = Vec::new();
    let mut served = HashMap::new();
    let mut terms = Vec::new();
    let new_keys = again.new.iter().map(Entry::key);
    let nodes = nodes_of(s, &members, form, shared.len())?;
    let of = |st: &State<T>| -> Vec<T::Var> {
    let Ok(choice) = first_choice::<Infallible>(&sizes, |chosen, gone_back| {
    let own = lower::OwnArguments {
    let p = m.split.parts();
    let parameters = Asked::new(Rule::Search, Premise::Parameters);
    let read = parameters_read_alike(s, members)?;
    let reads = if own {
    let rest: Vec<Var<S>> = m.root.st.delta.iter().map(Entry::key).collect();
    let root = m.outer.root.as_ref().unwrap_or(&m.root.st);
    let set = a_smallest_set_that_none_serves(s, &candidates, &calls);
    let shapes: Rc<Vec<Member<S::T>>> = Rc::new(
    let signature = &members[0].y.data.declared.signature;
    let signature = declared.signature.clone();
    let sizes: Vec<usize> = candidates.iter().map(Vec::len).collect();
    let sizes: Vec<usize> = columns.iter().map(Vec::len).collect();
    let slot = (st.label.slot_of(y.var)).expect("at a root each column is its own variable");
    let Some(chosen) = first_tuple(s, &roots, &columns)? else {
    let Some(f) = block.get(roots.len()) else {
    let span = m.root.f.at;
    let tele = Tele {
    let term = (m.root.st).asked(term, s, super::EMISSION, &[], m.root.f.at)?;
    let term = faces::check_each(s, root, &root.delta, term, m.root.f.at)?;
    let term = s.scope(|s| -> Ask<Tm<S>> {
    let variable = (m.root.st.variable(y)).expect("yᵢ is a variable").clone();
    let whole = judge::whole_from(st, first);
    let why = match set[..] {
    let why = Why::MutualBlock {
    let witness = judge::witness(s, yes, Client::Parameters);
    let witness_of = |s: &mut S, yes, p| witness_in(s, &m.root, yes, p);
    let y = (m.outer.stood.iter()).find(|(new, _)| *new == p.x.var);
    let y = *y;
    let y = m.root.st.delta[m.y.position].key();
    m.outer.root = Some(m.root.st.clone());
    m.outer.stood = new_keys.zip(again.old).collect();
    m.root.st.insert(0, front);
    m.root.st.label.reached = true;
    m.root.st.leaves_before(y, &[]);
    m.y.data =
    m.y.position = m.root.st.position(y).expect("it was bound again just now");
    m: &AtItsNode<'_, S::T>,
    m: &AtItsNode<'_, S::T>,
    m: &AtItsNode<'_, S::T>,
    m: &Chosen<'_, S::T>,
    m: &mut Chosen<'_, S::T>,
    made: &[AtItsNode<'_, S::T>],
    made: &mut [AtItsNode<'_, S::T>],
    match all.iter().all(|its| its.len() == all[0].len()) {
    match form {
    match st.asked(witness, s, by, &[p], span)? {
    member.st.refused(s, why, member.f.at).into()
    members: &[Chosen<'_, S::T>],
    members: &[Chosen<'_, S::T>],
    members: &[Chosen<'_, S::T>],
    members: &[Chosen<'_, S::T>],
    members: Vec<Chosen<'f, S::T>>,
    motive: &Tm<S>,
    mut clash: impl FnMut(&[usize], bool) -> Result<Option<usize>, E>,
    mut columns: Vec<Var<S>>,
    mut made: Vec<AtItsNode<'_, S::T>>,
    mut made: Vec<AtItsNode<'_, S::T>>,
    mut roots: Vec<Root<'f, S::T>>,
    Neither,
    nodes: Vec<(NodeAt<S::T>, Vec<CallId>)>,
    of_the_sorts: &[(Sort<S>, (Tm<S>, Tm<S>))],
    Ok(())
    Ok(())
    Ok(())
    Ok(())
    Ok((first.into_iter().chain(others).collect(), left))
    Ok((roots.into_iter().zip(columns).zip(chosen))
    Ok((shared, puts.into_iter().map(columns).collect()))
    Ok(made)
    Ok(match st.asked(reads, s, TEXT, &[], at)? {
    Ok(nodes)
    Ok(Ok(kinds))
    Ok(read)
    Ok(roots[first.caller]
    Ok(Some(chosen))
    Ok(terms)
    Ok(tree::over_the_root(s, &m.root.telescope, term))
    Ok(true)
    Ok(true)
    Ok(true)
    Ok(true)
    outer: Outer<T>,
    outer: Outer<T>,
    Over(Vec<(T::Var, T::V)>, T::V),
    own: bool,
    p: Typed<V<S>>,
    place: &'a PatPlace<T>,
    place: &PatPlace<S::T>,
    place: PatPlace<T>,
    place: PatPlace<T>,
    position: usize,
    position: usize,
    premise: Premise::Declared,
    refused_at_a_member(s, members, which, 0)
    Repeats,
    repeats: Vec<usize>,
    root: &Root<'_, S::T>,
    root: &Root<'_, S::T>,
    root: &Root<'_, S::T>,
    root: &Root<'_, S::T>,
    root: &Root<'_, S::T>,
    root: Option<State<T>>,
    root: Root<'f, T>,
    root: Root<'f, T>,
    roots: &[Root<'_, S::T>],
    roots: &[Root<'_, S::T>],
    rule: Rule::Search,
    s.probe_stack();
    s.scope(|s| -> Made<S, Tm<S>> {
    s.scope(|s| {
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
    shared: &[SegEntry<S::T>],
    shared: &[SegEntry<S::T>],
    shared: &[SegEntry<S::T>],
    shared: &[SegEntry<S::T>],
    shared: &[SegEntry<S::T>],
    shared: &[SegEntry<S::T>],
    shared: usize,
    signature: &[Sort<S>],
    signature: &[Sort<S>],
    signature: &[Sort<S>],
    sizes: &[usize],
    Sort, Subject, Tele, TeleOf, Tm, TypeHead, Typed, Types, V, Var,
    sort: Sort<S>,
    sort: T::Sort,
    split: Split<T>,
    splits: bool,
    st: State<T>,
    stands_at: usize,
    stood: Vec<(T::Var, Entry<T>)>,
    telescope: Vec<Entry<T>>,
    the_members_terms(s, &made, &eliminations, shared)
    the_members_terms(s, &made, &recursions, shared)
    to: &Eligible<S::T>,
    tree::every_clause_has_its_leaf(s, Form::Clauses, m.root.f, &m.root.alive)?;
    unserved: &Unserved,
    use super::*;
    which: MutualWhy<S::T>,
    which: MutualWhy<S::T>,
    while chosen.len() < sizes.len() {
    with_every_root(s, block, Vec::new()).map_err(|ended| match ended {
    with_the_motives_of_their_sorts(s, &mut made, signature, shared)?;
    y: &Variable<S::T>,
    y: Eligible<T>,
    yes: LivesBefore<S::T>,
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
    } else {
    } else {
    })
    })
    })
    })
    })
    })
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
#[allow(clippy::type_complexity)]
#[cfg(test)]
) -> bool {
) -> Ended<S::T, S::Here> {
) -> Ended<S::T, S::Here> {
) -> Made<S, ()> {
) -> Made<S, ()> {
) -> Made<S, ()> {
) -> Made<S, ()> {
) -> Made<S, (Vec<Eligible<S::T>>, Vec<LeftOut<S::T>>)> {
) -> Made<S, bool> {
) -> Made<S, Does<S::T>> {
) -> Made<S, Ended<S::T, S::Here>> {
) -> Made<S, Option<Vec<usize>>> {
) -> Made<S, Result<Vec<Kind<S::T>>, u32>> {
) -> Made<S, Shared<S::T>> {
) -> Made<S, Tm<S>> {
) -> Made<S, Tm<S>> {
) -> Made<S, V<S>> {
) -> Made<S, Vec<(NodeAt<S::T>, Vec<CallId>)>> {
) -> Made<S, Vec<AtItsNode<'f, S::T>>> {
) -> Made<S, Vec<Tm<S>>> {
) -> Made<S, Vec<Tm<S>>> {
) -> Made<S, Vec<Tm<S>>> {
) -> Made<S, Vec<Tm<S>>> {
) -> Result<Option<Vec<usize>>, E> {
) -> Vec<&'r Read<'f, S::T>> {
) -> Vec<Candidate<'a, T>> {
) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! Functions declared together (11.9).
//! generalizes ALL its other arguments. So the methods, or the step, name nothing of any member's own
//! telescope but its shape.
//! telescope, every member's term can carry them, and a sibling's call wants nothing of the sibling's
//! The data type's parameters that the members bind as arguments are bound once for the block; each member
///
///
///
///   first such member.
///   no such choice, and a choice of eligible columns is a tuple. So there is a smallest set of calls that none serves. One call
///   that descends nowhere: [`Why::NotStructural`]. Any other set: [`Why::NoChoiceServes`]. Both stand at the set's first call.
/// - A member with no free candidate has no recursion variable, whatever the calls do: [`Why::NoRecursionVariable`], at the
/// - Else no choice of free candidates serves all the calls: a column that a call of its own member's cannot descend from is in
/// 11.3, 3. A column of tuples is passed over too, and is opened beneath the node.
/// 11.9.2, 1: first the leftmost column at which every clause of fᵢ writes a constructor and whose type
/// 11.9.2, 2: the first tuple, lexically in the members' orders of columns, member 1 slowest, under which each call of a sibling
/// 11.9.2, 3's refusal. It tells the reason that holds, and stands where that reason is. It reads the text, the declarations, and what
/// 11.9.2: each member with its recursion variable.
/// 11.9.3's premises 1 to 4, in that order. (5 speaks of the motives, and is asked when they are made:
/// 11.9.3, 3, and 11.9.4's p̄: each parameter position is read alike in every member, each parameter column gets the block's one binder, and
/// 11.9.3, 3, in one member. `Err`: the position that is of no kind.
/// 11.9.4: a member's parameter columns are moved to the front of its Δ, each under the block's one binder for
/// 11.9.5: `P_X = λ ȳ y'. P₀ ȳ y' × … × P_{r−1} ȳ y'`, flat, in declared order; P₀ itself for one member.
/// 11.9.5: each member at its node, with its motive; and 11.9.3, 5: the motives land in one `Type κ`.
/// 11.9.6 (i): whether a block at one data type can do without `rec_below`. The type has no index; every call descends one constructor deep; and yᵢ is what
/// 11.9.6, at any depth: `B_X = X.rec_below {ℓ̄ κ} ps P̄ step̄`, with `step_X = λ ȳ y' H. (rest₀ , … , rest_{r−1})` for X's members, and
/// 4.6 and 18.7 at the column `y`, whose type is the data type `sort`. A lone function's column is held to them where 4.5 takes it. A block
/// [`at_their_nodes`].) It gives what the members share.
/// [`crate::tree::compile_block`] calls it. One function alone goes by 11.3.
/// [`eligible`] found: no type is asked that 11.9.2, 1 has not asked.
/// [`eligible`] has not asked are held to them now. Such a pattern refuses the block whatever the calls do.
/// [`refused_as_a_block`], at the span of the member `stands_at`.
/// `columns`: the dimensions that the block shares.
/// `fᵢ = λ Δᵢ. (b psᵢ ēᵢ yᵢ).j Σᵢ refl̄ Δ₂ᵢ` (11.9.6): the shared term at the member's own parameter columns, indices and
/// `fᵢ = λ Δᵢ. (B_{Xᵢ} ēᵢ yᵢ).j Σᵢ refl̄ Δ₂ᵢ`. Each restⱼ is compiled alone, from 11.7's state, with its sort's H.
/// `m` is a member at its sort: the type is stated in its state.
/// `λ Δᵢ. term`, once the member's clauses have each come to a leaf and its goal's own boundary is met (14.5).
/// `Π ȳ (y' : X ps ȳ). P ȳ y'`, over p̄: the type of the term that the members share (11.9.6). That term names nothing of any member's own telescope (11.9, "In one sentence").
/// a call of fᵢ itself, does not repeat) can be in no tuple (11.9.2, 2), and its type is not asked.
/// A call of fₖ in a clause of fᵢ, held to yᵢ and yₖ. With k = i it is 11.2's "descends" and "repeats".
/// A call of the block, with what it does at each candidate of its caller's (11.9.1).
/// A column at which some clause of a member writes a constructor, and which 11.9.2, 1 leaves out. It is kept for the refusal's
/// A column at which some clause of a member writes a constructor, as 11.9.2, 3's refusal reads it: an eligible one, or one
/// A column that may be a member's recursion variable (11.9.2, 1).
/// A member at its root (3.8).
/// A member with its node made.
/// A member with its recursion variable.
/// A member's candidates, in Δᵢ's order.
/// A member's case of its sort's constructor number `con`, with the methods already emitted.
/// A refusal of the whole block (11.9.3), told with the members and each yᵢ, at the first member's span.
/// A smallest set of the block's calls that no choice serves: no choice serves them all, and some choice serves them without any
/// and the terms are emitted (11.9.6).
/// are asked (11.9.3), the parameter columns are bound once (11.9.4), each member's node and motive are made (11.9.5),
/// Before 11.9.2, 3's refusal: a call may descend nowhere because a pattern writes another type's constructor. So the columns whose types
/// binders are a dead surplus of the context: it names none of them.
/// By the text and the declarations alone: whether each call in fᵢ's clauses descends from `place`, to some column of
/// case is compiled, and each is stated over its own member's binders. To a member's term the other members'
/// chooses its columns itself, and in the form `ind` it splits them itself (11.9.6).
/// clash. A beginning is asked once the shorter ones have none, so `clash` has its last number to judge: it gives the earlier
/// constructor, whose type has such a head form, and whose X has a `Below`. Any other is passed over, as in
/// descends and a member's own descends or repeats. It reads text, declarations, and head forms that hold; no "no" of a
/// each member matches first: every clause writes a constructor there, and a variable or a blank at each column before it.
/// Each member's head gets its SORT's motive P_X, admitted once, and the other sorts' beside it.
/// Each member's node, by 11.5 at a reach that is all that is left of Δ₁ᵢ after the `shared` parameter columns,
/// Each member's term, from what its sort's members share.
/// entries before its reach. **All the rest of Δᵢ is bound again,** each entry at its type over p̄ and the new binders
/// Every member's root is made, each in a scope within the last one's: the motives are wanted before any
/// For a refusal's words alone: m's case of constructor number `failed` was refused as missing. Its cases after that one are compiled, and each
/// For each member the columns that stay, its dimensions or its variables, in Δᵢ's order. The lists are empty unless all have one length.
/// has a head form at a data type; then, in Δᵢ's order, each other column at which some clause writes a
/// How a parameter position is read in a member (11.9.3, 3).
/// It reads the text and the declarations alone.
/// its callee's, at the data type of some candidate of the pattern there; or, a call of fᵢ itself, repeats at it.
/// its position. They stay live, and each slot stays direct: the state is a lone function's, with p̄ for the
/// judgment moves it on.
/// member whose number rules the last one out, or the last itself if it fails alone. It is told whether the search has gone back
/// one of them. It is the first call in the text that none serves alone. Where each call is served alone, it is what is left
/// over those binders the members' values convert.
/// p̄, and for each member its parameter columns, in p̄'s order.
/// recursion variable. `ty` is b's type over `shared`, p̄. Where there is a p̄, `b psᵢ` is bound by a `let`: so it is a call of its own, which the evaluator remembers (9.8a).
/// sake alone (11.9.2, 3).
/// so far: an entry that is typed over a column would else keep a binder that was made at the old type, and the state
/// that is missing is noted ([`Sem::is_missing`]). For each method a variable of its type stands in: the data type has no path constructor, so no later type looks into it.
/// that was left out.
/// The block with every member's root in scope: the recursion variables are chosen (11.9.2), the block's premises
/// The first choice of one number below `sizes[m]` for each member m, lexically, member 1 slowest, no beginning of which has a
/// The functions of a `mutual` block, compiled together: one term for each, in the block's order.
/// The rule and premise under which the text and the declarations are read (11.9.1, 11.9.2).
/// The text is read before the type is asked: a column from which some call in fᵢ's clauses descends at no X (and,
/// The witness of a yes (17.3, 4), which was said of p or of a type on which it hangs.
/// them. The shared term is compiled over p̄ and over new binders for all the rest (11.9.4).
/// Two lists of levels are one: of one length, and each level absorbs the other (2.5).
/// What a call of the block does with respect to a pair of recursion variables (11.9.1).
/// What a member's own term is written over, where the block has a parameter column: the member's binders as 3.8 made
/// when, from the text's end, each call is dropped without which the rest is still served by none.
/// Where no call goes deeper than one constructor (11.9.6): `B_X = elim_X {ℓ̄ κ} ps P̄ m̄`, and `fᵢ = λ Δᵢ. (B_{Xᵢ} ēᵢ yᵢ).j Σᵢ refl̄ Δ₂ᵢ`.
/// Where the type is a data type, the patterns at the column are held to its declaration at once ([`held_to_its_type`]).
/// Whether no call descends more than one constructor deep.
/// Whether some choice of one free candidate for each member serves all of `calls`.
/// with the calls that it leaves in S (11.9.2, 4).
/// With them: the other columns at which some clause writes a constructor, each with why it is left out.
/// would be no telescope (3.9). The member's own term is written over the binders as they stood ([`Outer`]).
/// yet: from then on the text's size does not bound the search, and `clash` is to count its steps.
const TEXT: Asked = Asked {
enum Does<T: Types> {
enum Kind<T: Types> {
fn a_smallest_set_that_none_serves<'r, 'f, S: Sem>(
fn at_the_roots<S: Sem>(s: &mut S, roots: Vec<Root<'_, S::T>>) -> Made<S, Vec<Tm<S>>> {
fn at_their_nodes<'f, S: Sem>(
fn by_one_recursion<S: Sem>(
fn by_the_eliminators<S: Sem>(
fn candidates<'a, T: Types>(
fn case_of<'a, T: Types>(m: &'a AtItsNode<'_, T>, con: usize, earlier: &'a [T::Tm]) -> Case<'a, T> {
fn choose<'f, S: Sem>(s: &mut S, roots: Vec<Root<'f, S::T>>) -> Made<S, Vec<Chosen<'f, S::T>>> {
fn closed<S: Sem>(s: &mut S, m: &AtItsNode<'_, S::T>, term: Tm<S>) -> Made<S, Tm<S>> {
fn columns_that_stay<T: Types>(members: &[Chosen<'_, T>], dimensions: bool) -> Vec<Vec<T::Var>> {
fn does<S: Sem>(
fn eligible<S: Sem>(
fn every_call_is_one_deep<S: Sem>(s: &mut S, members: &[Chosen<'_, S::T>]) -> Made<S, bool> {
fn every_call_may_descend_from<S: Sem>(
fn first_choice<E>(
fn first_tuple<S: Sem>(
fn held_to_its_type<S: Sem>(
fn its_later_cases<S: Sem>(
fn kinds<S: Sem>(
fn motive_of_a_sort<S: Sem>(s: &mut S, here: &[&AtItsNode<'_, S::T>]) -> Made<S, Tm<S>> {
fn no_pattern_is_to_blame<S: Sem>(
fn no_tuple<S: Sem>(
fn nodes_of<S: Sem>(
fn one_deep_at_the_first_match<S: Sem>(s: &mut S, members: &[Chosen<'_, S::T>]) -> Made<S, bool> {
fn one_list<S: Sem>(s: &mut S, a: &[Lv<S>], b: &[Lv<S>]) -> Ask<bool> {
fn parameters_read_alike<S: Sem>(s: &mut S, members: &[Chosen<'_, S::T>]) -> Made<S, Shared<S::T>> {
fn premises_on_the_variables<S: Sem>(
fn refused_as_a_block<S: Sem>(
fn refused_at_a_member<S: Sem>(
fn some_choice_serves<S: Sem>(
fn the_members_term<S: Sem>(
fn the_members_terms<S: Sem>(
fn type_of_what_is_shared<S: Sem>(
fn under_the_shared_binders<S: Sem>(
fn with_every_root<'f, S: Sem>(
fn with_the_motives_of_their_sorts<S: Sem>(
fn witness_in<S: Sem>(
impl<'f, T: Types> Read<'f, T> {
impl<T: Types> Outer<T> {
mod tests {
pub fn together<S: Sem>(s: &mut S, block: &[Function<S::T>]) -> Made<S, Vec<Tm<S>>> {
struct AtItsNode<'f, T: Types> {
struct Candidate<'a, T: Types> {
struct Chosen<'f, T: Types> {
struct Eligible<T: Types> {
struct LeftOut<T: Types> {
struct Outer<T: Types> {
struct Read<'f, T: Types> {
struct Root<'f, T: Types> {
type Shared<T> = (Vec<SegEntry<T>>, Vec<Vec<<T as Types>::Var>>);
use crate::deriv::{NodeAt, Split};
use crate::judge::{Head, LivesBefore};
use crate::sem::{
use crate::split::{self, Case};
use crate::state::{
use crate::stop::{Asking, finish};
use crate::text::{CallId, Form, Function, Pat, PatPlace, Pool, Unserved};
use crate::tree::{self, Alive};
use crate::why::{
use crate::{depend, faces, judge, lower};
use std::collections::{BTreeSet, HashMap, hash_map};
use std::convert::Infallible;
use std::rc::Rc;
use super::descent::{self, InClause, Reads};
use super::{AtData, at_data, reach};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
