

























































































































































































                                    .collect(),
                                    .map(|&d| self.zonk_in(ts, st, d, cache))
                                    return Some(Undetermined::Meta(b));
                                    self.came_through.set(Some(m));
                                "the universe level `{}` of `{}` in the type that constructor `{con}` states for itself here",
                                (ts.arg_vec(*args)[1..].iter())
                                con = crate::names::shown(&con)
                                crate::names::shown(&o.head),
                                crate::names::shown(&o.param),
                                frames.push(Fr::App(a));
                                frames.push(Fr::Ext(args));
                                frames.push(Fr::OutS);
                                frames.push(Fr::Proj(f));
                                head = f;
                                head = t;
                                head = ts.arg(args, 0);
                                head = u;
                                let a = self.zonk_in(ts, st, *a, cache);
                                None => {}
                                None if on.is_empty() => return Some(Undetermined::Meta(m)),
                                panic!("?{} eliminated before its {k} own argument(s)", m.0)
                                Some(&b) => {
                                Some(ts.add(Tm::App(f, a)))
                                }
                            "a level that is written as a blank".to_string(),
                            "constructor `{con}` stated its own type here, where no determined type was expected, and nothing decided its universe level: put `{con} …` where its data type is known — the body of a definition that has a signature, an argument of known type, a typed `let`",
                            "it is decided by the level arguments of what is written there: write those, or an `elim`'s motive, `elim e as (λ _. Type ℓ) [ … ]`",
                            "it is decided by the type that fills the blank: write that type",
                            "nothing decides it: write the level",
                            "the level argument {} of `{head}`",
                            "{head} {}",
                            ),
                            ),
                            _ => break,
                            binder: None,
                            binder: None,
                            binder: Some(o.param.clone()),
                            con = crate::names::shown(&con)
                            crate::names::braced(&o.param),
                            crate::names::braces(self.level_list_of(k, decl_levels))
                            describe,
                            describe: format!(
                            describe: format!("the universe level of {}", o.head),
                            format!("the universe level of {}", o.head),
                            format!("the universe level of {}", o.head),
                            format!("{con} {group}")
                            format!("{con} … {group}")
                            Fr::App(a) => Beyond::App(self.zonk_in(ts, st, *a, cache)),
                            Fr::App(a) => self.zonk_in(ts, st, *a, cache),
                            Fr::App(a) => {
                            Fr::Ext(args) => Beyond::Ext(
                            Fr::OutS => Beyond::OutS,
                            Fr::Proj(_) | Fr::Ext(_) | Fr::OutS => None,
                            Fr::Proj(_) | Fr::Ext(_) | Fr::OutS => {
                            Fr::Proj(f) => Beyond::Proj(*f),
                            from: None,
                            from: None,
                            from: Some(self.shown(from)),
                            head: None,
                            head: None,
                            head: Some(con.clone()),
                            kind: OriginKind::Level,
                            kind: OriginKind::Level,
                            kind: OriginKind::Level,
                            let blank = on.iter().find(|b| !self.is_hole(**b));
                            let on = self.waits_on(m);
                            m = *from;
                            match blank.or(on.first().filter(|_| holes_too)) {
                            None => crate::names::written(con),
                            return Some(Undetermined::Level(p));
                            rigid_spine.extend(down().take(length + 1));
                            site: o.site,
                            site: o.site,
                            site: o.site,
                            sites.push(listed_at(Some(*m), c, *span));
                            Some(ready) => ready.into(),
                            Tm::App(f, a) => {
                            Tm::ExtApp(args) => {
                            Tm::OutS(t) => {
                            Tm::Proj(u, f) => {
                            todo.push(*m);
                            |fr: &Fr| matches!(fr, Fr::App(a) if matches!(ts.get(*a), Tm::Var(_)));
                            }
                            }
                            }
                            }
                            }
                            }
                            }
                        "?{} applied to {} argument(s), fewer than its arity {k}",
                        "level arguments are written all or none, in braces after `{head}`, in the order of its level parameters; `{}` is the one undetermined here",
                        (_, None) => return Some(Undetermined::Meta(m)),
                        (_, Some(solution)) => stack.push(solution),
                        (false, _) => (
                        (Origin::Guarded { .. }, None) => {
                        (Origin::Hole { .. }, _) if !holes_too => {}
                        (true, false) => (
                        (true, true) => (
                        )),
                        ),
                        ),
                        ),
                        ),
                        ),
                        *open = open.or(its.and_then(|it| it.open));
                        ..
                        .collect();
                        .collect();
                        .iter()
                        .map(|fr| match fr {
                        .map(|fr| match fr {
                        // (applied to variables alone, as it is made, over its whole context: there is nothing in it to zonk)
                        // a solved one left folded (a lifted `where`-bound function, say) is as
                        // determined as its solution
                        /// an extension (path) application: the whole `Args` (head, dimensions)
                        _ => None,
                        App(TmId),
                        at: o.site,
                        binder: Some(o.param.clone()),
                        blank.get_or_insert(b);
                        constraints,
                        constraints,
                        constraints,
                        continue;
                        crate::names::shown(&o.param)
                        decided_by: decided_by(r, slot_type),
                        decided_by: Vec::new(),
                        decided_by: Vec::new(),
                        describe: format!(
                        edit: format!(
                        Ext(antt_terms::syntax::Args),
                        found.push(b);
                        found.push(written);
                        from: None,
                        head: Some(o.head.clone()),
                        hole.get_or_insert(b);
                        id: format!("?ℓ{k}"),
                        id: format!("?ℓ{k}"),
                        id: format!("?ℓ{k}"),
                        if *after_fields {
                        if let Origin::Guarded { span, .. } = &self.entry(*m).origin {
                        if let Some((length, _)) = last {
                        if let Some(p) = open_in(ts.level_arg(ls, i)) {
                        kind: OriginKind::Level,
                        known.insert((node, under), digest);
                        let a_variable =
                        let con = match head_to_write(o) {
                        let digest = its.map_or_else(|| digest_of(level), |it| it.digest);
                        let group = field.given("▢");
                        let its = self.reading(level);
                        let mut m = from;
                        LevelShown::Constant(_) => continue,
                        LevelShown::Itself => p,
                        LevelShown::Other(q) => q,
                        m.0,
                        match ts.get(head) {
                        names[own] = other;
                        None => {}
                        None if m != LEFT_OUT && !found.contains(&m) => found.push(m),
                        note(&ts.level_arg(ls, i));
                        note: None,
                        note: Some(format!(
                        note: Some(note.to_string()),
                        origin: ROrigin {
                        origin: ROrigin {
                        origin: ROrigin {
                        OutS,
                        outward.push(*outer);
                        own.len()
                        own.len() == k,
                        plainly(ts, s, filled)
                        Proj(antt_terms::syntax::Name),
                        reason: BlockReason::Chosen,
                        return frames.iter().all(a_variable).then_some(node);
                        return frames.iter().try_fold(head, |f, fr| match fr {
                        return None;
                        return Some(self.zonked_solution(ts, st, m, cache));
                        return Some(Undetermined::Level(p));
                        rigid_next = eliminated_by(&node);
                        said = true;
                        self.entry(m)
                        site: o.site,
                        slot_type: Shown::text("Level"),
                        Some(solution) => todo.push(solution),
                        Some(Tm::ExtLam(_, b)) => Some(super::termmap::subst0(ts, st, b, d)),
                        span: o.site,
                        span: o.site,
                        span: o.site,
                        spine.push(head);
                        todo.push(b);
                        ty: Shown::text("Level"),
                        ty: Shown::text("Level"),
                        ty: Shown::text("Level"),
                        unreachable!("found above")
                        waited_for_by.entry(b).or_default().push(g);
                        waited_for_by.entry(b).or_default().push(g);
                        while let Origin::Pruned { from, .. }
                        {
                        | Origin::Projected { from, .. } = &self.entry(m).origin
                        | Origin::Refined { from, .. }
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
                        },
                        },
                        },
                        };
                    !blocked.contains(&c),
                    !blocked.contains(&c),
                    "?{}'s solution as recorded has fewer λs than its arity ({}): {binder:?}",
                    "?{}'s solution has fewer λs than its arity ({}): {other:?}",
                    "?{}'s waiting list has the newest constraint before its end",
                    "?ℓ{}'s waiting list has the newest constraint before its end",
                    "`{binder}` is determined only by the result type of `{head}`, so it is inferred where the application — to its declared arguments and no more — is checked against an expected type that supplies it, not where its type is synthesized: give it as `{group}`, or, if the application's type is only synthesized where it stands, put the application in a checked position",
                    "a constructor takes the parameters of its block from the type that is expected, and none is known here: write the type, `{of}`, where it is left out, or bind the constructor with a typed `let`"
                    "by its whole path a constructor has none of its block's parameters, and no type that is expected tells this one: for the block's own write the bare name `{con}`, for another bind the term with a typed `let`"
                    "constructor `{con}` stated its own type here, where no determined type was expected, and nothing decided this part of it: put `{con} …` where its data type is known — the body of a definition that has a signature, an argument of known type, a typed `let`",
                    "constructor `{}` is short of arguments where no type is known: write its function type, at the blank or implicit argument that takes it, or in a typed `let`",
                    "the signature of `{head}` does not determine `{binder}`, so a use may have to write it",
                    "what a tactic has chosen, and what comes of that, decides no blank outside its call: write this one".into(),
                    && !found.contains(&m)
                    && matches!(self.entry(m).origin, Origin::Placeholder { .. })
                    && self.entry(m).solved_at.is_some()
                    (repeated.saturating_add(of(a).0).saturating_add(1), true)
                    (z != lv).then(|| ts.add(Tm::Type(ts.level(z))))
                    (z != lv).then(|| ts.add(Tm::Type(ts.level(z))))
                    )),
                    );
                    *branch = eliminated(ts, st, *branch, &beyond[k..], depth);
                    *open = open.or(waits.then_some(Undetermined::Meta(m)));
                    ..
                    ..
                    ..
                    ..
                    .collect()
                    .collect();
                    .filter(|c| self.constraints[c.0 as usize].is_waiting())
                    .in_posting_order(blocked.clone())
                    .inspect(|t| super::derived::free_levels(ts, *t, level, &mut |l| todo.push(l)));
                    .iter()
                    .map(|c| describe(st, &self.constraints[c.0 as usize], None))
                    .map(|k| solved(ts.level_arg_id(ls, k)))
                    .max_by_key(|c| c.end - c.start);
                    .unwrap_or_else(|| crate::names::written(&o.head).into_owned());
                    // (`…`: the explicit fields that come before it — written there already, or
                    // (a part of a spine, which the kernel shows: the head stays, over its arguments written out)
                    // (from here on it goes back into `zonk_in`, once for each metavariable in another's
                    // (spec §4.2): the edit is the whole list, the note says which slot this is
                    // `?m` with no arguments is a closed term: the function that its solution is. The clause compiler writes a metavariable
                    // arguments or solution)
                    // bare where its constant was an argument: a hole stays unsolved, a stand-in for a waiting
                    // emits the full spine before anything else can apply to it)
                    // level arguments are written all or none, positionally, after the head
                    // still to be given when the constructor is applied to fewer)
                    // term is solved by now. The asserts below still catch a spine that has some of its arguments but not all.
                    // the own arguments: the first k frames, applications all (the elaborator
                    // the spine — applications AND projections — down to its head
                    after_fields,
                    applied,
                    assert!(
                    assert!(kept[old], "a pruned closed type mentions a binder left out");
                    at: *site,
                    at: *site,
                    at: *span,
                    binder = binder.shown(),
                    binder = binder.shown(),
                    binder,
                    binder,
                    binder,
                    con = crate::names::shown(&con)
                    con,
                    constraints,
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    crate::names::shown(&con)
                    decided_by: vec![Edit {
                    digest_of((0..fs.len()).map(|k| ts.field(fs, k).0).collect::<Vec<_>>())
                    digest_of(m)
                    edit: "▢".to_string(),
                    edit: applied.edit(head, head_to_write(o).as_deref(), binder, "▢"),
                    edit: {
                    enum Fr {
                    field,
                    file(Obligation {
                    file(Obligation {
                    file(Obligation {
                    for (m, _) in stood_for.iter().flat_map(|w| &w.stands) {
                    for i in 0..ls.len() {
                    for i in 0..ls.len() {
                    found.push(m);
                    found.push(p);
                    frames.reverse();
                    group = binder.given("…"),
                    head = crate::names::shown(&head)
                    head = crate::names::shown(&head)
                    head,
                    head,
                    head,
                    how: None,
                    how: Some(How::ByResult),
                    id: format!("?ℓ{k}"),
                    if !self.is_solved(m) {
                    if cache.a_spine_may_be_cut && frames.len() < self.entry(m).arity as usize {
                    if frames.is_empty() && self.entry(m).arity > 0 {
                    if inside.insert(*outer) {
                    if let Some(other) = names.get(q.0 as usize).cloned() {
                    if let Some(p) = open_in(ts.get_level(l)) {
                    if self.is_level_meta(written) && !found.contains(&written) {
                    if self.waits_for_its_type(b) {
                    if self.waits_for_its_type(b) {
                    if self.waits_for_its_type(b) {
                    it
                    let (describe, note) = match (o.written_as_a_blank, o.head.is_empty()) {
                    let (slot_type, _) = show_slot(st, root_entry);
                    let beyond: Vec<Beyond> = (frames[k..].iter())
                    let body = self.zonked_solution_body(ts, st, m, cache);
                    let down = || std::iter::successors(Some(node), eliminated_by);
                    let e = self.entry(m);
                    let e = self.entry(m);
                    let k = e.arity as usize;
                    let last = down().take_while(|t| !rigid(t)).enumerate().last();
                    let lv = ts.get_level(l);
                    let lv = ts.get_level(l);
                    let mut frames = Vec::with_capacity(length);
                    let mut head = node;
                    let mut spine: Vec<TmId> = Vec::with_capacity(length + 1);
                    let old = src - 1 - i as usize;
                    let on_a_metavariable = |it: &(_, _)| matches!(ts.get(it.1), Tm::Meta(_));
                    let own: Vec<TmId> = frames[..k.min(frames.len())]
                    let put_in = cache.put_in.entry(PutIn::of(ts, &own)).or_default();
                    let r = root(self, &self.entry(from).origin);
                    let r = super::termmap::instantiate_a_graph(ts, st, body, &own, put_in);
                    let repeated = of(f).0.saturating_mul(of(a).0.max(1));
                    let rigid = |t: &TmId| rigid_next == Some(*t) || rigid_spine.contains(t);
                    let root_entry = {
                    let Some((length, _)) = last.filter(on_a_metavariable) else {
                    let stood_for = c.guard.and_then(|g| self.waits.get(&g));
                    let Tm::Meta(m) = ts.get(head) else {
                    let waits = metas.is_open(m) && !metas.is_hole(m);
                    let written = match self.level_shown(p) {
                    let z = self.zonk_level(&lv);
                    let z = self.zonk_level(&lv);
                    loop {
                    m = *from;
                    m.0
                    m.0, e.arity
                    m.0, e.arity
                    match (&e.origin, e.solution()) {
                    match self.entry(m).solution() {
                    mentioned[j as usize] = true
                    names[own] = std::sync::Arc::from(c.to_string().as_str())
                    next.push_back(h);
                    None => digest_of(i),
                    None => its_own.any(|m| inside.contains(&m)),
                    None => out.push(obligation),
                    None => ts.add(Tm::Proj(r, *f)),
                    None if c.demanded.contains(&MetaId(hole as u32)) => false,
                    note: Some(format!(
                    of_a_field |= matches!(self.entry(m).origin, Origin::Projected { .. });
                    Ok(ts.add(Tm::Var(Ix((dst - 1 - place[old]) as u32 + under))))
                    origin: ROrigin {
                    p.0
                    peeled = match peeled.map(|p| ts.get(p)) {
                    return at;
                    return None;
                    return None;
                    roots.insert(h, (root, through + 1));
                    self.by_head.entry(head).or_default().1.push(level);
                    self.constraints[c.0 as usize].state,
                    site,
                    site,
                    sites.push(at);
                    sites.push(listed_at(None, c, c.site));
                    slot_type,
                    slot_type,
                    slot_type,
                    Some(eliminated(ts, st, r, &beyond, 0))
                    Some(hole) => under_goals.push((*hole, obligation)),
                    Some(i) => ts.field(fs, i).1,
                    Some(level) => {
                    Some(m) => inside.contains(&m),
                    span: o.site,
                    spread.push(g);
                    st.probe();
                    super::termmap::visiting_at_most(metas.stack, super::SHOWN_STEPS, |s| {
                    super::unify::ConstraintState::Blocked {
                    term
                    ty: Shown::text("Level"),
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    } else if seen.insert(b) {
                    } else if self.is_hole(b) {
                    } else {
                    } else {
                    });
                    });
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
                    }],
                 its id, or a term held a level metavariable's number before it was made. Please report this message to antt's maintainers."
                "a cycle among metavariable solutions reached ?{}",
                "a fault in antt: MetaCxt::holds_any_metavariable kept an answer for {t:?}, and a fresh walk says otherwise: a node changed under \
                "the level argument {} of `{}`",
                "the universe level `{}` of `{}` in the type that constructor `{con}` states for itself",
                && !found.contains(&m)
                && !self.is_solved(m)
                && (!those_alone || of_holes.levels.contains_key(&k))
                && (p.refined_from, &p.stated_by, p.of_the_hole) == (None, &None, None)
                && blocked.last() != Some(&c)
                && m != LEFT_OUT
                && o.of_the_hole.is_none()
                (0..ls.len())
                (note, more) => note.or(more),
                (self.by_reading.entry(reading.digest).or_default()).push(level);
                (Some(note), Some(more)) => Some(format!("{note}; {more}")),
                )
                )),
                )),
                )),
                )),
                )),
                )),
                ),
                ),
                );
                );
                );
                *all -= 1;
                *open = open.or(metas.open_level_in(&l).map(Undetermined::Level));
                ..Zonked::default()
                .and_then(|w| w.stands.iter().find(|s| s.0 == m));
                .any(|(_, ls)| ls.iter().any(|p| self.level_solution(*p).is_none()))
                .cloned()
                .collect(),
                .collect();
                .definition
                .expect("a substituted level stays below the arithmetic bound")
                .expect("a written `let` has a definition");
                .filter(|_| matches!(e.origin, Origin::Refined { .. } | Origin::ConType { .. }));
                .filter(|c| self.constraints[c.0 as usize].is_waiting())
                .filter_map(|(a, k)| k.then_some(*a))
                .flatten()
                .get(a.0 as usize)
                .get(run)
                .in_posting_order(blocked.clone())
                .iter()
                .map(|c| describe(st, &self.constraints[c.0 as usize], hole))
                .then(|| self.level_solution(p))
                .unwrap_or_else(|| format!("ℓ{}", a.0));
                .waits
                // (a constructor's type parameters have no argument syntax of their own)
                // (exactly the members of `placeholders_decided`, read off the entry)
                // (not in the type that it states)
                // (of a form that takes no level argument, so there is no list to write: `head` says what it is)
                // (one that belongs to a hole waits for it, as a blank does)
                // (the clause beside `at`: the widest that holds the hole and not `at`; a case of a local form in it is narrower)
                // (the head as it is written there: the sentence, the edit and the note name it alike)
                // (the solution with every node replaced by the argument, at worst; then the argument itself, and this node)
                // decided where it is — there is no level-argument list to write for it
                // the universe level of a part of a refined type metavariable: a part of that one,
                // the universe level of the type a constructor stated for itself: no list to write
                _ => (sum, false),
                _ => 0,
                _ => false,
                _ => None,
                _ => None,
                _ => None,
                _ => SpineAt::Var(l),
                _ => unreachable!("only λs were kept"),
                _ => {}
                _ => {}
                _ => {}
                _ if blocked.iter().any(chosen) => Some(
                _ if let Some((_, Some(con))) = of_a_block => Some(format!(
                _ if let Some((of, _)) = of_a_block => Some(format!(
                a_spine_may_be_cut: true,
                at,
                blocked.push(c);
                blocked.push(c);
                blocked: Vec::new(),
                break;
                break;
                ClosedEntry::Bound(it.name, moved(st, dom, n, &places, doms.len()))
                con = crate::names::shown(&con)
                constraints,
                ConstraintState::Blocked { on, on_levels, .. } => Some((on, on_levels)),
                ConstraintState::Failed => None,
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
                continue;
                crate::names::braced(&o.param),
                crate::names::shown(&o.head),
                crate::names::shown(&o.param),
                debug_assert!(
                debug_assert!(
                decided_by: decided_by(r, slot_type),
                depth: cx.lvl().0,
                digest,
                Err(never) => match never {},
                file(Obligation {
                for &(p, _) in l.summands().1.iter() {
                for &b in on.iter().filter(|b| !self.is_solved(**b)) {
                for &b in on.iter().filter(|b| !self.is_solved(**b)) {
                for &b in on.iter().filter(|b| !self.is_solved(**b)) {
                for &d in &dims {
                for branch in faces.iter_mut().skip(1).step_by(2) {
                for c in waiting.filter(|c| c.is_waiting()) {
                for outer in stands_in.get(&m).into_iter().flatten() {
                format!("{} ({})", self.shown(m), self.entry(m).origin.describe())
                found.push(m);
                has_a_head,
                held,
                id,
                id: self.shown(MetaId(i as u32)),
                if !let_through_too {
                if !of_its_case || holds(&at) {
                if !roots.contains_key(&h) {
                if !seen.insert(m) {
                if !seen.insert(t) {
                if holds(&at) {
                if let Some(con) = &o.stated_by {
                if let Some(from) = o.refined_from {
                if let Some(head) = self.at(level).and_then(|it| it.1) {
                if let Tm::Meta(m) = ts.get(t)
                if o.param.is_empty() {
                if rests.contains(&node) {
                if said_otherwise.insert(g) {
                if self.is_level_meta(p) && self.level_solution(p).is_none() && !found.contains(&p)
                if sizes.len() + waiting >= most {
                it @ (Tm::CofSym(_) | Tm::Lit(_)) => digest_of(it),
                let (constant, summands) = l.summands();
                let a = weaken(st, *a);
                let a = weaken(st, *a);
                let at = listed_at(None, c, c.site);
                let beside = |c: &Span| holds(c) && !(c.start <= at.start && at.end <= c.end);
                let constraints = self
                let dims: Vec<TmId> = dims.iter().map(|&d| weaken(st, d)).collect();
                let dom = read(st, it.ty, n);
                let filled = metas.zonk_to_show_what_the_kernel_shows(ts, it.2);
                let head = (o.item.and_then(item_to_write))
                let head = of_a_call.then(|| head_of(ts, body, depth, under + 1))??;
                let it = cx.k.lookup(st, n - 1 - l).expect("an entry");
                let known = &mut Map::default();
                let l = ts.with_level(l, |l| metas.zonk_level(l));
                let level = super::termmap::level_if_free(depth, under, i)?;
                let MetaStatus::Unsolved { blocked } = &self.entry(m).status else {
                let mut faces = ts.arg_vec(faces);
                let mut file = |obligation: Obligation| match of_holes.levels.get(&k) {
                let mut its_own = stood_for.iter().flat_map(|w| &w.stands).map(|s| s.0);
                let mut kids = Vec::new();
                let mut m = MetaId(i as u32);
                let mut named = Vec::new();
                let mut peeled = Some(r);
                let of = solution(p).cloned().unwrap_or_else(|| Level::param(p, 0));
                let of_a_call = matches!(ts.get(body), Tm::App(..));
                let of_its_case = match m {
                let own = (self.clauses_read.iter().copied().filter(beside))
                let plain =
                let stood_for = c.guard.and_then(|g| self.waits.get(&g));
                let summands = Vec::from_iter(summands.iter().map(|&(p, k)| (p, k + n)));
                let term = if let Tm::The(_, it) = ts.get(term) {
                let waiting = blocked.iter().map(|c| self.constraint(*c));
                Level::from_summands(constant + n, &summands)
                levels.push(k);
                LevelShown::Constant(c) => {
                LevelShown::Itself => {}
                LevelShown::Other(q) => {
                m.0
                match (0..fs.len()).find(|&i| ts.field(fs, i).0 == *f) {
                matches!(
                next.push_back(g);
                next.raise_to(&raised(of, n));
                None => "▢".to_string(),
                None => fits.push((origin.site(), origin.describe(), m, terms)),
                None => out.push(obligation),
                None => true,
                note,
                o = &mc.entry(*from).origin;
                Ok(t) => t,
                open,
                origin: describe_origin(&e.origin),
                Origin::ConType { con, .. } => Some(format!(
                Origin::ConType { con, site, .. } if self.as_a_function.contains(site) => Some(format!(
                Origin::Field {
                Origin::Guarded { .. } => Some("antt cannot check this term's type without the term's own value: a `_` or an omitted argument in that type was set to this term, or to a term that waits for it. Write that `_` or argument out.".to_string()),
                Origin::Hole { .. }
                Origin::Implicit {
                Origin::Implicit {
                Origin::Implicit {
                Origin::Placeholder { span } => vec![Edit {
                other => panic!(
                own.unwrap_or(at)
                panic!(
                parts.extend(self.entry(m).solution());
                peeled.unwrap_or_else(|| ts.add(Tm::ExtApp(ts.args(&[&[r], &dims[..]].concat()))))
                plain
                r = eliminated(ts, st, branch, &beyond[k..], depth);
                r = ts.add(Tm::Sys(ts.args(&faces)));
                reach: cx.reach(),
                rests.insert(rest);
                return Some(digest_of((0u8, level, frames)));
                return Some(digest_of((8u8, head)));
                return t;
                return true;
                return;
                roots.insert(g, (root, 0));
                said |= !on_levels.is_empty();
                seed[lvl as usize] || matches!(ts.get(doms[k].1), Tm::IType | Tm::CofType)
                self.any_metavariable_stands_in(ts, t),
                self.digest((ts, metas), (t, 0, level), known, &mut open)
                self.entry(m)
                self.list_those_with(head, (ts, metas));
                self.listed.insert(level, reading.digest);
                self.make(st, (nth, Some((level, value, definition))));
                self.open_in(ts, term, &mut found, &mut levels);
                self.placeholders_decided.push(m);
                self.read((ts, metas), named);
                self.read_again.entry(open).or_default().push(level);
                Some(fit) => fit.3.extend(terms),
                Some(hole) => under_goals.push((*hole, obligation)),
                Some(l) => level_text(&l, &names),
                Some(Undetermined::Level(p)) => metas.level_solution(p).is_none(),
                Some(Undetermined::Meta(m)) => metas.is_open(m),
                span: *span,
                span: e.origin.site(),
                spread.push(g);
                st.probe();
                st.probe();
                StandInState::Failed
                StandInState::Left
                StandInState::LetThrough
                StandInState::Waits { root, through }
                StandInState::WaitsForLevels
                stands_in.entry(inner).or_default().push(m);
                state,
                std::cmp::Ordering::Equal => Some(shift_a_graph(ts, s, it, under)),
                std::cmp::Ordering::Greater => Some(ts.add(Tm::Var(Ix(i.0 - 1)))),
                std::cmp::Ordering::Less => None,
                super::derived::free_levels(ts, dom, k as u32, &mut |j| {
                super::derived::free_levels(ts, t, depth, &mut |l| named.push(l));
                super::termmap::subst0(ts, st, b, a)
                t = it;
                terms.insert(level, plain);
                text: text.clone(),
                Tm::App(..) | Tm::Proj(..) | Tm::ExtApp(..) | Tm::OutS(..) | Tm::Meta(_) => {
                Tm::App(f, a) if of(f).1 => {
                Tm::CLam(x, _) => Tm::CLam(x, b),
                Tm::Con(c, _) => digest_of(c),
                Tm::DataTy(s, ls) | Tm::Elim(s, ls) => digest_of((s, levels(ls))),
                Tm::Def(_, ls)
                Tm::Def(_, ls)
                Tm::Def(_, ls)
                Tm::Def(_, ls)
                Tm::Def(d, ls) => digest_of((d, levels(ls))),
                Tm::ExtApp(args) => (sum, of(ts.arg(args, 0)).1),
                Tm::ILam(x, _) => Tm::ILam(x, b),
                Tm::Lam(_, b) | Tm::ILam(_, b) | Tm::CLam(_, b) | Tm::LamP(_, b) => b,
                Tm::Lam(x, _) => Tm::Lam(x, b),
                Tm::LamP(phi, _) => Tm::LamP(self.zonk_in(ts, st, phi, cache), b),
                Tm::Meta(_) => (sum, !parts.is_empty()),
                Tm::Meta(_) => true,
                Tm::Meta(antt_terms::quote::LEFT_OUT) => {}
                Tm::Meta(LEFT_OUT) => {}
                Tm::Meta(m) => {
                Tm::Meta(m) => {
                Tm::Meta(m) => {
                Tm::PathCon(c, ls) => digest_of((c, levels(ls))),
                Tm::PrfType(_) => SpineAt::Prf,
                Tm::Proj(_, f) => digest_of(f),
                Tm::Proj(head, _) | Tm::OutS(head) => (sum, of(head).1),
                Tm::RecordTy(r, ls) => digest_of((r, levels(ls))),
                Tm::RecTy(fs) | Tm::Rec(fs) => {
                Tm::Type(l) => digest_of(solved(l)),
                Tm::Type(l) => level(ts.get_level(l)),
                Tm::Type(l) => note(&ts.get_level(l)),
                Tm::Type(l) => note(ts.get_level(l)),
                Tm::Type(l) => {
                Tm::Type(l) => {
                Tm::Type(l) if any_level => {
                Tm::Var(i) => match super::termmap::level_if_free(depth, under, i) {
                todo.extend(kids.into_iter().rev());
                todo.extend(stands_in.get(&m).into_iter().flatten());
                todo.pop();
                ts.add(Tm::App(r, a))
                ts.each_child(t, &mut |c| kids.push(c));
                ts.get(t) != Tm::Meta(m),
                ts.level(l)
                ts.rebuild_free_vars(t, &mut |ts, _, i, under| {
                ty,
                unreachable!("a closed type has a Π per telescope entry")
                unread.retain(|l| *l < level);
                waiting += 1;
                while let Origin::Pruned { from, .. }
                work.extend(children.map(|child| (child, false)));
                work.extend(parts.into_iter().map(|part| (part, false)));
                work.push(((node, under), true));
                work.push((node, true));
                written.unwrap_or_else(|| crate::names::shown(&o.head).to_string())
                written: cx.place_in_a_leaf(),
                {
                {
                {
                | Origin::ConType { .. }
                | Origin::Guarded { .. }
                | Origin::Lifted { .. } => Vec::new(),
                | Origin::Projected { .. }
                | Origin::Projected { from, .. } = &self.entry(m).origin
                | Origin::Pruned { .. }
                | Origin::Refined { .. }
                | Origin::Refined { from, .. }
                | Tm::DataTy(_, ls)
                | Tm::DataTy(_, ls)
                | Tm::DataTy(_, ls)
                | Tm::DataTy(_, ls)
                | Tm::Elim(_, ls)
                | Tm::Elim(_, ls)
                | Tm::Elim(_, ls)
                | Tm::Elim(_, ls)
                | Tm::PathCon(_, ls) => (0..ls.len()).any(|i| level(ts.level_arg(ls, i))),
                | Tm::PathCon(_, ls) => (0..ls.len()).for_each(|i| note(ts.level_arg(ls, i))),
                | Tm::PathCon(_, ls) => {
                | Tm::PathCon(_, ls) => {
                | Tm::RecordTy(_, ls)
                | Tm::RecordTy(_, ls)
                | Tm::RecordTy(_, ls)
                | Tm::RecordTy(_, ls)
                || guarded && said_otherwise.contains(&MetaId(i as u32))
                || those_alone && !of_holes.metas.contains_key(&MetaId(i as u32))
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } => Some(format!(
                } => vec![Edit {
                } => vec![Edit {
                } else {
                } if !binder.instance => Some(format!(
                });
                });
                });
                },
                };
                };
                };
                };
                }],
                }],
                }],
            "a constraint registered as the newest is not the last posted"
            "a constraint registered as the newest is not the last posted"
            "a level that is written as a blank".to_string()
            "level metavariables stay below those that stand for a lemma's level parameters"
            "level metavariables",
            "metavariables",
            "the log of solved {what} is out of step with them: {} is {}, and the log names it {logged} time(s)",
            "the numbering is told before any metavariable is made"
            "the universe level of the type that goes in this hole".to_string()
            && let Some(number) = self.number_of_the_hole_at(span)
            &mut |ts, _, node| match ts.get(node) {
            &mut |ts, args| any_level.then(|| self.zonk_level_args(ts, args)).flatten(),
            &mut |ts, args| self.zonk_level_args(ts, args),
            &mut |ts, st, node| match ts.get(node) {
            (&p.head, p.site) == (&o.head, o.site)
            (0, [(q, 0)]) => LevelShown::Other(*q),
            (_, Tm::Sys(faces)) => {
            (_, Tm::Sys(faces)) if let Some(branch) = the_branch_that_holds(ts, faces) => {
            (_, true) => {}
            (Beyond::App(a), _) => {
            (Beyond::App(a), Tm::Lam(_, b) | Tm::ILam(_, b) | Tm::CLam(_, b) | Tm::LamP(_, b)) => {
            (Beyond::Ext(dims), _) => {
            (Beyond::OutS, _) => ts.add(Tm::OutS(r)),
            (Beyond::OutS, Tm::InS(t)) => t,
            (Beyond::Proj(f), _) => ts.add(Tm::Proj(r, *f)),
            (Beyond::Proj(f), Tm::Rec(fs)) => {
            (c, []) => LevelShown::Constant(c),
            (closed.applied(ts, m), closed.levels().into());
            (self.levels_solved_order.iter()).map(|p| (p.0 - self.decl_levels) as usize),
            (true, _) => origin.of_the_hole = Some(m),
            (u32::try_from(n).map_or_else(|_| wide(), |n| l.plus(n)))
            )
            )
            );
            );
            *all += 1;
            *status = MetaStatus::Dropped;
            ..Default::default()
            ..Default::default()
            ..Unfolding::Nothing.into()
            .1
            .1
            .and_then(|(_, s, _)| s.as_ref())
            .binary_search_by_key(&(span.start, span.end), |(at, _)| (at.start, at.end))
            .chain((levels[self.solved.1..].iter()).map(|p| Undetermined::Level(*p)));
            .chain(made[..self.levels.len()].iter().cloned())
            .chunks(run)
            .collect()
            .collect();
            .find(|&p| self.is_level_meta(p) && self.level_solution(p).is_none())
            .flatten();
            .get((p.0 - self.decl_levels) as usize)
            .get(first)
            .into_iter()
            .is_none()
            .is_some_and(|(at, _)| span.covers(*at))
            .iter()
            .iter()
            .iter()
            .map(|&(p, _)| p)
            .map(|&v| close_over(cx, st, v, &self.defined_order).codomain(ts));
            .map(|n| crate::names::written(n).into_owned())
            .map(|rank| rank as u32)
            .map(|s| std::sync::Arc::from(&*crate::names::written(s)))
            .nth((k - begin) / run)
            .ok()
            .replace(l)
            // (a solution was recorded before any later placeholder was solved, so it still names
            // (of a form that takes no level argument: `head` says what it is)
            // (the level at which a hole stands for a type belongs to the goal)
            // in a checked position already, whose expected type did not supply it)
            // second remedy only helps where the application's type is synthesized: it may stand
            // spec §5.4: a result-determined implicit left unsolved — say so, with the edit (the
            // stands, over the variables in scope there
            // the slot's type: the root metavariable's, under its telescope — what goes where it
            // the terms that are stood for in which the hole stands, however deep
            // those as metavariables)
            _ => (origin.refined_from, origin.head) = (Some(m), what),
            _ => Err(*a),
            _ => LevelShown::Itself,
            _ => None,
            _ => None,
            _ => return None,
            _ => true,
            alike.retain(|l| *l != level);
            any_metavariable_held: Default::default(),
            arity: at.len(),
            arity: closed.arity as u32,
            arity: next,
            as_a_function: Set::default(),
            as_written: LetsAsWritten::sharing(readings),
            assert!(
            at,
            at.push(match ts.get(dom) {
            at.push(SpineAt::Prf);
            at: (self.at.iter().zip(kept))
            binders.push(binder);
            BlockReason::Chosen => Stuck::Deferred,
            BlockReason::FlexFlex => Stuck::FlexFlex,
            BlockReason::Hole => Stuck::Hole,
            BlockReason::LevelNonUnitary => Stuck::LevelNonUnitary,
            BlockReason::NonLinear => Stuck::NonLinear,
            BlockReason::NotAPattern => Stuck::NonPatternSpine,
            BlockReason::NotInvertible => Stuck::NotInvertible,
            BlockReason::Occurs => Stuck::Occurs,
            BlockReason::OccursUnread => Stuck::OccursUnread,
            BlockReason::PruningTypeIllFormed => Stuck::PruneIllTyped,
            BlockReason::Scope => Stuck::Scope,
            BlockReason::ScopeUnread => Stuck::ScopeUnread,
            BlockReason::StuckElimination => Stuck::StuckElimination,
            BlockReason::TermWaits => Stuck::TermWaits,
            BlockReason::TypeNotKnown => Stuck::TypeNotKnown,
            BlockReason::UnderFace(f) => Stuck::UnderFace(f.clone()),
            BlockReason::UnfoldedSince => Stuck::UnfoldedSince,
            body = match ts.get(body) {
            break;
            c.0 as usize + 1,
            c.0 as usize + 1,
            came_through: std::cell::Cell::new(None),
            checks: 0,
            clauses_read: Vec::new(),
            closed = closed.only(ts, &kept);
            closed = closed.only(ts, &kept);
            cod = rest;
            ConstraintId(u32::try_from(self.constraints.len()).expect("constraint count fits u32"));
            constraints: Vec::new(),
            continue;
            crate::hash::room_in_map(sizes);
            debug_assert_eq!(
            decl_levels,
            defined_order: Vec::new(),
            depth,
            depth: self.depth,
            doms.push((name, dom));
            doms.push((ts.name("ψ"), ts.add(Tm::PrfType(it))));
            doms.push((x, dom));
            dropped: 0,
            e = self.entry(*from);
            e.solved_at = Some(site);
            else {
            else {
            entries: Vec::new(),
            faces.push((place, it, over));
            false => (0..).zip(&levels).take_while(|(l, at)| l == *at).count() as u32,
            false => self.open_level_in(&l),
            for &(p, _) in self.zonk_level(l).summands().1.iter() {
            for &(p, n) in summands {
            for &g in waited_for_by.get(&b).into_iter().flatten() {
            for &h in waited_for_by.get(&g).map_or(&[][..], Vec::as_slice) {
            for (on, _) in self.still_waited_for_by(g) {
            for (on, _) in self.still_waited_for_by(g) {
            for (on, on_levels) in self.still_waited_for_by(g) {
            for c in self.constraints.iter().filter(|c| c.is_waiting()) {
            for inner in found {
            for level in self.read_again.remove(&it).into_iter().flatten() {
            format!(
            format!(
            format!("the `{of}` that {what} was refined to, at its level parameter `{param}`");
            format!("the universe level of {}", o.head)
            format!("the universe level of {}", o.head)
            holes: Default::default(),
            if !(self.held.get(nth)).is_some_and(|it| (it.0, it.1) == (level, value)) {
            if !matches!(e.origin, Origin::Guarded { .. }) || !self.is_open(g) {
            if !parts_done {
            if !seen.insert(t) {
            if !seen.insert(t) {
            if !seen.insert(t) {
            if !seen.insert(t) {
            if !seen_to {
            if *k == 0 { nm } else { format!("({nm} + {k})") }
            if as_written {
            if asked.insert(head) {
            if asked.is_empty() {
            if blocked.last() != Some(&c) {
            if closed(t) || !seen.insert(t) {
            if here {
            if kept[k] && k > first {
            if known.contains_key(&(node, under)) {
            if let MetaStatus::Unsolved { blocked } = &mut self.entries[m.0 as usize].status
            if let Some(&(_, term)) = term {
            if let Some((all, unread)) = head.and_then(|head| self.by_head.get_mut(&head)) {
            if let Some(open) = reading.open {
            if let Some(root) = blank.or(hole) {
            if let Tm::Meta(m) = ts.get(node) {
            if let Tm::Meta(m) = ts.get(t)
            if let Tm::Pi(_, _, rest) = ts.get(node) {
            if matches!(e.origin, Origin::Hole { .. })
            if matches!(e.origin, Origin::Placeholder { .. }) {
            if matches!(e.status, MetaStatus::Dropped) {
            if reading.has_a_head {
            if s.is_none()
            if said && said_otherwise.insert(g) {
            if self.is_level_meta(p) && !levels.contains(&k) {
            if self.is_solved(g) || !seen.insert(g) {
            if sizes.contains_key(&node) {
            if solved { "solved" } else { "open" }
            if src == dst {
            it => it == Tm::CofTop,
            kept[k] = stays(k) || mentioned[k];
            known.insert((node, under), digest_of((kind, own, parts)));
            leading: (0..).zip(&closed.at).take_while(its_own).count() as u32,
            left_out: None,
            let (all, unread) = self.by_head.entry(head).or_default();
            let (constant, summands) = now.summands();
            let (MetaStatus::Unsolved { .. }, Origin::Guarded { .. }) = (&e.status, &e.origin)
            let (MetaStatus::Unsolved { .. }, Origin::Guarded { run, .. }) = (&e.status, &e.origin)
            let (mut blank, mut hole) = (None, None);
            let (mut found, mut levels) = (Vec::new(), Vec::new());
            let (mut inside, mut outward) = (Set::<MetaId>::default(), vec![MetaId(hole as u32)]);
            let (mut todo, mut seen) = (vec![MetaId(hole as u32)], Set::<MetaId>::default());
            let (root, through) = *roots.get(&g).expect("it was given one when it was queued");
            let (slot_type, out_of_scope) = show_slot(st, root_entry);
            let (Tm::Lam(_, b) | Tm::ILam(_, b) | Tm::CLam(_, b) | Tm::LamP(_, b)) = binder else {
            let (x, dom) = doms[k];
            let alike = self.by_reading.get(&digest)?.iter();
            let binder = ts.get(under);
            let blocked = &mut self.levels[(p.0 - self.decl_levels) as usize].2;
            let children = children.map(|(child, binds)| (child, under + binds));
            let children = ts.children_under(node).into_iter();
            let chosen = |c: &ConstraintId| {
            let constraints: Vec<crate::report::ConstraintRef> = self
            let definition = written[level as usize]
            let digest = plain.map_or(digest_of(it), |t| {
            let digest = self.digest((ts, metas), of, &mut digests, &mut None);
            let dom = doms[k].1;
            let g = MetaId(i as u32);
            let g = MetaId(i as u32);
            let guarded = matches!(e.origin, Origin::Guarded { .. });
            let has_a_head = plain.is_some_and(|t| head_of(ts, t, level, 0).is_some());
            let head = head_of(ts, node, depth, under)?;
            let here = match ts.get(t) {
            let holds = |c: &Span| c.start <= span.start && span.end <= c.end;
            let hole = of_holes.metas.get(&MetaId(i as u32)).copied();
            let id = MetaId(i as u32);
            let ids: Vec<_> = new.into_iter().map(|l| ts.level(l)).collect();
            let it = moved(st, it, over, &places, doms.len());
            let k = (p.0.wrapping_sub(self.decl_levels)) as usize;
            let kind = std::mem::discriminant(&ts.get(node));
            let listed_at = |m: Option<MetaId>, c: &Constraint, at: Span| {
            let m = MetaId(m as u32);
            let MetaStatus::Unsolved { blocked } = &e.status else {
            let mut cache = Zonked {
            let mut kids = Vec::new();
            let mut kids = Vec::new();
            let mut levels = |ls: LevelArgs| -> Vec<_> {
            let mut next = raised(Level::constant(0), constant);
            let mut of_a_field = false;
            let mut open = None;
            let mut parts = Vec::new();
            let mut place = 0;
            let mut said = false;
            let mut solved = |l| {
            let nm = names
            let note = match (note, out_of_scope) {
            let note = match root(self, &e.origin) {
            let note = note.or_else(|| of_a_field.then(|| "antt decides the fields of a record or a tuple one by one, and nothing here decides this one. Write the whole record or tuple, or in a proof try `search L`, where `L` is the lemma that you are calling".to_string()));
            let obligation = Obligation {
            let of = (node, under, depth);
            let of = |part: TmId| sizes.get(&part).copied().unwrap_or((0, false));
            let of_a_block = (self.of_a_block.get(&e.origin.site()))
            let origin = &self.entry(m).origin;
            let Origin::Guarded { span, text, .. } = &e.origin else {
            let Origin::Hole { span } = &e.origin else {
            let own = decl.len() + k;
            let own = match ts.get(node) {
            let p = &self.levels[*i].0;
            let parts: Vec<u64> = children.map(|child| known[&child]).collect();
            let place = places[super::termmap::level_if_free(over, under, i)? as usize];
            let put = map_vars_of_a_graph(ts, s, body, &mut |s, under, i| match i.0.cmp(&under) {
            let r = root(self, &e.origin);
            let r: Result<TmId, std::convert::Infallible> =
            let read = self.reading(level).is_some_and(stands);
            let reading = Reading {
            let reading = self.reading(level).expect("it has just been read");
            let root_entry = {
            let sites = out.entry(*span).or_default();
            let size = match ts.get(node) {
            let solved = solved.map(|l| self.zonk_level(l));
            let Some(&m) = found.get(next) else { break };
            let Some(&plain) = terms.get(&level) else {
            let Some((it, _)) = self.at(level).filter(|_| !read) else {
            let stands = |it: Reading| match it.open {
            let state = if self.is_solved(id) {
            let sum = (parts.iter()).fold(1u64, |sum, part| sum.saturating_add(of(*part).0));
            let term = self
            let Tm::Pi(x, dom, rest) = ts.get(cod) else {
            let ty = show_ty(st, e);
            let value = k.value(st, k.lvl().0 - 1 - level);
            let wide = || {
            let x = alike.filter(|l| fit(**l)).min()?;
            lets.push((x, ty, def));
            level_lists: Map::default(),
            level_meta_names: std::cell::RefCell::new(Vec::new()),
            levels.push(level);
            levels: Vec::new(),
            levels_solved: 0,
            levels_solved_order: Vec::new(),
            list_a_let(st, &mut by_node, (level, v), in_a_goal);
            list_a_let(st, &mut self.table, (comes.0, comes.1), true);
            logged == u32::from(solved),
            made < LEVEL_METAS_MOST,
            made.push(std::sync::Arc::from(format!("?ℓ{k}").as_str()));
            made_at: None,
            made_in: self.now,
            match &self.constraints[id.0 as usize].state {
            match fits.iter_mut().find(|fit| fit.2 == m) {
            match o {
            match of_holes.metas.get(&MetaId(i as u32)) {
            match r {
            match self.level_shown(LevelParam(own as u32)) {
            match solved.filter(|l| l.summands().1.iter().all(|(p, _)| !self.is_level_meta(*p))) {
            match ts.get(t) {
            match ts.get(t) {
            match ts.get(t) {
            meta: m,
            name(k),
            name,
            native_ops: Vec::new(),
            next += 1;
            next += usize::from(*k);
            node_sets: std::cell::RefCell::new(Vec::new()),
            None => {
            now = next;
            now: MadeIn::default(),
            numbers: Default::default(),
            o
            of_a_block: Map::default(),
            ops: &self.native_ops,
            origin,
            origin,
            Origin::Guarded { run, .. } => self.waits.get(&run).map(|w| w.posted.as_slice()),
            Origin::Placeholder { .. } | Origin::Implicit { .. } | Origin::Field { .. }
            out.push(StandIn {
            place.push(next);
            placeholders_decided: Vec::new(),
            places[l as usize] = doms.len() as u32;
            pool: &self.node_sets,
            posts: 0,
            proof_fields: &self.proof_fields,
            proof_fields: Vec::new(),
            r = b;
            readings: readings.clone(),
            recycle(self.pool, set);
            return held;
            return LevelShown::Itself;
            return None;
            return None;
            return Some(m);
            return t;
            return t;
            return t;
            return t;
            return t;
            return Vec::from_iter(all.iter().map(|l| text(Some(l)))).join(", ");
            return;
            s,
            self.as_written.add(st.ts, comes, true);
            self.as_written.keep(stay);
            self.assert_the_logs_are_in_step();
            self.by_head.get(&head).filter(|it| it.0 > 0)?;
            self.constraints.len(),
            self.constraints.len(),
            self.dropped += 1;
            self.entries.is_empty(),
            self.entries.iter().map(solved),
            self.entries[m.0 as usize].made_at = Some(Box::new(MadeAt {
            self.held.push(comes);
            self.held.truncate(stay);
            self.is_level_meta(p)
            self.levels.iter().map(|(_, s, _)| s.is_some()),
            self.levels_solved += 1;
            self.levels_solved_order.push(p);
            self.make(st, (all, None));
            self.make(st, first.moves[nth]);
            self.numbers.stands_for_a_hole(m, number);
            self.numbers.stands_for_a_hole(m.0, self.number(twin));
            self.readings.borrow_mut().insert(it, reading);
            self.solved_order.iter().map(|m| m.0 as usize),
            self.solved_order.push(m);
            self.table.leave_from(first.0);
            self.unlist(level);
            self.unlist(level);
            self.waits.entry(g).or_default().posted.push(id);
            self.waits.entry(run).or_default().failed = true;
            self.zonk_in(ts, s, t, &mut cache)
            set: Some(set),
            site: o.site,
            sizes.insert(node, size);
            solution: None,
            solved_at: None,
            solved_except: Some(definitions),
            solved_order: Vec::new(),
            Some(&mut memo),
            Some(&mut super::termmap::NodeMemo::default()),
            Some(_) => ClosedEntry::Defined,
            Some(plainly(ts, s, put))
            Some(ts.add(Tm::Var(Ix((kept as u32).saturating_sub(place + 1) + under))))
            Some(ts.add(Tm::Var(Ix(depth - 1 - x + under))))
            spine: Spine(closed.at),
            SpineAt::Prf => MadeAt::A_PROOF,
            SpineAt::Prf => true,
            SpineAt::Var(l) => *l,
            SpineAt::Var(lvl) => {
            st,
            st.step();
            stack,
            stack_exhausted(self.stack);
            status: MetaStatus::Unsolved {
            still_waiting: None,
            super::derived::free_levels(ts, *t, n, &mut |k| mentioned[k as usize] = true);
            super::derived::free_levels(ts, it, over, &mut |l| place = place.max(l + 1));
            t,
            t,
            tells_what_fits: false,
            theory: cx.k.theory().clone(),
            these.add(st.ts, (level, value, definition), fit(level));
            Tm::App(of, _) | Tm::Proj(of, _) => of,
            Tm::App(u, _) | Tm::Proj(u, _) | Tm::OutS(u) => Some(u),
            Tm::CofEq(r, s) => ts.get(r) == ts.get(s),
            Tm::DataTy(s, _) if frames > 0 => return Some(digest_of((2u8, s, frames))),
            Tm::Def(d, _) if frames > 0 => return Some(digest_of((1u8, d, frames))),
            Tm::Elim(s, _) if frames > 0 => return Some(digest_of((3u8, s, frames))),
            Tm::Ext(..) if frames == 0 => return Some(7),
            Tm::ExtApp(args) => Some(ts.arg(args, 0)),
            Tm::ExtApp(run) => ts.arg(run, 0),
            Tm::Lam(_, body) => antt_text::print::free_indices(ts, body).0.contains(&0),
            Tm::Lam(_, body) if frames == 0 => {
            Tm::Pi(..) if frames == 0 => return Some(6),
            Tm::RecordTy(r, _) if frames > 0 => return Some(digest_of((4u8, r, frames))),
            Tm::RecTy(fields) if frames == 0 => return Some(digest_of((5u8, fields.len()))),
            Tm::The(_, it) if frames == 0 => {
            Tm::Var(i) => Ok(i.0),
            Tm::Var(i) if frames > 0 => {
            todo.extend(kids.into_iter().rev());
            todo.extend(kids.into_iter().rev());
            todo.extend(self.entry(m).solution());
            true => self.leading,
            true => self.open_level_in(&self.zonk_level(&l)),
            ts,
            ts,
            ts.add(match binder {
            ts.each_child(node, &mut |c| parts.push(c));
            ts.each_child(t, &mut |c| kids.push(c));
            ts.each_child(t, &mut |c| kids.push(c));
            ts.each_child(t, &mut |c| stack.push(c));
            ts.each_child(t, &mut |c| stack.push(c));
            ts.each_child(t, &mut |c| todo.push(c));
            ts.level_args(&ids)
            ty_tm = ts.add(Tm::Pi(x, moved(dom, k, place[k]), ty_tm));
            ty_tm,
            ty_tm,
            ty_tm: closed.ty_tm,
            under = b;
            Undetermined::Level(p) => self.describe_level_meta(p),
            Undetermined::Meta(m) => {
            unread.push(level);
            w.stands.push((m, behind));
            waiting -= 1;
            waits: Map::default(),
            while let Origin::Pruned { from, .. }
            while let Some(m) = outward.pop() {
            while let Some(m) = todo.pop() {
            while let Some(t) = todo.pop() {
            whose,
            {
            {
            {
            {
            {
            {
            {
            | Origin::Projected { from, .. } = o
            | Origin::Refined { from, .. }
            |k| format!("?{k}"),
            |k| format!("?ℓ{}", k as u32 + self.decl_levels),
            |o: &Origin| o.reported_under(&self.numbers, head_to_write(o).as_deref());
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if (self.still_waited_for_by(id))
            } else if let Some(&(root, through)) = roots.get(&id) {
            } else if matches!(&e.origin, Origin::Guarded { run, .. } if self.waits.get(run).is_some_and(|w| w.failed))
            } else {
            })
            }));
            });
            });
            });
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
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self,
        &self.by_node
        &self.constraints[c.0 as usize]
        &self.entries[m.0 as usize]
        &self.levels[(p.0 - self.decl_levels) as usize].0
        &self.placeholders_decided
        (!by_node.is_empty()).then_some(NamedLets { by_node, levels })
        (!self.table.is_empty()).then_some(&self.table)
        (antt_text::copy::conjuncts(ts, face).into_iter()).all(|it| match ts.get(it) {
        (doms, cod)
        (it.refined_from, it.stated_by, it.item) = (Some(from), None, None);
        (leading, levels)
        (m, applied)
        (new != old).then(|| {
        (node, under, depth): (TmId, u32, u32),
        (of_holes, those_alone): (&OfHoles, bool),
        (posted.unwrap_or_default().iter()).filter_map(|id| {
        (self.first_undetermined(ts, t, true, Some(true), closed)).is_some()
        (self.first_undetermined_in(ts, t, holes_too)).map(|u| match u {
        (self.held.iter()).map(|it| (it.0, it.1))
        (self.holes)
        (self.native_ops, self.proof_fields) = (ops, proof_fields);
        (self.zonked_size_within(ts, sizes, t, usize::MAX)).expect("no bound was set")
        (t, depth): (TmId, u32),
        (ts, metas): (&Terms, &MetaCxt),
        (ts, metas): (&Terms, &MetaCxt),
        (ty, boundary): (Val, &[Val]),
        )
        )
        );
        );
        );
        );
        );
        );
        );
        );
        .binder_steps()
        .collect();
        .filter(|_| cx.assumed.iter().all(|it| it.1 == 0));
        .iter()
        .map(|(a, k)| {
        // (a binder's type mentions only earlier positions: one pass from the last one down. Every
        // (a chain of solutions adds up its offsets, which can pass what a term may write)
        // (a layer of solutions at a time: two solutions may name one more, and a normal form names it once)
        // (a walk of the term GRAPH, each node once: `t` may be a zonk's output, whose shared
        // (a work list: a term read back from a computed value can be deeper than the stack. `true`: its parts have their sizes)
        // (a λ that names its variable in a call has one type)
        // (all before the first that can go stay, whatever they mention)
        // (every solution is logged once, where it is made: `solve`, `solve_level`)
        // (how many nodes wait on the list for their parts' sizes: a deep term has most of its nodes there, and few in `sizes`)
        // (it recurses only at a metavariable, and checks the stack there: most calls meet none)
        // (marked where that is so of the term itself, then spread to those that wait for it)
        // `t`, beneath the first `src` old binders, moved beneath the first `dst` kept ones
        // `Tm::Meta(m)` is never ?m's zonked body otherwise — that would be the cycle ?m := ?m)
        // a provisional entry: meeting ?m again before it is finished is a cycle (the bare
        // A term that still waits for its type waits, as a rule, on a metavariable that is listed
        // among them, which is why [`Self::only`] keeps `idom`)
        // an obligation's origin for the report; a pruned or split metavariable is decided where
        // application for an omitted implicit or field, the term itself at a `_`
        // Elimination nodes known to stand on a head that is NOT a metavariable, so that the walk to the head is made once per spine:
        // for an open metavariable, the terms that are stood for in which it stands
        // here, or on a hole, which is a goal: it is not listed.
        // old position ↦ new position
        // One that waits on nothing but other such terms is listed, so
        // subterms unfold to a tree exponentially larger than what the zonk built and counted)
        // that none reaches the kernel unsaid.
        // the edit that decides it, read off the (root) origin: the named-argument form at the
        // the function part of the last one, which `map_term` enters first; and all those met, since `memo` cuts the walk short.
        // the one it came from is
        // 𝕀 and 𝔽 binder stays: spine inversion finds the creation branch by a binder's place
        _ => None,
        arity,
        assert!(
        assert!(
        assert!(
        assert_in_step(
        assert_in_step(
        at,
        binders.into_iter().rev().fold(body, |b, binder| {
        blocked: Vec<ConstraintId>,
        body
        c.posted = self.stamp();
        c: Constraint,
        cache.bodies.insert(m, body);
        cache.bodies.insert(m, marker);
        cache: &mut Zonked,
        cache: &mut Zonked,
        cache: &mut Zonked,
        Closed {
        closed.applied(ts, m)
        closed: &Closed,
        closed: &dyn Fn(TmId) -> bool,
        closed: &dyn Fn(TmId) -> bool,
        ClosedDefinition { closed, body }
        cs
        cs.sort_by_key(|c| self.constraints[c.0 as usize].posted);
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        debug_assert!(origin.is_definition());
        debug_assert!(set.is_empty(), "a pooled node set comes back empty");
        debug_assert_eq!(
        debug_assert_eq!(
        debug_assert_eq!(decl.len(), self.decl_levels as usize);
        decl.iter()
        decl_levels: &[String],
        definition: ClosedDefinition,
        depth: n,
        describe: &mut Describes<'_>,
        e
        e.status = MetaStatus::Solved;
        false
        fit: &dyn Fn(u32) -> bool,
        fit: &dyn Fn(u32) -> bool,
        fit: &dyn Fn(u32) -> bool,
        fn root<'a>(mc: &'a MetaCxt, mut o: &'a Origin) -> &'a Origin {
        for &(p, _) in self.zonk_level(l).summands().1 {
        for ((level, ..), head) in self.held.split_off(stay).into_iter().rev() {
        for (hole, e) in self.entries.iter().enumerate() {
        for (i, e) in self.entries.iter().enumerate() {
        for (i, e) in self.entries.iter().enumerate() {
        for (i, e) in self.entries.iter().enumerate() {
        for (i, e) in self.entries.iter().enumerate() {
        for (k, (o, s, blocked)) in self.levels.iter().enumerate() {
        for (level, v) in cx.written_lets(st).into_iter().filter(|it| fit(it.0)) {
        for (level, value) in cx.written_lets(st) {
        for (m, e) in self.entries.iter().enumerate() {
        for (nth, &(level, definition)) in lets.iter().enumerate().skip(same) {
        for _ in 0..e.arity {
        for _ in 0..e.arity {
        for _ in 0..self.arity {
        for it in antt_text::copy::conjuncts(ts, face).into_iter().rev() {
        for it in since {
        for k in (0..self.arity).rev().filter(|k| kept[*k]) {
        for k in (first..self.arity).rev() {
        for k in 0..self.levels.len() {
        for k in kept {
        for k in made.len()..self.levels.len() {
        for level in unread {
        for m in on {
        for nth in self.moves.len()..moves {
        for p in on {
        for t in std::iter::once(&cod).chain(more) {
        format!("({})", parts.join(" ⊔ "))
        format!("{} ({})", l.name, l.whose)
        found
        frames += 1;
        g: MetaId,
        Guard(self.checks)
        head_to_write: &dyn Fn(&Origin) -> Option<String>,
        held
        holes_too: bool,
        holes_too: bool,
        holes_too: bool,
        id
        id
        if !(0..args.len()).any(|i| ts.with_level(ts.level_arg_id(args, i), names_one)) {
        if !seen.insert(t) {
        if !self.is_level_meta(p) || self.level_solution(p).is_none() {
        if !std::thread::panicking() {
        if blank {
        if e.solution.replace(solution).is_none() {
        if e.solved_at.is_none() {
        if l == n {
        if let ClosedEntry::Bound(name, dom) = entry {
        if let MetaStatus::Unsolved { .. } = status {
        if let Origin::Guarded { run, .. } = self.entry(m).origin {
        if let Origin::Hole { span } = self.entries[m as usize].origin
        if let Some(&held) = self.any_metavariable_held.borrow().get(&t) {
        if let Some(&t) = cache.bodies.get(&m) {
        if let Some(alike) = digest.and_then(|it| self.by_reading.get_mut(&it)) {
        if let Some(all) = self.level_lists.get(&o.site) {
        if let Some(comes) = comes {
        if let Some(first) = self.held.get(stay) {
        if let Some(g) = c.guard {
        if let Some(head) = head {
        if let Some(kept) = (cx.but_left_behind()).and_then(|seed| closed.kept(ts, &seed, &[])) {
        if let Some(kept) = closed.kept(ts, seed, &Vec::from_iter(named)) {
        if let Some(set) = self.set.take() {
        if let Some(Some(fits)) = fits.as_deref_mut() {
        if let Tm::Meta(m) = ts.get(t) {
        if m.0 as usize + 1 == self.entries.len() && !self.is_hole(m) {
        if seed.iter().all(|kept| *kept) {
        if self.held.is_empty() {
        if self.held.len() > all {
        if self.levels[(p.0 - self.decl_levels) as usize]
        if self.levels_solved_order.is_empty() && self.solved_order.is_empty() {
        if self.levels_solved_order.is_empty() && self.solved_order.is_empty() {
        if self.levels_solved_order.is_empty() {
        if self.stack.exhausted() {
        if w.stands.is_empty() {
        in_a_goal: bool,
        it.head =
        item_to_write: &dyn Fn(HeadItem) -> Option<String>,
        k: &KCxt,
        kept.contains(&false).then_some(kept)
        known: &mut Map<(TmId, u32), u64>,
        known[&of]
        l.summands()
        let (all, same) = (lets.len(), same.min(self.held.len()));
        let (applied, at): (_, std::rc::Rc<[u32]>) =
        let (doms, cod) = self.peeled(ts);
        let (doms, cod) = self.peeled(ts);
        let (level, _, definition) = it;
        let (mut by_node, mut levels) = (Lets::default(), Vec::new());
        let (mut digests, mut asked, mut rests) = (Map::default(), Set::new(), Set::new());
        let (mut found, mut todo) = (Vec::new(), vec![m]);
        let (mut stack, mut seen) = (vec![t], self.node_set());
        let (solved, levels) = (&metas.solved_order, &metas.levels_solved_order);
        let (ts, mut closed) = (st.ts, close_over(cx, st, ty, &self.defined_order));
        let (ts, mut closed) = (st.ts, close_over(cx, st, ty, &self.defined_order));
        let [of, param] = [&it.head, &it.param].map(|it| crate::names::shown(it).into_owned());
        let again = |(p, ..): &(LevelOrigin, _, _)| p.param == block[0].0.param;
        let any_level = !self.levels_solved_order.is_empty();
        let begin = (0..k).rev().take_while(together).last().unwrap_or(k);
        let blank = matches!(
        let block = &self.levels[begin..end];
        let body = self.zonked_solution_body(ts, st, m, cache);
        let closed = Closed {
        let ClosedDefinition { closed, body } = definition;
        let decided_by = |o: &Origin, slot_type: Shown| -> Vec<Edit> {
        let depth = self.depth;
        let depth = under + lets.len() as u32;
        let describe_origin =
        let digest = self.listed.remove(&level);
        let e = &mut self.entries[m.0 as usize];
        let e = &mut self.entries[m.0 as usize];
        let e = self.entry(m);
        let e = self.entry(m);
        let eliminated_by = |t: &TmId| match ts.get(*t) {
        let end = (k..self.levels.len()).take_while(together).count() + k;
        let entry = known.unwrap_or_else(|| match cx.k.definition(st, l) {
        let first = (0..self.arity).find(|k| !stays(*k))?;
        let first = (self.holes).partition_point(|(at, _)| at.start < span.start);
        let head = head_of(ts, definition, level, 0).filter(|_| may_be_named && typed());
        let held = self.any_metavariable_stands_in(ts, t);
        let how = crate::values::read::How {
        let id =
        let id = self.push_constraint(c);
        let it = &mut self.levels[(p.0 - self.decl_levels) as usize].0;
        let its_own = |(l, at): &(u32, &SpineAt)| **at == SpineAt::Var(*l);
        let key = |a: &TmId| match ts.get(*a) {
        let known = step.and_then(|it| it.closed.get().copied());
        let l = self.level_meta_legend(p);
        let leading = match gone.is_empty() {
        let level = |at: &SpineAt| match at {
        let level = |l: Level| l.summands().1.iter().any(|&(p, _)| self.is_level_meta(p));
        let levels = (self.made_at.iter()).flat_map(|made| (0..).zip(made.at.iter().copied()));
        let levels = Vec::from_iter(levels.filter(|it| !gone.contains(&it.0)).map(|it| it.1));
        let m = MetaId(self.entries.len() as u32);
        let m = self.entries.len() as u32 - 1;
        let m = self.left_out.filter(|_| m == LEFT_OUT).unwrap_or(m);
        let m = self.push_closed(cx, st, &closed, origin);
        let m = self.push_closed(cx, st, &closed, origin);
        let m = self.push_closed(cx, st, &closed, Origin::Hole { span });
        let made = u32::try_from(self.levels.len()).expect("level metavariable count fits u32");
        let marker = ts.add(Tm::Meta(m));
        let moved = |t: TmId, src: usize, dst: usize| -> TmId {
        let mut binders = Vec::with_capacity(e.arity as usize);
        let mut body = self.zonk_in(ts, st, solution, cache);
        let mut cod = self.ty_tm;
        let mut doms = Vec::with_capacity(self.arity);
        let mut fits = self.still_waiting.as_ref().map(|s| s.fits.borrow_mut());
        let mut kept = vec![true; self.arity];
        let mut made = self.level_meta_names.borrow_mut();
        let mut memo = super::termmap::NodeMemo::default();
        let mut mentioned = vec![false; self.arity];
        let mut names = self.level_names(decl);
        let mut next = 0usize;
        let mut next = found.len();
        let mut next = std::collections::VecDeque::new();
        let mut note = |l: &Level| {
        let mut note = |l: Level| self.open_in_level(&l, levels);
        let mut now = l.clone();
        let mut open = Vec::new();
        let mut out = Vec::new();
        let mut out = Vec::new();
        let mut out: Map<Span, Vec<Span>> = Map::default();
        let mut place = Vec::with_capacity(self.arity);
        let mut rigid_next = None;
        let mut rigid_spine = self.node_set();
        let mut roots: Map<MetaId, (MetaId, u32)> = Map::default();
        let mut said_otherwise: Set<MetaId> = Set::default();
        let mut seen = self.node_set();
        let mut seen = self.node_set();
        let mut seen = self.node_set();
        let mut seen = self.node_set();
        let mut seen = self.node_set();
        let mut seen: Set<MetaId> = Set::default();
        let mut spread = Vec::new();
        let mut stack = vec![t];
        let mut stands_in: Map<MetaId, Vec<MetaId>> = Map::default();
        let mut terms: Map<u32, Option<TmId>> = Map::default();
        let mut these = LetsAsWritten::sharing(&cx.postponed.readings);
        let mut todo = vec![t];
        let mut todo = vec![t];
        let mut todo = vec![t];
        let mut todo = vec![t];
        let mut ty_tm = moved(cod, self.arity, next);
        let mut under = e.solution().expect("solved");
        let mut waited_for_by: Map<MetaId, Vec<MetaId>> = Map::default();
        let mut waited_for_by: Map<MetaId, Vec<MetaId>> = Map::default();
        let mut waiting = 0;
        let mut work = vec![(of, false)];
        let mut work = vec![(t, false)];
        let n = self.arity as u32;
        let name = format!("?ℓ{}", p.0 - self.decl_levels);
        let named = boundary
        let names: Vec<String> = decl_levels
        let names_one = |l: &Level| l.summands().1.iter().any(|it| solved(it.0));
        let new: Vec<Level> = old.iter().map(|l| self.zonk_level(l)).collect();
        let nth = self.held.binary_search_by_key(&level, |it| it.0.0);
        let o = &self.levels[(p.0 - self.decl_levels) as usize].0;
        let o = &self.levels[k].0;
        let of = (node, under);
        let old: Vec<Level> = (0..args.len()).map(|i| ts.level_arg(args, i)).collect();
        let open = self.entries.len() - self.solved_order.len() - self.dropped;
        let open_in = |l: Level| match levels_through? {
        let open_levels = self.levels.len() - self.levels_solved_order.len();
        let origin = &mut self.levels[(p.0 - self.decl_levels) as usize].0;
        let Origin::Guarded { run, .. } = self.entry(m).origin else {
        let posted = match self.entry(g).origin {
        let raised = |l: Level, n: u64| {
        let roots = self.roots_of_what_waits();
        let run = (block.iter().skip(1).position(again)).map_or(block.len(), |i| i + 1);
        let set = self.node_sets.borrow_mut().pop().unwrap_or_default();
        let shown = block
        let shown = shown.map(|(_, solved, _)| text(solved.as_ref()));
        let since = (terms.map(|m| Undetermined::Meta(*m)))
        let solution = e.solution().expect("solved");
        let solution = |p| {
        let solved = |e: &MetaEntry| matches!(e.status, MetaStatus::Solved);
        let solved = |p| self.is_level_meta(p) && self.level_solution(p).is_some();
        let status = &mut self.entries[m.0 as usize].status;
        let stays = |k: usize| match self.at[k] {
        let step = steps.as_ref().map(|all| all[l as usize]);
        let terms = solved[self.solved.0..].iter();
        let text = |solved: Option<&Level>| {
        let together = |i: &usize| {
        let typed = || match ts.get(definition) {
        let unread = self.by_head[&head].1.clone();
        let w = self.waits.entry(run).or_default();
        let weaken = |st: &mut S, a: TmId| super::termmap::shift(ts, st, a, depth);
        let what = self.entry(m).origin.describe();
        let whose = if o.written_as_a_blank && o.head.is_empty() {
        let written = cx.as_elaborated();
        let written_out = super::termmap::visiting_at_most(self.stack, super::SHOWN_STEPS, |s| {
        lets: &[(u32, TmId)],
        LetsAsWritten {
        LevelLegend {
        LevelParam(self.decl_levels + made)
        levels_through: Option<bool>,
        Lifted {
        LiveLets {
        loop {
        m
        m: MetaId,
        m: MetaId,
        match (hole, written) {
        match self {
        match self.zonk_level(&Level::param(p, 0)).summands() {
        matches!(self.entry(m).origin, Origin::Guarded { .. })
        matches!(self.entry(m).origin, Origin::Guarded { .. })
        matches!(self.entry(m).origin, Origin::Hole { .. })
        matches!(self.entry(m).status, MetaStatus::Solved)
        matches!(self.entry(m).status, MetaStatus::Unsolved { .. })
        MetaCxt {
        metas: &MetaCxt,
        most: usize,
        names
        None
        now
        nth.ok().map(|nth| self.held[nth])
        on: &[MetaId],
        on_levels: &[LevelParam],
        open + open_levels
        open.is_empty()
        open: &mut Option<Undetermined>,
        origin: Origin,
        origin: Origin,
        origin: Origin,
        out
        out
        out
        p.0 >= self.decl_levels && ((p.0 - self.decl_levels) as usize) < self.levels.len()
        p: LevelParam,
        parts.pop().unwrap()
        parts.push(n.to_string());
        pool.borrow_mut().push(set);
        PooledNodeSet {
        PutIn(arguments.iter().map(key).collect())
        r = match (fr, ts.get(r)) {
        roots
        s: &mut S,
        same: usize,
        seed: &[bool],
        self
        self
        self
        self.any_metavariable_held.borrow_mut().insert(t, held);
        self.at.iter().map(level).collect()
        self.block_levels_newest(id, on_levels);
        self.block_newest(id, on);
        self.by_head.entry(head).or_default().1.clear();
        self.checks += 1;
        self.clauses_read.push(span);
        self.constraints.push(c);
        self.constraints[c.0 as usize].guard = Some(run);
        self.defined_order.push(m);
        self.dropped -= usize::from(matches!(e.status, MetaStatus::Dropped));
        self.entries.len()
        self.entries.push(MetaEntry {
        self.first_undetermined(ts, t, holes_too, Some(false), &|_| false)
        self.first_undetermined(ts, t, holes_too, Some(true), &|_| false)
        self.held.push((it, head));
        self.holes
        self.holes = holes;
        self.is_a_definition_from_now(m);
        self.level_meta_legend_under(p, None)
        self.levels
        self.levels.binary_search(&level).is_ok()
        self.levels.len() > self.levels_solved_order.len()
        self.levels.push((origin, None, Vec::new()));
        self.levels_in(ts, t, found, false);
        self.levels_in(ts, t, found, true);
        self.moves.len()
        self.moves.push((stay, comes));
        self.now.tree = tree;
        self.number_the_last();
        self.numbers = antt_text::print::MetaNumbers::over(holes.len() as u32);
        self.numbers.clone()
        self.numbers.of(m.0)
        self.numbers.shown(m.0)
        self.open_in(ts, ts.add(Tm::Meta(m)), &mut open, &mut Vec::new());
        self.peeled(ts).1
        self.posts
        self.posts += 1;
        self.read(by, unread.clone());
        self.readings.borrow().get(&self.at(level)?.0).copied()
        self.set.as_mut().expect("present until dropped")
        self.set.as_ref().expect("present until dropped")
        self.solution
        self.solve(st, m, body);
        self.solved = (solved.len(), levels.len());
        self.solved_order.len() + self.levels_solved_order.len()
        self.still_waiting = Some(sink);
        self.tells_what_fits = sink.fits.borrow().is_some();
        self.ty_tm
        self.unsolved_count() == 0
        self.unsolved_count() > 0
        self.zonk_in(ts, st, t, &mut Zonked::default())
        self.zonk_levels_counted_by(ts, &mut super::termmap::Uncounted::in_a_task(self.stack), t)
        set.clear();
        show_slot: &mut dyn FnMut(&mut Reader<'_, '_>, &MetaEntry) -> Slot,
        show_ty: &mut dyn FnMut(&mut Reader<'_, '_>, &MetaEntry) -> crate::report::Shown,
        shown.collect::<Vec<_>>().join(", ")
        sizes: &mut Map<TmId, (u64, bool)>,
        sizes: &mut Map<TmId, (u64, bool)>,
        Some(sizes.get(&t).map_or(0, |size| size.0))
        span: Span,
        Spine(self.at.clone()).apply(ts, ts.add(Tm::Meta(m)), depth)
        st.declare(m, closed.ty_tm);
        st.quote_as_a_graph(Q::new(over), v, how)
        st.solve(m, solution);
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut S,
        st: &mut S,
        st: &mut S,
        st: &Reader<'_, '_>,
        stack.check_thread();
        step.inspect(|it| _ = it.closed.set(entry));
        super::Natives {
        super::termmap::map_nodes_of_a_graph(ts, st, t, false, &mut |_, under, node| {
        super::termmap::map_term(
        super::termmap::map_term(
        super::termmap::map_vars_of_a_graph(ts, st, t, &mut |_, under, i| {
        t = match ts.get(t) {
        t: TmId,
        t: TmId,
        t: TmId,
        t: TmId,
        t: TmId,
        t: TmId,
        t: TmId,
        t: TmId,
        these
        these.solved = (metas.solved_order.len(), metas.levels_solved_order.len());
        Tm::Let(_, _, it, body) => {
        Tm::The(_, it) => Some(plainly(ts, s, it)),
        ts.each_child(t, &mut |c| work.push(c));
        ts: &Terms,
        ts: &Terms,
        ts: &Terms,
        ts: &Terms,
        ts: &Terms,
        ts: &Terms,
        ts: &Terms,
        ts: &Terms,
        ts: &Terms,
        ts: &Terms,
        ty: Val,
        ty_tm: (doms.iter().rev()).fold(cod, |t, &(x, dom)| ts.add(Tm::Pi(x, dom, t))),
        under_goals: &mut Vec<(Span, Unsolved)>,
        use crate::report::Stuck;
        use crate::report::{Edit, Obligation, Origin as ROrigin, OriginKind, Shown};
        w.posted.push(c);
        while let Origin::Pruned { from, .. }
        while let Some(&level) = todo.last() {
        while let Some(((node, under), seen_to)) = work.pop() {
        while let Some((_, it, over)) = faces.next_if(|it| it.0 == l) {
        while let Some((node, parts_done)) = work.pop() {
        while let Some(b) = spread.pop() {
        while let Some(g) = next.pop_front() {
        while let Some(g) = todo.pop() {
        while let Some(t) = stack.pop() {
        while let Some(t) = stack.pop() {
        while let Some(t) = todo.pop() {
        while let Some(t) = todo.pop() {
        while let Some(t) = todo.pop() {
        while let Tm::Let(x, ty, def, b) = ts.get(r) {
        while now.summands().1.iter().any(|it| solution(it.0).is_some()) {
        written: Option<String>,
        written_out.unwrap_or_else(|| self.zonk_levels_to_show(ts, t))
        {
        {
        {
        | Origin::Projected { from, .. } = &e.origin
        | Origin::Refined { from, .. }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if let Some(con) = &o.stated_by {
        } else if o.of_the_hole.is_some() {
        } else if o.param.is_empty() {
        } else if o.refined_from.is_some() {
        } else {
        })
        })
        })
        })
        })
        })
        })
        })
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
    #[inline(always)]
    (faces.as_chunks().0.iter()).find_map(|&[face, branch]| holds(face).then_some(branch))
    (lets.into_iter().rev()).fold(r, |r, (x, ty, def)| ts.add(Tm::Let(x, ty, def, r)))
    ) -> (MetaId, TmId) {
    ) -> bool {
    ) -> ConstraintId {
    ) -> impl Iterator<Item = (&Vec<MetaId>, &Vec<LevelParam>)> {
    ) -> LetsAsWritten {
    ) -> LevelLegend {
    ) -> Lifted {
    ) -> MetaId {
    ) -> Option<NamedLets> {
    ) -> Option<u64> {
    ) -> Option<Undetermined> {
    ) -> Option<Undetermined> {
    ) -> Option<Undetermined> {
    ) -> TmId {
    ) -> TmId {
    ) -> TmId {
    ) -> TmId {
    ) -> TmId {
    ) -> TmId {
    ) -> u64 {
    ) -> u64 {
    ) -> Vec<Unsolved> {
    ) {
    // (each right after the last variable that it mentions)
    // ---- constraints ----
    // ---- level metavariables (spec §5.5) ----
    // ---- terms that wait for their types (spec §5.3) ----
    // ---- the horizon (spec §5.7) ----
    ///
    ///
    ///
    /// "?ℓN (the level argument {ℓ} of `f`)" for a level metavariable of this declaration.
    /// ([`MetaCxt::note_solved_at`]): for a message that shows a placeholder's decided value
    /// ([`Origin::ConType`]): that constructor — there is no level-argument list to write for it
    /// ([`Origin::Guarded`]).
    /// ([`Origin::Guarded`]): re-run when that term is let through
    /// ([`Origin::Refined`]): that metavariable — the level is reported as a part of it, decided
    /// ([`Self::level_shown`]). Builds a new table on each call, so use it for messages only.
    /// (`node_sets`): returned to it, emptied but keeping its room, when the guard drops. Walks
    /// (`termmap::instantiate_a_graph`)
    /// (`termmap::instantiate`; EZ's `zonk`), the arguments and `t` themselves zonked — the
    /// (a constructor takes none), so it is reported with the remedy of its other parts
    /// (the comparison's own place can be the hole itself: a composition's is its tube, a case's its body), unordered, with repeats. And so on
    /// [`Cx::place_in_a_leaf`]
    /// [`MadeAt::at`]
    /// [`MetaCxt::zonked_solution_body`]
    /// [`MetaEntry::leading`] and [`MadeAt::at`] once the telescope's entries `gone` are removed.
    /// [`Self::block_newest`] for level metavariables.
    /// [`Self::first_undetermined_in`] as a message names it: "?3 (the implicit argument {A} of
    /// [`Self::first_undetermined_in`] for a term that has not been zonked, such as a value just read back: a solved level metavariable is read through to
    /// [`Self::holds_any_metavariable`], by a walk of `t`'s graph.
    /// [`Self::level_meta_legend`]; `written`: how the text writes the item whose level argument it is.
    /// [`Self::level_names`] for a text printed AS RECORDED, its levels not substituted: a level
    /// [`Self::unsolved_in`] for LEVEL metavariables: appends to `found`, skipping any already in
    /// [`Self::zonk_to_show`] of a term that a refusal of the kernel shows. The kernel is asked about terms in which solved metavariables stay folded, a `where` function's
    /// [`Self::zonked_size`] with a bound: it gives up, with `None`, rather than take up more than `most` nodes, counting those already in
    /// `?2 a b c d e`: the function of an application that the kernel refuses. Everywhere else a solved metavariable stands at all its own arguments or at none, which is asserted.
    /// `?m` applied to the telescope, in the context it was closed over.
    /// `?ℓ1 := ?ℓ0` shows, and lists, `?ℓ0`), in the term's child order.
    /// `args` with the solved level metavariables substituted; `None` if that changes nothing.
    /// `cs` in the order they were posted or last re-blocked.
    /// `f`)", "?ℓ0 (the level argument {ℓ} of `f`)".
    /// `fit` says yes of its level. But not the rest of a function type after an arrow: `N → N → N` does not become `N → T`. No step is counted.
    /// `holes`: the holes of the text of the top-level group that this task elaborates a part of. They have the first numbers in what is shown, and every other metavariable a
    /// `l` with solved level metavariables substituted (transitively).
    /// `let`'s value, are written from the `let`'s variable too.
    /// `m` as it is shown: `?3`.
    /// `m`, if it is the last that was made, stands for what `twin` stands for, and is shown as that.
    /// `m`, whose origin says so ([`Origin::is_definition`]), is noted as a definition made in the task.
    /// `p` is a level of the data type to which `from`, which is `what`, was refined.
    /// `p` is the level of the universe at which `m` stands for a type.
    /// `POOLED_SET_MAX_CAPACITY` is dropped rather than kept, since clearing costs capacity.
    /// `sizes`. The walk takes time and memory in proportion to the graph, no step counts it, and a graph can hold tens of millions of nodes.
    /// `solution`: a closed term, a λ for each entry of the telescope.
    /// `stack`: the calling thread's budget. Panics if it was measured on another thread. A term too deep
    /// `t` is a read-back that kept these, alone among solved metavariables, as metavariables.
    /// `t`, a term over `depth` variables that was read back in this context, with each part that has a head and is the definition of a `let` written as that `let`'s variable, if
    /// `unify::invert` finds the solution forced; a proof application, a projection it could not η-split the metavariable for — one after an
    /// `⊔` over a level metavariable, an inequation, or an offset only a later solution can raise
    /// a `mutual` block's task, between its members)
    /// a blank in it that was open, but not a hole
    /// A ceiling on the size, as a tree, of [`Self::zonk_to_show`] of `t`. The zonk walks a shared part once for each mention, so that size, and not
    /// A comparison need not wait in the list of each hole that it hangs on. The face check of a case that matches further compares a stuck eliminator, with the
    /// A comparison that it waited for has failed: it is never let through.
    /// A digest of the tree of a node under so many binders of a term over `depth` variables, binders' names apart, in which a `let`'s variable counts as its definition. The `let`s that it
    /// a face of the metavariable's own cube does not determine its interior (principle 5)
    /// A fresh level metavariable.
    /// A hole. `seed`: the levels that its telescope keeps, beside what its type or `boundary` names.
    /// a huge tree: whatever walks it counts its steps or remembers the nodes that it has met.
    /// A LEVEL is looked at as it is written, with nothing substituted: one that is solved to another that is open counts as determined. So this is for a
    /// A level metavariable of this declaration as a message's legend says it.
    /// A run of its own that is no `check` of a written term: one `fit`'s comparison of two types, or a composition's agreement
    /// a side is an elimination or composition that cannot compute until a metavariable it is
    /// a side is, or the solution would reach through, a term that waits for its type
    /// a solved level metavariable through, but writes it as it finds it, and a reader is to see the solution. Not counted in steps: the walk has a memo, so it is bounded by
    /// a variable of the spine occurs twice; pruning is not attempted (step 5)
    /// Adds `terms` to what [`WhatWaits::fits`] holds of the blank `m`. It is called at each horizon, so a list may hold a term twice.
    /// along a metavariable-headed line or of a metavariable-headed value at a data sort, a
    /// among them, and writes them as it finds them: `P (?0 k)` for `P (w k)`, which antt reads as a blank. A reader is to see the solutions, as in every other
    /// an elimination of the metavariable the unifier does not invert (an eliminator frame, unless
    /// An empty visited-node set for one walk of a term graph, from the scratch stack
    /// An entry has just been made. If it stands for a hole of the text, that is noted.
    /// an entry of Γ was left out, the entry is a proof `*`, or nothing was noted (a pruned metavariable: 0)
    /// and each binder the codomain, one of `more` (types beneath the same telescope) or a kept
    /// and is not returned; `those_alone`: no other is told. `decl_levels`: the declaration's level names.
    /// and place, and the runs may abut: so the block around `k` is cut where its first parameter comes again, and the list is the
    /// another unsolved metavariable (a rigid occurrence is a failure, not this)
    /// another unsolved metavariable (a rigid occurrence is a failure, not this)
    /// answers with the blank or hole that the term waits for. It puts `?g` here, because `?g` is
    /// Appends to `found` each unsolved metavariable that `t` reaches, through the solutions of the solved ones, and to `levels` each unsolved level
    /// Appends to `found`, skipping any already in it, each of [`Self::decided_placeholders`]
    /// Appends to `found`, skipping any already in it, each unsolved metavariable of `t`, in the
    /// Appends to `levels` each unsolved level metavariable of `l`, through the solutions of the solved ones, by its place in [`Self::levels`].
    /// are (the caller has reported them). Counted against the task's step budget, a step per
    /// asks this, not `!is_solved`, which is true of a dropped one too.
    /// binder's type and no codomain mentions a position left out).
    /// binder's type mentions. `None` when all stay. Decided on the terms: nothing is read back.
    /// breach at any moment before still shows here. (A check at each asking would take time by the square of the metavariables, which no step counts.)
    /// but only beneath a position conversion does not read (a type there has one element up to η)
    /// by [`Reading::digest`]: the levels of the `let`s that may be named for a term with this digest
    /// by [`Reading::open`]: the levels that are to be read again once it is solved. (Another `let` may stand at one by then, which is then only looked at again.)
    /// by head: how many of `held` have it, and the levels of those whose definitions are to be read
    /// by the place of a constructor that has left a parameter of a block open, the name of its type, and its own if it is written by its whole path
    /// by the place of a head, the level arguments that it leaves out
    /// by which numbers the entries are shown: kept up as they are made ([`Self::number_the_last`])
    /// By which numbers the metavariables are shown. What is handed out goes on learning of the holes that this task comes to.
    /// cap, its fourth child, after its tubes.
    /// changes under its id, and no term holds a level metavariable's number before that level metavariable is made.
    /// comparisons were run again; or it waits only for terms that wait for one another.
    /// comparisons.
    /// context ends, in every build. No solution is taken back and neither a log nor a list is ever cut, so a
    /// counted: it goes twice through the declaration's metavariables, and at most twice through
    /// declaration runs thousands of such walks, and growing a fresh hash set through its first
    /// did and have been let through, in the order in which they were set aside. No step is
    /// doublings was half of what they cost (13 M insertions on a math library,
    /// Each log holds what is solved, once, and nothing else: what [`Self::unsolved_count`] rests on. Run once, where the
    /// each move so far: how many of `held` stayed, and the one that came
    /// each one `t` writes that is open or was solved to a compound level; one solved to another
    /// eliminations above it (applications, projections, extension applications, `out_s`)
    /// Enters what was closed over `cx`, as a metavariable solved on the spot. Returns the metavariable and how to
    /// entries (not its `let`s) interleaved with the branch's hypotheses as proof binders,
    /// Every comparison has held, and the metavariable is solved by the term.
    /// every constraint that was posted with this run's number, re-run since or not
    /// every kernel question and formatted every name anew)
    /// Every metavariable and level metavariable still unsolved (holes apart — they are goals),
    /// every solved level metavariable is substituted in `Type ℓ` and in level-argument lists.
    /// Every term of this declaration that waits for its type, and with `let_through_too` those that
    /// extension application, or at a type not yet a record), or a candidate whose boundary/type
    /// failure — a value may exist — and nothing to solve by (§5.3)
    /// filled, and it is no obligation of its own (`head` and `param` are unused). Not for a level of a type that a hole was refined
    /// for (level solutions are never retracted, so substitution at an equal count is the same
    /// for a level of the type a CONSTRUCTOR stated for itself where no type was expected
    /// For a recursion over a term where no store is in hand: below the budget's floor the task is
    /// For a term that [`Self::holds_any_metavariable`] has been asked about, its answer.
    /// for each entry of the telescope: the level of the context's variable, or [`MadeAt::A_PROOF`]
    /// For each hole, by where it is written: the places of the source texts whose comparisons still
    /// For each unsolved term that waits: a blank, else a hole, that it waits for, itself or through
    /// for it is refused by unwinding, which only a kernel task's boundary catches, so make the context
    /// for the level of the universe at which a hole stands for a type (spec §4.7): that hole. The level is decided where the hole is
    /// for the report: `show_ty` prints a metavariable's closed type, `show_slot` the type UNDER
    /// for the universe level of a constituent of the type a type metavariable was refined to
    /// function)
    /// gone along once, however long the chain; a ring of terms that wait for one another does no
    /// half their instructions in regrowth). A small stack, because walks nest (a scan
    /// harm; and one that is in no answer waits for nothing that can be named.
    /// holes in its methods, with a neighbor's case that is stood for: it waits for that term alone. So two more things count. What waits for a term that is stood for
    /// holes, breadth first: a term that waits for one directly has it at no remove; then whatever
    /// how many `check`s have been entered
    /// how many constraints have been posted or re-blocked in place ([`MetaCxt::stamp`])
    /// how many level metavariables are solved: the "generation" a substituted term is valid
    /// How many metavariables and level metavariables are unsolved (holes included). It walks
    /// How many metavariables and level metavariables have been solved.
    /// how many metavariables are [`MetaStatus::Dropped`]
    /// How many moves have been made.
    /// how many of the spine's first entries are known to be Γ's first variables, each at its own level: past them
    /// how much of `solved_order` and `levels_solved_order` has been held against `read_again`
    /// in a chain of them.)
    /// in the header of a `module _` round the declaration, whose telescope each declaration's task elaborates: as a context of its own,
    /// inside a task.
    /// is none, no message looks for one ([`Self::decided_placeholders_in`])
    /// is not always a term the checker re-infers — a codomain under a disjunctive hypothesis
    /// it
    /// it comes of a tactic's choice, which decides nothing outside the call
    /// it meets a hole's placeholder, which is never solved: recorded for the goal's report and
    /// It waits for universe levels alone.
    /// It waits, and nothing that it waits for can be named: the elaboration ended before its
    /// It waits. `root`: a blank, an implicit argument or a hole that it waits for, directly or
    /// it, each one still open in the levels `t` writes (a universe's, a level argument's) once
    /// its level metavariables' (`?ℓk`), for printing (each `?ℓk` made once and shared from then on).
    /// its own `?ℓN`: it is unsolved, or solved to a compound level (`ℓ ⊔ ?ℓ2`, `?ℓ0 + 1`), whose
    /// its solution too.
    /// its telescope (what goes where the metavariable stands, by the telescope's names), with a sentence on the variables in it that the text there cannot write, if there are any; `describe` renders a blocked constraint. Empty means the declaration's terms can be zonked and given to the
    /// Keeps the first `stay` of `held`, then adds `comes`.
    /// Keeps the first `stay`.
    /// kept between walks instead of made and grown anew for each ([`MetaCxt::node_set`]): a
    /// kernel. (All three renderers are handed the task's store: printing a type zonks it, and
    /// level metavariables. Nothing if `g` stands for no term. (Read off the run's own list: to go
    /// level) go unless something kept mentions them: `seed`'s, every `𝕀`, `𝔽` and proof binder,
    /// likewise for an occurrence of the metavariable being solved
    /// listed by the clause in which the hole is written ([`Self::a_clause_is_read`]), and it is listed under every such hole.
    /// lowest first
    /// lowest first
    /// lowest first, each with its definition's head ([`head_of`]) if the `let` may be named
    /// made by a try of a check that was then dropped, and still open at that moment. No term, type,
    /// Makes the moves that `first` made before it had made `moves`, from where this table stands: so it holds the `let`s of `k`, which `first` held then.
    /// may nest; each gets its own.
    /// message. Not counted in the task's steps: whoever words a refusal holds no store. Putting arguments into solutions makes new nodes, so the walk has a bound of its own,
    /// metavariable gets that as its name; one solved to a compound level keeps its own
    /// metavariable is solved), so no η rule applies yet
    /// metavariable it waits on (`push_constraint` + `block_newest` + `block_levels_newest`).
    /// metavariable solved since to a constant, a level parameter or another open level
    /// metavariable that the nodes on the way write, likewise, by its place in [`Self::levels`]. (A walk of the term GRAPH, each node
    /// metavariable's telescope keeps folded ([`Self::fresh`])
    /// metavariable. It walks nothing.
    /// metavariables likewise.
    /// metavariables solved later). A cycle among
    /// metavariables.
    /// more is unfolded here than where the metavariable was made (inside an `unfold … in` that it was made outside of, spec
    /// more than once (once in each branch of a cofibration) has the places of all its metavariables.
    /// Moves to the context `k`, whose written `let`s are `lets`, by level and definition, lowest first. The first `same` are known to stand as they stood at the last move.
    /// names have been read. `open` is set if a blank is open in a node that is not yet `known`.
    /// No report lists `m` as open.
    /// No type annotation is introduced (a metavariable's closed type, read back from a value,
    /// node visited (`termmap`): the zonk of a chain of solutions is as large as its unfolding.
    /// none of which the checker infers under an elimination; and
    /// nothing.
    /// number past theirs (`antt_text::print::MetaNumbers`).
    /// of a blank's metavariable as [`MetaCxt::fresh`] makes it: [`MadeAt`]
    /// of that term with every `let` written out; of the `let` itself if the term is too large
    /// of that use's omitted level arguments, in the order of the head's level parameters, as it was solved, or `▢` if it is still
    /// once, as in [`Self::first_undetermined_in`]: written out, shared solutions can be a tree exponentially larger.)
    /// one included), so a waiting list that already has `c` (an earlier repeat in `on`, or this
    /// one of them has failed: the term is never let through
    /// One that the core has closed, to be applied to `at` in a context of `depth` entries.
    /// only the kernel could vouch for while it still mentions unsolved metavariables
    /// open one is listed as that other. Appended to `found` in child order, skipping repeats.
    /// open or its solution holds one that is. One use's metavariables are made side by side, the first parameter's first. A text
    /// or in a cofibration whose truth does not depend on it: not a
    /// or is not yet known to read (a type or a native call there waits on an unsolved metavariable),
    /// or, for a data or record declaration, as its leading parameters
    /// other terms that wait, and through how few of those. Worked out BACKWARD from the blanks and
    /// otherwise ignored (spec §5.2)
    /// over its context; all are solved when the last comparison holds
    /// per `check` whose comparisons left something waiting: what waits ([`Waits`])
    /// per level metavariable: its origin, its solution once found, the constraints waiting on it
    /// piece that holds `k`.
    /// posting's own registration a moment ago) has it as its last entry: no list is searched.
    /// proof `*`) when created under a non-trivial branch
    /// proof fields. Without this call: none.
    /// re-apply it to its telescope from any context extending `cx` ([`Spine`]).
    /// read back from a computed spine can be deeper than anything evaluated or elaborated to make it.
    /// read-back keeps folded so that [`Self::decided_placeholders_in`] finds them.
    /// reader sees (`Elab::finish_nf_jobs`, which clears this before it asks).
    /// reading a constraint's sides back runs on it.) One of `of_holes` goes to `under_goals` with its hole's place,
    /// reads a metavariable's type facts, which walks that type); a set one large walk grew past
    /// reads back as a split), and nothing is unfolded. Unsolved metavariables are left as they
    /// Reads the definitions of the `let`s at `todo`, each after those that it names, unless a reading stands: one was made, and no blank that was open in it has been solved.
    /// Reads the definitions that have this head, and lists their `let`s by how they read.
    /// Record that the comparison made at `site` solved `m` (a second call for `m` changes nothing).
    /// Record that the constraint `c`, posted LAST, waits on the unsolved among `on`. The caller
    /// reduced while the reduct is a λ / a record literal / a dimension abstraction / an `in_s`,
    /// refused at the stack limit, as by `Tables::probe_stack`, but with no step or byte figure. A term
    /// registers `c` before any OTHER constraint is registered with any list (a re-blocked older
    /// repeat. This walks the graph, each node once, and counts no step. `sizes` keeps the answers from call to call, each with whether
    /// returning `m` and the TERM `?m x̄` applied to Δ's variables (and proofs) in order.
    /// Says which definitions are native operations, and which fields
    /// Scratch space only: a set leaves and returns empty, so nothing a walk answers depends on
    /// sides are not equal as they stand (§5.9)
    /// so). There is no list of level arguments to write for it. `param` is unused
    /// solution or constraint that is kept names it. Nothing solves it, and it does not count as open
    /// solutions — which the unifier's occurs check excludes — is reported as a panic, not a hang.
    /// Solve the level metavariable `p := l`.
    /// Spec §5.2: a fresh `?m : Π Δ. A` in `cx`, where the telescope Δ is the context's BOUND
    /// Spec §5.7's zonk: every application `?m a₁ … aₖ` of a solved metavariable (k its arity: the elaborator writes the full
    /// spine, except that the clause compiler may write a solved `?m` bare, which becomes `λ x̄. t` whole) becomes the
    /// Stamps `c`, lists it for the `check` whose term waits for it, and adds it to the list of constraints.
    /// Store a postponed constraint and register it with every metavariable and level
    /// structural `hcom` at such a type or, at a data sort, with such a cap or tube — and the two
    /// stuck on is solved — `out_s`/`vproj`/`cap`/`tcoe` of a metavariable-headed value, `coe`
    /// term whose levels are zonked. [`Self::first_undetermined_in_what_is_not_zonked`] reads them through.
    /// term writes is read as [`Self::level_shown`] shows it, or with the solved ones substituted.
    /// term's child order. These are all the `?N` a message that prints `t` can show, in close to
    /// text cannot be a name: the printer writes a name inside `name + n` and `a ⊔ name`
    /// that `t` names, in the term's child order, and then those that their solutions name in
    /// that is read twice (a try that was dropped, the branches of a disjunction) leaves a run for each reading, with the same head
    /// the arena in hand, by its number ([`crate::ast::Ast::tree`])
    /// The body of the clause, or of a local form's case, at this place has been read.
    /// The closed solution.
    /// The closed type `Π Γ. A`, the source of truth for the telescope's binder sorts. It can be a small graph that unfolds to
    /// the constant it was solved to
    /// the constraints that were posted for terms which still wait.
    /// the context's size
    /// The declaration's level names, each as it is written ([`crate::names::written`]), followed by
    /// the declaration's own level parameters
    /// the definitions for which a native extension answers at literals
    /// the dimensions of an application at an extension type
    /// the entries that are definitions made in the task ([`Origin::is_definition`]), in the order in which they were made: what a fresh
    /// The entry for a metavariable of closed type `closed.ty_tm`, unsolved.
    /// the entry for what the core could not hand over
    /// the entry is a proof `*`, which no term shows by a name
    /// The first unsolved level metavariable among `l`'s own summands (no substitution), if any.
    /// The first unsolved metavariable or level metavariable that `t` mentions, a solved one read
    /// the flexible side's spine is not distinct variables (after forcing)
    /// the graph's, is what it costs. A solved metavariable counts as its solution, times the size of each argument, which the solution may
    /// the holes of the text of the top-level group, in the order of their places ([`Self::numbering_after`])
    /// the item that `head` names, where it names one
    /// the level is written as a blank, `_` (`head` is empty), or it is the universe level of a type that is written as a blank (`head` says
    /// The level metavariables a print of `t` as recorded shows ([`Self::level_names_as_solved`]):
    /// the level metavariables' printed names `?ℓk`, made once each (`level_names` is asked for at
    /// The levels and the entries that are held.
    /// The list of level arguments to write after the head that the `k`-th level metavariable, an omitted level argument, belongs to: each
    /// The metavariable that `e` was pruned or split off, through however many steps; `e` itself, if it was made for a place of its own.
    /// the metavariables solved so far in the order they were solved, and the level
    /// the metavariables that stand for terms that wait for this run's comparisons ([`Origin::Guarded`]), each with its term closed
    /// The native operations and the proof fields.
    /// The next count of constraints posted or re-blocked ([`Constraint::posted`]).
    /// the node is a spine on a solved metavariable, and holds good while nothing is solved; it grows by `crate::hash::room_in_map`.
    /// the nodes that exist.
    /// The number of the hole at `span` of the text, which is its goal's; `None`: the text has no hole there.
    /// The number under which `m` is shown.
    /// the one level parameter, or other level metavariable still open, it was solved to
    /// the order it shows them but not always exactly: for one, the printer writes an `hcom`'s
    /// The place of such a face check is the case's FIRST clause, and the case's own term is stood for while the check waits. Under a hole that stands in that term the check is
    /// the places of constructors that stand as functions at an open type
    /// the places of the clauses, and of the cases of local forms, whose bodies have been read in a sketch ([`Self::a_clause_is_read`])
    /// the proof fields of the data types that carry literals
    /// The report's name for it (spec §7.2 `stuck`).
    /// the right-hand side mentions a variable outside the spine, rigidly on the read-back term,
    /// the right-hand side mentions a variable outside the spine, under an elimination stuck on
    /// the right-hand side mentions the metavariable being solved, under an elimination stuck on
    /// the same by level
    /// The solution `λ x̄. t` of `m` with its `arity` binders peeled: `t`, zonked once per metavariable in a zonk (a solution may mention
    /// The solution `λ x̄. t` of `m`, zonked, whole: [`Self::zonked_solution_body`] under its binders again.
    /// the solution, closed ([`Self::solution`])
    /// the solved ones are substituted, as the display substitutes them ([`Self::zonk_level`]:
    /// the spine's length: Γ's bound (not `let`-defined) entries that were kept, plus one (the
    /// The stand-in `m`, for the term `behind`, waits for `c`.
    /// The table; `None` if it lists nothing.
    /// The telescope's binder types, outermost first, and the type beneath them.
    /// The term is only shown, and is written as a graph ([`Zonked`]).
    /// The type beneath the telescope.
    /// The unsolved metavariables and holes that the term behind `m` waits for ([`Origin::Guarded`]),
    /// The walk [`Self::unsolved_levels_in`] and [`Self::written_levels_in`] share: each level the
    /// The written `let`s of `cx`, in one pass over the context. Only those may be named of whose levels `fit` says yes.
    /// the written placeholders (`_`) a comparison has solved, in the order solved: while there
    /// The written placeholders a comparison has solved so far: what a
    /// their lengths, and a wrong count can move a verdict. That each holds
    /// They hold EVERY solution ever made and are never trimmed: [`Self::unsolved_count`] reads
    /// This closed type over the telescope positions `kept` flags only ([`Self::kept`]'s: no kept
    /// This zonk's term is one that the kernel shows in a refusal ([`MetaCxt::zonk_to_show_what_the_kernel_shows`]). That may be a part of a spine, `?2 a b c` out of
    /// Those of `cx`'s written `let`s of whose levels `fit` says yes. `None` if there is none. With `in_a_goal`, a field of a `let`'s record, and what begins with a
    /// through `through` other terms that wait. That is what the user can act on.
    /// through other such terms, in the order met. Empty if `m` stands for no term, or is solved.
    /// through the declaration's constraints for each stand-in made the horizon's listing cubic
    /// through those terms: what waits for a term that waits for the hole waits for the hole. A hole that is elaborated
    /// through to its solution; a hole counts only when `holes_too`. For a term that waits for its
    /// to: that is `refined_from`, which waits for a hole by the rule for every level
    /// turn (`c := d` at one place, `d := suc zero` at another: both sites explain the value).
    /// two flexible sides, neither solvable now
    /// type ([`Origin::Guarded`]): what it waits for ([`Self::waits_on`]), a metavariable before a hole.
    /// values compared at a type that is itself metavariable-headed (or cannot compute until a
    /// visited-node sets for the term-graph walks below and the unifier's `mentions` scans,
    /// wait in the waiting list (`blocked`) of its metavariable (spec §5.2), and of the terms that are stood for while those comparisons wait
    /// waits for a term that has its answer takes the same, one further. So each "waits for" is
    /// waits for each hole that stands IN that term. And a comparison that waits is listed under each hole that is written in its own place.
    /// what a message's term may cost to read back ([`super::SHOWN_STEPS`]). Past it the solved levels alone are written, and the metavariables stay.
    /// What each constraint that the term behind `g` still waits for is blocked on: metavariables,
    /// what has been written for the nodes of solutions' bodies, by the arguments that were put in
    /// what is solved, once, and nothing else is asserted where the context ends ([`Self::assert_the_logs_are_in_step`]).
    /// What no comparison solves or narrows, because it is given from elsewhere: a term that waits for its type
    /// What the level metavariable `p` is printed as by [`Self::level_names_as_solved`].
    /// what the text in question SHOWS, and a sentence about that text must name what its
    /// what was assumed where it was made
    /// what would fit is to be told
    /// What would fit the blanks that are left open goes into `sink`, which outlives the task.
    /// Where [`Self::first_undetermined_in`] meets the metavariable `?g` of a term that waits, it
    /// where in the source the comparison that solved it was made, when one was recorded
    /// where it is (`head` then describes the constituent, `param` is unused)
    /// where the comparisons not known to hold are left when this context is dropped; `None` when nobody asked
    /// Where the context ends in the ordinary way, asserts that the logs of solutions are in step with the
    /// where the elaborator stands: it says so as it goes ([`super::Elab::in_arena`], [`super::Elab::back_to`];
    /// where the elaborator stood when it was made; for one that was pruned or split off another, where that one was made
    /// Where the level metavariable `p` of this declaration came from.
    /// where the thread's stack ends ([`Self::probe_stack`])
    /// Whether [`Self::first_undetermined_in_what_is_not_zonked`] finds something, a hole too, outside the parts that are `closed`.
    /// Whether `m` is solved, and by nothing that is open.
    /// Whether `m` may still be solved: it is neither solved nor dropped. A loop over ALL the metavariables that looks for the open ones
    /// Whether `m` stands for a term that waits for its type ([`Origin::Guarded`]), solved or not.
    /// Whether a level metavariable of the declaration is unsolved. While none is, no level equation waits: one waits only for such a
    /// Whether a metavariable or a level metavariable stands anywhere in `t`, solved or not. The answer is kept for the task: a node never
    /// Whether anything is unsolved, holes among it.
    /// Whether no metavariable or level metavariable is unsolved, holes included. It walks nothing.
    /// Whether the `let` at `level` is one of these.
    /// whether the term has a head ([`head_of`])
    /// Which telescope positions stay when the context levels `seed` leaves out (a flag per
    /// Zonks the levels of a type of a goal's record, or of a term that a refusal of the kernel shows, where no more can be done for it ([`Self::zonk_to_show_what_the_kernel_shows`]). The kernel reads
    /// §4.15): what holds here need not hold where it stands
    /// β-reduct of its closed solution `λ x̄. t` at those arguments, computed on terms
    /// …of an elaborator that begins in the arena of this number ([`MetaCxt::now`]).
    a_spine_may_be_cut: bool,
    any_metavariable_held: std::cell::RefCell<Map<TmId, bool>>,
    App(TmId),
    arity: usize,
    at: Vec<SpineAt>,
    beyond: &[Beyond],
    bodies: Map<MetaId, TmId>,
    body: TmId,
    BuildHasherDefault::<DefaultHasher>::default().hash_one(it)
    by_head: Map<u64, (u32, Vec<u32>)>,
    by_node: Lets,
    by_reading: Map<u64, Vec<u32>>,
    checks: u32,
    Chosen,
    clauses_read: Vec<Span>,
    Closed {
    closed: Closed,
    Constant(u64),
    decl_levels: u32,
    defined_order: Vec<MetaId>,
    depth: u32,
    digest: u64,
    Dropped,
    dropped: usize,
    dyn FnMut(&mut Reader<'_, '_>, &Constraint, Option<Span>) -> crate::report::ConstraintRef + 'd;
    entries: Vec<MetaEntry>,
    Ext(Vec<TmId>),
    faces.sort_by_key(|it| it.0);
    Failed,
    failed: bool,
    FlexFlex,
    fn add(&mut self, ts: &Terms, it: Defined, may_be_named: bool) {
    fn any_metavariable_stands_in(&self, ts: &Terms, t: TmId) -> bool {
    fn applied(&self, ts: &Terms, m: MetaId) -> TmId {
    fn assert_the_logs_are_in_step(&self) {
    fn at(&self, level: u32) -> Option<(Defined, Option<u64>)> {
    fn codomain(&self, ts: &Terms) -> TmId {
    fn deref(&self) -> &NodeSet {
    fn deref_mut(&mut self) -> &mut NodeSet {
    fn digest(
    fn drop(&mut self) {
    fn drop(&mut self) {
    fn first_undetermined(
    fn in_posting_order(&self, mut cs: Vec<ConstraintId>) -> Vec<ConstraintId> {
    fn is_a_definition_from_now(&mut self, m: MetaId) {
    fn keep(&mut self, stay: usize) {
    fn kept(&self, ts: &Terms, seed: &[bool], more: &[TmId]) -> Option<Vec<bool>> {
    fn level_list_of(&self, k: usize, decl_levels: &[String]) -> String {
    fn levels(&self) -> Vec<u32> {
    fn levels_in(&self, ts: &Terms, t: TmId, found: &mut Vec<LevelParam>, as_written: bool) {
    fn list_those_with(&mut self, head: u64, by: (&Terms, &MetaCxt)) {
    fn make(&mut self, st: &mut Reader<'_, '_>, (stay, comes): (usize, Option<Defined>)) {
    fn number_the_last(&mut self) {
    fn of(ts: &Terms, arguments: &[TmId]) -> PutIn {
    fn only(&self, ts: &Terms, kept: &[bool]) -> Closed {
    fn open_in(&self, ts: &Terms, t: TmId, found: &mut Vec<MetaId>, levels: &mut Vec<usize>) {
    fn open_in_level(&self, l: &Level, levels: &mut Vec<usize>) {
    fn peeled(&self, ts: &Terms) -> (Vec<(antt_terms::syntax::Name, TmId)>, TmId) {
    fn push_closed(
    fn read(&self, (ts, metas): (&Terms, &MetaCxt), mut todo: Vec<u32>) {
    fn reading(&self, level: u32) -> Option<Reading> {
    fn roots_of_what_waits(&self) -> Map<MetaId, (MetaId, u32)> {
    fn sharing(readings: &Readings) -> LetsAsWritten {
    fn still_waited_for_by(
    fn unlist(&mut self, level: u32) {
    fn unsolved_count(&self) -> usize {
    fn zonk_in<S: super::termmap::Steps>(
    fn zonk_level_args(&self, ts: &Terms, args: LevelArgs) -> Option<LevelArgs> {
    fn zonk_levels_counted_by<S: super::termmap::Steps>(
    fn zonked_solution<S: super::termmap::Steps>(
    fn zonked_solution_body<S: super::termmap::Steps>(
    for &(face, over) in &cx.assumed {
    for (k, (solved, logged)) in solved.zip(logged).enumerate() {
    for (k, fr) in beyond.iter().enumerate() {
    for l in 0..=n {
    has_a_head: bool,
    held: Vec<(Defined, Option<u64>)>,
    held: Vec<Defined>,
    Hole,
    holes: HolesOfTheText,
    if parts.is_empty() || top.is_some_and(|t| n > t) {
    if parts.len() == 1 {
    if set.capacity() <= POOLED_SET_MAX_CAPACITY {
    Itself,
    Left,
    let (arity, cod) = (doms.len(), read(st, ty, n));
    let (mut doms, mut at, mut places) = (Vec::new(), Vec::new(), vec![0; n as usize]);
    let (mut seen, mut work) = (Set::new(), vec![t]);
    let (n, ps) = l.summands();
    let (ts, n) = (st.ts, cx.lvl().0);
    let cod = moved(st, cod, n, &places, arity);
    let computed = st.within(A_LETS_HEAD, |st| st.force(v)).is_some();
    let faces = ts.arg_vec(faces);
    let holds = |face: TmId| {
    let moved = |st: &mut Reader<'_, '_>, t, over: u32, places: &[u32], kept: usize| {
    let mut faces = faces.into_iter().peekable();
    let mut faces = Vec::new();
    let mut frames = 0u32;
    let mut lets: Vec<(antt_terms::syntax::Name, TmId, TmId)> = Vec::new();
    let mut logged = vec![0_u32; solved.len()];
    let mut parts: Vec<String> = ps
    let read = |st: &mut Reader<'_, '_>, v, over| {
    let steps = cx
    let top = ps.iter().map(|(_, k)| *k).max();
    LetThrough,
    Level(LevelParam),
    level_meta_names: std::cell::RefCell<Vec<std::sync::Arc<str>>>,
    LevelNonUnitary,
    levels: Vec<(LevelOrigin, Option<Level>, Vec<ConstraintId>)>,
    levels: Vec<u32>,
    levels_solved: u32,
    levels_solved_order: Vec<LevelParam>,
    listed: Map<u32, u64>,
    log.for_each(|k| logged[k] += 1);
    log: impl Iterator<Item = usize>,
    loop {
    map_nodes_of_a_graph(ts, s, t, true, &mut |s, _, node| match ts.get(node) {
    Meta(MetaId),
    moves: Vec<(usize, Option<Defined>)>,
    mut r: TmId,
    name: impl Fn(usize) -> String,
    native_ops: Vec<DefId>,
    node_sets: std::cell::RefCell<Vec<NodeSet>>,
    None
    NonLinear,
    NotAPattern,
    NotInvertible,
    numbers: antt_text::print::MetaNumbers,
    Occurs,
    OccursUnread,
    open: Option<Undetermined>,
    Other(LevelParam),
    OutS,
    placeholders_decided: Vec<MetaId>,
    pool: &'a std::cell::RefCell<Vec<NodeSet>>,
    posted: Vec<ConstraintId>,
    posts: u64,
    Proj(antt_terms::syntax::Name),
    proof_fields: Vec<(antt_terms::syntax::DataId, u32, u32)>,
    PruningTypeIllFormed,
    pub arity: u32,
    pub came_through: std::cell::Cell<Option<MetaId>>,
    pub constraints: Vec<Constraint>,
    pub fn a_level_is_open(&self) -> bool {
    pub fn anything_open(&self) -> bool {
    pub fn constraint(&self, c: ConstraintId) -> &Constraint {
    pub fn decided_placeholders(&self) -> &[MetaId] {
    pub fn decided_placeholders_in(&self, ts: &Terms, t: TmId, found: &mut Vec<MetaId>) {
    pub fn define_closed(
    pub fn entry(&self, m: MetaId) -> &MetaEntry {
    pub fn first_undetermined_in(
    pub fn first_undetermined_in_what_is_not_zonked(
    pub fn fresh(
    pub fn fresh_level(&mut self, origin: LevelOrigin) -> LevelParam {
    pub fn hole(
    pub fn is_awaited(&self, m: MetaId) -> bool {
    pub fn is_hole(&self, m: MetaId) -> bool {
    pub fn is_level_meta(&self, p: LevelParam) -> bool {
    pub fn is_open(&self, m: MetaId) -> bool {
    pub fn is_solved(&self, m: MetaId) -> bool {
    pub fn keep_waiting_in(&mut self, sink: StillWaiting) {
    pub fn len(&self) -> usize {
    pub fn level_meta_legend(&self, p: LevelParam) -> LevelLegend {
    pub fn level_names(&self, decl: &[String]) -> Vec<std::sync::Arc<str>> {
    pub fn level_names_as_solved(&self, decl: &[String]) -> Vec<std::sync::Arc<str>> {
    pub fn level_origin(&self, p: LevelParam) -> &LevelOrigin {
    pub fn level_shown(&self, p: LevelParam) -> LevelShown {
    pub fn level_solution(&self, p: LevelParam) -> Option<&Level> {
    pub fn new(decl_levels: u32, stack: antt_terms::StackBudget) -> Self {
    pub fn new_check(&mut self) -> Guard {
    pub fn note_solved_at(&mut self, m: MetaId, site: Span) {
    pub fn postpone(
    pub fn push_constraint(&mut self, mut c: Constraint) -> ConstraintId {
    pub fn solution(&self) -> Option<TmId> {
    pub fn solve(&mut self, st: &mut Reader<'_, '_>, m: MetaId, solution: TmId) {
    pub fn solve_level(&mut self, p: LevelParam, l: Level) {
    pub fn stamp(&mut self) -> u64 {
    pub fn stand_ins(&self, let_through_too: bool) -> Vec<StandIn> {
    pub fn stuck(&self) -> crate::report::Stuck {
    pub fn ty_tm(&self) -> TmId {
    pub fn undetermined_in(&self, ts: &Terms, t: TmId, holes_too: bool) -> Option<String> {
    pub fn unsolved_in(&self, ts: &Terms, t: TmId, found: &mut Vec<MetaId>) {
    pub fn unsolved_levels_in(&self, ts: &Terms, t: TmId, found: &mut Vec<LevelParam>) {
    pub fn waits_for_its_type(&self, m: MetaId) -> bool {
    pub fn waits_on(&self, m: MetaId) -> Vec<MetaId> {
    pub fn written_levels_in(&self, ts: &Terms, t: TmId, found: &mut Vec<LevelParam>) {
    pub fn zonk_level(&self, l: &Level) -> Level {
    pub fn zonk_to_show(&self, ts: &Terms, st: &mut Reader<'_, '_>, t: TmId) -> TmId {
    pub head: String,
    pub header: bool,
    pub id: MetaId,
    pub item: Option<HeadItem>,
    pub leading: u32,
    pub made_at: Option<Box<MadeAt>>,
    pub made_in: MadeIn,
    pub name: String,
    pub of_the_hole: Option<MetaId>,
    pub origin: Origin,
    pub param: String,
    pub refined_from: Option<MetaId>,
    pub site: Span,
    pub site: Span,
    pub solved_at: Option<Span>,
    pub span: Span,
    pub state: StandInState,
    pub stated_by: Option<String>,
    pub status: MetaStatus,
    pub text: String,
    pub theory: Theory,
    pub tree: u32,
    pub whose: String,
    pub written_as_a_blank: bool,
    pub(crate) as_written: LetsAsWritten,
    pub(crate) at: std::rc::Rc<[u32]>,
    pub(crate) const A_PROOF: u32 = u32::MAX;
    pub(crate) depth: u32,
    pub(crate) fn block_levels_newest(&mut self, c: ConstraintId, on: &[LevelParam]) {
    pub(crate) fn block_newest(&mut self, c: ConstraintId, on: &[MetaId]) {
    pub(crate) fn by_node(&self) -> &Lets {
    pub(crate) fn describe_level_meta(&self, p: LevelParam) -> String {
    pub(crate) fn follow(&mut self, first: &LiveLets, moves: usize, st: &mut Reader<'_, '_>) {
    pub(crate) fn has(&self, level: u32) -> bool {
    pub(crate) fn held(&self) -> impl Iterator<Item = (u32, Val)> {
    pub(crate) fn holds_any_metavariable(&self, ts: &Terms, t: TmId) -> bool {
    pub(crate) fn it_fits(&self, m: MetaId, terms: Vec<String>) {
    pub(crate) fn level_meta_legend_under(
    pub(crate) fn move_to(
    pub(crate) fn moves(&self) -> usize {
    pub(crate) fn named_in(
    pub(crate) fn natives(&self) -> super::Natives<'_> {
    pub(crate) fn node_set(&self) -> PooledNodeSet<'_> {
    pub(crate) fn number(&self, m: MetaId) -> u32 {
    pub(crate) fn number_of_the_hole_at(&self, span: Span) -> Option<u32> {
    pub(crate) fn numbering_after(mut self, holes: HolesOfTheText) -> Self {
    pub(crate) fn numbers(&self) -> antt_text::print::MetaNumbers {
    pub(crate) fn of(
    pub(crate) fn of_here(
    pub(crate) fn probe_stack(&self) {
    pub(crate) fn root_of<'s>(&'s self, mut e: &'s MetaEntry) -> &'s MetaEntry {
    pub(crate) fn sharing(readings: &Readings) -> LiveLets {
    pub(crate) fn shown(&self, m: MetaId) -> String {
    pub(crate) fn something_is_open_but_in(
    pub(crate) fn standing_in(mut self, tree: u32) -> Self {
    pub(crate) fn table(&self) -> Option<&Lets> {
    pub(crate) fn with_native_ops(mut self, (ops, proof_fields): super::seen::OfNatives) -> Self {
    pub(crate) fn zonk_to_show_what_the_kernel_shows(&self, ts: &Terms, t: TmId) -> TmId {
    pub(crate) fn zonked_size(
    pub(crate) fn zonked_size_within(
    pub(crate) now: MadeIn,
    pub(crate) reach: super::Reach,
    pub(crate) tells_what_fits: bool,
    pub(crate) written: Option<super::WrittenAt>,
    pub(super) as_a_function: Set<Span>,
    pub(super) fn a_clause_is_read(&mut self, span: Span) {
    pub(super) fn all_is_solved(&self) -> bool {
    pub(super) fn as_told([ty_tm, body]: [TmId; 2], at: Vec<SpineAt>, depth: u32) -> Self {
    pub(super) fn but_for(&self, gone: &[u32]) -> (u32, Vec<u32>) {
    pub(super) fn has_a_hole_within(&self, span: Span) -> bool {
    pub(super) fn has_failed(&mut self, m: MetaId) {
    pub(super) fn is_guarded_by(&mut self, m: MetaId, c: ConstraintId, behind: TmId) {
    pub(super) fn is_not_owed(&mut self, m: MetaId) {
    pub(super) fn is_shown_as(&self, m: MetaId, twin: MetaId) {
    pub(super) fn is_solved_outright(&self, ts: &Terms, m: MetaId) -> bool {
    pub(super) fn level_is_of(&mut self, p: LevelParam, m: MetaId, (hole, written): (bool, bool)) {
    pub(super) fn level_is_of_a_refined(&mut self, p: LevelParam, from: MetaId, what: &str) {
    pub(super) fn open_level_in(&self, l: &Level) -> Option<LevelParam> {
    pub(super) fn solved_so_far(&self) -> usize {
    pub(super) fn unsolved(
    pub(super) fn waiting_for_holes(&self, ts: &Terms) -> Map<Span, Vec<Span>> {
    pub(super) fn zonk_levels_to_show(&self, ts: &Terms, t: TmId) -> TmId {
    pub(super) left_out: Option<MetaId>,
    pub(super) level_lists: Map<Span, Vec<Level>>,
    pub(super) levels: Map<usize, Span>,
    pub(super) metas: Map<MetaId, Span>,
    pub(super) of_a_block: Map<Span, (String, Option<String>)>,
    pub(super) stack: antt_terms::StackBudget,
    put_in: Map<PutIn, super::termmap::Answered>,
    read_again: Map<Undetermined, Vec<u32>>,
    readings: Readings,
    s.step();
    Scope,
    ScopeUnread,
    set: Option<NodeSet>,
    solution: Option<TmId>,
    Solved,
    solved: (usize, usize),
    solved: impl ExactSizeIterator<Item = bool>,
    solved_order: Vec<MetaId>,
    st.list_a_let(lets, (level, v), [computed, parts, false]);
    st: &mut S,
    stands: Vec<(MetaId, TmId)>,
    still_waiting: Option<StillWaiting>,
    StuckElimination,
    table: Lets,
    TermWaits,
    ts: &Terms,
    ty_tm: TmId,
    ty_tm: TmId,
    type Target = NodeSet;
    TypeNotKnown,
    under: u32,
    UnderFace(String),
    UnfoldedSince,
    Unsolved {
    use std::hash::{BuildHasher, BuildHasherDefault, DefaultHasher};
    use super::termmap::{map_nodes_of_a_graph, map_vars_of_a_graph, shift_a_graph};
    Waits { root: MetaId, through: u32 },
    waits: Map<Guard, Waits>,
    WaitsForLevels,
    what: &str,
    while let Some(t) = work.pop() {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    },
    };
    };
    };
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Default)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
#[derive(PartialEq, Eq, Hash)]
) -> TmId {
) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The blanks and level blanks that the core has told of: what each stands for, its closed type, its solution, and what waits for it.
/// "(ℓ ⊔ (ℓ' + 1))"), from the kernel's normal form.
/// ([`MetaCxt::level_names_as_solved`]).
/// ([`MetaCxt::unsolved`]).
/// (`?ℓN`), what it stands for ("the level argument {ℓ} of `f`"), and where it was introduced.
/// (`insert`, `contains`, `extend` through `Deref`), handed out empty and, when dropped, emptied
/// [`POOLED_SET_MAX_CAPACITY`].
/// `levels[k]`), so the kernel evaluates and compares it as a rigid atom with no change and
/// `r` under the eliminations `beyond`, whose parts stand `under` binders further out. These four are the eliminations of which the kernel INFERS the principal's type, and it infers none of
/// `t` without its annotations and with its own `let`s written out, as a graph.
/// `ty` over the bound entries of `cx`, and a proof for each thing that is assumed. A `let` is read as its value; `definitions` stay folded.
/// A 64-bit digest by SipHash. Two terms with one digest are taken for one, so this is not our tables' hasher, which gives a run of zeros one digest at any length.
/// A `let`'s definition with its solved blanks filled in, and without annotations.
/// A `let`'s level, entry and definition.
/// A definition closed over its support, for [`MetaCxt::define_closed`] to enter.
/// A digest of the head of `t` and of how many eliminations stand on it, if `t` has one type wherever it stands: a definition, a variable, an eliminator or a type former that is
/// A level in surface spelling over the declaration's level parameter names ("0", "ℓ",
/// A level metavariable for a legend ([`MetaCxt::level_meta_legend`]): its name as printed
/// A metavariable that stands in `t`, if any does. Not counted in steps: asked of a term that two
/// A set grown past this many slots is not kept: clearing a hash set costs its capacity, not
/// A set of term nodes already visited, for walks of a term's GRAPH (hashed by the kernel's fixed,
/// A type closed over a context's telescope Δ (spec §5.2): the closed term, the
/// A visited-node set borrowed from [`MetaCxt::node_set`]: an ordinary [`NodeSet`] to its user
/// all in the first doublings anyway.
/// An elimination above a solved metavariable's own arguments, with its parts zonked.
/// an introduction. So a λ is applied, a record literal projected, a dimension abstraction applied to as many dimensions and an `in_s` canceled; once stuck, the rest is applied as it is.
/// applied or projected from, or a function, record or path type. `t` stands under `under` binders of a term over `depth` variables.
/// cheap hasher: the keys are its own ids).
/// counted passes have just built, whose nodes it visits once each.
/// creation context (pruned for a definition or a hole), and occurs applied to those variables.
/// Describes a waiting comparison. The span is the hole whose goal lists its blank, if any.
/// evaluated again, is made of other nodes than the `let`'s, so [`NamedLets`] misses it. Nothing is evaluated here: so the answer holds under every face and in every case in which the text is read.
/// How a term that was set aside stands when its declaration's elaboration ends.
/// How a text printed as recorded names a level metavariable
/// is pruned or split off such a one counts as made at the same place. For each entry that is kept here a closed type or the blank's term has a node in the term arena, so the arena's
/// its contents, so one big walk's set would tax every small walk after it, and the saving is
/// limit bounds this list too.
/// metavariable is a level PARAMETER past the declaration's own (`LevelParam(n + k)` is
/// metavariable is a level parameter past the declaration's own. The elaborator asks the kernel for judgments on terms that mention
/// metavariable stands for ([`MetaCxt::stand_ins`]).
/// More level metavariables than a declaration can have: each takes tens of bytes, so this many would take over a hundred gigabytes. A level
/// one context to the next, as the names are ([`super::LiveNames`]): to list the whole context for each would be quadratic in the nesting.
/// One metavariable (spec §5.1): it stands for a CLOSED term, abstracted over its
/// One term that waits for its type, or did ([`Origin::Guarded`]), for the note that says what its
/// or those judgments would fail the level-scope check. An admitted term mentions none: zonking
/// Panics unless `log` names each index at which `solved` is true once, and no other index. `name` writes an index as messages do.
/// reduced here is one that the kernel never sees.)
/// report at the horizon.
/// solution's body has the same arguments put in once. So a chain of solutions each of which names the one before at three places costs what the graph holds.
/// substitutes them, and admission checks against the declaration's own count.
/// telescope is. If the blank stays unsolved, the lines that tell of it name the telescope's variables as the text at the blank does. A metavariable that
/// telescope's size, and for each telescope entry what the context supplies there.
/// The arguments that a solved metavariable is applied to, as a key: a variable by its index, anything else by its node. (The arena does not look for an equal node, and
/// the elaborator writes a variable anew at each place. Two equal arguments that are no variables, at two nodes, are two keys.)
/// The eliminations go under the `let`s that lead `r` (a lifted `where` function has those of its context there), and into a split's branch that holds, or else into each, which copies them. (A redex that is
/// The first branch of a split whose face holds as it is written: `⊤`, `r = r`, or such faces under `∧`.
/// The name by which a text can write an entry of a context, if any, and that name's binder.
/// The per-declaration metavariable context. `MetaId(i)` is `entries[i]`; a level
/// The place at which a blank's metavariable was made: what the text there can write ([`Cx::reach`]), how many variables the context had, and which of them each entry of the
/// The steps that may go into bringing a `let`'s value to a head form, so that what begins with it is known.
/// The type of what goes where a metavariable stands, as it is shown, and a sentence on the variables in it that the text there cannot write, if there are any
/// The written `let`s of a context by their definitions, for naming a term that is one of those, to the letter. A value that came through a solved blank, or was read back and
/// The written `let`s of one context after another, listed as [`NamedLets::of_here`] lists them for a goal. A hover's type is read at every node of a text, so the table is moved from
/// The written `let`s that a reading names.
/// their places in the list of those.
/// them, so its kernel contexts have spare level parameters in scope past the declaration's own,
/// What [`MetaCxt::first_undetermined_in`] finds open in a term.
/// What belongs to a hole, each with the place of its hole: metavariables, and level metavariables by
/// What has been read, for all the places of one declaration.
/// What is left of one `check`'s comparisons.
/// What one zonk has worked out so far. Its term is written as a graph: a node that is met again in one walk is answered as it was, and a node of a
/// Where an omitted level argument came from.
/// Where in its declaration's trees the elaborator stood when it made something ([`MetaCxt::now`]). A place does not say that of what a host built,
/// which stands wherever the host put it.
/// Why a constraint waits (spec §5.3 "refused/blocked, each with the reason"); printed by the
/// zonking substitutes it.
/// — keeping its table — and put back for the next walk, unless it grew past
const A_LETS_HEAD: u64 = 256;
const POOLED_SET_MAX_CAPACITY: usize = 4096;
enum Beyond {
fn assert_in_step(
fn close_over(cx: &Cx, st: &mut Reader<'_, '_>, ty: Val, definitions: &[MetaId]) -> Closed {
fn eliminated<S: super::termmap::Steps>(
fn head_of(ts: &Terms, mut t: TmId, depth: u32, under: u32) -> Option<u64> {
fn level_text(l: &Level, names: &[String]) -> String {
fn list_a_let(st: &mut Reader<'_, '_>, lets: &mut Lets, (level, v): (u32, Val), parts: bool) {
fn recycle(pool: &std::cell::RefCell<Vec<NodeSet>>, mut set: NodeSet) {
fn the_branch_that_holds(ts: &Terms, faces: antt_terms::syntax::Args) -> Option<TmId> {
impl BlockReason {
impl Closed {
impl Closed {
impl ClosedDefinition {
impl Drop for MetaCxt {
impl Drop for PooledNodeSet<'_> {
impl LetsAsWritten {
impl LiveLets {
impl MadeAt {
impl MetaCxt {
impl MetaCxt {
impl MetaEntry {
impl NamedLets {
impl PutIn {
impl std::ops::Deref for PooledNodeSet<'_> {
impl std::ops::DerefMut for PooledNodeSet<'_> {
pub const LEVEL_METAS_MOST: u32 = 1 << 31;
pub enum BlockReason {
pub enum LevelShown {
pub enum MetaStatus {
pub enum StandInState {
pub enum Undetermined {
pub struct ClosedDefinition {
pub struct LevelLegend {
pub struct LevelOrigin {
pub struct MadeAt {
pub struct MadeIn {
pub struct MetaCxt {
pub struct MetaEntry {
pub struct StandIn {
pub(crate) struct LetsAsWritten {
pub(crate) struct LiveLets {
pub(crate) struct NamedLets {
pub(crate) struct PooledNodeSet<'a> {
pub(crate) struct Reading {
pub(crate) type Readings = std::rc::Rc<std::cell::RefCell<Map<Defined, Reading>>>;
pub(crate) type Writable = Option<(antt_terms::syntax::Name, crate::ast::BinderId)>;
pub(crate) use crate::elab::meta::*;
pub(super) fn a_metavariable_in(ts: &Terms, t: TmId) -> Option<MetaId> {
pub(super) fn digest_of(it: impl std::hash::Hash) -> u64 {
pub(super) fn plainly<S: super::termmap::Steps>(ts: &Terms, s: &mut S, t: TmId) -> TmId {
pub(super) struct OfHoles {
pub(super) type Slot = (crate::report::Shown, Option<String>);
struct Closed {
struct PutIn(Box<[Result<u32, TmId>]>);
struct Waits {
struct Zonked {
type Defined = (u32, Val, TmId);
type Describes<'d> =
type NodeSet = Set<TmId>;
use antt_terms::level::{Level, LevelParam};
use antt_terms::quote::LEFT_OUT;
use antt_terms::syntax::{DefId, Ix, LevelArgs, MetaId, Terms, Tm, TmId};
use crate::elab::shows::kcx::*;
use crate::hash::{Map, Set};
use crate::span::Span;
use crate::values::lets::Lets;
use super::Cx;
use super::determined::How;
use super::unify::{Constraint, ConstraintState};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
