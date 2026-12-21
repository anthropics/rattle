

















































































































                                    definition,
                                    false => inner,
                                    here.functions_of_blanks.push((cx.lvl().0, it.into()));
                                    here.holds = (it, here.holds.1 || another);
                                    let another = here.holds.0.is_some_and(|was| Some(was) != it);
                                    let it = Some(cx.lvl().0 - 1 - i.0);
                                    true => inner.with_the_whole(cx.lvl(), value),
                                    ty: ty_tm,
                                // (put off, so that an application prints the let's name)
                                _ => {}
                                again,
                                calls: [a, b].map(|it| (**it).clone()),
                                cx.define_shown(self.st, x, id, ty, v, value, stated)
                                given,
                                if let Some((_, it)) = of {
                                later - 1 - k,
                                let (ts, forms) = (self.el.terms(), self.el.unfolds.as_ref());
                                let (ty_tm, definition) = (None, Some(value));
                                let env = cx.k.env();
                                let inner = cx.define_hidden_as(self.st, shown, ty, v, so);
                                let of = a_blank_under_lambdas(self.el.terms(), value, cx.lvl().0);
                                let so = super::AsElaborated {
                                let v = of.as_ref().map_or(v, |it| self.st.put_off(env, it.0));
                                match forms.is_some_and(|it| it.named_in(ts, &[value])) {
                                Tm::CofEq(..) => here.holds.1 = true,
                                Tm::Var(i) => {
                                ts,
                                ts.field(fields, later as usize).1,
                                }
                                }
                                }
                                };
                            "a `×` type of {n} components, since a tuple pattern takes it apart"
                            && !std::mem::take(&mut self.lacks)
                            (self.el).show_two_vals_metas_capped(&cx, self.st, None, &one, &other);
                            (self.el.toks).passed_over(self.spelled(name), None, Span::default());
                            )
                            .filter(|a| ts.get(*a) != Tm::Prf);
                            .filter(|it| self.arena(it.0).is_an_opened_field(it.1)),
                            .is_none_or(|b| self.under_way.contains(&b))
                            .map(|it| arg(st, it))
                            antt_text::print::occurs(
                            because,
                            false => self.st.put_off(cx.k.env(), value),
                            format!("a `{of}`, since constructor `{c}` is checked against it");
                            format!("the type of the component `.{}` of", self.text(part)),
                            match ts.get(part) {
                            None => {
                            None if decided => cx.define_hidden(self.st, shown, ty, v),
                            sink.failed.replace(Some(crate::elab::FailedAttempt {
                            Some((x, id)) => {
                            Some((x, id)) if decided => cx.define(self.st, x, id, ty, v),
                            true => cx.k.eval(self.st, value),
                            }
                            }
                            }
                            }));
                        "the block's parameter `{}`, which `{of}` takes, in",
                        "{}, {},",
                        && (!used || antt_text::print::occurs(ts, b, 0)) =>
                        && (k + 1..fields.len() as u32).any(|later| {
                        && x != self.el.anon()
                        (
                        (level == here.levels.len() as u32).then_some(decl)
                        (self.argument_of_the_type(con, part), because)
                        (self.cx(expected), self.val(expected), self.val(actual));
                        (self.el).show_two_vals_metas(&cx, self.st, &expected, &actual);
                        (self.eval(&here, ty), None)
                        (self.eval(&here, ty), value)
                        )
                        );
                        .all(|part| text.contains(part)) =>
                        .deciding_from_here_on(|| super::Deciding::Tactic(doing));
                        .fold(whole.end, |end, c| end.max(c.at.end));
                        .iter()
                        .last()
                        .position(|it| it.as_ref().is_some_and(|it| it.name == name))
                        .splitn(2, Option::is_none)
                        .unwrap_or_default(),
                        0
                        _ => 0,
                        _ => None,
                        _ => Tm::Prf,
                        actual: actual.plain(),
                        at.min(told.len())
                        crate::names::shown(x)
                        cx.bind_id(self.st, shown, self.el.binder_id(it), ty)
                        cx.with_kernel(cx.k.bind(self.st, shown, ty))
                        expected: expected.plain(),
                        false => How::UNKNOWN.filter(|_| determined),
                        false => super::BoundIn::ATupleOfNames,
                        for part in antt_text::copy::conjuncts(ts, face) {
                        Head::Global(_, passes) => self.el.parameters_passed(&row, passes),
                        here.cx = here.cx.bind_phantom(id, (x != self.el.anon()).then_some(x));
                        here.cx = here.cx.displaying([cx.lvl()], [], []);
                        here.cx = self.assuming(&cx, face)
                        if let [(Term(a), _), (Term(b), _)] = &both
                        left_out.describe(),
                        legend: self.el.whose(&metas),
                        let (cx, one, other) = (self.cx(one), self.val(one), self.val(other));
                        let (of, c) = (self.sort_of(GlobalId(g.0)), self.text(con));
                        let (of, c) = (shown(&of), shown(&c));
                        let (own, expected) = (shown.actual.clone(), shown.expected.clone());
                        let (ty, value) = (self.term(ty), value.map(|it| self.term(it)));
                        let arg = level
                        let because =
                        let because = format!(
                        let both =
                        let it =
                        let its = |it: &&BlankTold| matches!(it.origin, BlankOrigin::Refined { from: of, .. } if of == from);
                        let n = self.made.told.blanks.iter().filter(its).count();
                        let ts = self.el.terms();
                        let ty = self.term(ty);
                        let v = match decided {
                        let value = self.moved(&here, value);
                        m.checked_sub(FIRST_BLANK)
                        match named {
                        not |= matches!(it, Tm::Meta(MetaId(m)) if under_way(m))
                        NoteKind::VariableLikeAConstructor,
                        said,
                        self.el.how_to_give(&left_out)
                        self.el.terms().get(t),
                        self.notes_a_blocks_parameter(con, part, site);
                        sink.by_then.replace(Some((own, expected, again)));
                        Some(Val::COF_SORT) => Tm::CofTop,
                        Some(Val::INTERVAL) => Tm::I0,
                        span(it.place),
                        Thing::Field(_, e) => Some(self.back.nodes[e.ix()])
                        Tm::IType | Tm::CofType | Tm::PrfType(_)
                        todo.push(next);
                        true => Some(How::ByResult),
                        true => super::BoundIn::AMatch,
                        ts.add(Tm::App(f, arg.unwrap_or(none)))
                        ty = head;
                        use crate::message::Part::Term;
                        {
                        }
                        }
                        }
                        }) =>
                        };
                    !not
                    " (this declaration has more large solutions than the {TOLD} that its notes list)"
                    ". One of these comparisons may not hold; they take too long to make again: at "
                    ". This comparison may be the one that does not hold; it takes too long to make again: at "
                    "a part of the function type of constructor `{}`",
                    "antt skipped a check of its own work on this `elim`: it did not confirm that each case computes as written, because more than 8 `elim`s with nested patterns or indices nest here. The kernel still checks the term. To have every case confirmed, move an inner `elim` into a function of its own",
                    "giving {} yourself, {}",
                    "replacing the `_` with the term it stands for".to_string()
                    "this signature leaves a level to the body, where filling a hole may still decide or move it, so `--allow-holes` does not admit the definition; write the level in the signature, and it does",
                    "{part} the type that constructor `{}` states for itself here",
                    && !matches!(tree[p], Pat::Var(_) | Pat::Blank)
                    && let name = tree.name(label.label.name)
                    && let Some(derived) = self.el.seen.derived_read(sort)
                    && let Some(k) = (skeleton.iter())
                    && let Some(told) = told.get_mut(k)
                    &[],
                    ([used, any].into_iter().flatten()).find(|it| !taken.contains(&Some(*it)));
                    (here.theirs(here.cx.lvl().0 - 1 - i.0), ts.add(none))
                    (hole.name).map(|n| self.tree.name(n).trim_start_matches('?').to_string());
                    (None, _, Some(decl)) => self.bind_function(&mut here, decl, ty),
                    (None, None, _) => cx.bind_hidden(self.st, shown, ty),
                    (None, None, _) if inserted => {
                    (None, Some((x, id)), _) => cx.bind_written(self.st, x, id, shown, ty, None),
                    (None, Some(_), _) if no_entry => cx.bind_hidden(self.st, shown, ty),
                    (param, it.item.map(|it| it.kernel))
                    (self.el).note_once(Note::new(
                    (self.el.metas).hole(cx, self.st, (ty, &[]), site, &cx.but_unnamed_hypotheses())
                    (self.el.notes).push(Note::new(span(it.place), NoteKind::UnfoldsNothing, said));
                    (self.el.terms()).for_each_reachable(&[t], |_, it| {
                    (Some(value), named, _) => {
                    )
                    )
                    )
                    ));
                    *told = super::determined::Told::BY_NONE;
                    .any(|t| super::names_a_variable(ts, *t, FIRST_BLANK))
                    .filter(its)
                    .filter(|a| matches!(a.kind, ArgKind::Explicit(_)));
                    .filter(|it| !it.is_empty())
                    .filter(|it| !taken.iter().flatten().any(|other| text(*other) == *it));
                    .flatten()
                    .fold(ts.add(Tm::Meta(*m)), |f, &(level, none)| {
                    .into_iter()
                    .into_iter()
                    .iter()
                    .iter()
                    .iter()
                    .iter()
                    .iter()
                    .map(|it| (*it, below.clone())),
                    .map(|it| format!("{} ({} steps)", short(&it.0), it.1)),
                    .map(|it| plainly(it, "; its terms cannot be shown")),
                    .map(|ty| self.cx(ty));
                    .map(|x| self.behind_a_star(x, ty))
                    .max_by_key(under);
                    .served
                    .told
                    .ty
                    // (a goal lists nothing at a type that it does not have)
                    _ => None,
                    _ => self.el.module_prefix_of(&row).map_or(0, |it| it.1),
                    _ => {
                    _ if matches!(node.map(|it| self.el.terms().get(it)), Some(Tm::PrfType(_))) => {
                    after_arguments: self.comes_after_arguments((head, at), &binder),
                    after_fields: self.comes_after_arguments((con, at), &field),
                    all.extend(listed.iter().map(|it| ts.name(&it.name)));
                    applied,
                    beginnings.extend(tree[args].iter().map(|it| (it.upto, e)))
                    binder,
                    BlankOrigin::Refined { .. }
                    blocks.extend(tree[clauses].iter().map(|c| c.wheres));
                    con,
                    con,
                    con: self.text(con),
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    continue;
                    failure,
                    false => {
                    field,
                    field,
                    format!(
                    format!(
                    format!(", and so were {} and {last} beside it", most.join(", "))
                    format!("{what} ({because})")
                    from,
                    from,
                    has_forms = true;
                    head: self.head_name(head, at),
                    here.cx = here.cx.claiming(names, None);
                    here.cx = here.cx.clone().read_by(cx.lvl(), &skeleton);
                    here.cx = here.cx.leaving_behind([cx.lvl()]);
                    here.variables.push(cx.lvl().0);
                    how,
                    how: match by_result {
                    if (head.rsplit('.').take(1).flat_map(|name| name.split('◌')))
                    if (stopped.with_blanks || again.is_some()) && !self.lacks {
                    if leads && k == 0 {
                    if let (Tm::RecordTy(next, _), []) = (ts.get(ty), listed) {
                    if let Some((one, other, given)) = stopped.computing {
                    if let Some((x, id)) = var.filter(|_| no_entry).map(|x| written(self, x)) {
                    if let Some(k) = n.checked_sub(under)
                    if under == n
                    if untold && !reads {
                    in_a_match,
                    it.param = derived.kappa.clone();
                    item: self.head_item(con, at),
                    item: self.head_item(head, at),
                    let (cx, expected, actual) =
                    let (start, end) = (tree.pat_at(it.pat).start, tree.at(it.body).end);
                    let (tok, sort) = (self.tok(var), crate::trees::rows::old_sort(sort));
                    let [(expected, mut metas), (actual, more)] =
                    let again = stopped.again.map(span);
                    let args = Vec::from_iter((0..*depth).map(|level| arg(st, level)));
                    let bound_in = match in_a_match {
                    let doing = std::rc::Rc::new(tactics::Doing(doing));
                    let listed = self.el.seen.lends(id, k);
                    let mut not = self.el.terms().get(t) == Tm::Prf;
                    let none = match here.cx.k.lookup(self.st, i.0).map(|it| it.ty) {
                    let note = self.of_a_call(it, what);
                    let origin = self.of_a_twin(told);
                    let said = crate::report::at_a_dear_type_note(self.el.text(self.tok(var)));
                    let said = self.unfolds_nothing(it);
                    let shown = super::ShownComparison {
                    let under_way = |m: u32| {
                    lines.push(names);
                    matches!(
                    meta: self.meta(subject),
                    metas.extend(more);
                    more.map_or_else(|| here.levels[level as usize], |n| here.cx.lvl().0 + n);
                    motives.extend(tree[its].iter().copied())
                    names |= matches!(it, Tm::Meta(MetaId(m @ FIRST_BLANK..)) if !self.metas.contains_key(&(m - FIRST_BLANK)))
                    None
                    None => {
                    NoteKind::CasesNotChecked,
                    NoteKind::SignatureNotAdmitted,
                    on_behalf,
                    opened: match head {
                    plainly(it, "")
                    projection: matches!(head, Thing::Field(..)),
                    return (name != self.el.anon()).then_some(name);
                    return None;
                    return Some(ts.field(fields, k as usize).0);
                    return Some(x);
                    return;
                    return;
                    row.telescope
                    row.telescope.get(passed as usize..).unwrap_or_default(),
                    self.cx(deepest.unwrap_or(left)),
                    self.el
                    self.el.how_to_give(first)
                    self.el.met_sealed(d);
                    self.el.metas.a_clause_is_read(Span { start, end });
                    self.el.metas.as_a_function.insert(site);
                    self.el.metas.fresh(cx, self.st, ty, origin).1
                    self.el.note_once(note);
                    self.el.warns_at_a_data_type(tok, sort, bound_in);
                    self.el.woken_failures.pop();
                    self.made.told.blanks[from.0 as usize].origin,
                    self.never_holds(it.place, face, (text, how));
                    self.remark(number);
                    self.served_above(at);
                    self.val(left),
                    self.val(right),
                    short(first),
                    short,
                    short: false,
                    shown(&con)
                    shown(&con)
                    sink.shown.replace((!self.lacks).then_some(shown));
                    site,
                    site,
                    site,
                    site,
                    site,
                    site,
                    Some(&Step::Mark(Mark::Function { level, decl })) => {
                    Some((con @ Thing::Item(g), _)) => {
                    Some(A::Head(head) | A::OpApp { op: head, .. }) => match head {
                    Some(d)
                    Some(under) => (here.cx, here.symbols) = under,
                    sort,
                    Sortless::Cofibrations => unify::NoUniverse::Cofibrations,
                    Sortless::Interval => unify::NoUniverse::Interval,
                    Sortless::Pretype => unify::NoUniverse::Pretype,
                    Sortless::Proofs => unify::NoUniverse::Proofs,
                    termmap::instantiate_a_graph(ts, st, solution, &args, &mut Default::default())
                    told = self.left_to_a_tactic(told);
                    true => (self.any_type(), None),
                    true if reads => {
                    unreachable!("a level has no universe")
                    var,
                    variable: (name, level),
                    what
                    what,
                    what,
                    what,
                    what,
                    while let Tm::App(head, _) = ts.get(ty) {
                    whole.end = tree[clauses]
                    }
                    }
                    }
                    }
                    }
                    }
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
                    }),
                    });
                    },
                    },
                    },
                    },
                    };
                    };
                    };
                    };
                ", `",
                "_" => format!("argument {} of `{of}` in", k + 1),
                "` against `",
                "`"
                "`{name}` is an `abbrev` with no `unfolding` line of its own, so it unfolds everywhere already: on this {place} the name does nothing and can go"
                "`{name}` is an axiom, which has no body: on this {place} the name unfolds nothing"
                "a face that did not hold where the blank was written".into(),
                "bring the declaration under the limit"
                "{} writing {what} may speed this declaration up, because comparisons ran for {} of its {steps} steps without it. `antt info` at this place shows what antt filled in",
                "{} {} was filled in with a large term",
                && (of_the_group || clauses.len() > 1)
                &expected.plain(),
                &found.plain(),
                (&self.back.decls[decl.ix()].kind, self.of_a_helper(decl))
                (*ty, [*lhs, *rhs]) = (it.ty.some(), it.sides);
                (0, 1) => {
                (0, _) => {
                (_, 0) => format!("giving it yourself, {},", self.el.how_to_give(first)),
                (at[its.1.len()..].iter()).fold(var(*level), |f, &x| ts.add(Tm::App(f, var(x))))
                (cx, unify::Problem::Value { ty, lhs, rhs })
                (h, written.count())
                (here, ty)
                (here.levels.len() as u32).saturating_sub(told.lets),
                (it.0).is_some_and(|l| here.levels[l as usize] == depth - 1 - i)
                (it.head, it.param) = (self.head_name(head, at), self.text(param));
                (it.head, it.param) = (self.text(of), self.text(param));
                (None, both)
                (Origin::Placeholder { .. }, _) => {
                (self.calls(here, it).into_iter()).for_each(|it| cx.has_the_hypotheses(it));
                (self.el).list_as_unreachable(vec![(span(hole.place), name)], &shown);
                (self.el).note_an_elim_at_a_term(cx, subject, refusal, whole);
                (self.el).show_two_vals_metas_capped(&cx, self.st, None, &expected, &found);
                (self.el.named_bare(&self.text(it), None)).of_an_instance(instance)
                (self.el.named_to_unfold).extend(its.iter().map(|d| (*d, c, span(it.at))));
                (self.root(), problem)
                (self.root(), unify::Problem::Level { lhs, rhs })
                (Some(d), [its.ty, body].map(|t| self.with_metas(t)))
                (t.holes.get(&b.0)).is_some_and(|h| span(it.at).covers(span(h.place)))
                (tree[clauses].iter()).for_each(|c| self.el.metas.a_clause_is_read(span(c.at)));
                )
                )
                ),
                ),
                ),
                );
                );
                );
                );
                );
                );
                ..
                ..
                ..
                ..
                ..
                .and_then(|k| how.iter().rev().nth(k))
                .any(|it| matches!(it.kind, ArgKind::Named(by, _) if tree.name(by.label.name) == binder.name)),
                .collect(),
                .el
                .extend(binder.iter().map(|(x, name)| (x.0, &**name)));
                .extend(it.binder.iter().map(|(x, name)| (x.0, &**name)));
                .extend(it.binder.iter().map(|(x, name)| (x.0, &**name)));
                .filter(|_| told || (0..tree.tms()).map(Node::new).any(written_first));
                .find(|it| (tree, it.from) == is)
                .for_each(|it| assumed[it.ty.ix()] = true);
                .guests()
                .is_none_or(Option::is_some);
                .iter()
                .iter()
                .iter()
                .map(|k| ((at(k).start, at(k).end), k))
                .next()
                .notes
                .notes
                .position(|it| it.as_ref() == Some(binder));
                .push((left_out.describe(), at, it.steps));
                .push(Note::new(at, NoteKind::SolvedLate, said));
                .push(Note::new(span(*at), NoteKind::LargeSolution, said));
                .reported_under(&Default::default(), None)
                .rev()
                .solved_late
                .take_while(|it| !matches!(it.kind, ArgKind::Explicit(_)))
                .then_some((x, body))
                .under_symbols(&self.root.cx, self.st, &mut symbols)?;
                // (a blank that is under way is not come back to)
                // (a recursive field, in a face of its constructor)
                // (no name that means a variable where the blank stands)
                // (no text says whose it is: its place does)
                // (the extra level of a derived definition)
                0 => "",
                0 => format!("{what} ({steps} steps to write out){others}; {how}{rest} may {gain}"),
                1 => ", and giving the other in its own place,",
                [] => String::new(),
                [most @ .., last] => {
                [one] => format!(", and so was {one} beside it"),
                _ => ", and giving the others in their own places,",
                _ => "; at ",
                _ => "x",
                _ => (false, false),
                _ => (None, a),
                _ => continue,
                _ => format!(
                _ => format!("{what} too ({steps} steps){others}"),
                _ => None,
                _ => return,
                _ => {
                _ => {}
                _ => {}
                _ => {}
                _ if *depth == u32::MAX => ts.add(Tm::Meta(*m)),
                _ if under <= n => ts.push_children_under(t, under, &mut todo),
                after(
                after(
                after(&skeleton, &[])
                all.extend(if let Tm::Def(d, _) = it {
                all.extend(names.then_some(self.depths[k as usize].0 - 1));
                all.push(label);
                antt_text::names::bare(&self.declared_as(it)).into()
                antt_tree::syntax::Tm::App(_, args) => {
                antt_tree::syntax::Tm::Elim { motives: its, .. } => {
                at,
                at..at,
                before,
                binder,
                binder: field,
                binder: Thing::None,
                BlankOrigin::Hole => {
                body,
                break self.root.clone();
                by_result,
                call: call.map(val),
                clause,
                code,
                cof,
                continue;
                continue;
                crate::report::LARGE_SOLUTION_NOTE,
                crate::report::SOLVED_LATE_NOTE,
                cx.assuming(one.pop().expect("one branch").1, face)
                cx.clone()
                cx.in_the_guest(self.el.terms(), arena, guest)
                cx.passing_over(std::iter::once((level, span(at))))
                cx: root.clone(),
                dead[..dead.partition_point(|d| *d < self.depths[leaf as usize].0)].into();
                decl,
                entry,
                Err(d) => Referent::Def(DefId(d)),
                f
                false => to = half,
                family,
                family,
                family,
                family,
                first.describe()
                for it in &tree[cases] {
                format!(", at `{text}`")
                found,
                found: match found {
                fronts[dead.partition_point(|d| *d < t.depths[k as usize].0)],
                functions: Vec::new(),
                functions_of_blanks: Default::default(),
                has,
                has: self.level(has),
                head,
                head: con,
                Head::Con(all) => (all.iter().any(|it| it.0 == g.0), false),
                Head::Derived(it) => (it.sort.0 == g.0, it.from_outside),
                Head::FromOutside(it) => (it.0 == g.0, true),
                Head::Global(it, _) => (it.0 == g.0, false),
                header: None,
                helpers: Default::default(),
                here.cx = cx.alias(ours(&here, level), x, id);
                here.cx = cx.bind_phantom(id, (x != self.el.anon()).then_some(x));
                here.cx = cx.define(self.st, x, id, ty, v);
                here.cx = cx.displaying([], level, []);
                here.cx = match (value, var.map(|x| written(self, x)), function) {
                here.holds.1 = true;
                here.levels.push(cx.lvl().0);
                here[1..]
                hint: "",
                holds: (None, holds_otherwise(tree)),
                if *code != of_match::code_and_kind(&whole.0.case.taken.why).0 {
                if both
                if lacks && point {
                if left == 0 {
                if let (Some((expected, actual)), Some(sink)) = (both, self.el.comparing.clone()) {
                if let (Thing::Position(_), Some(super::KernelRef::Sort(sort))) =
                if let ArgPat::Named(label, p) = *pat
                if let DeclKind::Function { clauses, .. } = tree[g].kind {
                if let ScopedKind::Function { ty, .. } = self.back.decls[decl.ix()].kind =>
                if let Some(doing) = stopped.doing.and_then(|it| self.doing(it)) {
                if let Some(names) = var
                if let Some(skeleton) = var.and_then(|x| self.of_a_field(x)) {
                if row.is_some_and(|it| it.instance) {
                if self.el.seen.field_is_opened(id, k) == Some(true) {
                if self.holes.contains_key(&b.0) {
                if unread {
                if value.is_none() {
                in_a_form: false,
                inserted,
                is: FaceIs::Itself,
                it.head = "this blank, which stands as a type".into();
                it.item = self.head_item(head, at);
                it.stated_by = Some(self.text(con));
                it.steps.min(steps),
                it.written_as_a_blank = true;
                its.origin == BlankOrigin::StandIn && span(it.at).covers(span(its.at))
                k = k.bind(self.st, name, dom);
                k,
                Kind::Call(what) => {
                Kind::NestNotChecked => (
                Kind::NeverHolds(face, text, how) => {
                Kind::SignatureNotAdmitted => (
                Kind::Tactic(number) => {
                Kind::UnfoldsNothing => {
                Kind::VariableAtADearType(var) => {
                Kind::VariableLikeAConstructor {
                let ((x, id), term, ty) = (written(self, var), self.term(term), self.term(ty));
                let (any, origin) = (self.any_type(), self.stand_in(Span::default()));
                let (arena, node) = self.back.nodes[e.ix()];
                let (cx, face) = (self.cx(face), self.tm(face));
                let (cx, lhs, rhs) = (
                let (from, what) = part_of(self, from, "what is left of".into());
                let (from, what) = part_of(self, from, part);
                let (from, what) = part_of(self, from, String::new());
                let (here, ty) = (self.here_but(at, &told.dead), self.term(ty));
                let (label, mut ty) = ts.field(fields, k);
                let (lacks, point) = self.is_short(con, at);
                let (lhs, rhs) = (self.level(left), self.level(right));
                let (lhs, rhs) = (self.level(one), self.level(other));
                let (mut here, it) = t.place_of(it);
                let (part, because) = match self.constructor_at(at) {
                let (part, con) = (self.argument_of_the_type(con, part), self.text(con));
                let (terms, mut names) = (Vec::from_iter(terms.into_iter().flatten()), false);
                let (ty, at, _) = self.made.told.shown[ty.0 as usize];
                let (ty, value) = match untold {
                let (v, ty) = (self.eval(&here, term), self.eval(&here, ty));
                let (x, id) = written(self, var);
                let (x, id) = written(self, var);
                let [used, any] = [true, false].map(|it| name.is_none().then(|| own(it)).flatten());
                let a_sort = |t| {
                let again = matches!(
                let ahead = level.checked_sub(here.levels.len() as u32);
                let applied = meta::Applied {
                let around = self.el.in_arena(&self.back.decls[decl.ix()].ast);
                let at = before.map_or(usize::from(!leads || k > 0), |it| it + 1);
                let before = told.iter().rposition(|e| e.span.end <= failure.span.start);
                let binder = self.binder(binder);
                let body = self.el.def_body_read(d).and_then(|it| it.term());
                let both = [ty, body].map(|t| self.with_metas(t));
                let both = self.compared_at(stopped);
                let con = self.text(con);
                let deepest = [ty, Some(right), Some(left)]
                let determined = self.is_determined(head, &binder);
                let face = self.moved(&here, face);
                let face = self.term(face);
                let field = self.binder(field);
                let field = self.text(field);
                let first = cx.lvl().0 == 0 && cx.assumed.is_empty() && !here.in_a_form;
                let free =
                let function = match after {
                let guest = self.arena(arena).guest(node).expect("it is marked");
                let head = self.st.head_in_a_share(ty);
                let here = at.map_or(self.root.clone(), |at| self.place_of(at).0);
                let how = row.determined.get(passed as usize..).unwrap_or_default();
                let index = (here.cx.lvl().0).checked_sub(level + 1);
                let its = &made.told.blanks[b.0 as usize];
                let its = self.el.guard_of(c);
                let its = self.made.told.blanks[subject.0 as usize]
                let leads = self.made.stop.as_ref() == Some(it);
                let level =
                let level = ahead.map_or_else(|| ours(level), |n| Lvl(cx.lvl().0 + n));
                let level = cx.slot(written(self, var).1).flatten().map(|it| it.0);
                let level = here.levels[termmap::level_if_free(theirs, under, i)? as usize];
                let level = here.theirs(depth - 1 - i).filter(|l| *l < over).ok_or(())?;
                let m = self.el.metas.fresh(&self.root.cx, self.st, any, origin).0;
                let m = t.meta(b);
                let Meta::Blank(of) = of else {
                let more = level.checked_sub(here.levels.len() as u32);
                let mut own = |used| self.binder_of_a_side(at?, level - here.cx.lvl().0, used);
                let mut told = self.of_a_match(&whole.0, None);
                let name =
                let name = (name.map(|it| it.name).or(free).map(text)).or(primed);
                let name = index.and_then(|i| here.cx.k.lookup(self.st, i));
                let name = name.unwrap_or("_".into());
                let no_entry = unread && node.is_some_and(|ty| self.el.terms().get(ty) == Tm::Prf);
                let node = self.head_item(head, site).and_then(|it| it.node);
                let node = self.nodes.get(ty as usize).copied().flatten();
                let on_behalf = on_behalf.map(|it| self.meta(it));
                let passed = match node.map(|it| self.el.ast.get(it.1)) {
                let primed = (used.map(|it| text(it) + "'"))
                let problem = unify::Problem::universe_of(self.meta(of), self.level(level));
                let reads = untold && node.is_some_and(reads);
                let reads = |t| {
                let row = self.el.seen.row(GlobalId(g.0));
                let row = self.el.seen.row(GlobalId(g.0));
                let row = self.el.seen.row_of_kernel(&[super::KernelRef::Sealed(d)]);
                let short = applied && lacks && !point;
                let shown = self.el.show_tm(&cx, self.st, face).print().into_text();
                let shown = self.kernel_name(self.spelled(name));
                let skeleton = self.el.skeleton(ty);
                let Some((its, body)) = self.el.def_read(d).zip(body) else {
                let stands_in = ElabError::new(EK::CannotInfer, span(it.at), "");
                let stated = (stated && !unread).then(|| self.term(ty));
                let stated = stated.map(|it| self.moved(&here, it));
                let subject = Some(self.node_of(subject));
                let taken = its.map_or(Vec::new(), |cx| cx.writable(self.el));
                let terms = [ty, value].map(|it| self.nodes.get(it as usize).copied().flatten());
                let text = |it| self.el.terms().name_str(it).to_string();
                let told = self.by_a_tactic(*answer, it.open);
                let ty = self.eval(&here, ty);
                let ty = ty.map(|it| self.val(it));
                let under = |it: &Shown| self.made.told.shown[it.0 as usize].2;
                let untold = unread && !node.is_some_and(a_sort);
                let View::Pi { name, dom, cod } = view(self.st, head) else {
                let what = format!(
                let what = format!(
                let what = if again {
                let what = what.trim_start().to_string();
                let written = tree[args]
                let x = k.value(self.st, 0);
                levels.push(depth.checked_sub(x.0 + 1)?);
                levels: Default::default(),
                m,
                match first.then(|| self.under_the_line(face)).flatten() {
                met.push(m - FIRST_BLANK);
                meta: self.meta(subject),
                meta: self.meta(subject),
                meta: self.meta(subject),
                meta: self.meta(subject),
                Meta::Blank(b) => metas.push(self.meta(b)),
                Meta::Level(k) => levels.push(self.level_meta(k)),
                motives,
                name,
                name,
                name,
                names,
                node = *f;
                None
                None => places.push((it.at, vec![one])),
                None => return None,
                None => spine
                None => todo.push(k),
                None => ts.add(Tm::Var(Ix(skipped + shared - 1 - level))),
                None if self.lacks => {
                Ok(l) => Referent::Variable(ours(l) as usize),
                Ok::<_, ()>(ts.add(Tm::Var(Ix(over - 1 - level + bound))))
                Origin::ConType {
                Origin::ConType {
                Origin::Field {
                Origin::Implicit {
                Origin::Implicit { head, .. } | Origin::Field { con: head, .. }
                Origin::Placeholder { .. } if text == "_" => "a term in place of `_`".to_string(),
                Origin::Placeholder { span: site }
                Origin::Projected {
                Origin::Pruned {
                Origin::Refined { from, what, site }
                others.push(d);
                ref fields,
                return leads.then(|| self.guessing_at_the_stop(stopped.doing, stands_in));
                return None;
                return None;
                return None;
                said += &format!(
                said::hinted(self, it, told)
                said::hinted(self, it, told)
                self.el.back_to(around);
                self.el.derived_name(it.sort, &it.which)
                self.el.met_sealed(c);
                self.el.metas.as_a_function.insert(site);
                self.el.metas.is_not_owed(m)
                self.el.metas.is_not_owed(m);
                self.el.metas.left_out = Some(m);
                self.lacks = false;
                self.made
                self.notes_a_blocks_parameter(con, part, site);
                self.origin(at, BlankOrigin::Field { con, field })
                self.tree[names].iter().any(|name| name.at == it.place)
                site: Span::default(),
                Some(&solution) => {
                Some((it.at, self.compared_at(stopped)?))
                Some(_) => ts.add(Tm::Prf),
                Some(d)
                Some(here) => here.1.push(one),
                Some(k) if 3 + k < parts.len() as u32 => put(st, part(3 + k)),
                Some(known) => break known.clone(),
                Some(told) => told,
                Some(told) if !placed => ElabError { arena: 0, ..told },
                Some(ts.add(Tm::Var(Ix(ours - 1 - level + under))))
                sorts[k as usize] = Some(if cof { Val::COF_SORT } else { Val::INTERVAL });
                spine.into(),
                st.a_short_part(cx.k.lvl().0, whole, (crate::values::refused::SHORT, false))
                stated,
                subject,
                subject,
                subject: Some(subject),
                super::NfSide::are_of_later_refusals(&mut its, &jobs);
                symbols: Default::default(),
                t.a_check_waits(stand_in, (ty, it.at), on);
                t.el.metas.constraints[id.0 as usize].demanded.push(m);
                t.el.metas.has_failed(stand_in);
                t.eval(&here, it)
                text
                Text::Global(g, _) | Text::FromOutside(g) => named.push((tree.at(e), g)),
                Text::Unfold(names, _) => {
                Tm::Pi(x, _, b)
                Tm::Prf => meta::SpineAt::Prf,
                Tm::RecTy(fields)
                Tm::The(_, term) => Some(term),
                Tm::Var(i) => meta::SpineAt::Var(here.levels[here.levels.len() - 1 - i.0 as usize]),
                Tm::Var(i) => {
                told.insert(
                true => from = half + 1,
                ts.for_each_reachable(&terms, |_, it| {
                ty = self.st.inst(cod, x);
                ty,
                ty,
                ty,
                ty,
                UnifyError::LevelUnsolvable { lhs, rhs }
                UnifyError::Scope {
                unreachable!("two counts")
                use crate::ast::{Head, Tm as A};
                val: val(value),
                Val::COF_SORT => "φ",
                Val::INTERVAL => "i",
                value,
                value,
                value,
                value: Some(value),
                var,
                variables: Default::default(),
                waited
                wants,
                wants: self.level(wants),
                whole: Some(whole),
                Written::TermsAnd(&one, More::Patterns(block.then_some(&[])))
                x => format!("the argument `{}` of `{of}` in", crate::names::shown(x)),
                x if self.is_of_a_block(con, part) => {
                {
                {
                {
                {
                {
                {
                {
                | Tm::Bind(x, b)
                | Tm::CLam(x, b)
                | Tm::Ext(x, b)
                | Tm::ExtLam(x, b)
                | Tm::ILam(x, b)
                | Tm::Lam(x, b)
                |it: &&[Shown; 2]| at(it[0]).and_then(|k| self.depths[k as usize].1) == Some(leaf);
                || matches!(tree[tree.root()].kind, DeclKind::Mutual(all) if tree[all].contains(&d));
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } => {
                } else {
                } else {
                })
                });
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
            "_" => self.el.anon(),
            "antt skipped a check of its own work on {n} clause(s) or case(s) here: it could not read the right side a second time, and compared each with what it first read. The kernel still checks the term"
            && !self.made.holes.is_empty()
            && (it.0 as usize) < made.told.shown.len()
            && let (leaf, front @ 1..) = key(self, leaf)
            && let (ScopedKind::Function { ty, .. }, Some(how)) =
            && let Some((both, dead)) = self.to_serve.pop()
            && let Some((here, b, solution)) = self.to_solve.pop()
            && self.served_at.insert((leaf, front))
            &mut self.put,
            (
            (
            (&self.metas, &self.helpers, &self.instead),
            (all.iter().map(|&d| DefId(d)).collect(), root)
            (by.into_iter()).for_each(|by| self.el.metas.note_solved_at(m, span(by)));
            (cx, unify::Problem::Value { ty, lhs, rhs }),
            (from, format!("{what} {whole}"))
            (it.by).filter(|by| some && it.guards.is_none() && *by != it.at && t.has_faces(*by));
            (levels.collect(), it.calls.iter().map(call).collect())
            (self.el).note_once(Note::new(at, NoteKind::ImplicitBinders, text));
            (self.el).note_once(Note::new(it.at, NoteKind::NeverHolds, it.message()));
            (self.el.metas).level_is_of(self.level_meta(k), m, (hole, written));
            (self.el.metas).solve_level(self.level_meta(k), Level::constant(0));
            (self.el.opened_in_clauses).push(super::OpenedInAClause {
            (self.el.terms()).for_each_reachable(&[found], |_, it| {
            (t.el.binder_name(tok), t.el.binder_id(tok))
            (t.el.metas).solve_level(LevelParam(first + k), to);
            (tree.instances.iter()).flat_map(|it| tree[it.above_blocks].iter().chain([&it.here]));
            (ts.get(on) == Tm::Var(Ix(0)) && !antt_text::print::occurs(ts, f, 0))
            )
            ),
            ),
            ),
            ),
            );
            );
            );
            );
            );
            ..
            ..
            .and_then(|it| it.1.opened)
            .and_then(|k| row.determined.get(k))
            .collect();
            .contains(&antt_terms::globals::ItemRef::Def(d));
            .copied()
            .count()
            .def_read(d)
            .el
            .el
            .filter(of_hovers)
            .filter(|_| own && !self.helpers.contains_key(&d.0))
            .filter(|_| self.el.metas.waits_on(m).is_empty())
            .filter(|_| self.lines_of_goals > MOST_LINES)?;
            .filter(|e| self.tree.at(*e) == at)
            .filter(|it| !listed.contains(it))
            .filter(|it| ***it == *name)
            .find(|it| it.0.var == x);
            .g
            .get(&b.0)
            .holes
            .in_hand
            .is_none_or(Option::is_some)
            .is_some_and(|it| it.1.is_empty());
            .iter()
            .iter()
            .iter()
            .iter()
            .map(Node::new)
            .map(|e| e.ix());
            .map(|it| it.name)
            .map(|k| format!("?ℓ{k}")),
            .map_or(m, |b| self.meta(Blank(b as u32)))
            .rposition(|it| it.as_ref() == Some(binder));
            .st
            .tail()
            .telescope
            .then_some(())?;
            .where_names
            .zip(&tree[lines])
            .zip(fields.iter().map(labels))
            // (a `where` function's clause is no case of the match around it)
            // (a kept context copies its lists' spines, one pointer for 64 entries)
            // (a type that the term states holds its neighbors' values at its faces)
            // (nothing is said of a call that the text doesn't show so: a host built it, or a `use` line renamed its head)
            // (the face holds where its value is read)
            // (the session words it, from what is left here)
            // (what was too long to read is left out of the words, which stand)
            <= 1;
            ]);
            _ => "_",
            _ => &[],
            _ => (decl == root).then_some(0),
            _ => (depth, leaf),
            _ => (e, 0),
            _ => (false, false),
            _ => (LevelParam(p), k),
            _ => break None,
            _ => cx.clone(),
            _ => false,
            _ => false,
            _ => false,
            _ => match words::worded(self, it) {
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => only = false,
            _ => return,
            _ => self.declared_as(it),
            _ => self.el.named_bare(&self.text(it), None),
            _ => self.el.terms().name(text),
            _ => self.text(head),
            _ => v,
            _ => Vec::new(),
            _ => {}
            _ => {}
            above: Map::default(),
            ahead,
            all.extend(up.take_while(|k| depths[*k as usize] > leaf.own[1]));
            all[..later.unwrap_or(first)].iter().any(Option::is_none)
            antt_tree::syntax::Tm::Unfold(names, _) => {
            antt_values::FIRST_BLANK.. => (self.level_meta(p - antt_values::FIRST_BLANK), k),
            arguments.extend(named.map(|x| self.kernel_name(tree.name(tree[*x].name))));
            at = told.steps[k as usize].0;
            at.push(match ts.get(a) {
            at: tok,
            at_holes: Vec::new(),
            b.0,
            back,
            beginnings,
            beneath: Map::default(),
            blank,
            BlankOrigin::Component { from, field } => {
            BlankOrigin::Field { con, field } => {
            BlankOrigin::Hole => Origin::Hole { span: site },
            BlankOrigin::Implicit {
            BlankOrigin::Implicit {
            BlankOrigin::Pruned { from, on_behalf } => {
            BlankOrigin::Refined { from, part } => {
            BlankOrigin::StandIn | BlankOrigin::Called { .. } => self.stand_in(site),
            BlankOrigin::StatedByCon { con, part, applied } => {
            BlankOrigin::TypeOfBinder {
            BlankOrigin::Written | BlankOrigin::TypeOfBinder { .. } => {
            Blocked::FlexFlex => BlockReason::FlexFlex,
            Blocked::Hole => BlockReason::Hole,
            Blocked::LevelNonUnitary => BlockReason::LevelNonUnitary,
            Blocked::NonLinear => BlockReason::NonLinear,
            Blocked::NotAPattern => BlockReason::NotAPattern,
            Blocked::NotInvertible => BlockReason::NotInvertible,
            Blocked::Occurs => BlockReason::Occurs,
            Blocked::OccursUnread => BlockReason::OccursUnread,
            Blocked::PruningTypeIllFormed => BlockReason::PruningTypeIllFormed,
            Blocked::Scope => BlockReason::Scope,
            Blocked::ScopeUnread => BlockReason::ScopeUnread,
            Blocked::StuckElimination => BlockReason::StuckElimination,
            Blocked::TermWaits => BlockReason::TermWaits,
            Blocked::TypeNotKnown => BlockReason::TypeNotKnown,
            Blocked::UnderFace(_) => BlockReason::UnderFace(
            Blocked::UnfoldedSince => BlockReason::UnfoldedSince,
            BlockReason::Chosen
            boundary,
            Branches::Split(mut one) if one.len() == 1 => {
            Cof::And(a, b) => todo.extend([(a, a_part), (b, a_part)]),
            Cof::Eq(Dim::Var(x), Dim::Var(y)) if x == y => return true,
            Cof::Eq(Dim::Zero, Dim::Zero) | Cof::Eq(Dim::One, Dim::One) => return true,
            Cof::Forall(_, it) => todo.push((it, true)),
            Cof::Or(a, b) => todo.extend([(a, true), (b, true)]),
            Cof::Var(_) if a_part => return true,
            contexts: Map::default(),
            continue;
            continue;
            cx,
            Dead::AtAPartialType => Written::AtAPartialType(node),
            Dead::Binders => Written::TermsAnd(&one, More::Binders),
            Dead::InAV => Written::InAV(node),
            Dead::Patterns { block } => {
            Dead::Section => Written::Section(node),
            Dead::Telescope => Written::TermsAnd(&one, More::Telescope),
            Dead::Term => Written::Term(node),
            Dead::TubeInAFace => Written::TubeInAFace(node, span(at)),
            decided: decided_by_matches(&told.steps),
            DeclKind::Data { cons, .. } => tree.name(tree[cons][k as usize].name.name),
            DeclKind::Function { clauses, .. } => &tree[clauses],
            DeclKind::Mutual(all) => tree[all].iter().position(|it| *it == decl),
            depths: depths_and_leaves(&told.steps),
            determined: (self.of_a_helper(decl)).unwrap_or(vec![How::UNKNOWN; telescope.len()]),
            EK::BoundaryMismatch
            EK::TypeMismatch
            EK::TypeMismatch,
            el,
            else {
            else {
            false => "`unfolding` line",
            false => format!(
            false => t.el.side_jobs.clear(),
            false => termmap::map_vars_of_a_graph(ts, self.st, t, &mut |_, under, i| {
            for &g in &tree[block] {
            for (k, failure) in late.with_the_others().into_iter().enumerate() {
            for d in all {
            for k in 0..fields.len() {
            for left in (0..=n).rev() {
            for pat in lists.flat_map(|it| &tree[it]) {
            from_outside: names_it && from_outside,
            fronts.push(*self.unread.entry((front, level)).or_insert(next));
            functions,
            head = f;
            head = f;
            head = f;
            head: String::new(),
            header,
            helper |= matches!(node, Tm::Def(d, _) if self.helpers.contains_key(&d.0));
            helper |= self.a_helper_out_of_view(d);
            helpers,
            helpers: Map::default(),
            here = self.step(here, &steps[k as usize].1, after, how);
            here.cx = (here.cx).bind_unwritten(self.st, self.el.terms().name(x), ty);
            here.cx.lvl().0,
            here.levels.push(level);
            HoleIs::Goal { blank, .. } => Some((blank.0, hole)),
            HoleIs::Unreachable(_) => None,
            holes: made.holes.iter().filter_map(by_blank).collect(),
            if !told.is_empty() {
            if (its.1, its.2, self.sides.get(&it).copied()) == key && k < under {
            if it.failed {
            if k + 1 == places.len() && made.large.len() > TOLD {
            if k > 0 || !finished || it.steps < A_LONG_WAIT.max(steps / 2) {
            if let (false, Some(on)) = (guarded.contains(&b), it.waits_for) {
            if let (Tm::Def(d, _), true) = (node, some) {
            if let (true, Some((_, cx))) = (motives.is_empty(), cx) {
            if let DeclKind::Function { clauses, .. } = tree[d].kind
            if let HoleIs::Unreachable(face) = hole.is {
            if let Meta::Blank(b) = *on {
            if let Some(c) = self.el.seen.row(GlobalId(it.item.0)).opens_by() {
            if let Some(Some(it)) = self.st.in_a_share(|st| {
            if let Step::Bind {
            if let super::KernelRef::Sealed(c) = self.el.seen.row(GlobalId(g.0)).kernel {
            if let Text::Elim { cases, .. } = tree[e] {
            if let Tm::Meta(MetaId(m @ FIRST_BLANK..)) = node {
            if new == kids { t } else { ts.rebuild(t, &new) }
            if self.el.metas.left_out.is_none() {
            in_hand: None,
            inserted || var.is_some_and(|x| tree[x].origin == antt_tree::syntax::Origin::Inserted)
            instance: matches!(it, Thing::Instance(_)),
            instead: Map::default(),
            item: None,
            jobs.extend(its);
            kernel: self.el.seen.row(GlobalId(g.0)).kernel,
            lacks: false,
            let (cx, expected, found) = (self.cx(expected), self.val(expected), self.val(found));
            let (cx, found, state) = (self.cx(found), self.tm(found), self.el.signature_state);
            let (cx, ty) = (&here.cx, self.eval(&here, ty));
            let (cx, ty) = (t.root(), t.any_type());
            let (data, ts) = (self.el.data_read(c.data)?, self.el.terms());
            let (first, steps) = &here[0];
            let (front, next) = (fronts[fronts.len() - 1], self.unread.len() as u32 + 1);
            let (here, ty) = (self.here_but(at, &dead), self.term(ty));
            let (kind, said) = match it.kind {
            let (left_out, at) = (self.origin(it.at, it.origin), span(it.at));
            let (level, ty) = (here.cx.lvl().0, sort.unwrap_or(self.any_type()));
            let (lhs, rhs) = (self.level(left), self.level(right));
            let (m, _) = self.el.metas.fresh(&self.root.cx, self.st, any, origin);
            let (m, at) = (self.meta(b), self.made.told.shown[fits.0 as usize].1);
            let (m, at) = open_at(ts, node, ours + under)?;
            let (m, by) = (self.meta(b), self.made.told.blanks[b.0 as usize].solved_at);
            let (m, nothing) = t.el.metas.fresh(&cx, t.st, ty, origin);
            let (m, spine, depth) = &metas[&(b - FIRST_BLANK)];
            let (mut k, mut ty) = (self.cx(Shown(it as u32)).k, self.val(Shown(it as u32)));
            let (stand_in, behind) = (t.meta(stand_in), behind.map_or(nothing, |it| t.tm(it)));
            let (Thing::Item(g), Thing::Position(k)) = (con, part) else {
            let (Tm::Var(Ix(shared)), Tm::Var(Ix(skipped))) = (ts.get(part(1)), ts.get(part(2)))
            let (tree, marks) = (self.tree, antt_tree::syntax::Marks::WHOLE_PATH);
            let (ty, at, _) = self.made.told.shown[ty.0 as usize];
            let (ty, body) = (el.def_read(entry)?.ty, el.def_body_read(entry)?.term());
            let [(expected, _), (found, _)] =
            let [of, a, b] = [ty.unwrap_or(Val::NONE), *lhs, *rhs].map(|v| self.st.solved(v));
            let above = || crate::scope::OpenedHere::above(&self.el.opened, k);
            let after = todo.last().map(|next| &steps[*next as usize].1);
            let ahead = Vec::from_iter(ahead.iter().map(|it| self.binder(*it)));
            let all = [left, right, ty.unwrap_or(left)];
            let all = all.iter().map(|it| t.level_of(it)).collect();
            let applied = match told.origin {
            let applied = |(level, its): &(u32, Rc<OpenAt>)| {
            let around = self.el.in_arena(&self.back.decls[decl.ix()].ast);
            let at = crate::message::Place::range(self.el.src, &lines, span(at));
            let at = if leads { 0 } else { told.len() };
            let at = if text.is_empty() {
            let at = |it: Shown| self.made.told.shown[it.0 as usize].1;
            let bare = whole.then(|| crate::names::shown(&self.text(con)).into_owned());
            let before = match (k, long.len()) {
            let behind = made.told.blanks[stand_in.0 as usize].behind;
            let behind = termmap::map_nodes_of_a_graph(ts, t.st, behind, false, &mut bare);
            let below: Rc<[u32]> =
            let beside = Vec::from_iter(
            let binders = termmap::peel_telescope(ts, sort.formation_ty).0;
            let clause = whole;
            let cof = t.el.cof_val(cx, t.st, face);
            let cx = contexts.iter().find(|it| whole.covers(it.0));
            let dead = self.but_the_lets_that_wait(b, at);
            let dims = self.el.data_read(c.data)?.con(c).dims as usize;
            let entry = el.seen.definition_met(&name)?;
            let face = t.tm(face);
            let field = self.term(*field);
            let fields = row.telescope.iter().filter(|it| it.is_none()).count();
            let fields = self.el.record_read(id).expect("admitted").fields;
            let first = places.next().unwrap_or(all.len());
            let fits = |it: &&(u32, Rc<OpenAt>)| it.1.0 == m && at.starts_with(&it.1.1);
            let from = t.meta(from);
            let from_the_end = skeleton
            let half = (from + to) / 2;
            let here = self.here(self.made.told.shown[at.0 as usize].1);
            let here = self.here_but(at, &self.made.told.blanks[b.0 as usize].dead);
            let hole = told.origin == BlankOrigin::Hole;
            let how = (unread, self.decided.contains(&k));
            let how = match (first, beside.len()) {
            let is = |it: &(Option<u32>, _)| {
            let its =
            let its = told.shown[it.0 as usize];
            let its = Vec::from_iter(
            let kids = Vec::from_iter(ts.children_under(t).into_iter().map(|it| it.0));
            let later = places
            let level = here.levels.len() as u32;
            let levels = it.levels.iter().map(|&l| Lvl(ours(l)));
            let listed = listed.contains(&Meta::Blank(b));
            let lists = tree[clauses].iter().filter_map(|it| it.pats);
            let m = self.stands_for(b, &here, applied);
            let mut all = (0..tree.tms()).map(antt_tree::syntax::TmId::new);
            let mut all = Vec::new();
            let mut arg = |st: &mut Reader<'_, '_>, level: u32| match level.checked_sub(shared) {
            let mut bare = |_: &mut Reader<'_, '_>, _, it| match ts.get(it) {
            let mut its = t.el.jobs_for_the_words_of(&no);
            let mut places = (0..all.len()).filter(|&k| all[k].as_ref() == Some(binder));
            let mut said = match k {
            let mut val = |it| {
            let named = lets.iter().filter(fits).last().filter(|it| written(&it.0));
            let named = tree[binders].iter().flat_map(|b| &tree[b.vars]);
            let new = Vec::from_iter(kids.iter().map(|it| put(st, *it)));
            let nothing = t.el.terms().add(Tm::Prf);
            let of = (self.head_name(head, at), self.binder(binder));
            let of = crate::names::shown(of.rsplit('.').next().unwrap_or_default()).into_owned();
            let of = crate::names::shown(sort.name.rsplit('.').next()?).into_owned();
            let of = self.sort_of(GlobalId(g.0));
            let of_the_group = d == tree.root()
            let one = (self.origin(it.at, it.origin), it.steps);
            let origin = self.of_a_twin(told);
            let origin = t.level_origin(at, origin);
            let origin = t.stand_in(span(by));
            let others = match &beside[..] {
            let own = under(left).max(under(right)).max(ty.map_or(0, under));
            let part = |k: u32| ts.arg(parts, k as usize);
            let place = spine.iter().position(is).ok_or(())? as u32;
            let refusal = refusal.filter(|it| whole.covers(it.span));
            let rest = match beside.len() {
            let root = match *root {
            let row = self.el.seen.row(GlobalId(g.0));
            let said = format!(
            let skeleton = self.el.skeleton(*ty);
            let Some((t, under)) = todo.pop() else { break };
            let Some(k) = next else {
            let sort = &data.sorts[data.con(c).sort as usize];
            let stand_in = t.meta(b);
            let super::KernelRef::Con(c) = row.kernel else {
            let super::KernelRef::Con(c) = self.el.seen.row(GlobalId(g.0)).kernel else {
            let text = crate::report::implicit_binders_note(&Vec::from_iter(&ahead));
            let text = self.el.written_at(at);
            let text = self.el.written_briefly(span(it.at));
            let Text::Elim {
            let there = ts.rebuild_free_vars(body, &mut |ts, _, i, bound| {
            let Thing::Item(g) = con else { return None };
            let to = solved.next_if(|it| it.0 == k);
            let to = to.map_or(Level::constant(0), |it| t.level_of(&it.1));
            let tok = t.tok(x);
            let told = matches!(how.get(first), Some(Some(it)) if *it != How::ByResult);
            let ts = t.el.terms();
            let under = self
            let under = |it: Shown| self.made.told.shown[it.0 as usize].2;
            let unread = dead.binary_search(&level).is_ok();
            let up = std::iter::successors(*outer, |k| steps[*k as usize].0);
            let var = |level: u32| ts.add(Tm::Var(Ix(ours + under - 1 - level)));
            let what = format!(
            let what = match &left_out {
            let whole = all.any(|e| tree.at(e).start == site.start && tree.marks(e).has(marks));
            let whole = crate::values::refused::Pair::new(of, [a, b]);
            let whole = span(self.tree.at(e));
            let whole = t.el.describes(&t.el.metas.entry(from).origin);
            let written = told.origin == BlankOrigin::Written;
            let x = match ty {
            LevelOrigin::Argument { head, param } => {
            LevelOrigin::OfAForm(what) => it.head = format!("this {what}, which stands as a type"),
            LevelOrigin::OfAMotive => it.head = "the types that this `elim`'s motive gives".into(),
            LevelOrigin::StatedByCon { con, of, param } => {
            LevelOrigin::UniverseOf(_) => {
            LevelOrigin::UniverseOf(b) => Some((b, k)),
            LevelOrigin::Written => it.written_as_a_blank = true,
            lhs,
            lifted,
            lines_of_goals: Default::default(),
            m
            made,
            Mark::Argument(name) => cx.before_the_argument(self.kernel_name(self.spelled(name))),
            Mark::Calls(ref it) => {
            Mark::Form | Mark::Header(_) => cx.clone(),
            Mark::Function { .. } | Mark::Helper { .. } | Mark::Opened { .. } => cx.clone(),
            Mark::Guest(e) => {
            Mark::Leaf(ref it) => self.at_a_leaf(here, it),
            Mark::PassedOver(level, at) => {
            Mark::SectionsPlace(level) => cx.has_a_sections_place(ours(level)),
            match *it {
            match instead.get(&(b - FIRST_BLANK)) {
            match places.iter_mut().find(|here| here.0 == it.at) {
            match self.contexts.get(&key(self, k)) {
            match self.levels[half] < ours {
            match tree[e] {
            match tree[e] {
            match tree[e] {
            match ts.get(t) {
            matches!(hole.is, HoleIs::Goal { probe: None, .. }) && !self.universes.contains_key(&b);
            Matter::ByATactic { answer, .. } => {
            Matter::KernelRejected(ElaborationMetALimit { stopped, .. }) => {
            Matter::KernelRejected(KernelRejected::ElaborationMetALimit { stopped, .. }) => {
            Matter::OfAMatch {
            Meta::Blank(b) => (Some(self.meta(b)), None),
            Meta::Blank(b) => theirs.metas.insert(t.meta(b), hole),
            Meta::Blank(b) => {
            Meta::Blank(b) => {
            Meta::Level(_) => false,
            Meta::Level(_) => false,
            Meta::Level(k) => (None, Some(self.level_meta(k))),
            Meta::Level(k) => theirs.levels.insert(k as usize, hole),
            metas: Map::default(),
            motives,
            name,
            name: name.clone(),
            name: self.text(it),
            named.2.extend(if let Tm::Def(d, _) = it {
            names: told.names.iter().map(|(n, it)| (n.0, &**it)).collect(),
            next = steps[k as usize].0;
            node = Some(*f);
            node: node.filter(|_| names_it).map(|it| (self.el.ast.tree(), it)),
            nodes,
            None
            None => "make this declaration much cheaper to check",
            None => (self.root.clone(), any),
            None => self.el.metas.fresh(&here.cx, self.st, ty, origin).1,
            None => told,
            None => {}
            None if !told.owed && !self.made.told.fits.iter().any(|it| it.0 == b) => {
            NoteKind::CasesNotChecked,
            of_the_hole: None,
            Ok::<_, ()>(ts.add(Tm::Var(Ix(arity - 1 - place + bound))))
            on.rotate_right(1);
            on: Vec::from_iter(blank),
            on_levels: Vec::from_iter(level),
            open.retain(|it| !unlisted.contains(&it.id));
            Origin::Implicit { binder, .. } | Origin::Field { field: binder, .. } => binder.shown(),
            Origin::Lifted {
            origins: 0,
            other => other.describe(),
            over_lets: false,
            param: String::new(),
            PFace {
            placed: (0..tree.tms())
            put: Default::default(),
            rank(it).and_then(|_| left_out.pop()).map_or(b, |it| it.1),
            reason: BlockReason::TermWaits,
            refined_from: None,
            refusal.message.append(crate::m![
            rest = cod;
            rest = cod;
            return (known.clone(), t);
            return all;
            return false;
            return false;
            return false;
            return false;
            return from_the_end
            return known.0;
            return m;
            return m;
            return m;
            return m;
            return None;
            return Ok(open);
            return self.el.metas.is_not_owed(stand_in);
            return self.st.left_out();
            return t;
            return t;
            return true;
            return UnifyError::Mismatch;
            return;
            return;
            return;
            return;
            return;
            return;
            return;
            rhs: lhs,
            root: Here {
            run: self.el.metas.new_check(),
            said,
            said,
            self.above.entry(k).or_insert_with(above).clone()
            self.arena(tree)
            self.arrive_at(at);
            self.binds_its_own(id, sides);
            self.contexts.insert(key(self, k), here.clone());
            self.el
            self.el
            self.el
            self.el.ast.get(node)
            self.el.back_to(around);
            self.el.decided_as_told.push((span(it.at), m));
            self.el.in_arena(self.arena(self.back.nodes[text.ix()].0));
            self.el.metas.constraints[id.0 as usize].own = own;
            self.el.metas.is_not_owed(m);
            self.el.metas.is_not_owed(m);
            self.el.metas.is_not_owed(m);
            self.el.metas.is_shown_as(m, twin.0);
            self.el.metas.of_a_block.insert(site, (of, bare));
            self.el.note_once(Note::new(span(it.place), kind, said));
            self.el.signature_state = state;
            self.el.was_looked_up(&cx, (found, span(at)), of);
            self.eval(here, ty),
            self.instead.extend(there.map(|it| (b.0, it)));
            self.is_solved(&here, b, fits);
            self.is_solved(&here, b, solution);
            self.lacks |= number != u32::MAX;
            self.made.told.blanks[b.0 as usize].solution.is_none(),
            self.metas.insert(b.0, (m, [].into(), u32::MAX));
            self.moved(here, value),
            self.names
            self.names
            self.root(),
            self.served(both, &dead);
            self.sides.extend(all.map(|it| (it, all)));
            self.st,
            self.st.m.holds_beside(level as usize / 2);
            self.st.step_by(u64::from(level / 64));
            self.stands_in(&here);
            self.term(ty),
            self.term(value),
            self.the_forms_that_were_put();
            self.to_serve.extend(its);
            self.tree[e],
            self.under_the_line = Some((under, self.el.body_symbols.borrow().clone()));
            self.under_way.pop();
            self.under_way.push(b.0);
            served_at: Default::default(),
            shown.get_or_insert(it);
            shown_from: (once && self.el.toks.generated(tok).is_none()).then_some(depth),
            sides: Map::default(),
            SidesThatWaited::Levels { left, right } => {
            SidesThatWaited::Universe { of, level } => {
            SidesThatWaited::Values { left, .. } => Some(left),
            SidesThatWaited::Values { left, right, ty } => {
            site,
            site: span(at),
            Solvers::CandidateRefused { .. } => UnifyError::Mismatch,
            Solvers::Levels { one, other, .. } => {
            Solvers::NoUniverse {
            Solvers::Occurs { subject } => UnifyError::Occurs {
            Solvers::OffItsBoundary { subject } => UnifyError::OffItsBoundary {
            Solvers::OutOfScope { subject, level } => {
            Solvers::Universe {
            Some((self.constructor_at(at)?.1 < fields + dims, dims == 0))
            Some(_) => return,
            Some(A::Head(head) | A::OpApp { op: head, .. }) => match head {
            Some(crate::ast::Tm::Head(crate::ast::Head::Derived(it))) => {
            Some(hole) => self.goal(&here, hole, ty),
            Some(match &*ts.name_str(binders.get(k as usize)?.0) {
            Some(Meta::Blank(b)) => told.about(self.meta(b)),
            Some(Meta::Level(k)) => told.about_a_level(self.level_meta(k)),
            Some(named.map_or(node, applied))
            Some(solution) => self.to_solve.push((here, b, solution)),
            Some(stop) if stop.kind() == Kind::KernelRejected(KernelKind::ResourceLimit) => {
            Some(super::unfold::Plan {
            Some(ty) => {
            Some(View::Record { id, .. }) => vec![id],
            span(hole.place),
            span(tree[tree.root()].name.at),
            span,
            spine.push(match ts.get(a) {
            st,
            stated_by: None,
            std::mem::take(&mut self.lacks),
            Step::Assume { face } => {
            Step::Bind {
            Step::Bind { .. } => (depth + 1, leaf),
            Step::Mark(Mark::Form) => here.in_a_form = true,
            Step::Mark(Mark::Header(k)) => here.header = Some(k as usize),
            Step::Mark(Mark::Helper { decl, call }) => self.helper(&mut here, decl, call),
            Step::Mark(Mark::Leaf(_)) => (depth, Some(k)),
            Step::Mark(Mark::Opened {
            Step::Mark(ref mark) => here.cx = self.marked(&here, mark),
            Step::NoEntry { var } => {
            Step::OutOfReach { var } => {
            Step::Rename { var, level } => {
            Step::Solved { var, term, ty } => {
            super::determined::told_among_the_last(&it, skeleton.len())
            symbols,
            t,
            t.block_reason(it.why)
            t.el.metas.fresh_level(origin);
            t.el.metas.is_guarded_by(m, id, nothing);
            t.el.metas.is_guarded_by(stand_in, id, behind);
            t.el.metas.level_lists.insert(span(*at), all);
            t.el.tell_at_the_horizon(end.as_ref().unwrap_or(root), t.st, Vec::new())
            t.here(Some(k));
            t.names
            t.origin(*at, *origin)
            telescope,
            text: self.el.written_briefly(span),
            Text::App(_, args) if tree.at(e).start == site.start => (tree[args].iter())
            Text::App(h, args) => {
            Text::Con(all) if all.len() == 1 => Some((Thing::Item(tree[all][0]), written)),
            Text::Lam(..) | Text::Sys(_) | Text::Hcom { .. } | Text::Com { .. } | Text::Vin(_)
            Text::Prf(it) | Text::Cof(it) if !assumed[e.ix()] => todo.push((it, false)),
            Text::Section(h, places) => (h, tree[places].iter().flatten().count()),
            Text::Sub(_, all) => todo.extend(tree[all].iter().map(|it| (it.cof, false))),
            Thing::Bare(n) | Thing::Implicit(n) | Thing::Instance(n) => self.spelled(n).into(),
            Thing::Decl(_) | Thing::OwnCon(..) => {
            Thing::Decl(d) => tree.name(tree[d].name.name).into(),
            Thing::Decl(decl)
            Thing::Field(g, _) => {
            Thing::Implicit(_) | Thing::Instance(_) => self.el.named_implicit(&self.binder(it)),
            Thing::Item(g) => self.el.named_by_its_row(GlobalId(g.0)),
            Thing::Item(g) => {
            Thing::Item(g) | Thing::Field(g, _) => self.el.name_of_the_row(GlobalId(g.0)).into(),
            Thing::Label(_, instance) => {
            Thing::None => "_".into(),
            Thing::OwnCon(d, k) => self.own_con(d, k).into(),
            Thing::Position(_) => self.el.label_named(&self.text(it)),
            Thing::Position(k) => k.to_string(),
            Thing::Text(n) | Thing::Label(n, _) => tree.name(n).into(),
            Thing::Var(x) => self.el.named_at(self.tok(x)),
            Thing::Var(x) => tree.name(tree[x].name).into(),
            Thing::Written(_) => self.el.named_so(&self.text(it), None),
            Thing::Written(at) => self.el.written_at(span(at)).into(),
            Tm::App(f, x) if let Tm::Var(x) = ts.get(x) => {
            Tm::CofAnd(..) => {}
            Tm::CofSym(d) => symbols.push(d),
            Tm::Def(..) | Tm::DataTy(..) | Tm::RecordTy(..) => self.st.m.open(v),
            Tm::Def(d, _) => {
            Tm::Meta(m) => break Some((m, levels.into_iter().rev().collect())),
            Tm::The(ty, body) => {
            to_serve: Vec::new(),
            to_solve: Vec::new(),
            told = &self.made.told.blanks[from.0 as usize];
            told = plainly(it, &format!("{at}; its terms cannot be shown"));
            told = self.of_a_member(text, told);
            told = told.came_out_of(self.back.nodes[text.ix()].0);
            told.splice(
            tree,
            tree.walk(name, |it| listed.insert(it));
            tree[binders]
            true => "`unfold … in`",
            true => format!(
            true => super::NfSide::are_of_later_refusals(&mut jobs, &t.el.side_jobs),
            true => t,
            ts,
            ty: None,
            under_the_line: None,
            under_way: Vec::new(),
            UnifyError::Mismatch,
            universes: (0..).zip(&told.level_blanks).filter_map(universe).collect(),
            unlisted.extend((!listed).then(|| t.el.metas.shown(stand_in)));
            unlisted.insert(t.el.metas.shown(m));
            unreachable!("a function")
            unreachable!("a function")
            unreachable!("a metavariable at its spine")
            unreachable!("an item")
            unreachable!("an open line")
            unreachable!("an open line")
            unreachable!("it has a blank")
            unread: Map::default(),
            use antt_tree::syntax::{ArgPat, Pat};
            Vec::from_iter((0..tree.decls()).map(|d| tree[DeclId::new(d)].sealing.unfolding));
            Vec::from_iter(self.el.labels_from_a_name(field).into_iter().skip(its_own))
            waited.extend(it.is_late().then_some(it));
            while let crate::ast::Tm::App(f, _) = self.el.ast.get(node) {
            why = UnifyError::LevelUnsolvable { lhs, rhs };
            written_as_a_blank: false,
            {
            {
            {
            |it: &BlankTold| it.owed && it.origin == BlankOrigin::StandIn && span(it.at) == at;
            |l: &antt_tree::ids::Level| l.params.iter().any(|it| it.0 >= antt_values::FIRST_BLANK);
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } = self.tree[e]
            } = told.steps[k as usize].1
            } => UnifyError::SolutionPretype {
            } => UnifyError::SolutionUniverse {
            } => {
            } => {
            } => {
            } else {
            } else {
            } if let Some((con, _)) = self.constructor_at(at) => {
            } if matches!(self.kernel(con), Some(super::KernelRef::Con(_))) => {
            })
            })
            })
            }) => self.an_open_line(&here, decl, [value, ty], fields),
            }) {
            }),
            });
            });
            });
            });
            });
            },
            },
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
        #[expect(clippy::disallowed_methods, reason = "the group's own items")]
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &self.said[it.0 as usize]
        (0..made.told.level_blanks.len() as u32)
        (at.into_iter()).for_each(|at| self.el.metas.note_solved_at(m, span(at)));
        (cx, problem): (Cx, unify::Problem),
        (el.metas).post_as_told((&cx, span(at)), problem, told_as, (metas, levels), reason)
        (head, site): (Thing, Place),
        (here, t)
        (made, tree, back, said): (&'t Made, &'t Tree, &'t Back<'a>, &'t [Refusal]),
        (node != t && ts.get(node) == Tm::CofTop).then(|| ts.add(Tm::Var(Ix(index + under))))
        (on, reason): (&[Meta], BlockReason),
        (open && bare && at.start < at.end && self.at_holes.iter().any(|it| it.0 == at))
        (self.lacks, self.in_hand) = (false, it.text);
        (self.levels.get(from) == Some(&ours)).then_some(from as u32)
        (self.metas).insert(
        (stop.comparing).filter(|it| (it.0.0.max(it.1.0) as usize) < all)
        (t, under) = (body, under + 1);
        (text, how): (antt_tree::syntax::TmId, Dead),
        (unread, decided): (bool, bool),
        )
        ) = (&mut problem, &why, &kind)
        ));
        ));
        );
        );
        );
        );
        );
        );
        );
        .any(|it| matches!(it, antt_tree::finding::Aside::InACopy(_)));
        .collect();
        .filter(in_the_body);
        .filter(|it| it.1.owed)
        .filter_map(|it| it.guards)
        .iter()
        .map(Blank)
        .map(|it| it.0)
        .told
        .waiting
        .zip(&made.told.blanks)
        // (a blank that meets a hole waits with it)
        // (a function type may stand behind a definition)
        // (a host may give several holes one place)
        // (a recursive call that is not served stands as a hole of which nothing is told)
        // (and one at a hole's very place waits for no term beside it)
        // (its origin, context or type may lead back to it: there it has a twin, over fewer `let`s, or bare)
        // (of the holes that it waits for, those in its own text)
        // (the head, which is listed behind its arguments, is what is to be written)
        // (the instances in scope are listed in the tree, and are no part of the text)
        // (the kind is the core's: a host may give several texts one place, and the words may have found another)
        // (the solution of a whole names the part that asks for it)
        // (what a type is shows at sight)
        // (what gets smaller at a call is read off the call's text, so a print writes each implicit argument on which a clause matches)
        // (words that blame antt go on as they are: the telling notes them, and keeps the core's refusal)
        _ => false,
        _ => None,
        _ => Some((false, it.at.start)),
        _ => {
        after: Option<&Step<u32>>,
        all
        all
        all
        all.dedup();
        all.filter_map(one).max_by_key(|it| it.1)
        all.find(|it| it.tree() == number).unwrap_or(self.el.ast)
        all.push(match step {
        all.sort();
        at.reverse();
        at: Place,
        at: Place,
        at: Place,
        binder: &ImplicitBinder,
        BlankOrigin::Component { .. } | BlankOrigin::Refined { .. } => Some((true, it.at.start)),
        BlankOrigin::Hole | BlankOrigin::StandIn | BlankOrigin::Called { .. } => None,
        bound.leaving_behind([cx.lvl()])
        const A_LONG_WAIT: u64 = 20_000;
        const TOLD: usize = 9;
        crate::span::Placed::Ticket(_)
        depths.push(before + u32::from(matches!(step, Step::Bind { .. })));
        el: &'t mut Elab<'a>,
        else {
        else {
        end: if a_range { end } else { start },
        Err(late) => {
        face: Shown,
        faces && !self.motives.contains(&e)
        failed.any(|it| t.el.metas.constraint(it.0).cx.assumes_as(&cx.k))
        false => Ok(Vec::new()),
        first
        for &(at, origin, _) in &told.level_blanks {
        for &(found, at, [head, binder]) in self.made.told.looked_up.iter().filter(|_| refused) {
        for &(it, k, cof) in &told.atoms {
        for &b in &it.decided {
        for &level in dead {
        for &name in lists.flat_map(|it| tree[it.names].iter().chain(&tree[it.not_admitted])) {
        for (_, g) in named {
        for (at, all) in told.level_lists.iter().filter(|it| it.1.iter().any(open)) {
        for (k, &(at, (expected, found))) in long.iter().enumerate() {
        for (k, (at, here)) in places.iter().enumerate() {
        for (k, _) in (0..).zip(&made.told.level_blanks).filter(|it| it.1.2) {
        for (k, _) in (0..).zip(&told.level_blanks).filter(|it| !it.1.2) {
        for (k, it) in (0..).zip(made.solved_late.iter().filter(|it| 100 * it.steps >= steps)) {
        for _ in 0..4096 {
        for d in (0..tree.decls()).map(DeclId::new) {
        for d in others {
        for e in (0..self.tree.tms()).map(Node::new) {
        for e in (0..tree.tms())
        for e in (0..tree.tms()).map(antt_tree::syntax::TmId::new) {
        for e in (0..tree.tms()).map(Node::new) {
        for hole in &self.made.holes {
        for it in &self.made.notes {
        for it in lines.into_iter().flat_map(|line| &tree[line]) {
        for it in made.large.iter().take(TOLD) {
        for it in on {
        for it in std::mem::take(&mut self.el.dead) {
        for on in &it.demanded {
        for sort in sorts {
        globals.terms().for_each_reachable(&all, |_, it| {
        globals: &antt_terms::Globals,
        here
        here
        Here {
        here.functions.push(it);
        here.helpers.insert(tok, it);
        hole.name.map(|n| self.tree.name(n))
        if !ahead.is_empty() {
        if !matches!(&no.matter, Matter::KernelRejected(RefusedByTheKernel { refused }) if refused.limit.is_none())
        if !std::mem::replace(&mut self.lacks, lacked) {
        if has_forms {
        if it.why == Blocked::NotAPattern && !on.is_empty() {
        if let (
        if let (&SidesThatWaited::Levels { left, right }, UnifyError::Mismatch) = (sides, &why) {
        if let (1, Some(ty)) = (visits, told.ty) {
        if let (BlankOrigin::StandIn | BlankOrigin::Called { .. }, Some(ty)) = (it.origin, it.ty) {
        if let (Thing::Item(g), true) = (con, self.is_of_a_block(con, part)) {
        if let DeclKind::Function { clauses, .. } = tree[decl].kind {
        if let Held::Shown(it) = it
        if let SidesThatWaited::Values { left, right, ty } = *sides {
        if let SidesThatWaited::Values { left, right, ty } = *sides {
        if let Some(&(id, _)) = self.el.woken_failures.last() {
        if let Some(&k) = self.universes.get(&b) {
        if let Some(at) = at {
        if let Some(by) = by {
        if let Some(crate::ast::Tm::Head(crate::ast::Head::Sibling(_))) = call
        if let Some(known) = self.beneath.get(&key).or((under == 0).then_some(&here)) {
        if let Some(known) = self.metas.get(&b.0) {
        if let Some(leaf) = at.and_then(|k| self.depths[k as usize].1)
        if let Some(m) = self.not_shown_again(b, any) {
        if let Some(stand_in) = it.guards {
        if let Some(text) = it.text {
        if let Some(text) = it.text {
        if let Some(twin) = self.metas.get(&b.0) {
        if let Step::Mark(Mark::Helper { .. }) = step {
        if let Step::Mark(Mark::Leaf(leaf)) = step {
        if let Thing::Decl(decl) = head
        if lets.is_empty() {
        if met.is_empty() && !helper {
        if only && self.under_the_line.is_none() {
        if self.lacks || told.kind != words::kind(it.kind()) && !its_own {
        if self.made.told.waiting.is_empty() {
        if several && jobs.len() < MOST_JOBS {
        if visits > 0 {
        ImplicitBinder {
        it
        it
        let (any, site) = (self.any_type(), span(told.at));
        let (arena, node) = back.nodes[e.ix()];
        let (arena, node) = self.back.nodes[in_hand.or_else(placed)?];
        let (at, open) = (
        let (blank, level) = match on {
        let (cx, face) = (self.cx(face), self.tm(face));
        let (cx, lhs) = (self.cx(ty), self.val(ty));
        let (cx, ours) = (&here.cx, |level: u32| Lvl(here.levels[level as usize]));
        let (def, closed) = match ts.get(head) {
        let (depth, arity) = (here.cx.lvl().0, spine.len() as u32);
        let (depth, leaf) = outer.map_or((0, None), |k| all[k as usize]);
        let (el, first) = (&*self.el, self.declared_as(Thing::Decl(self.tree.root())));
        let (here, t) = self.place_of(it);
        let (here, t) = self.place_of(it);
        let (here, ty) = match told.ty {
        let (lacked, value, ty) = (
        let (long, lines) = (Vec::from_iter(long), self.el.toks.lines(self.el.src));
        let (m, spine, over) = self.metas[&b.0].clone();
        let (mut beginnings, mut motives) = (Map::default(), crate::hash::Set::new());
        let (mut from, mut to) = (0, self.levels.len());
        let (mut here, t) = (self.here(at), self.term(t));
        let (mut met, mut helper, mut others) = (Vec::new(), false, Vec::new());
        let (mut metas, mut levels) = (Vec::new(), Vec::new());
        let (mut named, mut has_forms) = (Vec::new(), false);
        let (mut problem, mut why) = (self.problem(sides), self.why(why, side));
        let (mut symbols, mut only) = (Vec::new(), true);
        let (mut todo, mut next) = (Vec::new(), at);
        let (mut whole, mut blocks) = (span(clause.at), vec![clause.wheres]);
        let (name, at) = (self.name_of_a_hole(hole), span(hole.place));
        let (name, site) = (self.el.text(tok).to_string(), self.el.toks.span(tok));
        let (names_it, from_outside) = match node.map(|it| self.el.ast.get(it)) {
        let (origin, root) = (
        let (p, from) = (t.level_meta(k), t.meta(from));
        let (root, name) = (self.root.clone(), self.name_of_a_hole(hole));
        let (site, shown) = (span(at), |it: &str| crate::names::shown(it).into_owned());
        let (steps, mut fronts) = (&self.made.told.steps, vec![0]);
        let (t, at, under) = self.made.told.shown[it.0 as usize];
        let (theirs, ours) = (here.levels.len() as u32, here.cx.lvl().0);
        let (Thing::Item(g) | Thing::Field(g, _)) = head else {
        let (Thing::Item(g), Thing::Position(k)) = (con, part) else {
        let (told, mut sorts) = (&self.made.told, vec![None; under as usize]);
        let (told, ts) = (&self.made.told, self.el.terms());
        let (told_as, listed) = ((EK::TypeMismatch, None), [on]);
        let (tree, root) = (self.tree, self.tree.root());
        let (tree, ts, mut all) = (self.tree, self.el.terms(), Vec::new());
        let (tree, until) = (self.tree, self.made.stop.as_ref().map(|it| it.at.end));
        let (ts, all, k) = (self.el.terms(), &self.made.told.shown, side.0 as usize);
        let (ts, body) = (self.el.terms(), here.cx.k.quote(self.st, value));
        let (ts, depth, mut at) = (self.el.terms(), here.cx.lvl().0, Vec::new());
        let (ts, mut head, mut spine) = (self.el.terms(), applied, Vec::new());
        let (ts, v, mut head) = (self.el.terms(), here.cx.k.lazy(self.st, t), t);
        let (x, body) = named(ts.get(node))?;
        let a_hole = matches!(on, Meta::Blank(b) if self.holes.get(&b.0).is_some_and(outside));
        let a_hole = |on: &Meta| matches!(on, Meta::Blank(b) if t.holes.contains_key(&b.0));
        let above = header.and_then(|k| {
        let after = |all: &[Option<ImplicitBinder>], how: &[Option<How>]| {
        let ahead = ahead.iter().map(|it| it.map(|it| t.binder(it))).collect();
        let all = (0..tree.tms()).map(Node::new).filter(here).map(applies);
        let all = made.told.fits.iter().map(one).collect();
        let all = self.made.told.shown.len();
        let all = Vec::from_iter(t.nodes.iter().copied().flatten());
        let alone = it.on.iter().any(here);
        let applied = match self.holes.get(&b.0).copied() {
        let applies = |e: Node| match tree[e] {
        let around = self.el.in_arena(&scoped.ast);
        let around = self.el.in_arena(&scoped.ast);
        let around = t.el.in_arena(t.arena(arena));
        let at = self.made.told.blanks[b.0 as usize].solved_at;
        let at = |k| tree.at(antt_tree::syntax::TmId::new(k));
        let bare =
        let before = outer.map_or(0, |k| depths[k as usize]);
        let body = self.el.def_body_read(d).and_then(|it| it.term());
        let body = subjects_in_place(ts, st, body);
        let both = (t.meta(b), on_behalf.map(|it| t.meta(it)));
        let both = names.flat_map(|it| [Made::Unfolding.below(&it), it]);
        let bound = cx.bind_function(self.st, shown, ty, &skeleton, &told);
        let bound = segments(its.name).rev().nth(1) == Some(Segment::Made(Made::Where));
        let by =
        let by_blank = |hole: &'t Hole| match hole.is {
        let call = self.node(at).map(|mut node| {
        let call = |(all, root): &(Vec<u32>, Result<u32, u32>)| {
        let clauses = (0..tree.decls()).flat_map(|d| match tree[DeclId::new(d)].kind {
        let closed = [its.ty, body].map(|t| self.with_metas(t));
        let closed = meta::ClosedDefinition::as_told(closed, at, depth);
        let closed = meta::ClosedDefinition::as_told(closed, Vec::new(), 0);
        let closed = termmap::lambdas_over(ts, &doms[..arity as usize], closed);
        let closed = ts.rebuild_free_vars(body, &mut |ts, _, i, bound| {
        let contexts = std::mem::take(&mut self.at_holes);
        let cx = &here.cx;
        let cx = &here.cx;
        let cx = cx.before_a_match(arguments.into_iter());
        let cx = here.cx.clone();
        let cx = t.cx(shown);
        let DeclKind::Function { ty: mut rest, .. } = tree[d].kind else {
        let DeclKind::Function { ty: mut rest, .. } = tree[decl].kind else {
        let DeclKind::Open { value: text, .. } = tree[line].kind else {
        let DeclKind::Record { fields, .. } = self.tree[self.tree.root()].kind else {
        let DeclKind::Record { fields, lines, .. } = tree[tree.root()].kind else {
        let doms = termmap::peel_telescope(ts, self.el.metas.entry(m).ty_tm()).0;
        let e = *self.beginnings.get(&site)?;
        let el = &mut *self.el;
        let face = |t: &mut Self, &(face, value, call): &(Shown, Shown, Option<Shown>)| {
        let faces = matches!(
        let faces = Vec::from_iter(boundary.iter().map(|it| face(self, it)));
        let finished = made.stop.is_none() && made.unsolved.is_empty() && made.holes.is_empty();
        let first = el.level_names.len() as u32;
        let first = self.made.told.blanks.iter().position(its);
        let found = self.made.found_again.iter().find(|it| it.0 == *blank);
        let gain = match &made.stop {
        let guessed = t.guessed();
        let guest = cx.display.guest.as_ref().and_then(|it| of(it.is));
        let here = |e: &Node| tree.at(*e) == at || tree.at(applies(*e).0) == at;
        let here = |on: &Meta| matches!(on, Meta::Blank(b) if t.holes.get(&b.0).is_some_and(|h| h.place == it.at));
        let hole = self
        let hole = span(made.told.blanks[hole.0 as usize].at);
        let HoleIs::Goal {
        let how = how.filter(|it| it.len() >= skeleton.len());
        let how = how.or_else(|| self.of_a_helper(decl));
        let how = row.map(|it| crate::trees::rows::old_determined(&it.determined));
        let id = self.post((cx, problem), at, told_as, (listed, BlockReason::TermWaits));
        let id = self.post(problem, at, told_as, (&[], BlockReason::FlexFlex));
        let id = t.post(problem, it.at, (kind, None), (&on, reason));
        let in_a_body = until.filter(|_| tree.decls() == 1);
        let in_a_form = |k| match self.tree[antt_tree::syntax::TmId::new(k)] {
        let in_hand = self
        let inside = |on: &Meta| match *on {
        let it = (*name, cx.lvl(), skeleton, bound.k.entries(), told);
        let it = (self.el).hole_as_told(&root.cx, self.st, name, false, &any, at, &[]);
        let it = (self.el).hole_as_told(cx, self.st, name, told, &ty, at, &faces);
        let it = super::lift::WhereFn {
        let its =
        let its = self.made.told.blanks[blank.0 as usize].ty;
        let its_own = self.el.labels_from_a_name(value).len();
        let its_own = told.blames_antt() || matches!(it.matter, Matter::BySession(_));
        let key = (at, under, self.sides.get(&it).copied());
        let key = |t: &Self, k: u32| {
        let kind = if it.of_a_boundary {
        let labels = |field: &u32| {
        let last = self.el.goals.len() - 1;
        let lent = guest.and_then(|it| super::opened_in(opened, it));
        let lets = &here.functions_of_blanks;
        let level = here.holds.0.filter(|it| !here.holds.1 && written(it));
        let lifted = (self.el.metas).define_closed(&here.cx, self.st, closed, origin);
        let lifted = (self.el.metas).define_closed(&root, self.st, closed, origin);
        let line = tree[fields]
        let listed = &listed[..usize::from(a_hole)];
        let lists =
        let long = no.also.iter().skip(1).filter_map(|it| match &it.matter {
        let m = self.stands_for(b, &here, applied);
        let made = self.made;
        let made = self.made;
        let made = self.made;
        let member = match tree[root].kind {
        let met = it.why == Blocked::Hole && it.on.iter().any(a_hole);
        let most = self.tree.tms() as u32;
        let mut all = self.back.decls.iter().map(|it| &it.ast);
        let mut all = told.blanks[b.0 as usize].dead.clone();
        let mut arguments = Vec::new();
        let mut failed = t.el.woken_failures.iter();
        let mut head = call;
        let mut here = loop {
        let mut it = meta::LevelOrigin {
        let mut lines =
        let mut listed = crate::hash::Set::new();
        let mut node = self.node(site).or_else(|| self.application_up_to(site));
        let mut on = it.on.clone();
        let mut params = Vec::from_iter(it.params.iter().map(param));
        let mut places = Vec::<(Place, Vec<(Origin, u64)>)>::new();
        let mut solved = told.solved_levels.iter().peekable();
        let mut t = Teller {
        let mut todo = match star.then(|| view(self.st, ty)) {
        let mut todo = Vec::from_iter(near.iter().filter_map(node));
        let mut told = how.map_or(Vec::new(), |it| {
        let mut told = match &it.matter {
        let mut told = self.asides(it, told);
        let name = crate::names::shown(&row.name);
        let name = its.name.rsplit('.').next().unwrap_or_default().to_string();
        let named = || {
        let names = (1..=most).map(|k| Made::Form(k).below(&owner));
        let names = names
        let near = Vec::from_iter((k.saturating_sub(1)..all.len().min(k + 2)).filter(there));
        let node = self.head_item(head, site).and_then(|it| it.node);
        let node = self.node_of(text);
        let node = |&it: &usize| Some(((*self.nodes.get(all[it].0 as usize)?)?, 0));
        let nodes = antt_text::door::open_nodes(globals, &made.shown, &param).unwrap_or_default();
        let nothing = self.el.terms().add(Tm::Prf);
        let of = |is @ (tree, _)| {
        let Ok(closed) = closed else {
        let once = self
        let one = [node];
        let one = |&(b, fits): &(Blank, Shown)| {
        let one = |(h, written)| match tree[h] {
        let open =
        let opened = above.as_ref().unwrap_or(&self.el.opened);
        let origin = Origin::Lifted {
        let origin = self.origin(told.at, told.origin);
        let Origin::Guarded { span: at, .. } = self.el.metas.entry(m).origin else {
        let ours = |here: &Here, level: u32| Lvl(here.levels[level as usize]);
        let ours = |l: u32| here.levels[l as usize];
        let outside = |it: &&Hole| !span(at).covers(span(it.place));
        let own = self
        let owner = format!("{}{first}", el.seen.prefix());
        let param = |&(p, k): &(u32, u64)| match p {
        let param = |k| first + k;
        let part_of = |t: &mut Self, from: Blank, what: String| {
        let phi = self.el.cof_val(&cx, self.st, face);
        let phi = self.el.cof_val(cx, self.st, face);
        let place = match (0..self.tree.tms()).any(in_a_form) {
        let place = row
        let placed = self.node(it.at).is_some() || it.text.is_some();
        let placed = || self.placed.get(&(at.start, at.end)).copied();
        let plan = |name: String| {
        let plans = both.filter_map(plan).collect();
        let problem = t.problem(&it.sides);
        let problem = unify::Problem::Value {
        let read = self.made.told.bodies_read.iter().map(|d| DefId(*d));
        let reason = if it.chosen {
        let refused = self.made.stop.is_some();
        let row = member.and_then(|k| self.made.rows.get(k));
        let row = self.el.seen.row(GlobalId(g.0));
        let row = self.el.seen.row(GlobalId(g.0));
        let row = self.el.seen.row(GlobalId(g.0));
        let said = "(this goal is not shown, because the goals of this declaration are very long: the hole is met in several cases or faces, and the first are shown)";
        let said = format!(
        let scoped = self.back.decls[decl.ix()];
        let scoped = self.back.decls[decl.ix()];
        let ScopedKind::Function { name, ty: text, .. } = &scoped.kind else {
        let ScopedKind::Function { name: tok, ty, .. } = scoped.kind else {
        let ScopedKind::Open { names, .. } = &self.back.decls[line.ix()].kind else {
        let segments = |name| Vec::from_iter(antt_text::names::segments(name));
        let short = |it: &Origin| match it {
        let short = || {
        let shown = self.el.name_in_hand(*name);
        let side = match *sides {
        let skeleton = self.el.skeleton(*text);
        let skeleton = self.el.skeleton(self.back.nodes[ty.ix()].1);
        let some = !self.el.where_names.is_empty();
        let some = it.on.iter().any(inside);
        let some = some || it.on.iter().any(waits_inside);
        let Some(&Some(call)) = self.nodes.get(call as usize) else {
        let Some(&Some(t)) = self.nodes.get(number as usize) else {
        let Some(body) = body.filter(|_| bound) else {
        let Some(clause) = { clauses }.find(|c| tree[c.wheres].contains(&line)) else {
        let Some(e) = self.placed.get(&(at.start, at.end)).map(|k| Node::new(*k)) else {
        let Some(its) = self
        let Some(no) = self.made.stop.as_ref() else {
        let Some(no) = t.refusal(it) else {
        let Some(why) = why else {
        let stands = |on: &Meta| matches!(on, Meta::Blank(b) if made.told.blanks[b.0 as usize].origin == BlankOrigin::StandIn);
        let star = line
        let state = self.el.signature_state;
        let steps = made.steps + made.calls.iter().map(|it| it.1).sum::<u64>();
        let t = level.map_or(t, |level| as_assumed(ts, self.st, t, ours - 1 - level));
        let t = match theirs == ours {
        let t = self.moved(here, t);
        let t = self.with_metas(t);
        let telescope = self.el.skeleton(ty);
        let theirs = self.term(self.made.told.shown[solution.0 as usize].0);
        let there = |&it: &usize| (all[it].1, all[it].2) == (all[k].1, all[k].2);
        let Thing::Item(g) = head else { return None };
        let Thing::Item(g) = it.of[0] else {
        let Tm::Meta(m) = ts.get(head) else {
        let told = &made.told;
        let told = &self.made.told.blanks[b.0 as usize];
        let told = &self.made.told.blanks[b.0 as usize];
        let told = its.is_some_and(|it| self.made.told.shown[it.0 as usize].0 != u32::MAX);
        let told = self.made.told.determined.iter().find(|it| it.0 == decl);
        let tree = self.tree;
        let tree = self.tree;
        let tree = self.tree;
        let tree = self.tree;
        let tree = self.tree;
        let tree = self.tree;
        let ts = self.el.terms();
        let ts = self.el.terms();
        let ts = self.el.terms();
        let ty = self.tree[fields].iter().find(|f| f.var == x)?.ty;
        let universe = |(k, it): (u32, &(Place, LevelOrigin, bool))| match it.1 {
        let value = (
        let value = self.eval(here, theirs);
        let visits = self.under_way.iter().filter(|it| **it == b.0).count();
        let waits_inside = |on: &Meta| match *on {
        let what = t.el.describes(&t.el.metas.entry(from).origin);
        let whose = it.whose.as_ref().map(|(at, origin, binder)| {
        let why = self.the_solvers(why, at);
        let written = match how {
        let written = |level: &u32| here.cx.writable_at_levels(ts, &[Some(*level)])[0].is_some();
        let written = |t: &Self, x: Var| {
        let written_first = |e: Node| {
        let zero = self.st.m.level_nat(0);
        Level::from_summands(it.n, &params).expect("a level")
        LevelParam(self.el.level_names.len() as u32 + k)
        m
        m
        match *mark {
        match *sides {
        match *step {
        match *why {
        match head {
        match it {
        match it {
        match it {
        match it {
        match leads {
        match node.map(|it| self.el.ast.get(it.1)) {
        match origin {
        match origin {
        match row.axiom {
        match self.el.branches(cx, self.st, phi) {
        match text {
        match told.solution {
        match tree[d].kind {
        match tree[e] {
        match tree[it] {
        match ts.get(head) {
        match why {
        met.into_iter().for_each(|b| _ = self.meta(Blank(b)));
        met.sort_unstable();
        mut here: Here,
        named().unwrap_or_else(|| "an implicit field in".into())
        named.2.dedup();
        named.2.sort_unstable();
        named.retain(|it| in_a_body.is_none_or(|end| it.0.start <= end));
        named.sort();
        near.into_iter().find_map(|it| {
        Ok(_) => {
        Ok(mut open) if told.is_empty() => {
        on.retain(|on| !met || a_hole(on) || stands(on));
        on.retain(|on| (!some || inside(on) || !a_hole(on)) && !(alone && stands(on)));
        Origin::Guarded {
        params.sort();
        place
        problem: (Cx, unify::Problem),
        put_metas(
        return known;
        return t.el.tell_at_the_horizon(root, t.st, guessed);
        return t;
        root: &Cx,
        self.arrive_at(hole.place);
        self.arrive_at(it.at);
        self.at_holes.push((at, cx.clone()));
        self.back.vars[x.ix()]
        self.beneath.insert(key, here.clone());
        self.el.amb.opaque_fns.clone_from(functions);
        self.el.amb.opened_in_a_guest = lent.or(above);
        self.el.back_to(around);
        self.el.back_to(around);
        self.el.block_in_hand = header.map(|k| (k, self.el.modules.blocks[k].0.module));
        self.el.bodies_read.list().1.extend(read.clone());
        self.el.body_symbols.replace(symbols.clone());
        self.el.goals[last].goal = Some(crate::report::Shown::text(said));
        self.el.goals_changed_from(last);
        self.el.in_arena(self.arena(arena));
        self.el.look_ups.found_here = found.map(|(_, it)| {
        self.el.metas.constraints[id.0 as usize].state = unify::ConstraintState::Blocked {
        self.el.metas.constraints[id.0 as usize].state = unify::ConstraintState::Failed;
        self.el.metas.is_guarded_by(stand_in, id, nothing);
        self.el.metas.now.header = false;
        self.el.metas.now.header = here.header.is_some();
        self.el.metas.solve(self.st, m, closed);
        self.el.module_prefix_of(&row).is_some_and(|it| k < it.1)
        self.el.passed_over(&cx, self.st, &phi, written);
        self.el.read_in_the_run.list().1.extend(read);
        self.el.signature_state = state;
        self.el.spans.entry(applied).or_insert(span(told.at));
        self.el.unfolds = Some(super::unfold::Lifts::as_put(plans));
        self.el.were_in_hand.push(it.clone());
        self.el.where_fns = helpers.clone();
        self.el.woken_failures.push((id, why));
        self.eval(&here, t)
        self.has_failed(problem, at, (kind, None), why);
        self.helpers.extend(def.map(|d| (d.0, lifted.meta)));
        self.helpers.insert(d.0, lifted.meta);
        self.here_but(at, &[])
        self.level_of(&self.made.told.levels[it.0 as usize])
        self.lines_of_goals += here.levels.len();
        self.moved(&here, t)
        self.names.get(&n.0).copied().unwrap_or("_")
        self.node(hole.place);
        self.one_comparison(sides);
        self.one_comparison(sides);
        self.origin(told.at, told.origin)
        self.origins += 1;
        self.origins -= 1;
        self.place_of(it).0.cx
        self.root.cx.clone()
        self.st.m.meter.probe();
        self.st.m.meter.probe();
        self.st.m.meter.probe();
        self.st.m.meter.probe();
        self.st.m.universe_at(zero)
        self.stands_in(&here);
        self.stands_in(here);
        self.under_the_line.clone().filter(|_| only)
        self.under_way.pop();
        self.under_way.push(b.0);
        short().unwrap_or_default()
        skeleton.iter().any(Option::is_some).then_some(skeleton)
        Some(match it.open {
        Some(meta::HeadItem {
        Some(node)
        Some(self.node_of(e))
        Some(self.stands_for(b, &root, it))
        Some(termmap::subst0(ts, st, body, x))
        Span::at(end as usize).placed(),
        spine.reverse();
        st.levels_are_open_from(first);
        st: &'t mut Reader<'g, 'v>,
        start,
        step: &Step<u32>,
        Step::Bind { var, inserted, .. } => {
        subjects_in_place(self.el.terms(), self.st, t)
        symbols.sort_by_cached_key(|d| self.el.def_read(*d).map(|it| segments(it.name)));
        t
        t = match ts.get(t) {
        t.at_holes.push((no.span, cx));
        t.binds_its_own(id, &it.sides);
        t.el.ahead_of_an_elim.insert(t.el.node_key(node), ahead);
        t.el.back_to(around);
        t.el.metas.level_is_of_a_refined(p, from, &what);
        t.el.narrowed_as_told.push(both);
        t.el.notes.push(Note::new(
        t.el.side_jobs.extend(jobs);
        t.el.worked_for.push(whose);
        t.meta(Blank(
        t.one_of_these_fails(first);
        termmap::map_nodes_of_a_graph(ts, self.st, t, false, &mut |_, under, node| {
        Tm::Def(d, _) => helpers.get(&d.0).map_or(t, |m| ts.add(Tm::Meta(*m))),
        Tm::ExtApp(parts) if let Tm::Meta(MetaId(b @ FIRST_BLANK..)) = ts.get(ts.arg(parts, 0)) => {
        Tm::Let(_, _, x, body) if let (Tm::Var(_), Tm::App(f, on)) = (ts.get(x), ts.get(body)) => {
        told.map(|it| crate::trees::rows::old_determined(&it.1))
        told.push(no);
        told_as: (EK, Option<unify::About>),
        told_as: (EK, Option<unify::About>),
        true
        true => {
        ts.for_each_reachable(&[face], |_, node| match node {
        ts.for_each_reachable(&[t], |_, node| {
        use antt_text::names::Made;
        use antt_text::names::{Made, Segment, segments};
        use antt_tree::finding::{KernelKind, Kind};
        use antt_tree::made::NoteKind as Kind;
        use antt_tree::syntax::{ArgKind, Tm as Text, TmId as Node};
        use antt_tree::syntax::{ArgKind, Tm as Text, TmId as Node};
        use antt_tree::syntax::{Tm as Text, TmId as Node};
        use antt_tree::syntax::{Tm as Text, TmId as Node};
        use antt_tree::syntax::{Tm as Text, TmId as Node};
        use antt_tree::syntax::{Tm as Text, TmId as Node};
        use BlankOrigin::{Component, Pruned, Refined};
        use crate::ast::{Head, Tm as A};
        use KernelRejected::{ElaborationMetALimit, RefusedByTheKernel};
        use super::{More, Written};
        while from < to {
        while let antt_tree::syntax::Tm::Pi(binders, cod) = tree[rest] {
        while let Component { from, .. } | Pruned { from, .. } | Refined { from, .. } = told.origin
        while let Some(A::App(f, _)) = node.map(|it| self.el.ast.get(it)) {
        while let Some(block) = blocks.pop() {
        while let Some(id) = todo.pop() {
        while let Some(k) = at {
        while let Some(k) = todo.pop() {
        while let Text::Pi(binders, cod) = tree[rest] {
        while let Tm::App(f, _) = ts.get(head) {
        while let Tm::App(f, a) = ts.get(head) {
        while let Tm::App(f, a) = ts.get(head) {
        while self.origins == 0
        while self.under_way.is_empty()
        whole.end = whole.end.max(tree.at(text).end);
        why
        why: UnifyError,
        {
        {
        {
        {
        {
        {
        {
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
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } = &hole.is
        } else {
        } else {
        })
        })
        })
        })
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
        }: &Here,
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
    &'a Map<u32, MetaId>,
    &'a Map<u32, Remade>,
    &'a Map<u32, TmId>,
    (made, tree, back, said): (&Made, &Tree, &Back<'a>, &[Refusal]),
    (made.told.waiting.iter()).for_each(|it| t.one_comparison(&it.sides));
    (own.into_iter().eq(depth..under) && levels.iter().all(|l| *l < depth)).then_some(())?;
    ) -> bool {
    ) -> Here {
    ) -> meta::ConstraintId {
    ) -> Self {
    ) {
    ) {
    ) {
    );
    );
    // (a comparison of the body has waited under the `unfolding` line)
    // (a hover makes levels of its own)
    // (a look-up brings what no text names)
    // (what the text leaves out goes by its place, parts last; holes and terms that wait come as they were met)
    // ---- blanks
    // ---- comparisons
    // ---- names and places
    // ---- notes and hovers
    // ---- terms and contexts
    /// "the argument `A` of `List` in"
    /// [`Self::text`], behind the named blocks in which it is declared.
    /// `at`: a side of the comparison. What is shown next is shown where it stands.
    /// `dead`: the core's levels, rising, whose types are not to be read.
    /// `t`, a term over the core's context, as one over ours.
    /// A `where` function is shown through, as a metavariable that is solved.
    /// A bare metavariable and a goal that says why it is not shown, if the goals are long already and this hole has one.
    /// A comparison that waited and then failed: the horizon tells it.
    /// a context under so many more binders; each comparison binds variables of its own, so its sides are part of the key
    /// A note for each place at which something left out was filled in with a large term. The first says what writing it gains.
    /// A task's copy of a term that waits is told as that term.
    /// a term named something that is not at hand, so what was made of it is not to be shown
    /// A term that has not been read yet: a hole lists it among what waits for it, and no blank among what was tried.
    /// After the kernel's no: the comparisons that were left to it and are too long to make again.
    /// An item by its row; anything else bare.
    /// As [`Self::helper`], for one of the group's that no context tells of. Whether `d` is one.
    /// As a term of [`Self::cx`].
    /// by block: [`crate::scope::OpenedHere::above`]
    /// by the last step, and the number of the list of levels below it that are not read
    /// For an entry whose type is not told.
    /// From now on the blank is written as this metavariable at its spine.
    /// how many origins are being looked up, and the solutions that wait for that to end
    /// How the implicit places of a `where` function are determined.
    /// If the solution cannot be closed as the metavariable is, it is written in its place.
    /// in the header of the block of this number
    /// In the run that tells what would fit.
    /// Its arena is in hand from now on.
    /// Its bare name.
    /// None: it is told at the horizon, with the other comparisons that waited.
    /// of each step: how many entries there are after it, and the leaf in which it stands
    /// Records a comparison as one that waits for `on`.
    /// such lists, each by its front and its last; the empty one is 0
    /// That argument of the constructor's type is a parameter of a block around the text.
    /// That of the blank, or of the whole of which it is a part.
    /// The application of which a beginning stands at `site`.
    /// the applications by the places of their beginnings; the written motives; the level blank of each blank's universe
    /// the blanks whose contexts are being made
    /// the calls that are still to be noted where these levels are not read
    /// the context at each hole, and at a refusal
    /// The context in which it is shown.
    /// The core's level of one of ours.
    /// the entries of the contexts of the goals so far
    /// The implicit places of a field of the record that is being declared.
    /// The level here of a cofibration variable that is assumed, for which the core's terms have ⊤; and whether ⊤ may stand for something else too.
    /// the level here of each of them
    /// the levels here of the `let`s that are a blank under λs, each with that blank
    /// the levels here of those that are no `let`s
    /// The levels that are dead for the blank, and those of the `let`s that name a blank which has no metavariable yet.
    /// the metavariable for each definition that is a `where` function
    /// The name of the head of the text at `site`. A derived definition is told by its data type.
    /// The name that `side`, or a term that is shown beside it, gives a variable that it binds under `n` others; with `used`, and uses.
    /// The names that `open x use *` under this field may bring, as far as the declarations show them.
    /// The node at this place, whose arena is in hand from now on.
    /// The note on each `elim` at a term in which a goal or the refusal lies.
    /// The one constructor that heads the text at this place, and how many explicit arguments it has there.
    /// The root under `face`, if that is the symbols of the `unfolding` line.
    /// The rows of what was solved late, and a note on the longest wait if that took half of a finished elaboration's steps.
    /// The sealed definitions that the text names up to the refusal, those that it unfolds, and those whose bodies were read.
    /// the steps that bind a name of a pattern to what a match has made of it
    /// The term of this number, over the core's context, with our metavariables.
    /// the text whose rule made the refusal in hand: several nodes can have one place
    /// The two sides that a stop was comparing, if they were handed over.
    /// The variables that the comparison has bound are none of the text's.
    /// those of the `unfolding` line, in a body
    /// What is shown next is shown as the text here writes it.
    /// What the kernel said.
    /// Whether a λ, a system, a composition or a `vin` stands there, and is no written motive.
    /// Whether an explicit position of `head` comes before `binder`.
    /// Whether the constructor at this place lacks an argument or a dimension, and whether it is a point's.
    above: Map<usize, Option<std::sync::Arc<[crate::scope::OpenedHere]>>>,
    all
    all
    at_holes: Vec<(Span, Cx)>,
    beginnings: Map<Place, antt_tree::syntax::TmId>,
    beneath: Map<(Context, u32, Option<[Shown; 3]>), Here>,
    Blank, BlankOrigin, BlankTold, Blocked, Context, Finding, Held, Holds, KernelRejected,
    contexts: Map<(u32, u32), Here>,
    cx: Cx,
    decided: crate::hash::Set<u32>,
    depth: u32,
    depths: Vec<(u32, Context)>,
    el: &mut Elab<'a>,
    end.symbols = (t.under_the_line.clone()).map_or(end.symbols, |it| it.1);
    Err(first.and_also(told))
    false
    fn a_check_waits(&mut self, stand_in: MetaId, (ty, at): (Shown, Place), on: Meta) {
    fn a_helper_out_of_view(&mut self, d: antt_terms::syntax::DefId) -> bool {
    fn an_open_line(&mut self, here: &Here, line: DeclId, [value, ty]: [u32; 2], fields: &[u32]) {
    fn any_type(&mut self) -> Val {
    fn application_up_to(&mut self, site: Place) -> Option<TmRef> {
    fn arena(&self, number: u32) -> &'a Ast {
    fn argument_of_the_type(&self, con: Thing, part: Thing) -> String {
    fn assuming(&mut self, cx: &Cx, face: TmId) -> Cx {
    fn behind_a_star(&mut self, x: Var, ty: Val) -> Vec<Name> {
    fn bind_function(&mut self, here: &mut Here, decl: DeclId, ty: Val) -> Cx {
    fn binder_of_a_side(&mut self, side: Shown, n: u32, used: bool) -> Option<Name> {
    fn binds_its_own(&mut self, id: meta::ConstraintId, sides: &SidesThatWaited) {
    fn block_reason(&mut self, why: Blocked) -> BlockReason {
    fn but_the_lets_that_wait(&self, b: Blank, mut at: Context) -> Vec<u32> {
    fn clauses_and_cases(&mut self) {
    fn comes_after_arguments(
    fn compared_at(&self, stop: &antt_tree::finding::Stopped) -> Option<(Shown, Shown)> {
    fn constructor_at(&self, at: Place) -> Option<(Thing, usize)> {
    fn elims_at_terms(&mut self, refusal: Option<&ElabError>) {
    fn eval(&mut self, here: &Here, t: TmId) -> Val {
    fn failed_late(&mut self, sides: &SidesThatWaited, at: Place, kind: EK, why: &Why) {
    fn goal(&mut self, here: &Here, hole: &Hole, ty: Val) -> TmId {
    fn guessed(&mut self) -> Vec<MetaId> {
    fn has_faces(&self, at: Place) -> bool {
    fn has_failed(
    fn head_item(&mut self, head: Thing, site: Place) -> Option<meta::HeadItem> {
    fn head_name(&mut self, head: Thing, site: Place) -> String {
    fn helper(&mut self, here: &mut Here, decl: DeclId, call: u32) {
    fn here(&mut self, at: Context) -> Here {
    fn here_but(&mut self, at: Context, dead: &[u32]) -> Here {
    fn is_determined(&mut self, head: Thing, binder: &ImplicitBinder) -> bool {
    fn is_of_a_block(&self, con: Thing, part: Thing) -> bool {
    fn is_short(&self, con: Thing, at: Place) -> (bool, bool) {
    fn is_solved(&mut self, here: &Here, b: Blank, solution: Shown) {
    fn kernel_name(&self, text: &str) -> Name {
    fn large_solutions(&mut self) {
    fn level_of(&self, it: &antt_tree::ids::Level) -> Level {
    fn level_origin(&mut self, at: Place, origin: LevelOrigin) -> meta::LevelOrigin {
    fn marked(&mut self, here: &Here, mark: &Mark<u32>) -> Cx {
    fn moved(&mut self, here: &Here, t: TmId) -> TmId {
    fn name_of_a_hole(&mut self, hole: &Hole) -> Option<&'t str> {
    fn never_holds(
    fn new(
    fn not_shown_again(&mut self, b: Blank, any: Val) -> Option<MetaId> {
    fn notes(&mut self) {
    fn notes_a_blocks_parameter(&mut self, con: Thing, part: Thing, site: Span) {
    fn of_a_field(&mut self, x: Var) -> Option<Vec<Option<ImplicitBinder>>> {
    fn of_a_helper(&self, decl: DeclId) -> Option<Vec<Option<How>>> {
    fn of_a_twin(&mut self, mut told: &'t BlankTold) -> Origin {
    fn one_comparison(&mut self, sides: &SidesThatWaited) {
    fn one_of_these_fails(&mut self, refusal: &mut ElabError) {
    fn origin(&mut self, at: Place, origin: BlankOrigin) -> Origin {
    fn own_con(&self, d: DeclId, k: u32) -> &'t str {
    fn post(
    fn problem(&mut self, sides: &SidesThatWaited) -> (Cx, unify::Problem) {
    fn refusal(&mut self, it: &Finding) -> Option<ElabError> {
    fn solved_late(&mut self) {
    fn spelled(&self, n: Sym) -> &'t str {
    fn stand_in(&mut self, span: Span) -> Origin {
    fn stands_for(&mut self, b: Blank, here: &Here, applied: TmId) -> MetaId {
    fn stands_in(
    fn step(
    fn term(&mut self, number: u32) -> TmId {
    fn the_forms_that_were_put(&mut self) {
    fn the_solvers(&mut self, why: &Solvers, at: Option<Shown>) -> UnifyError {
    fn theirs(&self, ours: u32) -> Option<u32> {
    fn under_the_line(&mut self, face: TmId) -> Option<(Cx, super::LineSymbols)> {
    fn unfolds_nothing(&self, it: &antt_tree::made::Note) -> String {
    fn unreachable_holes(&mut self) {
    fn what_the_text_mentions(&mut self) {
    fn with_metas(&mut self, t: TmId) -> TmId {
    for &(b, on_behalf) in &made.told.narrowed {
    for &(it, hole) in &made.told.of_holes {
    for &(k, from) in &made.told.refined_levels {
    for (b, it) in (0..)
    for (b, it) in owed {
    for (e, ahead) in &made.told.ahead {
    for (k, (_, step)) in (0..).zip(&made.told.steps) {
    for (k, (outer, step)) in (0..).zip(steps) {
    for (outer, step) in steps {
    for d in (0..tree.decls()).map(DeclId::new) {
    for e in (0..tree.tms()).map(Node::new) {
    for it in &made.own_work {
    for it in &made.told.waiting {
    for it in all {
    functions: Vec<super::OpaqueFn>,
    functions_of_blanks: crate::pvec::PVec<(u32, Rc<OpenAt>)>,
    globals: &antt_terms::Globals,
    header: Option<usize>,
    helpers: Map<u32, MetaId>,
    helpers: super::lift::WhereFns,
    holds: (Option<u32>, bool),
    holes: Map<u32, &'t Hole>,
    if !any {
    if let (None, n @ 1..) = (&made.stop, made.carried.1) {
    if let Some(&known) = memo.get(&t) {
    if let Some((no, shown)) = told.first().zip(shown) {
    if let Some(first) = told.first_mut() {
    if let Some(named) = t.el.named_bare.as_mut().map(std::sync::Arc::make_mut) {
    if several {
    if t.el.metas.tells_what_fits && !made.told.fits.is_empty() {
    in_a_form: bool,
    in_hand: Option<antt_tree::syntax::TmId>,
    index: u32,
    instead: Map<u32, TmId>,
    left_out.sort_unstable_by(|a, b| b.cmp(a));
    let (m, mut levels) = open_at(ts, t, under).filter(|_| under > depth)?;
    let (mut depths, mut all) = (Vec::<u32>::new(), crate::hash::Set::new());
    let (mut todo, mut assumed) = (Vec::new(), vec![false; tree.tms()]);
    let (mut told, mut jobs, mut waited) = (Vec::new(), Vec::new(), Vec::new());
    let a_range = start <= end && !a_ticket;
    let a_ticket = matches!(
    let all = (made.stop.iter()).flat_map(|first| std::iter::once(first).chain(&first.also));
    let at = |f, l: &u32| ts.add(Tm::App(f, ts.add(Tm::Var(Ix(depth - 1 - l)))));
    let end = (t.under_the_line.clone())
    let first = told.remove(0);
    let guarded: crate::hash::Set<_> = made
    let in_the_body = |cx: &Cx| {
    let inserted = |step: &Step<u32>| match *step {
    let late = !t.el.woken_failures.is_empty();
    let leads = (made.stop.as_ref()).is_some_and(Finding::is_late);
    let listed: crate::hash::Set<_> = made.unsolved.iter().map(|it| it.open).collect();
    let made = match ts.get(t) {
    let mut all = Vec::<(u32, Context)>::new();
    let mut any = false;
    let mut end = t.root.clone();
    let mut left_out = Vec::from_iter(owed.iter().filter_map(|it| Some((rank(it.1)?, it.0))));
    let mut levels = Vec::new();
    let mut put = |st: &mut Reader<'_, '_>, a| put_metas(ts, st, a, memo, of);
    let mut shown = None;
    let mut t = Teller::new(el, root, st, globals, (made, tree, back, said));
    let mut theirs = meta::OfHoles::default();
    let mut under = depth;
    let mut unlisted = crate::hash::Set::new();
    let named = |node| match node {
    let of_hovers = |k: &u32| !made.hovers.is_empty() && !listed.contains(&Meta::Level(*k));
    let open = match told.is_empty() || late {
    let owed = Vec::from_iter((0..).zip(&made.told.blanks).filter(|it| it.1.owed));
    let own = levels.split_off(levels.len().checked_sub((under - depth) as usize)?);
    let rank = |it: &BlankTold| match it.origin {
    let refused = (made.stop.iter()).flat_map(|first| std::iter::once(first).chain(&first.also));
    let several = made.stop.as_ref().is_some_and(|it| !it.also.is_empty());
    LevelOrigin, Mark, Matter, Meta, Shown, ShownLevel, Step, Sym, Thing, Why, of_match,
    levels: crate::pvec::PVec<u32>,
    lines_of_goals: usize,
    loop {
    made
    made.stop.each(&mut |it| {
    made.told.served.iter().for_each(|it| t.served(*it, &[]));
    match open {
    memo.insert(t, made);
    memo: &mut termmap::NodeMemo,
    metas: Map<u32, Remade>,
    motives: crate::hash::Set<antt_tree::syntax::TmId>,
    mut t: TmId,
    names: Map<u32, &'t str>,
    nodes: Vec<Option<TmId>>,
    of @ (metas, helpers, instead): Instead<'_>,
    origins: u32,
    placed: Map<(u32, u32), usize>,
    pub back: &'t Back<'a>,
    pub el: &'t mut Elab<'a>,
    pub fn binder(&self, it: Thing) -> ImplicitBinder {
    pub fn cx(&mut self, it: Shown) -> Cx {
    pub fn level(&self, it: ShownLevel) -> Level {
    pub fn level_meta(&self, k: u32) -> LevelParam {
    pub fn meta(&mut self, b: Blank) -> MetaId {
    pub fn named(&self, it: Thing) -> NamedItem {
    pub fn node(&mut self, at: Place) -> Option<TmRef> {
    pub fn root(&self) -> Cx {
    pub fn said(&self, it: antt_tree::finding::Said) -> &'t Refusal {
    pub fn text(&self, it: Thing) -> String {
    pub fn tm(&mut self, it: Shown) -> TmId {
    pub fn tok(&self, x: Var) -> TokIx {
    pub fn val(&mut self, it: Shown) -> Val {
    pub fn why(&mut self, why: &Why, at: Option<Shown>) -> UnifyError {
    pub lacks: bool,
    pub made: &'t Made,
    pub st: &'t mut Reader<'g, 'v>,
    pub tree: &'t Tree,
    pub(in crate::elab::shows::told) fn place_of(&mut self, it: Shown) -> (Here, TmId) {
    pub(super) fn as_it_waits(&mut self, m: MetaId) -> MetaId {
    pub(super) fn declared_as(&self, it: Thing) -> String {
    put: termmap::NodeMemo,
    root: &Cx,
    root: Here,
    said: &'t [Refusal],
    served_at: crate::hash::Set<(u32, u32)>,
    sides: Map<Shown, [Shown; 3]>,
    Some((levels.iter().fold(ts.add(Tm::Meta(m)), at), (m, levels)))
    Span {
    st.m.meter.probe();
    st.m.meter.probe();
    st: &mut Reader<'_, '_>,
    st: &mut Reader<'_, '_>,
    st: &mut Reader<'_, '_>,
    symbols: super::LineSymbols,
    t.advise(&mut told);
    t.cases_of_calls();
    t.clauses_and_cases();
    t.el.amb.opaque_fns.clear();
    t.el.look_ups.a_binder_was_inserted = made.told.steps.iter().any(|it| inserted(&it.1));
    t.el.look_ups.stopped_in_a_copy = (refused.flat_map(|it| &it.asides))
    t.el.of_holes_as_told = theirs;
    t.elims_at_terms(told.first());
    t.fillings();
    t.hovers();
    t.large_solutions();
    t.notes();
    t.solved_late();
    t.stands_in(&end);
    t.unreachable_holes();
    t.what_the_text_mentions();
    t: TmId,
    t: TmId,
    termmap::map_nodes_of_a_graph(ts, st, t, false, &mut |_, under, node| {
    termmap::map_nodes_of_a_graph(ts, st, t, false, &mut |st, _, node| {
    to_serve: Vec<([Shown; 2], Rc<[u32]>)>,
    to_solve: Vec<(Here, Blank, Shown)>,
    told.iter().for_each(|it| t.left_as_expected(it));
    ts.for_each_reachable(&[t], |_, node| any |= named(node).is_some());
    ts: &antt_terms::syntax::Terms,
    ts: &antt_terms::syntax::Terms,
    ts: &antt_terms::syntax::Terms,
    under_the_line: Option<(Cx, super::LineSymbols)>,
    under_way: Vec<u32>,
    universes: Map<Blank, u32>,
    unlisted.extend(
    unread: Map<(u32, u32), u32>,
    use antt_tree::syntax::{Cof, Dim, Tm as Text, TmId as Node};
    variables: crate::pvec::PVec<u32>,
    while let Some((it, a_part)) = todo.pop() {
    while let Tm::Lam(_, body) | Tm::ILam(_, body) = ts.get(t) {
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
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    });
    };
    };
    };
    };
    };
    };
#[derive(Clone)]
) -> Option<(TmId, OpenAt)> {
) -> Result<Vec<meta::Unsolved>, ElabError> {
) -> TmId {
) -> TmId {
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What the core has found, in words: its contexts, blanks and terms are made again here, and shown.
/// `?m x̄`, if `t` is `λ ȳ. ?m x̄ ȳ`.
/// `t` with each blank at its context's entries written as its metavariable at its spine.
/// `t` with that variable for each `⊤` in it.
/// `t` without the `let`s by which an `elim` with a motive names the variable that it matches on.
/// `t`, a term over `depth` variables, if it is a metavariable at variables.
/// A blank's metavariable; for each of its arguments the core's level (none for a proof), and what stands for it where the core
/// A context of the core's as one of ours, which may have more entries.
/// A metavariable at the variables of these levels.
/// Fills `el` with the goals, notes and hovers of `made`; gives its refusal, or what it left open.
/// has nothing; and the depth of the blank's context in the core.
/// How many terms are computed after the task for the words of several refusals.
/// Past this many entries in the goals' contexts, a hole that has a goal is not shown again.
/// What runs from or to a host's ticket is told where it begins.
/// What stands for each blank, each helper, and each blank that is written out.
/// Whether a type or an argument has a formula that holds by itself, or by a variable that is only a part of it. What a signature assumes for its clauses is shown in none.
const MOST_JOBS: usize = 64;
const MOST_LINES: usize = 1 << 16;
fn a_blank_under_lambdas(
fn as_assumed(
fn decided_by_matches(steps: &[(Context, Step<u32>)]) -> crate::hash::Set<u32> {
fn depths_and_leaves(steps: &[(Context, Step<u32>)]) -> Vec<(u32, Context)> {
fn holds_otherwise(tree: &antt_tree::Tree) -> bool {
fn open_at(ts: &antt_terms::syntax::Terms, mut t: TmId, depth: u32) -> Option<OpenAt> {
fn put_metas(
fn subjects_in_place(ts: &antt_terms::syntax::Terms, st: &mut Reader<'_, '_>, t: TmId) -> TmId {
impl Here {
impl<'t, 'a, 'g, 'v> Teller<'t, 'a, 'g, 'v> {
mod hovers;
mod matches;
mod said;
mod words;
pub(crate) fn span(Place { start, end }: Place) -> Span {
pub(crate) fn tell<'a>(
pub(crate) mod tactics;
pub(crate) struct Teller<'t, 'a, 'g, 'v> {
pub(crate) use words::plainly;
struct Here {
type Instead<'a> = (
type OpenAt = (MetaId, Vec<u32>);
type Remade = (MetaId, Rc<[(Option<u32>, TmId)]>, u32);
use antt_terms::level::{Level, LevelParam};
use antt_terms::syntax::{DefId, Ix, MetaId, Name, Tm, TmId};
use antt_text::copy::Referent;
use antt_text::door::FIRST_BLANK;
use antt_text::refusal::Refusal;
use antt_tree::finding::parts::{SidesThatWaited, Solvers, Sortless};
use antt_tree::finding::{
use antt_tree::made::{Dead, Hole, HoleIs, Made};
use antt_tree::syntax::{DeclId, DeclKind, Var};
use antt_tree::{Place, Tree};
use crate::ast::{Ast, GlobalId, ImplicitBinder, TmRef};
use crate::elab::shows::kcx::*;
use crate::hash::Map;
use crate::matter::NamedItem;
use crate::report::{Note, NoteKind};
use crate::scope::ScopedKind;
use crate::span::Span;
use crate::token::TokIx;
use crate::trees::lower::Back;
use std::rc::Rc;
use super::cubical::Branches;
use super::determined::How;
use super::error::{ElabError, ElabErrorKind as EK};
use super::meta::{self, BlockReason, Origin};
use super::unify::{self, UnifyError};
use super::{Cx, Elab, FaceIs, PFace, termmap};
}
}
}
}
}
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
