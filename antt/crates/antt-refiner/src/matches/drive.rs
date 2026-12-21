






















































                                own
                                sort.indices.len()
                            .chain([CallArg::Variable(name, 0)]);
                            .map(|_| CallArg::Blank)
                            args: args.collect(),
                            at: *at,
                            id,
                            if motives.len() == 1 {
                            it.1,
                            let [tm, ty] = [it.value, ty].map(|v| self.el.quote(self.cx, v.val));
                            let tm = self.el.m.shortened(tm);
                            Named::Term { tm, ty, depth }
                            of: FunctionId(0),
                            } else {
                            },
                        && let Pat::Variable { name, .. } = **field
                        (
                        )
                        _ => NodeKind::Rec(it),
                        actual,
                        at,
                        cx = self.el.a_candidate(cx, level);
                        expected,
                        field,
                        hypothesis: Some(_),
                        let args = (0..opens)
                        let id = CallId(calls.next().expect("a number"));
                        motive,
                        named.push(Call {
                        NodeKind::Ind(_) => NodeKind::Ind(it),
                        None => Named::Level(level),
                        others,
                        reason,
                        scrutinee,
                        self.el.quote(self.cx, it.value.val),
                        Some(ty) => {
                        ty.map_or(Val::INTERVAL, |ty| ty.val),
                        }
                        });
                    (self.computed(bare, it, Val::NONE)).unwrap_or_else(|| self.m.quote(bare, it));
                    (self.el.told.stated_so).insert((level, ty), (was, its));
                    );
                    ..
                    .at(at)
                    .calls
                    .filter_map(|c| served_among(&it.serves, c.id));
                    .iter()
                    0 => Speaks::RefusesLast,
                    _ => Speaks::AsThingsStand,
                    asking,
                    at: node.at,
                    block: it.block.clone(),
                    columns: node.columns.clone(),
                    constructor,
                    cx = self.a_let(cx, Called::Hint(name), [ty, it.value], &mut lets);
                    cx = self.a_let(cx, Called::Var(var), [ty, it.value], &mut lets);
                    cx = self.el.rename(cx, var, named);
                    cx = self.el.rename(cx, var, Named::Term { tm, ty, depth });
                    expected,
                    explicit,
                    goal: it.goal,
                    if let Pat::WithHypothesis {
                    if self.el.tree[var].instance {
                    indices: it.indices.clone(),
                    k = self.el.m.retyped(k, level, ty);
                    kind: match node.kind {
                    Label::empty(Form::LocalElim),
                    let (dom, cod) = (self.quote(cx, ty), self.mk(Node::Interval));
                    let (expected, actual) = (el.show(cx, wanted), el.show(cx, found));
                    let (tm, ty) = (
                    let each = |(it, sort): (&(_, Val), &Sort)| {
                    let its = self.el.m.outer(k, level + 1);
                    let level = self.bound(x).level;
                    let motive = others.remove(own);
                    let mut others = Vec::from_iter(motives.iter().copied().map(typed));
                    let named = match ty.filter(|ty| ty.val != self.el.m.type_at(cx.k, level)) {
                    let over = self.mk(Node::Pi(dom, cod));
                    let own = self.m.indices(ty).len();
                    let sorts = &self.m.data(DataId(self.m.aux(ty))).sorts;
                    let ty = self.el.quote(self.cx, ty);
                    let value = self.m.at_level(cx.k.env, cx.depth() + under - 1 - x);
                    LocalForm::Motive {
                    motives.iter().zip(sorts).map(each).collect()
                    named: by_name,
                    None => Ok(all),
                    open,
                    pinned: it.pinned.clone(),
                    place: it.place.clone(),
                    scrutinee,
                    seen.push(b);
                    self,
                    self.name_binder(x, name);
                    self.open_in_value(value, &mut open);
                    self.text.at,
                    self.wait(cx, goal.ty, no.at, Until::Solved(on), Speaks::Refuses, go)
                    serves,
                    solved: it.solved.clone(),
                    Some(no) => Err(Short::Refused(Why::RefusedOutside.into(), no)),
                    sort: it.sort,
                    stop,
                    stop::Asking::of(Asked::new(Rule::LocalElim, Premise::Guard), Vec::new());
                    syntax::Origin::Written | syntax::Origin::Given
                    telescope: node.telescope.clone(),
                    through,
                    tree[x].origin,
                    TypeMismatch::MotiveHasAnotherType {
                    variable,
                    vec![(self.eval(cx, over), 0)]
                    what,
                    work.extend(self.waits_for(b).unwrap_or_default());
                    {
                    }
                    }
                    }
                    }
                    } = field
                    },
                    };
                    };
                && !it.hypothesis
                && (it.path.iter().zip(&at.path[..])).all(|(a, b)| word(a) == word(b))
                && el.m.reach(it.value.val, &mut el.matches.reach) > base
                (_, Node::Blank(_)) => {}
                (None, Some(ty)) if ty.val != Val::COF_SORT => {
                (None, ty) => {
                (self.el).wait(cx, against, clause.at, Until::Solved(on), speaks, read)
                (self.el.m).restate_beside(self.cx.k, &dead, (*was, those, *became))
                (Some(x), _) => {
                (Some(x), ty) => {
                )
                ) =>
                *all = columns;
                *node = Rc::new(NodeRecord {
                .1;
                .at(at))
                .at(tree[x].at)))
                .blank(cx, against, clause.at, BlankOrigin::StandIn, Role::StandIn)
                .chain([at.column as u32, at.path.len() as u32]),
                .collect(),
                .el
                .filter(|it| it.0 == Some(Implicit { name, instance }))
                .iter()
                .iter()
                .map(|f| j.scope(|j| tree::compile(j, f)))
                .map(|it| it.1);
                .map(|it| it.positions[0].expect("found") + 1);
                .named
                // (an instance field behind a definition's name)
                // (outside calls it is a form that waits, which no later case lets through)
                [found, wanted],
                _ => work.extend(self.m.terms.kids(t).map(|(c, more)| (c, under + more))),
                _ => {}
                _ if self.born_before(mark, on) => return Some(on),
                again(subject, motives),
                ahead,
                ahead,
                ahead: 0,
                all.extend(b.vars.is_empty().then_some((b.kind, None)));
                all.extend(self.tree[b.vars].iter().map(|&x| (b.kind, Some(x))));
                antt_tree::finding::LevelOrigin::OfAMotive,
                at,
                at,
                at,
                at,
                at,
                at,
                at,
                binders,
                body,
                body,
                body: case.body,
                body: clause.body,
                break;
                c.body,
                calls,
                calls: named,
                case,
                clauses,
                columns.saturating_sub(own),
                continue;
                continue;
                continue;
                cx = self.el.a_candidate(cx, level);
                cx = self.el.is_taken_apart(cx, level);
                cx,
                cx,
                el.leaves_no_level(cx, mark, tm, clause.at)?;
                el.now.around *= u32::from(when == When::Ready);
                el.now.around = around;
                entered_again,
                Err(CannotInfer::TermForTheKernelMentionsSomethingOpen {
                Err(ScrutineeInCase::ScrutineeInARecursiveCall { case }.at(at))
                explicit,
                explicit: 1,
                explicit: vec![pattern],
                faces,
                false => self.check(cx, motive, Goal::wanted(wanted)),
                false => self.out_of_a_leaf(no, &leaf),
                false,
                for field in explicit.iter().chain(by_name.iter().map(|it| &it.pat)) {
                found
                go,
                goal.ty,
                goal.ty,
                hypotheses.retain(|it| Some(*it) != named.entry(terms));
                id,
                id,
                id: ClauseId(k),
                if it.own.is_none() {
                if matches!(
                if was == self.el.m.type_at(k, level) {
                it.map(|it| crate::call::binder(it.name, it.instance))
                j.own_at(depth - 1 - j.el.m.terms.var(t)?)
                left,
                left: Left::Case(case.pat),
                let (what, open, through) = (ForTheKernel::Clause, crate::told::meta(on), None);
                let ahead = el.past(skeleton, from as u32);
                let all = Vec::from_iter(all.into_iter().map(|t| self.emit(t, depth)));
                let around = el.now.around;
                let asking =
                let constructor = Thing::Item(c);
                let depth = self.text.outer.depth();
                let found = again(subject, motives)(el, When::Ready);
                let from = past(after).max(next);
                let it = CannotInfer::ImplicitBinderAnswersNothing { written };
                let it = Recursion {
                let level = it.own.map_or(cx.depth(), |x| self.bound(x).level);
                let mut serves = Vec::from_iter(it.serves.iter().take(1).chain(own).cloned());
                let no = self.handed_on(&taken, here);
                let no = self.in_its_case(no, &taken, here);
                let no = self.refusal.take().expect("the elaborator's refusal");
                let own = clause
                let speaks = match self.el.now.around {
                let t =
                let t = j.el.m.shortened(t);
                let t = j.el.quote(j.cx, it.value.val);
                let ty = it.ty.expect("a field");
                let written = Thing::Label(label.label.name, label.instance);
                named,
                named: Vec::new(),
                next = from + el.place_named(d, *clause, rest, by, ahead)? + 1;
                None => LocalForm::Lambda { expected },
                None => vec![(goal.ty, opens)],
                None,
                Ok(Out::term(tm))
                Ok(vec![Some(next - 1)])
                On::Blank(b) if !seen.contains(&b) => {
                open,
                outside,
                Pat::Con {
                return Err(it.at(label.label.at));
                return Err(self.heads_no_case(it.0, it.1));
                return Err(waits);
                return match self.refusal.take() {
                return Ok(Vec::new());
                self.all_open(t, &mut open);
                self.became_at_a_leaf(cx, e, tm, goal.ty);
                self.compiled_form(checked, tm);
                self.el.a_pattern_binds(var, ty.val, [true; 2]);
                self.matches.late_forms.push(e);
                self.outside(Err(OfScope::CatchAllNamedLikeAConstructor {
                self.past(skeleton, own),
                self.tree.at(motives[0]),
                serves.dedup_by_key(|it| it.call);
                serves.sort_by_key(|it| it.call);
                Short::Refused(taken.why.into(), no)
                Short::Refused(taken.why.into(), no)
                Short::Refused(Why::RefusedOutside.into(), no)
                Short::Waits(meta, self.handed_on(&taken, here))
                Site::new(cx, at, late),
                Some((_, ty)) => {
                Some((_, ty)) if motives.is_empty() => {
                Some(opens),
                Some(scrutinee) => {
                Some(scrutinee) if motives.is_empty() => LocalForm::NoMotive {
                Speaks::AsThingsStand,
                Speaks::Refuses,
                stop::finish(
                through,
                true => no,
                true => self.motive(cx, motive, wanted),
                ty,
                ty,
                ty: ty.into(),
                undetermined: crate::told::blank(b),
                Until::Solved(on),
                Until::Solved(on),
                use antt_matches::{state::Label, stop, text::Form};
                value: j.written(out.tm, out.val),
                want,
                what,
                When::Last => Err(no),
                When::Ready => {
                wheres: clause.wheres,
                wheres: List::EMPTY,
                whose: (body == Body::Term).then_some(Whose::Function(d, clauses.len() as u32)),
                whose: None,
                x = like;
                x,
                | App(..)
                | Con(_)
                | Derived { .. }
                | FromOutside(_)
                | Global(..)
                | Proj(..)
                | ProjN(..)
                | Where(_)
                |el, reason| {
                }
                }
                }
                }
                }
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
                },
                };
                };
                };
            !j.hypotheses.contains(&x) && !j.records.contains(&x)
            && !self.built_as_a_dimension(y)
            && !self.el.sketch
            && binds(y)
            && cases.is_empty()
            && let Some(&LamBinder::Implicit(label, _)) = self.tree[binders].first()
            && let Some(on) = self.el.a_form_waits_for(mark)
            && let Text_::Var(y) = self.tree[y]
            && motives.is_empty()
            (implicit, ahead) = self.place(ahead);
            (it.column, it.path.len() + 1) == (at.column, at.path.len())
            (j.drive.dry, j.functions) = (dry, std::slice::from_ref(cases));
            (leaf.live.iter().copied()).filter(|&x| !leaf.left_out.contains(&x) || !again(self, x));
            (nodes, all.map(|it| self.bound(it.0).level).collect())
            ) = (&pattern, opens)
            ),
            ),
            );
            )?;
            )?;
            ..
            ..
            .at(at)
            .constructor_named(sort, tree.name(tree[x].name))
            .el
            .filter(|it| it.id == leaf.clause)
            .flat_map(|c| &c.named)
            .for_each(|&x| dead[(self.bound(x).level - self.base) as usize] = false);
            .iter()
            .iter()
            .looks
            .looks
            .map(|(&(d, ty), k)| self.function_text(k, d, ty, &mut text));
            .map(|it| it.positions[0].expect("found") + 1);
            .nth(leaf.clause.0 as usize)
            .row_of(Kernel::Sort(antt_tree::ids::Sort { data, sort }));
            .zip(0..)
            // (at a field that is a function the hypothesis comes under a λ for each argument)
            // (at last it is read as if no call stood around, and may still have to wait)
            // a name for a hypothesis is a call of the form's own function at the field (matches 12.4)
            0 => cx,
            _ => Ok(()),
            _ => Ok(()),
            _ => Ok(()),
            _ => self.level_blank(
            _ => {
            _ if let Some(no) = self.misfit_of_a_definition(&taken.why) => {
            actual,
            all.push((read?, wanted));
            apart.extend(self.el.functions_around(cx).iter().map(|it| it.1));
            assert!(inner.depth() == cx.depth(), "a block binds no variable");
            at,
            at: self.tree[d].name.at,
            bare.lets = Val::NONE;
            BinderKind::Cof => Plicity::Constraint,
            BinderKind::Explicit => Plicity::Explicit,
            BinderKind::Implicit | BinderKind::Instance => Plicity::Implicit,
            binders: binders.iter().map(plicity).collect(),
            block = self.el.with_values(cx, live);
            c.ahead = self.past(skeleton, columns);
            CannotInfer::TermForTheKernelMentionsSomethingOpen {
            cases,
            cases,
            class: Binder::Term,
            clauses,
            clauses.push(Clause {
            clauses.push(Clause {
            clauses: Vec::new(),
            clauses: written,
            compared => self.with_ambient(cx, |it| it.compared = compared),
            cx = self.el.holes_leave_out(cx, hypotheses);
            cx = self.el.in_a_checked_clause(cx, apart);
            cx = self.el.in_plain_order(cx, plain);
            cx = self.el.one_copy(cx);
            cx = self.el.rename(cx, x, named);
            cx = self.el.with_ambient(cx, |it| it.split = true);
            DataId(self.m.aux(ty)),
            dead.sort_unstable();
            decided.map_err(|no| Short::Refused(Why::RefusedOutside.into(), no))?;
            el.compiled_once(cx, text, all, block, dry)
            el.horizon(mark, if local { Ends::ItsOwn } else { Ends::TheWhole })?;
            el.m.is_of_type(tm, inner.k, Ok(ty));
            el.reads_the_body(inner, goal);
            el.same(
            Err(Ended::Refused(failed)) => failed,
            Err(Ended::Stopped(stop)) => {
            Err(short) => Err(short.into()),
            Err(Short::Waits(on, _)) if when == When::Ready => self.wait(
            expected,
            explicit,
            faces = self.el.carry(faces, Carried::OfACase(face, partial, call));
            false => all
            false => Err(ScrutineeInCase::ScrutineeUsedInACase { case }.at(at)),
            false => Ok(()),
            for &[was, ty] in &self.drive.witnessed {
            for (_, named, ..) in self.el.names_of(cx).filter(|it| it.0.is_some()) {
            for b in &self.tree[binders] {
            for it in self.m.params(ty).iter().filter(|it| it.meta()) {
            Function {
            head.into_iter()
            hidden.push(Hidden {
            id: FunctionId(id),
            if a_copy {
            if implicit.is_none() {
            if it.serves.len() > 2 * clause.calls.len() + 16 {
            if let (
            if let (Pat::Tuple { .. }, Some(it)) = (&pattern, walk.first()) {
            if let Err(waits @ Short::Waits(..)) = found {
            if let Left::Clause(.., all) = &mut c.left {
            if let Some(level) = outside.entry(self.el.m.terms) {
            if let Some(ty) = it.ty.filter(|_| !it.hypothesis) {
            if named.clone().next().is_some_and(|k| k < columns) && named.any(|k| k >= columns) {
            if self.ambient(cx).compared > 0 {
            if self.m.terms.loose(t) <= under || !seen.insert((t, under)) {
            it.own.is_none()
            j.el.phase(outer);
            j.faces.began = Some(j.el.mark());
            j.finished(made.map(|t| vec![t]))
            let (at, calls) = (clause.at, Vec::new());
            let (at, until) = (self.tree.at(e), Until::Head(subject.1));
            let (explicit, named) = self.patterns(&mut walk, pats, &mut position, &[])?;
            let (mut hypotheses, terms) = (self.left_out(&leaf), self.el.m.terms);
            let (name, instance) = (self.name(label.label.name), label.instance);
            let (NodeKind::Ind(it) | NodeKind::Rec(it)) = &node.kind else {
            let (out, found) = el.synth(cx, e, true)?;
            let (pats, mut next) = (clause.pats.unwrap_or_default(), 0);
            let (var, name) = (pats::var(tree, it.name), self.el.pattern_name(it.name));
            let (what, open, through) = (ForTheKernel::Clause, crate::told::meta(open[0]), None);
            let (what, role) = (BlankOrigin::StandIn, Role::StandIn);
            let (written, data_type) = (motives.len() as u32, self.sort_named((d, own as u32)));
            let actual = self.show(cx, ty);
            let ahead = self.places(goal.ahead).map(named).collect();
            let all = failed.hypotheses().iter();
            let all = || explicit.iter().chain(named.iter().map(|it| &it.pat));
            let at = crate::told::up_to(self.tree.at(motives[1]), self.tree.at(last));
            let at = crate::told::up_to(self.tree.pat_at(case.pat), self.tree.at(case.body));
            let body = self.body_form(case.body, |y| pats::binds(&pattern, y));
            let body = self.body_form(clause.body, |y| all().any(|p| pats::binds(p, y)));
            let call = self.own_call(cx, &leaf).unwrap_or(Val::NONE);
            let decided = self.a_clause_was_left_open_by(found.is_err());
            let depth = self.cx.depth();
            let expected = Some(goal.ty.into());
            let for_a_hole = local && self.el.is_refused_for_a_hole(&no);
            let form = form(&mut j);
            let found = run(self, true);
            let go = move |el: &mut El, when| el.with_motives(cx, e, subject, goal, when);
            let go = move |el: &mut El, when| el.with_motives(cx, e, subject, goal, when);
            let go = move |el: &mut El, when| {
            let goal = Goal {
            let hidden = &mut self.el.matches.hidden;
            let id = ClauseId(text.clauses.len() as u32);
            let implicit;
            let inner = el.where_block(block, clause.wheres)?;
            let inner = el.with_values(inner, cx.k);
            let it = &covers[j].0;
            let itself = |j: &mut Self| {
            let k = first + if motives.len() == 1 { own } else { k };
            let last = motives[motives.len() - 1];
            let left = Left::Clause(id, pats, 0);
            let level = self.bound(x).level;
            let live = self.el.m.restate(cx.k, &dead);
            let made = elim::local(&mut j, form, cases);
            let made = made.inspect(|&t| j.holds_as_it_stands(t, since));
            let mark = el.mark();
            let mut apart = self.left_out(&leaf);
            let mut bare = cx.k;
            let mut dead = self.left_out(&leaf);
            let mut j = Judge::new(el, text.outer, text);
            let mut named = (self.places(ahead).zip(0..))
            let mut named = Vec::new();
            let mut position = |el: &mut El, by, after, rest| {
            let mut typed = |(out, ty): (Out, Val)| Typed {
            let mut walk = Vec::new();
            let mut walk = Vec::new();
            let named = Named::Subject(hidden.len() as u32 - 1);
            let named = |it: Option<crate::skeleton::Implicit>| {
            let no = match for_a_hole {
            let none = ExpectedDataType::ElimWithAMotiveOnNoDataType { actual };
            let on = self.first_open(goal.ty).expect("something is open");
            let open = self.el.open_with_its_lets(cx, body);
            let open = |b| ExpectedDataType::ElimWithAMotiveOnAnOpenType {
            let out = el.until_the_case_ends(a_copy, |el| el.check(inner, clause.body, goal))?;
            let out = self
            let out = self.with_motives(cx, e, subject, Goal::part(ty), When::Ready)?;
            let outer = j.el.phase(Phase::Clauses);
            let outside = open.into_iter().find(waits);
            let outside = self.el.named(cx, x).expect("a bound name");
            let own = (it.own).or_else(|| it.hypothesis.then(|| itself(self))?);
            let own = it
            let own = own.fold(past(it.explicit.len()), usize::max) as u32;
            let partial = self.el.m.mk(Kind::Delay, 0, [value.val]);
            let pattern = self.pattern(&mut walk, case.pat)?;
            let plain = leaf.nodes.label.plain_order().iter();
            let plain = plain.filter(|x| leaf.live.contains(x));
            let plain = plain.map(|&x| self.bound(x).level).collect();
            let read = match k == first + own {
            let since = j.el.matches.clauses.mark();
            let Some(var) = var else {
            let tm = el.computed_ahead(cx, out.tm);
            let tm = el.m.zonk_but_names(cx.k, tm);
            let trial = self.begin_trial();
            let ty = el.goal_by_the_names(inner, against);
            let ty = self.type_that_waits(cx, self.tree.at(e), on);
            let waits = |&on: &On| self.el.waited_for_outside(mark, &[on]).is_some();
            let wanted = self.m.eval_with(Scope::empty(lv), &before[..k], shared[k]);
            level: cx.depth(),
            like: None,
            local: false,
            match (own, it.ty) {
            match (self.m.terms.var(t), self.m.node(t)) {
            match on {
            match subject.map(&mut typed) {
            members: Vec::new(),
            motives,
            motives,
            move |el: &mut El, when| el.form_at(cx, e, subject, motives, goal, when)
            name: self.el.binder_name(called),
            named: true,
            None => (self.el).in_phase(Phase::Terms, |el| read(el, When::Ready)),
            None => self.el.m.restate(self.cx.k, &dead),
            Ok(_) if self.drive.dry || !self.text.local && self.el.reads_blanks(self.cx) => {
            Ok(all) => {
            Ok(out)
            Ok(Out::term(tm))
            Ok(self.el.blank(cx, against, clause.at, what, role).1.tm)
            Ok(tm) => {
            On::Blank(b) => (self.its_one_element(b), self.is_open(b)).1,
            On::Level(_) => false,
            open => open.is_some(),
            opens += 1;
            outer,
            over: Vec::new(),
            pattern: tree.pat_at(it.case),
            reason,
            return Body::ElimOfNoCase(pats::pat_var(y));
            return Err(no);
            return Err(self.m.blocker(ty).map_or(none, open).at(at));
            return Err(self.no_expected_type(e));
            return Err(self.no_expected_type(e));
            return Err(TypeMismatch::MotivesAreNotOneForEachType { written, data_type }.at(at));
            return match when {
            return Ok(());
            return Ok(());
            return Ok(());
            return Ok((out, ty));
            return Ok(body);
            return Ok(body);
            return Ok(body);
            return Ok(found);
            return Ok(out);
            return Ok(self.here_tm(out.tm, Val::NONE));
            return self.check(cx, e, Goal::wanted(wanted));
            return self.form_at(cx, e, subject, Vec::new(), goal, When::Ready);
            return self.meet(cx, e, out, ty, goal);
            return self.wait(
            return self.wait(cx, goal.ty, at, until, Speaks::Refuses, go);
            return;
            self.all_open(body, &mut open);
            self.binds_no_column(
            self.cases_text(cx, e, cases, motives.is_empty().then_some(opens), ahead)?;
            self.catches_under_another_name(var, it.catches)?;
            self.drive.behind = self.drive.behind.or(outside);
            self.drive.behind.get_or_insert(on);
            self.drop_trial(trial).does_not_count(Because::AskedAgain);
            self.el.all_open(body, &mut open);
            self.el.hover(cx, || crate::hover::Noted::Bound(x));
            self.el.hover(cx, || crate::hover::Noted::Bound(x));
            self.el.matches.case_left_open = around;
            self.el.reads_on_past(no, !want, for_a_hole)?;
            self.form_to_check(e, &mut text, &cases, subject.map(|it| it.1), goal.ty, opens);
            self.m.meter.walk(1);
            self.m.part(ty, 1).as_nat().expect("a sort") as usize
            self.m.part(ty, 1).as_nat().expect("a sort") as usize,
            self.matches.heads_a_check(self.tree, subject);
            self.pass_over(body, crate::text::Rule::NoCase);
            self.told.ahead.push((e, ahead));
            self.tree[e],
            Short::Refused(_, no) => no,
            Short::Waits(on, no) => no.about(crate::told::meta(on)),
            Some(&on) if open.iter().all(|on| matches!(on, On::Level(_))) => {
            Some((_, no)) if self.now.around == 0 && !heads => return Err(no),
            Some((was, those, became)) => {
            Some(c)
            Some(no) if self.nothing_is_owed() && !self.sketch => Err(no),
            Some(Ok(level)) => level,
            Some(on) => {
            subject, motives, ..
            subject: None,
            subject: Some(e), ..
            subject: Some(subject),
            subject: Some(y),
            subject: written,
            text,
            text.clauses.push(Written {
            text.over = match subject {
            text.subject = Some((x, cases.clauses.iter().any(|c| !c.calls.is_empty())));
            text.uses.push(walk);
            true => Ok(it.outside),
            true => self.a_clause_was_left_open(),
            true => tree::compile_block(&mut j, all),
            true if it.entered_again => {
            ty = cod;
            ty: signature,
            ty: ty.into(),
            under_a_motive: None,
            unreachable!("a function")
            unreachable!("an elim with its subject")
            unreachable!("an elim")
            unreachable!("an elim")
            unreachable!("an elim")
            uses.push(walk);
            uses: Vec::new(),
            val: value.val,
            Var(_)
            variable: Thing::Var(it.x),
            when == When::Ready && given.skip(subject.iter().len()).chain([goal.ty]).any(open);
            while let Some(like) = j.bound(x).like {
            Why::RefusedOutside => {
            Why::WaitsOn { meta, .. } if !self.drive.has_read => {
            written.push(Written {
            {
            {
            |el: &El, on: &On| el.born_before(mark, *on),
            |on: &On| matches!(on, On::Level(_)),
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (j.functions, j.drive.dry) = (all, dry);
        (out, ty): (Out, Val),
        (self.matches.left_open).take_if(|no| refused && !of_a_call(no));
        (subject, ty): (Out, Val),
        (text.local, text.clauses, text.uses) = (true, written, uses);
        ) {
        ))
        );
        );
        );
        .at(at))
        // (a case ends with all it has decided)
        // (for words: what is no data type is shown as it was stated)
        // (or by a guess, which is no fault, unless the run before was refused for it)
        // (the block is read without the hypotheses)
        // (the match's own refusal stands, unless it may come of a call that was left as it is written)
        // (what has kept its place has a type that names nothing dead)
        // (what the body binds again is not in its reach)
        // (with no call counted, each function has its own tree)
        // the place behind so many explicit binders
        // Whether a judgment waits is asked first, with no body read: so the whole match waits, and nothing is dropped (matches 16.3).
        ahead: u32,
        all
        all.extend(
        all.extend(at.path[rest..].iter().flat_map(word));
        all: &[Function<K>],
        all: &[Function<K>],
        before.resize(first + sorts, Val::STAR);
        block: bool,
        block: bool,
        Body::Term
        Box::new(OfACase {
        CannotInfer::NoTypeIsKnownHere { of }.at(self.tree.at(e))
        cases: &Function<K>,
        cases: List<Case>,
        catches: Option<antt_values::ConId>,
        cx = self.el.a_new_leaf(cx);
        cx = self.el.beneath_a_form(cx, clause.whose);
        cx = self.el.in_a_case(cx, case_of(&leaf.covers));
        cx = self.el.in_a_copy(cx);
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        dry: bool,
        dry: bool,
        e: TmId,
        e: TmId,
        e: TmId,
        e: TmId,
        e: TmId,
        else {
        else {
        else {
        else {
        else {
        else {
        Err(self.short(failed))
        Err(TypeMismatch::MotiveGivesAnotherType {
        for &(face, value) in &leaf.boundary {
        for &x in live.iter().filter(|_| !self.drive.witnessed.is_empty()) {
        for (c, it) in text.clauses[first..].iter_mut().zip(&clauses) {
        for (case, k) in self.tree[cases].iter().zip(0..) {
        for (k, &motive) in motives.iter().enumerate() {
        for clause in &self.tree[written] {
        for it in names {
        for node in &mut leaf.nodes.list {
        for x in (reading.names.iter()).filter_map(|it| pats::var(tree, it.name)) {
        for x in leaf.names.iter().filter_map(|it| pats::var(tree, it.name)) {
        form: &dyn Fn(&mut Judge) -> LocalForm<V>,
        found
        from = above.unwrap_or(from);
        goal: Goal,
        goal: Goal,
        goal: Option<Val>,
        if !clause.wheres.is_empty() {
        if !leaf.covers.is_empty() && leaf.names.iter().any(in_parts) {
        if !left {
        if !local {
        if !matches!(
        if !self.goes_on_as_a_sketch() && !self.el.reads_blanks(self.cx) {
        if !self.sketch && self.m.open_blanks()[1] > 0 {
        if (open.iter().map(|&on| self.el.cause_of(on))).all(|on| level(&on) && older(self.el, &on))
        if heads {
        if let (Some((x, entered_again)), Left::Case(case)) = (self.text.subject, clause.left) {
        if let Body::ElimOfNoCase(_) = self.body_form(body, |_| true) {
        if let Some((on, no)) = self.open_parameter(cx, e, subject.1) {
        if let Some((out, ty)) = self.form_again(cx, e)? {
        if let Some(found) = self.form_again(cx, e)? {
        if let Some(Text_::Var(x)) = written.map(|t| self.tree[t]).filter(|_| motives.is_empty()) {
        if let Text_::Elim {
        if let Text_::Lam(binders, _) = self.tree[body]
        if level(&open[0]) || open.iter().any(|on| !level(on) && older(self.el, on)) {
        if may_wait {
        if motives.is_empty() && can_wait && self.m.open_in(goal.ty) == Open::Terms {
        if motives.is_empty() {
        if motives.len() > 1 && motives.len() != sorts {
        if open || on.is_some() {
        if self.drive.dry {
        if self.drive.dry {
        if self.el.is_compiled(clause.whose) && !self.el.reads_blanks(self.cx) {
        if self.el.sketch {
        if self.el.tree.calls() > 0 {
        if self.m.kind_of(ty) != Some(Kind::Data) {
        if self.text.local
        if self.text.local && !leaf.covers.is_empty() {
        if self.text.local && self.el.now.around > 0 && !self.el.sketch && !self.el.nothing_open() {
        if self.wording && written.is_none() && goal.ahead != 0 {
        if text.uses.iter().any(|it| !it.is_empty()) {
        if ty.meta() && ty.tag() == antt_values::Tag::Data {
        if when == When::Ready && self.m.blocker(subject.1).is_some() {
        j.finished(made)
        let (all, whole, _) = self.motives(cx, e, subject, None)?;
        let (all, whole, at) = self.motives(cx, e, subject, Some(goal.ty))?;
        let (at, late) = (self.tree.at(e), Late::Types);
        let (at, motives) = (self.tree.at(e), &self.tree[motives]);
        let (binders, first) = (self.written_binders(signature), text.clauses.len());
        let (clause, against) = (self.text.clauses[leaf.clause.0 as usize], leaf.against.val);
        let (cx, _) = self.with_names(cx, &reading.names)?;
        let (cx, tree) = (self.el.in_a_copy(cx), self.el.tree);
        let (d, own) = (
        let (el, base) = (&mut *self.el, self.base);
        let (expected, actual) = (self.show(cx, goal.ty), self.show(cx, whole));
        let (first, mut all) = (before.len(), Vec::new());
        let (id, ty) = (FunctionId(0), Val::NONE.into());
        let (it, case) = (self.matches.hidden[hidden as usize], self.the_case(hidden));
        let (it, tree) = (self.matches.hidden[hidden as usize], self.tree);
        let (level, older) = (
        let (mark, local) = (self.el.mark(), self.text.local);
        let (mut before, shared) = (self.m.params(ty).to_vec(), self.shared_types(d));
        let (mut clauses, skeleton) = (Vec::new(), self.skeleton_of(d));
        let (mut cx, lets) = self.with_names(cx, &leaf.names)?;
        let (mut lets, mut names, tree) = (Vec::new(), names.to_vec(), self.el.tree);
        let (mut open, mut work, mut seen) = (Vec::new(), vec![(body, 0)], Set::default());
        let (mut opens, mut ahead) = (0, goal.ahead);
        let (mut text, cases) =
        let (mut work, mut seen) = (Vec::from_iter(open.iter().rev().copied()), Vec::new());
        let (mut written, mut clauses, mut calls) = (Vec::new(), Vec::new(), 0..);
        let (out, inside) = self.unwrapped(cx, self.tree.at(e), out, head)?;
        let (rest, con) = (above.map_or(0, |_| at.path.len() - 1), con.map(|c| c.0));
        let (taken, here) = antt_matches::judge::map::Taken::of(failed);
        let (tree, variable) = (self.el.tree, Thing::Var(x));
        let (want, ahead) = (self.evaluates, clause.ahead);
        let a_copy = local && !leaf.covers.is_empty();
        let above = (from..k).find(is_above);
        let again = move |subject, motives| {
        let again = |j: &Self, mut x| {
        let all = all.collect::<Res<Vec<_>>>()?;
        let all = members
        let args = self.m.indices(ty).iter().chain([subject.val]);
        let around = self.el.matches.case_left_open;
        let at = self.tree.at(e);
        let at = self.tree.at(e);
        let binders = implicit.chain([Plicity::Explicit]).collect();
        let body = antt_values::At { tm: body, cx: cx.k };
        let body = body.and_then(|body| self.closed_clause(cx, clause.at, mark, body.tm));
        let body = body.or_else(|no| {
        let body = match self.drive.behind {
        let body = self.node(super::tm::E::At(body, Val::NONE));
        let body = self.noted(&leaf, cx, body)?;
        let body = self.outside(body)?;
        let call = self.el.a_call_waits(&open);
        let can_wait = when == When::Ready && self.now.around > 0;
        let checked =
        let clause = self.text.clauses[reading.clause.0 as usize];
        let columns = named.fold(past(explicit), usize::max) as u32;
        let Compared::Differs(reason) = met else {
        let cx = self.among(&reading.lambda);
        let cx = self.among(&Vec::from_iter(live));
        let cx = self.as_a_block_lists_it(cx, &reading.lambda);
        let cx = self.as_a_goal_lists_it(cx, &leaf);
        let cx = self.el.a_new_leaf(cx);
        let cx = self.el.in_no_case(cx);
        let cx = self.outside_a_name(cx);
        let data = self.m.outer_id(d.0).1;
        let dead = Vec::from_iter((self.base..).zip(dead).filter(|it| it.1).map(|it| it.0));
        let DeclKind::Function {
        let explicit = clauses[0].explicit.len();
        let failed = match made {
        let first = self.tree[members[0].0].name;
        let form = self.m.former(inside);
        let form = |j: &mut Judge| {
        let found = self.in_phase(Phase::Clauses, |el| {
        let given = (subject.iter().chain(&motives)).flat_map(|it| [it.0.val, it.1]);
        let guessed = |no: &Finding| self.guessing && self.told.refused_at != Some(no.at);
        let head = [above.map(|j| j as u32), con].map(|it| it.unwrap_or(u32::MAX));
        let head = self.m.former(ty);
        let heads = self.matches.heads.contains(&e) && self.ambient(cx).form == 0;
        let implicit = std::iter::repeat_n(Plicity::Implicit, opens.unwrap_or(0));
        let in_parts = |it: &LeafName<K>| {
        let is_above = |&j: &usize| {
        let kappa = match goal.map(|goal| self.m.sort_of(cx.depth(), goal).level()) {
        let left = self.matches.left_open.is_some();
        let lets = lets.into_iter().rev();
        let levels = [self.m.terms.levels(lv.levels()), &[kappa]].concat();
        let live =
        let lv = Lenv::new(self.m.levels(&levels), cx.k.held());
        let lv = Lenv::of(self.m.part(ty, 0));
        let made = match block && !j.el.reads_blanks(cx) {
        let may_wait =
        let met = self.compare(site, None, whole, goal.ty, false)?;
        let mut all = self.functions.iter().flat_map(|f| &f.clauses);
        let mut all = Vec::new();
        let mut block = cx;
        let mut cx = self.serving(cx, &leaf);
        let mut dead = vec![true; self.own.len()];
        let mut faces = 0;
        let mut j = Judge::new(self, cx, text);
        let mut k = match &self.drive.restated {
        let mut open = Vec::new();
        let mut open = Vec::new();
        let mut open = Vec::new();
        let mut text = Text::aside(at, cx);
        let mut text = Text::aside(first.at, cx);
        let mut uses = Vec::new();
        let named = clauses
        let no = call.unwrap_or_else(|| {
        let no = self.mentions_what_is_open(ForTheKernel::ParametersOfAnElim, e, on);
        let none = self.m.kind_of(form) != Some(Kind::Data) && self.m.blocker(form).is_none();
        let noted = self.el.told.hovers.len();
        let nth = |k| places.clone().nth(k).map_or(binders.len(), |it| it.0 + 1);
        let of = CheckedOnly::Elim;
        let of_a_call = |no: &Finding| matches!(no.matter, Matter::OfAMatch { .. });
        let on = open.into_iter().find(|&on| match on {
        let on = self.m.blocker(subject.1);
        let open = match self.open_parameter(cx, e, subject.1) {
        let open = |v| self.m.open_in(v) != Open::Nothing;
        let out = self.form_at(cx, e, Some(subject), all, Goal::part(whole), When::Ready)?;
        let out = self.form_at(cx, e, Some(subject), all, Goal::part(whole), When::Ready)?;
        let owed = |b| self.is_open(b) && matches!(self.role(b), Role::Free | Role::Instance);
        let own = if all.len() == 1 { 0 } else { own };
        let own = subject.filter(|_| motives.len() > 1).map_or(0, |(_, ty)| {
        let past = |explicit: usize| explicit.checked_sub(1).map_or(0, nth);
        let places = (binders.iter().enumerate()).filter(|it| it.1.0 == BinderKind::Explicit);
        let places = leaf.covers.iter().map(|it| size_of_val(&it.0.path[..]));
        let plicity = |it: &(BinderKind, _)| match it.0 {
        let read = move |el: &mut El, _| {
        let read = self.el.where_block(cx, clause.wheres);
        let row = self
        let run = |el: &mut Self, dry| {
        let site = Site::new(cx, self.tree.at(e), Late::Types);
        let Some(c) = catches else {
        let Some(clause) = all
        let Some(subject) = subject.filter(|_| !motives.is_empty()) else {
        let sort = (self.el.m.con_ref(c).data, self.con_decl(c).sort);
        let sorts = self.m.data(d).sorts.len();
        let stated = (self.wording && none && inside == head).then(|| self.m.peek(ty));
        let stated = stated.filter(|&ty| self.m.blocker(ty).is_none());
        let subject = (subject.map(|it| self.out_of_its_subtypes(cx, e, it))).transpose()?;
        let subject = self.out_of_its_subtypes(cx, e, subject)?;
        let subject = self.out_of_its_subtypes(cx, e, subject)?;
        let subject = self.synth(cx, subject, true)?;
        let subject = subject.map(|t| self.synth(cx, t, true)).transpose()?;
        let Text_::Elim {
        let Text_::Elim {
        let Text_::Elim {
        let Text_::Elim {
        let Text_::Elim { motives, .. } = self.tree[e] else {
        let Thing::Item(sort) = self.el.sort_named(sort) else {
        let tree = self.el.tree;
        let whole = lets.fold(body, |body, (x, ty, value)| self.let_in(x, ty, value, body));
        let whole = self.m.apps(all[own].0.val, args);
        let x = Bound {
        lets.push((self.new_binder(x), self.quote_tm(ty), self.quote_tm(value)));
        live.iter()
        match hidden < self.ambient(cx).compared {
        match open.first() {
        match self
        match self.local(&text, &cases, &form, may_wait) {
        match self.matches.hidden.len() as u32 {
        match self.matches.left_open.is_some() && (refused || self.nothing_is_owed()) {
        match self.matches.left_open.take().filter(|no| !guessed(no)) {
        match short {
        match taken.why {
        may_wait: bool,
        motives: Vec<(Out, Val)>,
        names.sort_by_key(|it| pats::var(tree, it.name).map_or(u32::MAX, |x| tree[x].slot));
        None
        Ok((
        Ok(())
        Ok((all, whole, self.tree.at(motives[own])))
        Ok((cx, lets))
        Ok((out, whole))
        Ok((self.valued(cx, out), stated.unwrap_or(form)))
        Ok(body)
        Ok(Function {
        Ok(run(self, false)?[0])
        Ok(self.functions(cx, &[(d, ty)], false)?[0])
        Ok(whole)
        open
        open.retain(|&on| !self.born_before(mark, on));
        open.sort_by_key(level);
        opens: Option<usize>,
        PatStep::Con(c, k) => [c.0, k as u32],
        PatStep::Tuple(k, _) => [u32::MAX, k as u32],
        row.map_or(Thing::None, Thing::Item)
        self.a_flat_case(&leaf, cx, whole);
        self.all_open(body, &mut open);
        self.drive.has_read = true;
        self.drive.restated = Some((self.cx.k, dead, k));
        self.el.define(cx, called, ty.val, value.val)
        self.el.m.holds_beside(places.sum());
        self.el.matches.case_left_open &= local;
        self.el.matches.left_open = Some(no);
        self.el.no_face_waits(mark)?;
        self.el.note_the_reading(cx, clause, body);
        self.el.told.hovers.truncate(noted);
        self.el.with_values(self.cx, k)
        self.functions(cx, members, true)
        self.going()?;
        self.going()?;
        self.guarded(cx, wanted, at, |el| {
        self.m.meter.probe();
        self.m.meter.probe();
        self.m.open_blanks()[1] == 0 && !(0..self.mark().blanks).map(BlankId).any(owed)
        self.narrow_what_waits(subject.map_or(goal.ty, |it| it.1));
        self.outside(read).map(drop)
        self.sketch || self.matches.left_open.is_some()
        self.stay_in_their_copy(cx, mark.levels);
        self.text.local || self.el.is_not_to_be_admitted()
        self.told.above = (failed.nodes().cloned()).map(|nodes| {
        self.with_its_own_calls(&mut leaf);
        self.with_motives(cx, e, subject, goal, When::Ready)
        self.with_their_calls(members, &text, all, block)
        Some((on, no))
        subject.inspect(|&t| self.matches.heads_a_check(self.tree, t));
        subject: (Out, Val),
        subject: Option<(Out, Val)>,
        Text {
        text.members = members.to_vec();
        text.under_a_motive = subject.filter(|_| !motives.is_empty()).map(|it| it.1);
        text: &Text,
        text: &Text,
        text: &Text,
        use Text_::*;
        when: When,
        when: When,
        while let Some((t, under)) = work.pop() {
        while let Some(on) = work.pop() {
        while let Text_::Pi(binders, cod) = self.tree[ty] {
        while subject.is_none() {
        x: Var,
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
        } = self.tree[body]
        } = self.tree[d].kind
        } = self.tree[e]
        } = self.tree[e]
        } = self.tree[e]
        } = self.tree[e]
        })
        })
        })
        });
        });
        });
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
    ) -> Ask<()> {
    ) -> Res<(Out, Val)> {
    ) -> Res<(Text, Function<K>)> {
    ) -> Res<(Vec<Read>, Val, At)> {
    ) -> Res<Out> {
    ) -> Res<Out> {
    ) -> Result<Tm, Short> {
    ) -> Result<Vec<Tm>, Short> {
    ) -> Result<Vec<Tm>, Short> {
    /// `a_clause_was_left_open` at the end of its match; `refused`: the match is.
    /// `form` is given the terms that the author wrote as values that carry them.
    /// A blank in the parameters of the data type that the form splits, as they are read back, and the refusal for it. One at a type
    /// a body has been read, which is not read again
    /// A body with no case is the compiler's to read.
    /// A body's `λ {x}` is for the first place of that name past its own left side. Where that is among the columns that other clauses
    /// A clause was left open, and what was open has been decided by other text.
    /// A function's clauses, numbered from `text.clauses.len()` on, with no call listed yet.
    /// by `ClauseId`
    /// by `ClauseId`: the patterns that definitions head
    /// for what the match has stopped
    /// if there are some in a form: for each motive, or else once, a type whose binders end in what is matched, and how many precede it
    /// local form leaves open is first for the call around it to decide (matches 9.7).
    /// no body is read: the run finds out whether a judgment waits
    /// none: it is not checked
    /// of the member of this number, which takes so many of its written binders
    /// One run of the compiler. `cx` extends `text.outer`, under which the terms stand.
    /// Refuses a body in which something is open that only another clause could decide; a level from outside may stay. What a case of a
    /// Refuses a level that is still open: one that is left out is one level, in every copy of a case.
    /// The `where` block of an absurd clause.
    /// The bodies of a block's functions.
    /// The body of a function by clauses, at its type.
    /// the cases of a flat form: the constructor, the binders of its method, and what stands under them
    /// The clause's names: a binder, or a `let` of what the name stands for, which is given back (matches 9.7).
    /// The context in hand, in which only Γ and these binders can be named by what is made.
    /// The context of a recursive call's arguments, where a subject's name may be written to be compared (s4 §4.10).
    /// The first of these, or of what they wait for, that is older than the mark.
    /// The form at its subject and motives, which have been read; it waits whole for what a judgment waits on.
    /// the function whose clause has last taken a case
    /// the functions that are compiled, with their types
    /// the implicit places that lie ahead of the body
    /// the last context in which binders were put out of reach: as it was, their levels, and as it became
    /// The leading binders of a signature as it is written.
    /// The motives at the subject's type, each with its type, and the type of the whole (s4 §4.10).
    /// The name at which a whole body is `elim y [ ]` (matches 4.8).
    /// the name that the cases may not use, and whether a case names its hypothesis
    /// The subject at the proofs of its faces and out of its subtypes, with the head form of its type.
    /// the subject's type
    /// The terms under Γ, or why there are none.
    /// The text has a hole, or a clause was left open.
    /// the witnesses of types
    /// under a written motive, the constructor whose cases are gone through
    /// what a case has left open outside the form, for which the later cases wait
    /// What is kept of a recursion node names the calls of this clause alone, and one more to tell that it serves some.
    /// What is open in the term, and in the values of the `let`s that it names other than as what a blank may read.
    /// What the name stands for outside the case, if it may be written here.
    /// With no clause.
    /// with one element is solved.
    /// write, it is not for a later one.
    /// Γ
    all
    BlankOrigin, CannotInfer, ExpectedDataType, Matter, Scope as OfScope, ScrutineeInCase, Thing,
    Body, Call, CallArg, CallId, Clause, ClauseId, Function, FunctionId, Pat, PatStep, Plicity,
    Case(syntax::PatId),
    case: syntax::PatId,
    Clause(u32, List<syntax::ArgPat>, u32),
    fn a_clause_was_left_open_by(&mut self, refused: bool) -> Res {
    fn a_let(&mut self, cx: Cx, called: Called, [ty, value]: [V; 2], lets: &mut Vec<Let>) -> Cx {
    fn binds_no_column(&mut self, body: TmId, ahead: u32, columns: u32) -> Res {
    fn body_form(&self, body: TmId, binds: impl Fn(Var) -> bool) -> Body {
    fn cases_text(
    fn catches_under_another_name(
    fn closed_clause(&mut self, cx: Cx, at: At, mark: Mark, body: Tm) -> Res<Tm> {
    fn compiled_once(
    fn finished(&mut self, made: Result<Vec<T>, Ended<K, Cx>>) -> Result<Vec<Tm>, Short> {
    fn form_at(
    fn from(short: Short) -> Finding {
    fn function_text(&mut self, id: u32, d: DeclId, ty: Val, text: &mut Text) -> Res<Function<K>> {
    fn functions(&mut self, cx: Cx, members: &[(DeclId, Val)], block: bool) -> Res<Vec<Tm>> {
    fn leaves_no_level(&mut self, cx: Cx, mark: Mark, body: Tm, at: At) -> Res {
    fn local(
    fn motive(&mut self, cx: Cx, e: TmId, wanted: Val) -> Res<Out> {
    fn no_expected_type(&self, e: TmId) -> Finding {
    fn nothing_is_owed(&self) -> bool {
    fn open_parameter(&mut self, cx: Cx, e: TmId, ty: Val) -> Option<(On, Finding)> {
    fn open_with_its_lets(&mut self, cx: Cx, body: Tm) -> Vec<On> {
    fn waited_for_outside(&self, mark: Mark, open: &[On]) -> Option<On> {
    fn with_its_own_calls(&self, leaf: &mut Leaf<K>) {
    fn with_motives(
    fn with_names(&mut self, mut cx: Cx, names: &[LeafName<K>]) -> Ask<(Cx, Vec<Let>)> {
    for (k, (at, con)) in covers.iter().enumerate() {
    let (mut all, mut from) = (Vec::new(), 0);
    let word = |step: &PatStep<K>| match *step {
    pub ahead: u32,
    pub at: At,
    pub at: At,
    pub behind: Option<On>,
    pub body: TmId,
    pub cases_of: Option<antt_values::ConId>,
    pub clauses: Vec<Written>,
    pub dry: bool,
    pub entered_again: bool,
    pub flat: Vec<(antt_values::ConId, Vec<Option<X>>, T)>,
    pub fn a_clause_was_left_open(&mut self) -> Res {
    pub fn among(&mut self, live: &[X]) -> Cx {
    pub fn aside(at: At, outer: Cx) -> Text {
    pub fn at_a_leaf(&mut self, mut leaf: Leaf<K>) -> Ask<T> {
    pub fn block_alone(&mut self, reading: Reading<K>) -> Ask<()> {
    pub fn check_elim(&mut self, cx: Cx, e: TmId, goal: Goal) -> Res<Out> {
    pub fn clauses(&mut self, cx: Cx, d: DeclId, ty: Val) -> Res<Tm> {
    pub fn clauses_together(&mut self, cx: Cx, members: &[(DeclId, Val)]) -> Res<Vec<Tm>> {
    pub fn compiled(
    pub fn goes_on_as_a_sketch(&self) -> bool {
    pub fn in_a_recursive_call(&mut self, cx: Cx) -> Cx {
    pub fn is_not_to_be_admitted(&self) -> bool {
    pub fn motives(
    pub fn out_of_its_subtypes(
    pub fn pass_over_no_case(&mut self, body: TmId) {
    pub fn short(&mut self, failed: Failed<K, Cx>) -> Short {
    pub fn sort_named(&mut self, (d, sort): super::SortId) -> Thing {
    pub fn subject_named(&mut self, cx: Cx, hidden: u32, at: At) -> Res<Named> {
    pub fn synth_elim(&mut self, cx: Cx, e: TmId) -> Res<(Out, Val)> {
    pub fn the_case(&self, hidden: u32) -> Box<OfACase> {
    pub fn written_binders(&self, mut ty: TmId) -> Vec<(BinderKind, Option<Var>)> {
    pub has_read: bool,
    pub left: Left,
    pub local: bool,
    pub member: usize,
    pub members: Vec<(DeclId, Val)>,
    pub outer: Cx,
    pub outside: Named,
    pub over: Vec<(Val, usize)>,
    pub subject: Option<(Var, bool)>,
    pub under_a_motive: Option<Val>,
    pub uses: Vec<pats::Uses>,
    pub waited: Option<On>,
    pub wheres: List<DeclId>,
    pub whose: Option<Whose>,
    pub witnessed: Vec<[Val; 2]>,
    pub x: Var,
    Refused(Box<Why<K>>, Finding),
    restated: Option<(antt_values::Cx, Vec<u32>, antt_values::Cx)>,
    self, BinderKind, Case, DeclId, DeclKind, LamBinder, List, Tm as Text_, TmId, Var,
    TypeMismatch,
    Waits(On, Finding),
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The drivers: functions by clauses, blocks, the local `elim`, and a clause's leaf (matches 9.7, 12, 16; s4 §4.10).
/// A key for one copy of a clause: each constructor that it covers with its place, which is written from the listed place above it.
/// A name's binder, type and value.
/// A subject's name in a case.
/// A term that was read, with its type.
/// How a match ended short of its term.
/// What the text of a match holds beside its patterns.
impl El<'_, '_> {
impl From<Short> for Finding {
impl Judge<'_, '_, '_> {
impl Text {
pub enum Left {
pub enum Short {
pub fn case_of(covers: &Covers<K>) -> Vec<u32> {
pub struct Hidden {
pub struct State {
pub struct Text {
pub struct Written {
type Let = (X, T, T);
type Read = (Out, Val);
use antt_matches::elim::{self, LocalForm};
use antt_matches::sem::*;
use antt_matches::state::{NodeKind, NodeRecord, Recursion, served_among};
use antt_matches::text::{
use antt_matches::tree;
use antt_matches::why::{Ended, Failed, Why};
use antt_tree::finding::parts::{Case as OfACase, CheckedOnly, ForTheKernel};
use antt_tree::finding::{
use antt_tree::made::Phase;
use antt_tree::rows::Kernel;
use antt_tree::syntax::{
use antt_tree::{Finding, Place as At};
use antt_values::globals::Sort;
use antt_values::hash::Set;
use antt_values::{Binder, BlankId, DataId, Kind, Lenv, Node, Open, Scope, Tm, Val};
use crate::face::Carried;
use crate::skeleton::Implicit;
use crate::unify::Compared;
use crate::wait::{Because, Ends, Late, Mark, On, Role, Site, Speaks, Until, When};
use crate::{Called, Cx, El, Goal, Named, Out, Res};
use std::rc::Rc;
use super::clauses::Whose;
use super::tm::Bound;
use super::{Judge, K, T, V, X, pats};
}
}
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
