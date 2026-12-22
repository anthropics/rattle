



































                        [r, s, line, base, a.val].map(|v| el.m.subst(v, at));
                        open,
                        through,
                        what,
                    (true, _, Node::Bot) | (true, Node::Top, _) | (false, Node::Bot, _) => b,
                    (true, Node::Bot, _) | (true, _, Node::Top) | (false, _, Node::Bot) => a,
                    .1
                    .ok_or_else(|| TypeMismatch::NotAnIntervalVariable.at(at))?
                    [base, cap, el.m.coe(s, r, line, side)]
                    [of(el, s), el.on(part, s), el.on(its, s)]
                    _ => self.connected(and, a, b),
                    data_type,
                    el.behind(id).unwrap_or(t)
                    el.m.equiv_at(level, a, b)
                    el.mk(Node::VProj([written.tm, a, b, given, x.tm])),
                    Err(actual) => CofibrationVariableExpected { actual }.at(at),
                    Err(actual) => NoDimension::VariableOfAnotherType { actual },
                    Err(actual) => TcoeOfNoDataType { actual }.at(at),
                    Err(actual) => TypeMismatch::VprojOfNoVType { actual }.at(at),
                    Err(line) => LineOfAnFcoeIsNoDataType { line }.at(at),
                    let (a, b) = (el.on(left, s), el.m.subst(right, s));
                    let (what, through) = (ForTheKernel::UniverseOfAType, None);
                    let [r, s, line, base, cap] =
                    let clause = self.m.clause(s);
                    let it = CannotInfer::TermForTheKernelMentionsSomethingOpen {
                    let j = left.iter().position(|it| el.m.equivalent(it.0.val, phi))?;
                    let open = told::meta(el.first_open(right).expect("open"));
                    let rows = Vec::from_iter(rows.iter().map(|&[c, t]| [c, built(self, t)]));
                    let side = el.on(side, at);
                    of_the_type,
                    Ok(out)
                    Ok(undetermined) => LineOfAnFcoeIsOpen { undetermined }.at(at),
                    Ok(undetermined) => TcoeOfAnOpenType { undetermined }.at(at),
                    Ok(undetermined) => TypeMismatch::VprojOfAnOpenType { undetermined }.at(at),
                    Ok(waits_on) => CofibrationVariableOfAnOpenType { waits_on }.at(at),
                    Ok(waits_on) => NoDimension::VariableOfAnOpenType { waits_on },
                    other => other.ok_or_else(|| NotACofibrationVariable.at(at))?.1,
                    return Err(it.at(at));
                    return Ok(out);
                    return Some(vec![(k, phi, text)]);
                    self.hover_name(cx, Hovered::Head(e), Val::COF_SORT);
                    self.hover_name(cx, Hovered::Head(e), Val::INTERVAL);
                    self.mk(Node::Sys(&rows))
                    self.written_dim(cx, d, at)?;
                    Some((out, Val::COF_SORT)) => return Ok(out),
                    Some(left.remove(j))
                    take(self, clause).map(|(phi, text)| (k, phi, text))
                    undetermined,
                    written,
                    };
                &mut pieces,
                &mut |el, at| {
                &ty,
                (&what, repeated),
                (cx, whole),
                (inner, at, Val::TOP),
                (Text::Sys(faces), Node::Blank(id)) if faces.len() > 1 => {
                ))
                ..
                .at(el.tree.at(text)));
                [[_, only]] => [phi, b, only],
                [ty, got, el.m.subst(cap, s)]
                _ => built(self, u),
                _ => Err(TypeMismatch::CofibrationExpected { a_variable: true }.at(at)),
                _ => t,
                actual,
                actual,
                actual,
                data_type,
                dimension,
                each.collect()
                el.agree((cx, at), zero, Meeting::Equivalence, true, &mut |el, s| {
                end,
                Err(_) => el.first_open(right),
                Err(expected) => TypeMismatch::VinAtNoVType { expected },
                Err(match self.open_or_shown(cx, ty) {
                expected,
                expected,
                expected,
                false => cx,
                false => read(self),
                for d in [r, s].into_iter().filter(|&d| !bound(d)) {
                if let Some((_, text)) = take(self, phi.val) {
                kind: Coercion::Total,
                let (a, b) = (self.formula(cx, a, at)?, self.formula(cx, b, at)?);
                let (a, b) = (self.without(cx, a, at, all)?, self.without(cx, b, at, all)?);
                let (actual, expected) = (el.show(cx, ty), el.show(cx, start));
                let (part, at) = (el.m.delay_in(cx.k.env, given), el.tree.at(e));
                let (r, s) = (self.written_dim(cx, r, at)?, self.written_dim(cx, s, at)?);
                let (tm, val) = (self.mk(Node::Eq(r.tm, s.tm)), self.m.cof_eq(r.val, s.val));
                let (written, of_the_type) = (el.show(cx, written.val), el.show(cx, i));
                let [_, a, b, _] = el.v_terms(cx, head);
                let [ty, got] = [line, this].map(|it| el.on_at(it, r, s));
                let and = matches!(self.tree[phi], Cof::And(..));
                let each = self.branches(phi.val).into_iter().map(|s| {
                let given = el.check_under(cx, zero, equiv, Dead::InAV, &of, goal)?;
                let goal = Goal::wanted(right);
                let it = KernelRejected::VprojAtAnotherDimension {
                let line = el.show_tm(inner, a);
                let mut take = |el: &mut Self, phi| {
                let of = |el: &mut El, s| {
                let Ok(level) = el.m.sort_of(cx.depth(), right).level() else {
                let ty = match self.sorted(cx, x) {
                let zero = el.m.cof_eq(i, Val::ZERO);
                Meeting::CapOfAPair,
                Node::Sys(rows) if self.branches(phi).len() > 1 => {
                None => NoDimension::NoVariableHere,
                of_the_type,
                Ok(_) => None,
                Ok(Out { tm, val })
                Ok(Out::term(
                Ok(self.connected(matches!(self.tree[phi], Cof::And(..)), a, b))
                Ok(undetermined) => TypeMismatch::VinAtAnOpenType { undetermined },
                other
                Out::term(self.along(dim, Node::Coe([r.tm, s.tm, a.tm, x]))),
                phi,
                r == s
                reason,
                reason,
                reason,
                ref rows => [phi, b, self.mk(Node::Sys(rows))],
                return Err(CannotInfer::TcoeMayBeginElsewhere { actual, expected }.at(at));
                return Err(FcoeAtADataTypeWithoutIndices { data_type }.at(at));
                return Err(it.at(el.tree.at(r)));
                return Err(LineOfATcoeIsAnother { data_type, line }.at(el.tree.at(text)));
                return Err(LineOfATcoeIsOpen {
                return Err(match el.open_or_shown(cx, ty) {
                return Err(match el.open_or_shown(cx, ty) {
                return Err(match el.open_or_shown(inner, generic) {
                return Err(TcoeAtADataTypeWithoutIndices { data_type }.at(at));
                return Ok(match (and, self.m.node(a.tm), self.m.node(b.tm)) {
                row,
                self.mark_read(sides);
                self.synth_waits(cx, self.tree.at(e), Until::Head(ty), go)
                Some((_, ty)) => match self.open_or_shown(cx, ty) {
                Some((out, Val::COF_SORT)) => {
                Some((out, Val::INTERVAL)) => {
                true => self.one_reading(cx, [nth, texts.len(), first]),
                true => self.until_it_ends(read),
                true,
                use TypeMismatch::*;
                written,
                || params.len() != el.m.params(head).len()
                }
                }
                }
                }
                }
                }
                }
                })
                });
                });
                });
                });
                });
                })?;
                },
                },
                };
                };
                };
                };
                };
            &rows,
            (Node::One, Val::ONE)
            (Node::Zero, Val::ZERO)
            ));
            )?;
            )?;
            *u = self.along(dim, Node::Coe([j, to, moved, *u]));
            ..
            ..goal
            ..Goal::part(start)
            .at(self.tree.at(e)));
            // (of a system each face has been checked, though their agreement may wait for the cap)
            // a side for the tube's face, or one for each branch of it
            [r.tm, s.tm, a, cap.tm],
            [ty, got, el.m.equiv_app(f, u)]
            _ => Err(TypeMismatch::CofibrationExpected { a_variable: false }.at(at)),
            _ => go(self),
            _ => NoDimension::AnotherForm,
            _ => return self.formula(cx, phi, at),
            _ => self.at_its_head(cx, e, goal.ty, move |el| el.vin(cx, e, goal.ty)),
            _ => self.vproj(cx, e),
            bare.lets = Val::NONE;
            body,
            body,
            cap,
            Cof::And(a, b) | Cof::Or(a, b) => {
            Cof::And(a, b) | Cof::Or(a, b) => {
            Cof::Eq(Dim::Zero, Dim::One) | Cof::Eq(Dim::One, Dim::Zero) => false,
            Cof::Eq(r, s) => {
            Cof::Eq(r, s) if r == s || bound(r) || bound(s) => {
            Cof::Forall(i, _) => self.without(cx, phi, at, &Foralls(i, None)),
            Cof::Forall(i, body) => return self.without(cx, body, at, &Foralls(i, Some(all))),
            Cof::Var(x) => {
            dim,
            dim,
            dim,
            el.m.equiv_at(level, a, b)
            el.same_types(inner, at, [generic, fixed], true, varies)?;
            end,
            Err(actual) => TypeMismatch::IntervalVariableExpected { actual }.at(at),
            ExpectedType::BOfAVTypeInNoUniverse { b_is, ty }
            ExpectedType::LineOfACoeInNoUniverse { line_is, ty }
            ExpectedType::LineOfAComInNoUniverse { line_is, ty }
            faces: 0,
            false => (Node::Bot, Val::BOT),
            false => (Node::Or(a.tm, b.tm), self.m.cof_or(a.val, b.val)),
            false => self.visits(sides, None),
            goal.faces = self.carry(0, Carried::Face(start, cap));
            goal.faces = self.carry_last(goal.faces, Val::TOP, &pieces);
            if !matches!(el.m.node(name), Node::Data(its, k, _) if (its, k) == (d, sort))
            if el.m.indices(head).is_empty() {
            if el.m.kind_of(head) != Some(Kind::V) {
            if indices.is_empty() {
            if let Some(undetermined) = el.stuck_on(val) {
            if texts.iter().any(|it| it.2 != sides) {
            if waits.is_some() {
            if written.val != i {
            kind,
            let (_, waits) = el.all_held(|el| el.same_types(cx, at, [ty, start], false, begins))?;
            let (a, b) = (el.on(left, s), el.m.subst(b.val, s));
            let (data_type, indices) = (el.thing_of_type(head), el.m.indices(head));
            let (f, u) = (el.on(equiv, s), el.on(part, s));
            let (fixed, dimension) = (el.m.data_value(d, sort, lv, &all), Thing::Var(dim));
            let (head, at) = (el.m.former(ty), el.tree.at(body));
            let (head, at) = (el.m.former(ty), el.tree.at(v));
            let (inner, _) = el.bind(cx, Called::Var(dim), Val::INTERVAL);
            let (inner, _) = self.bind(cx, Called::Var(tube.dim), Val::INTERVAL);
            let (name, params) = antt_values::data::spine(el.m.terms, a);
            let (phi, at) = (self.cof(cx, tube.cof, tube.at)?, self.tree.at(tube.body));
            let (phi, line) = (face.val, tubes[k][1]);
            let (start, cap) = (self.m.cof_eq(j, r), self.m.mk(Kind::Delay, 0, [cap]));
            let (what, row) = (|it| Meeting::Parts(former, it), [phi, Out::term(u)]);
            let (whole, until) = (el.tree.at(e), Until::Asked(Box::new(open)));
            let (written, of_the_type) = (self.show(cx, written.val), self.show(cx, i));
            let [i, left, right, its] = [0, 1, 2, 3].map(|k| el.m.part(head, k));
            let [ty, got] = [right, v.val].map(|it| el.m.subst(it, s));
            let all = Vec::from_iter(params.chain(indices));
            let begins = |expected, actual, reason| TypeMismatch::TcoeBeginsElsewhere {
            let built = |el: &mut Self, t| match (el.tree[text], el.m.node(t)) {
            let carried = Vec::from_iter(indices.iter().map(|ix| el.quote(cx, ix)));
            let components = parts.len() as u32;
            let data_type = el.thing_of_type(head);
            let each = (self.tree[faces].iter()).map(|f| Ok((self.cof(cx, f.cof, f.at)?, f.body)));
            let expected = self.show(cx, goal.ty);
            let found = texts.iter().map(own).collect::<Option<Vec<_>>>();
            let head = el.m.former(generic);
            let here = match again {
            let indices = el.m.indices(head).iter();
            let it = KernelRejected::VinAtAnotherDimension {
            let lands = |expected, actual, reason| TypeMismatch::ComLandsElsewhere {
            let line = el.m.line_in(cx.k.env, a);
            let mut bare = cx.k;
            let mut left = each.collect::<Res<Vec<_>>>()?;
            let of = |el: &mut El, at: Subst| el.on_at(line, s, at);
            let open = move |el: &mut El| match el.m.sort_of(cx.depth(), right).level() {
            let out = el.wait(cx, right, whole, until, Speaks::Refuses, move |el, _| {
            let Out { tm: a, val } = el.part_by_part(|el| el.line_of_a_tcoe(inner, text))?;
            let own = texts.iter().zip(&pieces).filter(|it| it.0.0 == k);
            let own = |&(k, phi, _): &(usize, Out, TmId)| {
            let params = el.m.params(head).iter().map(|p| el.m.subst(p, zero));
            let read = |el: &mut Self| el.check_under(here, phi, text, Dead::Term, &of, goal);
            let row = [face, Out::term(u)];
            let seen = match self.m.node(u) {
            let side = self.m.delay_in(cx.k.env, seen);
            let start = el.m.apps(line, [r.val].into_iter().chain(indices.iter()));
            let start = Meeting::Cap(former, r);
            let this = self.m.line_in(cx.k.env, u);
            let tm = el.along(dim, Node::TCoe([r.tm, s.tm, a, x.tm], &carried));
            let ty = move |el: &mut El, s| el.on_at(line, j, s);
            let u = match again {
            let u = self.check_under(inner, phi.val, tube.body, Dead::Term, &ty, goal)?;
            let varies = |expected, actual, reason| TypeMismatch::FcoeVariesTheParameters {
            let View::Data(d, sort, ..) = el.m.view(head) else {
            let View::Data(d, sort, lv, _) = el.m.view(head) else {
            let what = (&Meeting::SidesOfAPair as &dyn Fn(_) -> _, true);
            let x = el.check_part(cx, body, start)?;
            let x = self.check_part(cx, body, start)?;
            let zero = (el.m).substitution(&mut [(cx.depth(), Val::ZERO)], Held::NONE);
            line,
            line: text,
            line: text,
            match Vec::from_iter(own.map(|it| it.1.row))[..] {
            Noted::Plain(Hovered::Formula(at), Shows::Cofibration)
            Ok((out, right))
            Ok((Out::term(tm), el.m.tcoe_type(r.val, s.val, line, indices)))
            Ok(Out::term(el.along(dim, Node::FCoe([r.tm, s.tm, a.tm, x]))))
            Ok(waits_on) => TypeMismatch::IntervalVariableOfAnOpenType { waits_on }.at(at),
            other => {
            Out::term(self.composition([r.tm, s.tm, ty, cap], tubes, &rows)),
            r,
            r,
            r,
            return Err(it.at(self.tree.at(r)));
            return Err(KernelRejected::HcomInAPretype { expected }.at(self.tree.at(e)));
            return Err(match self.open_or_shown(cx, ty) {
            return Err(TypeMismatch::TupleAtACompositeType { components }.at(self.tree.at(e)));
            return Ok((
            return Ok(self.end(d == Dim::One));
            s,
            s,
            s,
            self.agree(
            self.agree((cx, at), phi.val, start, repeated, &mut |el, s| {
            self.along(dim, Node::Coe([r.tm, s.tm, a.tm, cap.tm])),
            self.dim(cx, r)?,
            self.dim(cx, s)?,
            self.meets_earlier(
            self.meets_earlier((cx, whole, Val::TOP), &mut pieces, row, what, &of)?;
            self.mk(Node::VIn([written.tm, a, b, e, u, v.tm])),
            self.quote(cx, end),
            self.same_types(cx, self.tree.at(e), [end, goal.ty], true, lands)?;
            self.taken_apart(cx, body)?,
            self.uncounted(|el| el.bind(cx, Called::Var(i), Val::INTERVAL));
            Some((out, Val::INTERVAL)) => return Ok(out),
            Some(it) if self.now.can_wait_for(it.0) => {
            t = self.m.quote(bare, ty);
            Text::Blank => return Err(CannotInfer::BlankForADimension.at(at)),
            Text::Coe {
            Text::Coe { .. } => self.coe(cx, e),
            Text::Cof(_) => NoDimension::Connection,
            Text::Cof(phi) => self.cof(cx, phi, at),
            Text::Com { .. } => Ok(self.com(cx, e, Some(goal))?.0),
            Text::Com { .. } => self.com(cx, e, None),
            Text::End(one) => return Ok(self.end(one)),
            Text::Hcom { .. } => self.hcom(cx, e, goal),
            Text::Numeral(_) => NoDimension::Number,
            Text::Sys(faces) => self.check_system(cx, e, faces, goal),
            Text::V(parts) => self.v_type(cx, parts),
            Text::Var(x) => match self.sorted(cx, x) {
            Text::Var(x) if !self.built_as_a_dimension(e) => match self.sorted(cx, x) {
            texts = (found.filter(|_| left.is_empty())).map_or(texts, |it| it.concat());
            tm: self.mk(node),
            true => (Node::And(a.tm, b.tm), self.m.cof_and(a.val, b.val)),
            true => (Node::Top, Val::TOP),
            true => self.passed_over(cx, Val::BOT, sides, Dead::Term),
            tubes,
            tubes,
            unreachable!()
            unreachable!()
            unreachable!()
            unreachable!()
            unreachable!()
            unreachable!()
            unreachable!()
            unreachable!()
            use ExpectedDataType::*;
            use ExpectedDataType::*;
            val,
            want,
            want: !tubes.is_empty(),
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
            } => self.tcoe(cx, e),
            })?;
            })?;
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
            }?;
        &mut self,
        &mut self,
        &mut self,
        ([r, s, a], tubes.to_vec())
        (former, tubes): (Former, List<Tube>),
        (Out::term(cap), self.m.part(ty, 3))
        (r, cap): (Val, Val),
        ))
        ))
        )))
        );
        );
        // each with the number of its tube and its face
        [r, s, text]: [TmId; 3],
        cx: Cx,
        cx: Cx,
        cx: Cx,
        dim: Var,
        e: TmId,
        else {
        else {
        else {
        Err(match self.open_or_shown(cx, ty) {
        Err(TypeMismatch::DimensionExpected { found }.at(at))
        for (nth, &(k, face, text)) in texts.iter().enumerate() {
        for [_, u] in &mut rows {
        for tube in &self.tree[tubes] {
        go: impl FnOnce(&mut El<'_, '_>) -> Res<(Out, Val)> + 'static,
        goal.faces = 0;
        if kind == Coercion::Coe {
        if let (Cof::Forall(i, _), true) = (self.tree[phi], self.mode.hovers) {
        if let (Text::Sys(faces), false) = (self.tree[sides], texts.is_empty()) {
        if let Some(goal) = goal {
        if self.carries() {
        if self.m.is_pretype(cx.depth(), goal.ty) {
        if self.m.kind_of(head) != Some(Kind::V) {
        if self.m.terms.var(t).is_some() {
        if written.val != i {
        known.then(|| self.variable(cx, x, self.tree[x].at).ok())?
        let &[sides, cap] = &self.tree[parts] else {
        let (([from, to, over], lines), whole) = (self.composite_terms(cx, ty), self.tree.at(e));
        let ([r, s, a], _) = self.line_of(cx, [r, s, line], dim, |line_is, ty| {
        let ([r, s, a], inner) = self.line_of(cx, [r, s, text], dim, |line_is, ty| {
        let ([r, s, base], tubes) = self.composite_terms(cx, ty);
        let (at, generic) = (self.tree.at(text), self.m.app(a.val, Val::dim(cx.depth())));
        let (b, level) = self.kan_type(cx, b, true, |b_is, ty| {
        let (cap, ty) = (
        let (here, tube) = (cx.k, self.m.assume(cx.k, Val::INTERVAL).0);
        let (inner, _) = self.bind(cx, Called::Var(dim), Val::INTERVAL);
        let (line, [start, end]) = (a.val, [r, s].map(|it| self.m.app(a.val, it.val)));
        let (node, val) = if one {
        let (node, val) = match holds {
        let (out, ty) = self.synth(cx, e, false)?;
        let (r, s) = (self.dim(cx, r)?, self.dim(cx, s)?);
        let (r, s) = (self.dim(cx, r)?, self.dim(cx, s)?);
        let (r, s, (x, ty)) = (
        let (repeated, j) = (former == Former::Hcom, Val::dim(cx.depth()));
        let (Text::Vin([r, a, b]), head) = (self.tree[e], self.m.former(ty)) else {
        let (tm, val) = match and {
        let (v, zero) = (self.check(cx, b, goal)?, self.m.cof_eq(i, Val::ZERO));
        let (written, (x, ty)) = (self.dim(cx, r)?, self.taken_apart(cx, v)?);
        let (zero, universe) = (self.m.cof_eq(r.val, Val::ZERO), self.m.universe_at(level));
        let [_, a, b, e] = self.v_terms(cx, head);
        let [i, left, right, equiv] = [0, 1, 2, 3].map(|k| self.m.part(head, k));
        let [r, s, base] = [0, 1, 3].map(|k| self.m.part(ty, k));
        let [start, end] = [r, s].map(|it| self.m.app(a.val, it.val));
        let a = self.check(cx, cap, goal)?;
        let a = self.check_under(cx, zero, a, Dead::InAV, &|_, _| universe, goal)?;
        let a = self.quote(cx, goal.ty);
        let again = texts.len() > 1 && texts.iter().all(|it| it.2 == sides);
        let all = tubes.iter().zip(&lines).map(face).enumerate();
        let at = self.tree.at(b);
        let at = self.tree.at(e);
        let at = self.tree.at(e);
        let bound = |d| std::iter::successors(Some(all), |it| it.1).any(|it| d == Dim::Var(it.0));
        let cap = (self.m.out()).named(Node::Cap([r, s, base, v], &tubes), &names);
        let cap = self.check(cx, cap, goal)?;
        let cap = self.check(cx, cap, goal)?;
        let Dim::Var(x) = d else {
        let e = self.check_under(cx, zero, e, Dead::InAV, &ty, Goal::part(universe))?;
        let face = |(&[val, _], &[tm, _]): (&[Val; 2], &[Tm; 2])| Out { tm, val };
        let first = self.next_assumed();
        let found = match self.tree[e] {
        let go = move |el: &mut El, _| {
        let goal = Goal {
        let goal = Goal {
        let goal = Goal::wanted(base);
        let goal = Goal::wanted(right);
        let goal = Goal::wanted(universe);
        let head = self.m.former(ty);
        let holds = match self.tree[phi] {
        let j = self.m.out().var(0);
        let known = matches!(self.named(cx, x)?, Named::Level(_) | Named::Term { .. });
        let left = self.m.delay_in(cx.k.env, a);
        let line = self.m.mk(Kind::Delay, 0, [goal.ty]);
        let live = all.filter(|it| !self.branches(it.1.val).is_empty());
        let moved = self.m.weaken_under(At { tm: a.tm, cx: here }, 1, tube);
        let mut pieces = Vec::new();
        let mut pieces = Vec::new();
        let mut rows = self.tubes(cx, (Former::Com, tubes), line, (r.val, cap.val), goal)?;
        let mut t = self.quote(cx, ty);
        let mut texts = Vec::from_iter(live.map(|(k, phi)| (k, phi, sides)));
        let name = self.name(self.tree[dim].name);
        let names = self.m.tube_names(self.m.parts(ty).from(4));
        let names = self.m.tube_names(self.m.parts(ty).from(4));
        let names = Vec::from_iter(tree[tubes].iter().map(|it| self.name(tree[it.dim].name)));
        let Node::HCom([r, s, _, a], tubes) = self.form_of(cx, ty) else {
        let Node::V(parts) = self.form_of(cx, ty) else {
        let on = self.m.principal_of(head);
        let out = self.wait(cx, end, at, Until::Head(generic), Speaks::Refuses, go)?;
        let pair = Node::Box([from, to, over, a.tm], &sides);
        let part = self.m.delay_in(cx.k.env, u);
        let r = self.dim(cx, r)?;
        let rows = self.tubes(cx, (Former::Hcom, tubes), line, (r.val, cap.val), goal)?;
        let side = |(k, &[phi, b]): (usize, &[Tm; 2])| {
        let sides = Vec::from_iter(lines.iter().enumerate().map(side));
        let Text::Coe {
        let Text::Coe {
        let Text::Com {
        let Text::Hcom { r, s, cap, tubes } = self.tree[e] else {
        let Text::Vproj([r, v, equiv]) = self.tree[e] else {
        let tm = self.kan_type(inner, text, false, refuse)?.0.tm;
        let tm = self.mk(node);
        let tm = self.mk(tm);
        let to = self.m.weaken(At { tm: s.tm, cx: here }, tube);
        let tree = self.tree;
        let tubes = self.m.parts(ty).from(4).to_vec();
        let tubes = tubes.as_chunks::<2>().0;
        let ty = match self.sorted(cx, x) {
        let ty = |el: &mut El, s| {
        let u = self.check_under(cx, zero, a, Dead::InAV, &|el, s| el.on(left, s), goal)?;
        let val = self.m.line_in(cx.k.env, tm);
        let want = !tubes.is_empty();
        let written = self.dim(cx, r)?;
        line: Val,
        match self.stuck_on(ty) {
        match self.tree[e] {
        match self.tree[e] {
        match self.tree[e] {
        match self.tree[phi] {
        match texts.is_empty() {
        mut goal: Goal,
        Ok((
        Ok(([r, s, Out { tm, val }], inner))
        Ok((out, end))
        Ok((Out::term(self.mk(Node::V([r.tm, a, b.tm, e]))), universe))
        Ok(Out { tm, val })
        Ok(Out::term(
        Ok(Out::term(self.composition(
        Ok(Out::term(self.m.out().named(pair, &names)))
        Ok(pieces.iter().map(|it| it.row).collect())
        Out {
        Out { tm, val }
        parts
        refuse: impl FnOnce(Sortless, Shown) -> ExpectedType,
        self.agree((cx, at), zero, Meeting::Vin, true, &mut |el, s| {
        self.at_the_head_of(cx, e, ty, move |el| {
        self.at_the_head_of(cx, e, ty, move |el| {
        self.formula(cx, phi, at)
        self.hover(cx, || Noted::Plain(Hovered::Node(e), Shows::Dimension));
        self.hover(cx, || {
        self.m.blocker(head).map(told::blank)
        self.m.deeper();
        self.m.deeper();
        self.m.kind_of(on) == Some(Kind::Blank)
        self.m.node(t)
        self.m.out().named(node, &[name])
        self.m.out().named(Node::HCom(front, rows), &names)
        self.mark_read(e);
        self.mark_read_as_a_dimension(e);
        self.stuck_on(ty).ok_or_else(|| self.show(cx, ty))
        self.tree.marks(e).has(Marks::DIMENSION)
        self.unwrapped(cx, self.tree.at(e), out, ty)
        ty: Val,
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        } = self.tree[e]
        } = self.tree[e]
        } else {
        })
        })
        })
        });
        })?;
        })?;
        })?;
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
    ) -> Res<([Out; 3], Cx)> {
    ) -> Res<(Out, Val)> {
    ) -> Res<Vec<[Tm; 2]>> {
    /// `cap v`, of a term in hand whose type is this composite type in head form.
    /// `coe` and `fcoe` (s4 §4.8).
    /// `com` (s4 §4.8).
    /// `hcom` against a type (s4 §4.8).
    /// `tcoe` (s4 §4.8).
    /// `V r A B e` (s4 §4.8).
    /// A coercion whose line binds `dim`.
    /// A coercion, `com`, `V` or `vproj`, and its type.
    /// A cofibration (s4 §4.1).
    /// A dimension (s4 §4.1).
    /// A pair against a composite type (s4 §4.8).
    /// A rule that takes the type of its subject apart waits only for a blank that is older than the check in hand.
    /// A system, `hcom`, `com` or `vin` against a type.
    /// A term whose type's head form the rule takes apart, out of its subtypes.
    /// A type in head form as a term of that form, whatever let names it.
    /// A variable that may be a dimension or a cofibration, and its type.
    /// An argument at 𝔽.
    /// Of a variable that a host has given as a dimension: it is read as nothing else.
    /// Reads each tube at the type that `line` has at its dimension, and compares it with the cap at `r` and with earlier tubes.
    /// The blank on which the type is stuck, or else the type to show.
    /// The blank on which the type's head form is stuck.
    /// The ends, and the line of types between them: its context, its term and its value.
    /// The ends, base and tubes of a composite type in head form, as terms.
    /// The formula without the clauses that name one of these variables. No clause absorbs another.
    /// The head form is a blank under arguments, projections and eliminators alone.
    Blank, CannotInfer, ExpectedDataType, ExpectedType, KernelRejected, Shown, Thing, TypeMismatch,
    fn along(&mut self, dim: Var, node: Node) -> Tm {
    fn coe(&mut self, cx: Cx, e: TmId) -> Res<(Out, Val)> {
    fn com(&mut self, cx: Cx, e: TmId, goal: Option<Goal>) -> Res<(Out, Val)> {
    fn composite_terms(&mut self, cx: Cx, ty: Val) -> ([Tm; 3], Vec<[Tm; 2]>) {
    fn composition(&mut self, front: [Tm; 4], tubes: List<Tube>, rows: &[[Tm; 2]]) -> Tm {
    fn connected(&mut self, and: bool, a: Out, b: Out) -> Out {
    fn end(&mut self, one: bool) -> Out {
    fn form_of(&mut self, cx: Cx, ty: Val) -> Node<'h> {
    fn formula(&mut self, cx: Cx, phi: CofId, at: Place) -> Res<Out> {
    fn hcom(&mut self, cx: Cx, e: TmId, goal: Goal) -> Res<Out> {
    fn line_of(
    fn sorted(&mut self, cx: Cx, x: Var) -> Option<(Out, Val)> {
    fn tcoe(&mut self, cx: Cx, e: TmId) -> Res<(Out, Val)> {
    fn tubes(
    fn v_terms(&mut self, cx: Cx, ty: Val) -> [Tm; 4] {
    fn v_type(&mut self, cx: Cx, [r, a, b, e]: [TmId; 4]) -> Res<(Out, Val)> {
    fn vin(&mut self, cx: Cx, e: TmId, ty: Val) -> Res<Out> {
    fn vproj(&mut self, cx: Cx, e: TmId) -> Res<(Out, Val)> {
    fn without(&mut self, cx: Cx, phi: CofId, at: Place, all: &Foralls) -> Res<Out> {
    fn written_dim(&mut self, cx: Cx, d: Dim, at: Place) -> Res<Out> {
    pub fn at_the_head_of(
    pub fn built_as_a_dimension(&self, e: TmId) -> bool {
    pub fn cap_of(&mut self, cx: Cx, v: Tm, ty: Val) -> (Out, Val) {
    pub fn check_box(&mut self, cx: Cx, e: TmId, parts: List<TmId>, ty: Val) -> Res<Out> {
    pub fn check_cube(&mut self, cx: Cx, e: TmId, goal: Goal) -> Res<Out> {
    pub fn cof(&mut self, cx: Cx, phi: CofId, at: Place) -> Res<Out> {
    pub fn cof_argument(&mut self, cx: Cx, e: TmId) -> Res<Out> {
    pub fn dim(&mut self, cx: Cx, e: TmId) -> Res<Out> {
    pub fn headed_by_a_blank(&mut self, head: Val) -> bool {
    pub fn open_or_shown(&mut self, cx: Cx, ty: Val) -> Result<Blank, Shown> {
    pub fn stuck_on(&mut self, ty: Val) -> Option<Blank> {
    pub fn synth_cube(&mut self, cx: Cx, e: TmId) -> Res<(Out, Val)> {
    pub fn taken_apart(&mut self, cx: Cx, e: TmId) -> Res<(Out, Val)> {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Dimensions, cofibrations and cubical terms (s4 §4.8).
/// The variables that the `∀`s around bind.
impl<'h> El<'_, 'h> {
struct Foralls<'a>(Var, Option<&'a Foralls<'a>>);
use antt_tree::finding::parts::{ForTheKernel, Former, NoDimension, Sortless};
use antt_tree::finding::{
use antt_tree::made::{Dead, Hovered, Shows};
use antt_tree::Place;
use antt_tree::syntax::{Coercion, Cof, CofId, Dim, List, Marks, Tm as Text, TmId, Tube, Var};
use antt_values::{At, Held, Kind, Node, Subst, Tm, Val, View};
use crate::face::{Carried, Meeting};
use crate::hover::Noted;
use crate::wait::{Speaks, Until};
use crate::{Called, Cx, El, Goal, Named, Out, Res, told};
}
};
