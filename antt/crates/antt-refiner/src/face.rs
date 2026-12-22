




























































                                    let x = self.m.subst(x, *s);
                                    self.m.app(*v, x)
                                    self.m.ext_app(*v, self.m.parts(dims), Val::NONE)
                                _ => self.m.out_s(*v),
                                Carried::At(x) => {
                                Carried::Cube(_, dims) => {
                                false => self.m.subst(v, s),
                                true => self.on(v, s),
                                }
                                }
                            *v = match step {
                            all.push((s, both.map(there)));
                            let there = |v| match k < partial && v != Val::NONE {
                            }
                            };
                        .map(|s| (s, [self.on(u, s), self.m.subst(call, s)])),
                        .tm
                        for s in self.branches(phi) {
                        for v in both.iter_mut().filter(|v| **v != Val::NONE) {
                        let (phi, both) = (self.m.subst(phi, s), both.map(|v| self.m.subst(v, s)));
                        let [a, b] = [one, own].map(|t| self.m.eval_in(k.env, t));
                        let phi = self.m.clause(was);
                        self.m.conv_ty(k.depth as usize, a, b)
                        }
                        }
                    !others.any(|it| self.m.lies_within(s, it.1))
                    [el.m.subst(family, s), got, el.on(u, s)]
                    _ => None,
                    earlier,
                    earlier,
                    el.guarded_part(cx, here.ty, at, |el| read(el, cx, here))?
                    el.now.branch = Some((at, mark.blanks, el.what_stands_around()));
                    el.now.in_a_branch = true;
                    el.partial_element(cx, (e, faces), phi, cod, goal)
                    el.parts_agree((cx, at), (&all, &terms), &what, &types)?
                    face,
                    face,
                    face,
                    for (k, (was, both)) in std::mem::take(&mut all).into_iter().enumerate() {
                    for (s, both) in &mut all {
                    former,
                    given,
                    got,
                    got,
                    got,
                    let clause = self.m.clause(s);
                    let got = el.m.subst(body.val, s);
                    let got = through_face(el, got).unwrap_or(got);
                    let mut others = less.iter().take_while(|it| it.0 < own);
                    let other = terms.iter().find(|&&t| t != terms[0]).unwrap_or(&terms[0]);
                    let own = says(self.m, s);
                    let what = |_| Meeting::Types([terms[0], *other]);
                    now.into_iter()
                    of_the_type,
                    partial = 0;
                    reason,
                    reason,
                    reason,
                    reason,
                    self.show(cx, clause)
                    Some(On::Blank(b)) => Some(told::blank(b)),
                    start,
                    tm: self.quote(cx, val),
                    ty,
                    ty,
                    ty,
                    ty,
                    val,
                    waited,
                    waited,
                    want,
                    want,
                    want,
                    || self.m.sort_in(k, one).is_ok() && {
                    }
                    }
                    }
                #[cfg(antt_second_reading)]
                &mut |el, s| {
                (el.now.in_a_branch, el.now.branch) = outer;
                (inner, at),
                (out, ty) = self.at_its_proof(cx, at, out, ty, phi)?;
                );
                ..goal
                ..goal
                .assumed(inner)
                .filter(|_| el.ambient(inner).assumed != outer);
                .iter()
                .map(|(&x, &y)| self.merged(x, y, known));
                .map(|()| out)
                .next()
                .zip(its)
                // (one that lies within another, and so says more, is no branch of its own)
                0 => Vec::new(),
                1 => read(self, inner, s, 1),
                1 => Vec::new(),
                [el.m.subst(base, s), el.m.subst(out.val, s), el.on(u, s)]
                [got, want],
                [ty(el, s), el.on(new, s), el.on(it.partial, s)]
                _ => Dead::AtAPartialType,
                _ => Late::Says(Rc::new(say)),
                _ => self.binder_name(name),
                _ => {
                _ => {
                all
                all.extend(
                all.retain(|&s| {
                antt_matches::flip::turn(antt_matches::flip::Flip::Faces, &mut all);
                branches.push(cx.k);
                Called::Hint(Name(0)) => own.get(k).copied().unwrap_or(Name(0)),
                Carried::At(Val::STAR) => partial = all.len(),
                Carried::Face(phi, u) => more.extend([phi, u]),
                Carried::OfACase(phi, u, its) => (more, call) = (vec![phi, u], its),
                Carried::Under(s) => {
                clauses.iter_mut().for_each(|c| *c = self.m.shift(*c, 1));
                continue;
                continue;
                earlier: el.show(cx, earlier),
                Err(CannotInfer::AgreementOfFacesWaits { waits_for }.at(at))
                Err(self.not_covered(cx, e, phi, &[], 0))
                face,
                face,
                face,
                face,
                face,
                faces,
                faces: self.carry(faces, Carried::Face(phi, u)),
                FacesDoNotCoverBranchesOfAPartialType { needed, bare }
                false => read(el, cx, here)?.tm,
                former,
                found
                goal.faces = self.carry_last(goal.faces, psi, &pieces);
                got,
                got,
                got,
                got,
                got,
                if of > 1 {
                less.sort_by_key(|it| it.0);
                let (given, of_the_type) = (got, want);
                let [one, other] = readings.map(|t| el.show_tm(cx, t));
                let bare = bare.iter().map(each).collect();
                let cod = self.split_inside(clauses, &cods, known);
                let dom = self.split_inside(clauses.clone(), &doms, known);
                let each = |&s| {
                let earlier = el.show(cx, earlier);
                let earlier = el.show(cx, earlier);
                let found = read(el, cx);
                let it = TypeMismatch::EquivalenceOfAVprojIsAnother {
                let mark = self.m.sp;
                let mut all = Vec::from_iter(self.m.clauses(phi));
                let mut less = Vec::from_iter(all.iter().map(|&s| (says(self.m, s), s)));
                let name = self.m.terms.binder(terms[0]);
                let now = self.branches(phi);
                let outer = (el.now.in_a_branch, el.now.branch);
                let says = |m: &Machine, s| m.entries(s).count() + m.greatest(m.held_by(s)).count();
                let start = el.show(cx, start);
                let waits_for = match on {
                Meeting::Boundary(what, from),
                Meeting::Equivalence => Late::Types,
                Meeting::Vin | Meeting::CapOfAPair | Meeting::SidesOfAPair(_) => Late::Boundary,
                more = self.m.boundary(ty, self.m.parts(dims)).to_vec();
                next = self.m.open(next);
                next = self.m.open(told);
                next = self.m.part(next, 0);
                of => self.until_it_ends(|el| read(el, inner, s, of)),
                open,
                Out {
                out.tm = self.mk(Node::OutS(out.tm));
                out.val = known.map_or(Val::NONE, |_| self.later(cx, out.tm));
                Out::term(t),
                own == one
                phi,
                reason,
                reason,
                reason,
                reason,
                reason,
                repeated,
                return it.at(at);
                return Ok((out, ty));
                return told;
                return Unsupported::TypeDiffersUnderTheFaces { one, other }.at(at);
                self.enter_partial(cx, ty, goal, |el, cx, cod, goal| {
                self.faces.visited.push((e, None));
                self.m.out().pi(name, dom, cod)
                self.m.sp = mark;
                self.may_be_reached_later(before);
                SidesOfAPairAtACompositeTypeDisagree {
                Site { cx, at, late, face },
                Text::Section(..) => Dead::Section,
                TextDiffersBetweenAlternatives {
                through,
                told = self.m.pi_cod(next, Val::STAR);
                true => {
                true,
                TubeDoesNotStartAtTheCap {
                ty = self.m.part(ty, 0);
                ty,
                ty,
                ty,
                ty,
                ty.some(),
                ty: base,
                ty: of.some().map(|_| ty),
                ty: ty(el, s),
                unwritten: cx.depth().saturating_sub(from),
                waited,
                waited,
                waited,
                want,
                want,
                want,
                want,
                want,
                want: false,
                want: false,
                what,
                what,
                |el, why| what.refusal(el, (cx, at), all, why, false),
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
                },
                },
                };
                };
                };
            &mut |el, face| el.cof(cx, face.cof, face.at),
            &ty,
            (.., 0) => FacesDoNotCoverAPartialType { needed },
            (_, 0, _) => EmptySystemAtAPartialType { needed },
            (_, Some((at, on))) => {
            (found, None) => Ok(found),
            (inner, i) = self.bind(inner, name, Val::INTERVAL);
            (Text::Hole { .. }, _) if self.is_subtype(ty) => Ok(None),
            (Text::Sys(_), Some(phi)) if self.can_hold(ty) => {
            (Text::Sys(faces), Some(phi)) if !faces.is_empty() => {
            (Val::TOP, ..) => FacesDoNotCoverWhereOneMustBeDefined { needed },
            (Val::TOP, 0, _) => EmptySystemWhereOneMustBeDefined { needed },
            );
            )?;
            *here.filter(|_| all.len() > 1).unwrap_or(&phi)
            ..goal
            ..Goal::part(family)
            .collect()
            .collect::<Option<(Vec<_>, Vec<_>)>>()
            .filter(|it| it.row[1] != tm.tm)
            .filter(|it| it.row[1] == tm.tm)
            .iter()
            .iter()
            .iter()
            .iter()
            .last()
            .map(parts)
            .map(|(s, [v, call])| [self.m.clause(s), v, call])
            .map_or(0, |it| it.alike);
            .try_fold(none, |a, &b| self.merged(a, b, &mut known));
            .try_fold(none, |a, &b| self.merged(a, b, known))
            // (of two readings of one hole nothing comes but that they wait, which is told once)
            // (the empty system stands under all the hypotheses)
            // a further hypothesis may have passed over the same text
            [_, dead] if dead || a == b => return Some(a),
            [true, _] => return Some(b),
            ];
            _ => Meeting::Alternatives,
            _ => None,
            _ => None,
            _ => Ok((out, opened)),
            _ => self.enter_by(cx, e, goal, &mut |el, cx, goal| el.check(cx, e, goal)),
            _ => self.split(&clauses, &terms),
            _ => Val::TOP,
            _ => {
            _ => {
            _ => {}
            agree(self)
            ahead: self.place(goal.ahead).1,
            alike: alike + 1,
            branch,
            branch: branch as u32,
            branches.iter().zip(&terms).all(same)
            clause,
            clause,
            cx,
            cx,
            Dead::Term | Dead::InAV => |earlier| Meeting::Parts(Former::System, earlier),
            el.check(cx, e, goal)
            el.cof(cx, face.cof, face.at)
            el.m.pi_cod(ty, Val::STAR)
            el.meet_as_written(inner, e, (Out { tm, val }, ty), goal, meet)
            el.same_types(cx, at, [found, ty], false, of_a_term)
            el.under(cx, phi, e, how, cod, goal, read)
            face: face.val,
            faces,
            faces: self.carry(goal.faces, Carried::At(Val::STAR)),
            faces: self.carry(goal.faces, Carried::Cube(ty, dims)),
            first,
            first: first as u32,
            for &[phi, u] in more.as_chunks().0 {
            Former::System,
            found?;
            goal,
            held_up |= holes && self.m.clauses(both).next().is_some();
            i
            if !matches!(former, Former::ExtensionType) {
            if !matches!(self.faces.visited.get(mark), Some(&(it, Some(_))) if it == e) {
            if got == want {
            if holes && held_up {
            if let Carried::Cube(ty, dims) = step {
            if self.is_subtype(ty) {
            if self.partial(next) == Some(Val::TOP) {
            if term.is_err() {
            let (all, terms) = el.in_branches(cx, phi, (e, Dead::Term), |el, cx, _, of| {
            let (inner, mark) = (self.assume(cx, s, [k, all.len(), first]), self.faces.mark());
            let (mut more, mut call) = (Vec::new(), Val::NONE);
            let (out, found) = go(el)?;
            let (phi, at) = (formula(self, face)?, self.tree.at(face.body));
            let (val, ty) = (el.m.subst(out.val, s), el.m.subst(ty, s));
            let (what, open, through) = (ForTheKernel::TypeInABranch, told::meta(it), None);
            let [base, phi, u] = [0, 1, 2].map(|k| self.m.part(ty, k));
            let [ty, got, want] = sides(self, s);
            let all = [self.m.clause(s), ty, got, want];
            let all = Vec::from_iter(m.clauses(phi).map(|s| m.clause(s)));
            let both = self.m.cof_and(here, it.face);
            let clauses = match terms.len() {
            let defined_on = self.show(cx, phi);
            let dom = self.m.pi_dom(ty);
            let each = kids
            let face = all[0];
            let faces = el.carry(goal.faces, Carried::Under(s));
            let faces = self.carry(goal.faces, Carried::Out);
            let found = self.same(
            let here = all.iter().find(|&&it| m.entails(face, it));
            let here = Goal {
            let here = self.m.cof_and(psi, phi.val);
            let holes = hole(self, tm.tm).is_some_and(|e| hole(self, it.row[1]) == Some(e));
            let how = match el.tree[e] {
            let i;
            let inner = Goal {
            let it = CannotInfer::TermForTheKernelMentionsSomethingOpen {
            let kids = each.collect::<Option<Vec<_>>>()?;
            let known = out.val.some();
            let late = match what {
            let name = match name {
            let new = el
            let node = self.m.terms.node(a);
            let out = self.guarded(cx, base, at, |el| read(el, cx, inner))?;
            let rest = self.m.open(rest);
            let rest = self.m.pi_cod(ty, Val::STAR);
            let row = [
            let s = new.map_or(Subst::ID, |it| it.clause);
            let same = |(&k, &own): (&antt_values::Cx, &Tm)| {
            let say = move |el: &mut El, why| what.refusal(el, (cx, at), all, why, true);
            let t = self.computed_ahead(cx, t);
            let term = match all.len() {
            let tm = el.weaken(out.tm, cx, inner);
            let ty = el.m.open(ty);
            let ty = el.m.subst(ty, s);
            let ty = self.m.open(ty);
            let ty = self.m.subst(ty, s);
            let types = |_: &mut El, _| Val::NONE;
            let u = Out::term(self.check_under(cx, here, face.body, Dead::Term, ty, goal)?);
            let val = self.m.clause(s);
            let what = |earlier| Meeting::Parts(former, earlier);
            match step {
            matches!(node, Node::Interval | Node::CofSort | Node::PrfSort(_))
            Meeting::Alternatives(earlier) => {
            Meeting::Boundary(what, from) => DiffersFromTheBoundaryOfItsExtensionType {
            Meeting::Cap(former, start) => {
            Meeting::CapOfAPair => CapOfAPairAtACompositeType {
            Meeting::Equivalence => {
            Meeting::Parts(_, phi) => branch(el.m, phi),
            Meeting::Parts(former, _) => PartsDisagree {
            Meeting::SidesOfAPair(earlier) => {
            Meeting::Subtype => DiffersFromTheFacesOfItsSubtype {
            Meeting::Types(readings) => {
            Meeting::Vin => SecondComponentOfAVin {
            Node::Blank(b) if el.role(b) == Role::Hole => el.origin(b).text,
            Node::Pi(a, b) => Some((a, b)),
            None => meet(self, cx, (out, ty), goal),
            None => return go(self),
            of,
            of: of as u32,
            Ok((clauses, terms))
            Ok(match goal.want || of > 1 {
            On::Blank(b) => b.0 >= mark.blanks || !self.now.can_wait_for(b.0),
            On::Level(p) => p - FIRST_BLANK >= mark.levels || self.now.began.is_none(),
            outer,
            outer,
            partial: new,
            parts.for_each(|it| self.pass_over(it, crate::text::Rule::DeadFace));
            return cx;
            return Err(it.at(at));
            return Err(TypeMismatch::PartialElementOffItsFace { defined_on }.at(at));
            return faces;
            return it;
            return None;
            return Ok(());
            return Ok(());
            return Ok((out, ty));
            return Ok(None);
            return Ok(None);
            return Ok(only);
            return Ok(only);
            return Ok(self.mk(Node::Sys(&[])));
            return Ok(self.mk(Node::Sys(&rows)));
            return Ok(Some(Out::term(self.mk(Node::InS(out.tm)))));
            return one;
            return true;
            return;
            row: [face.tm, tm.tm],
            rows.push(([phi.tm, u.tm], phi.val));
            self.agree(
            self.agree((cx, at), both, what(it.face), repeated, &mut |el, s| {
            self.agree((cx, at), phi, Meeting::Subtype, true, &mut |el, s| {
            self.can_hold(rest)
            self.faces_of_a_type(agree)
            self.holes_out_of_reach(cx, phi, whole);
            self.horizon(mark, Ends::TheText)?;
            self.m.cof_and(psi, face.val),
            self.m.delay_in(cx.k.env, tm.tm),
            self.m.out().named(Node::ExtLam(t), &[name])
            self.m.part(dom, 0)
            self.m.pi_dom(ty),
            self.m.read_text(&Ren::own(cx.k), at, text, cx.depth()),
            self.m.zonk(k, t)
            self.meets_earlier((cx, at, psi), &mut pieces, [phi, u], (&what, true), ty)?;
            self.meets_earlier((cx, at, Val::TOP), &mut pieces, row, (what, true), ty)?;
            self.note(at, NoteKind::NeverHolds(face, e, how), Vec::new());
            self.passed_over(cx, phi, e, how);
            self.passed_over(cx, psi, e, Dead::AtAPartialType);
            self.tree.at(e),
            self.visits(e, Some((cx, phi, self.tree.at(e), how)));
            self.visits(e, Some((cx, phi, self.tree.at(e), how)));
            Some((doms, cods)) if doms.iter().all(|&a| a == doms[0]) || !doms.iter().any(sort) => {
            Some(On::Blank(b)) => Some(b),
            Some(On::Level(_)) => None,
            Some(out) => Ok(out),
            Some(self.m.out().remake(a, &kids))
            Speaks::Refuses,
            Tag::Pi | Tag::Obj => self.unwrapping(cx, at, out, opened),
            terms.push(term?);
            ty = self.m.open(ty);
            ty,
            unreachable!()
            unreachable!()
            Until::Head(ty),
            Val::BOT => Vec::new(),
            Val::TOP => vec![Subst::ID],
            Val::TOP,
            want: false,
            |el, _| go(el),
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if let Some(phi) = self.partial(ty) {
            } else if self.is_subtype(next) {
            } else {
            } else {
            })
            })?;
            })?;
            })?;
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
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (all, terms): (&[Subst], &[Tm]),
        (all.into_iter())
        (cx, at): (Cx, Place),
        (cx, at): (Cx, Place),
        (cx, at): (Cx, Place),
        (cx, at, psi): (Cx, Place, Val),
        (e, at): (TmId, Place),
        (e, faces): (TmId, List<Face>),
        (e, how): (TmId, Dead),
        (out, ty): (Out, Val),
        (what, at, from): (Meets, Place, u32),
        (what, repeated): (&dyn Fn(Val) -> Meeting, bool),
        )
        );
        );
        )?;
        .at(at)
        .at(self.tree.at(e))
        // (a branch in which the text was passed over has no say)
        // (a recursive call as it is written belongs to its branch)
        // (an implicit place that comes next is bound in front of a system)
        // each clause with its value there; so many of the first wait for the branch in which a proof holds
        // one reading serves, if it is in each branch a type, and the one that was read there
        // The kernel makes this comparison, so the sides are not built.
        // the readings are closed, but for what is older than a check that can wait
        [e, whole]: [TmId; 2],
        [face, of, got, want]: [Val; 4],
        [face, tm]: [Out; 2],
        all.dedup_by_key(|it| it.0);
        all.sort_by_key(|it| (self.tree.at(it.0), it.0, it.1.is_some()));
        alone: bool,
        at: Place,
        at: Place,
        at: Place,
        body: impl FnOnce(&mut Self, Cx, TypeAt, Goal) -> Res<Tm>,
        clauses: Vec<Tm>,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        e: TmId,
        e: TmId,
        e: TmId,
        e: TmId,
        el: &mut El,
        Err(KernelRejected::FacesDoNotCoverTheContext { together }.at(self.tree.at(e)))
        Err(self.not_covered(cx, e, psi, bare, faces.len()))
        faces: List<Face>,
        for &[phi, u] in boundary.as_chunks().0 {
        for &face in &self.tree[faces] {
        for (&s, &t) in all.iter().zip(terms) {
        for (_, step) in steps.into_iter().rev() {
        for (e, (face, at, how)) in all.into_iter().filter_map(|it| Some((it.0, it.1?))) {
        for (k, &s) in all.iter().enumerate() {
        for it in pieces[..pieces.len() - alike]
        for s in self.branches(phi) {
        former: Former,
        formula: &mut dyn FnMut(&mut Self, Face) -> Res<Out>,
        go: impl FnOnce(&mut El<'_, '_>) -> Res<(Out, Val)> + 'static,
        go: impl FnOnce(&mut El<'_, '_>) -> Res<Out> + 'static,
        goal.want = faces.len() > 1;
        goal: Goal,
        goal: Goal,
        goal: Goal,
        goal: Goal,
        goal: Goal,
        goal: Goal,
        how: Dead,
        how: Dead,
        how: Dead,
        if !matches!(self.tree[e], Text::Sys(faces) if faces.is_empty()) {
        if !matches!(ty.tag(), Tag::Pi | Tag::Obj) {
        if !self.carries() || faces == 0 && !adds {
        if !wrapped(self, found) || wrapped(self, wanted) || self.is_a_holes(wanted) {
        if all.is_empty() {
        if all.is_empty() {
        if all.iter().all(|it| it.1.is_none()) {
        if alone && !self.nothing_open() {
        if bare.is_empty() {
        if clause == Subst::ID {
        if left && !self.wording && self.nothing_open() && !cfg!(antt_audit_comparisons) {
        if let &[only] = &terms[..] {
        if let &[only] = &terms[..] {
        if let Some(&it) = known.get(&(a, b)) {
        if let Some(it) = open.into_iter().find(refuses).filter(|_| alone) {
        if let Some(one) = terms
        if phi != Val::TOP {
        if phis.contains(&Val::TOP) {
        if self.branches(phi).is_empty() {
        if self.is_subtype(ty) {
        if ty.tag() != Tag::Pi {
        it.flatten()
        known.insert((a, b), it.flatten());
        known: &mut Map<(Tm, Tm), Option<Tm>>,
        let (all, terms) = self.in_branches(cx, phi, (e, how), |el, cx, s, of| {
        let (at, text) = (self.m.scope_of(ty), self.m.terms.children(text)[0]);
        let (b, ty, _) = self.type_blank(cx, at, what, Role::Free);
        let (before, first) = ((self.faces.mark(), self.holes_met()), self.next_assumed());
        let (clauses, terms) = if alone {
        let (cx, at) = (self.face(cx, clause), self.faces.assumed.len() as u32);
        let (found, wanted) = (self.m.open(ty), self.m.open(wanted));
        let (here, new) = (
        let (inner, _) = self.bind(cx, Called::Hint(Name(0)), dom);
        let (kids, its) = (all.children(a), all.children(b));
        let (line, r) = (self.m.subst(line, s), self.m.subst(r, s));
        let (mut all, mut partial) = (Vec::<(Subst, [Val; 2])>::new(), 0);
        let (mut branches, mark) = (Vec::new(), self.mark());
        let (mut clauses, terms): (Vec<_>, Vec<_>) = read.unzip();
        let (mut inner, mark, ty) = (cx, self.m.sp, goal.ty);
        let (mut known, none) = (Map::default(), self.mk(Node::Sys(&[])));
        let (mut pieces, mut rows) = (Vec::new(), Vec::new());
        let (mut told, mut next) = (ty, self.m.open(ty));
        let (outer, clause) = (self.ambient(cx).assumed, Subst::ID);
        let (rows, phis) = self.faces(
        let (rows, phis) = self.faces(cx, faces, former, psi, ty, goal, &mut |el, face| {
        let (ty, at) = (self.m.open(goal.ty), self.tree.at(e));
        let (written, dom) = (
        let [branch, of, first] = which.map(|it| it as u32);
        let [face, ty] = [face, of].map(|v| el.show(cx, v));
        let [got, want] = [got, want].map(|v| el.show_at(cx, v, of));
        let adds = !matches!(step, Carried::At(_) | Carried::Out | Carried::Under(_));
        let after = self.place(goal.ahead).1;
        let alike = all.tag(a) == all.tag(b) && kids.len() == its.len() && !kids.is_empty();
        let alike = pieces
        let all = self.branches(phi);
        let all = self.branches(psi);
        let all = self.m.terms;
        let at = self.faces.assumed.len() as u32;
        let at = self.tree.at(e);
        let bare = if all.len() > 1 { &bare[..] } else { &[] };
        let bare = Vec::from_iter(all.iter().copied().filter(bare));
        let bare = |&s: &Subst| phis.iter().all(|&phi| self.m.subst(phi, s) != Val::TOP);
        let binder = Thing::None;
        let body = body(self, inner, &cod, goal)?;
        let body = self.guarded(inner, family, at, |el| read(el, inner, goal))?;
        let boundary = self.m.boundary(ty, self.m.parts(dims)).to_vec();
        let branch = |m: &mut Machine, phi| {
        let clauses = self.parts_agree((cx, at), (&all, &terms), &what, ty)?;
        let closed = !terms.iter().any(|&t| self.m.terms.hole(t));
        let cod = move |el: &mut El, s| {
        let dead = dead.map(|(cx, phi, at, how)| (self.show(cx, phi), at, how));
        let dead = |it: &(TmId, Option<_>)| it.0 == e && it.1.is_some();
        let dims = self.m.mk_tuple(dims);
        let dims = Vec::from_iter(names.iter().map(each));
        let each = |&name| {
        let each = |(&k, t)| {
        let earlier = match self {
        let entered = self.enter_by(cx, e, goal, &mut |el, inner, goal| {
        let face = self.m.cof_and(psi, it.face);
        let faces = Vec::from_iter(clauses.iter().zip(terms).map(|(&c, &t)| [c, t]));
        let family = self.m.family(ty, self.m.parts(dims));
        let former = Former::System;
        let functions = Vec::from_iter(self.functions_around(cx).iter().map(|it| it.1));
        let goal = Goal {
        let goal = Goal {
        let hole = |el: &Self, t| match el.m.node(t) {
        let it = (alike && self.m.out().remake(a, its) == b).then(|| {
        let it = pieces[pieces.len() - 1];
        let it = self.m.subst(partial, s);
        let lam = |t, (k, &name)| {
        let left = repeated && self.may_leave() && self.is_all_put(cx);
        let merged = terms
        let mut agree = |el: &mut Self| {
        let mut all = std::mem::take(&mut self.faces.visited);
        let mut held_up = false;
        let mut open = Vec::new();
        let mut pieces = Vec::new();
        let mut terms = Vec::with_capacity(all.len());
        let needed = self.show(cx, psi);
        let Node::Pi(dom, _) = self.m.terms.node(self.m.text_in(ty)) else {
        let none = self.mk(Node::Sys(&[]));
        let one = merged.ok_or_else(|| terms.iter().copied().filter(|_| closed).find(serves));
        let one = one.map_or_else(|one| one.map(served), Some);
        let open = match self.open_in(&on) {
        let opened = self.m.open(ty);
        let out = self.wait(cx, ty, at, on, Speaks::Refuses, move |el, _| {
        let outer = self.ambient(cx).assumed;
        let outer = self.ambient(cx).assumed;
        let own = self.m.terms.dimensions(self.m.text_in(ty));
        let parts = |&t| match self.m.terms.node(t) {
        let phi = self.partial(ty).filter(|_| self.place(after).0.is_none());
        let read = clauses.into_iter().zip(terms).filter(|it| *it.1 != none);
        let refuses = |it: &On| match *it {
        let row = |at: u32| Some(self.faces.assumed[at.checked_sub(1)? as usize]);
        let row = |at: u32| Some(self.faces.carried[at.checked_sub(1)? as usize]);
        let served = |one| self.one_side(one, branches[0].depth, &functions, false);
        let serves = |&one: &Tm| {
        let since = self.faces.visited.iter_mut().skip(visits);
        let Some(phi) = self.partial(ty) else {
        let Some(psi) = self.partial(ty) else {
        let sort = |&a| {
        let star = self.mk(Node::Star);
        let steps = Vec::from_iter(std::iter::successors(row(faces), |it| row(it.0)));
        let terms = Vec::from_iter(branches.iter().zip(terms).map(each));
        let tm = names.iter().enumerate().rev().fold(body.tm, lam);
        let tm = self.m.out().lam(Name(0), Binder::Proof(written), body);
        let tm = self.mk(Node::App(out.tm, &[star]));
        let together = self.m.cof_any(phis.iter().copied());
        let together = self.show(cx, together);
        let ty = self.m.open(goal.ty);
        let ty = self.type_that_waits(cx, at, open);
        let ty = |el: &mut El, s| el.m.subst(goal.ty, s);
        let val = (out.val.some()).map_or(Val::NONE, |_| self.later(cx, tm));
        let View::Pi(text, _) = self.m.view(ty) else {
        let what = BlankOrigin::TypeOfBinder { binder };
        let what = match how {
        let wrapped = |el: &mut Self, ty| el.is_subtype(ty) || el.partial(ty).is_some();
        let written = written.unwrap_or_else(|_| self.quote(cx, self.m.part(dom, 0)));
        loop {
        loop {
        match (psi, faces, bare.len()) {
        match (self.tree[e], phi) {
        match [a, b].map(|t| matches!(all.node(t), Node::Sys([]))) {
        match entered {
        match opened.tag() {
        match phi {
        match self {
        match self.all_held(f)? {
        match terms
        matches!(self.m.terms.node(dom), Node::PrfSort(_)).then(|| {
        meet: &mut dyn FnMut(&mut El<'_, '_>, Cx, (Out, Val), Goal) -> Res<Out>,
        mut goal: Goal,
        mut read: impl FnMut(&mut Self, Cx, Subst, usize) -> Res<Tm>,
        names: &[Called],
        Ok(())
        Ok(())
        Ok((all, terms))
        Ok((Out { tm, val }, self.m.pi_cod(ty, Val::STAR)))
        Ok((out, ty))
        Ok(one.unwrap_or_else(|| self.split_inside(clauses, &terms, &mut known)))
        Ok(Out::term(self.mk(Node::Sys(&rows))))
        Ok(Out::term(tm))
        Ok(pieces.iter().map(|it| it.row[0]).collect())
        Ok(rows.into_iter().collect())
        Ok(self.split(&clauses, &terms))
        Ok(Some(Out::term(tm)))
        on: Until,
        out: Out,
        out: Out,
        parts: impl Iterator<Item = TmId>,
        phi: Val,
        phi: Val,
        phi: Val,
        phi: Val,
        phi: Val,
        phi: Val,
        phi: Val,
        pieces.push(Piece {
        pieces: &mut Vec<Piece>,
        psi: Val,
        psi: Val,
        read: &mut dyn FnMut(&mut Self, Cx) -> Res<Tm>,
        read: Read,
        read: Read,
        reason: Why,
        repeated: bool,
        self,
        self.branches(psi).into_iter().any(|s| {
        self.carry(faces, Carried::Face(face, it.partial))
        self.covered(cx, e, &phis)?;
        self.enter_partial(cx, ty, goal, |el, cx, cod, goal| {
        self.faces.assumed.len() + 1
        self.faces.assumed.push(Assumed {
        self.faces.assumed.push(Assumed {
        self.faces.carried.len() as u32
        self.faces.carried.push((faces, step));
        self.faces.visited.push((e, dead));
        self.faces.visited.push((e, None));
        self.group_holds(text::HOLE | text::UNFOLD)
        self.holes_out_of_reach(cx, phi, e);
        self.is_only_passed_over(e) && self.faces.visited.iter().any(dead)
        self.m.app(it, Val::STAR)
        self.m.app(line, r)
        self.m.deeper();
        self.m.deeper();
        self.m.meter.probe();
        self.m.meter.probe();
        self.m.sp = mark;
        self.mk(Node::Sys(&faces))
        self.one_word_of_each_hole();
        self.only_goals_since(holes);
        self.told.types_that_wait.extend(on.map(|on| (b, on)));
        self.under(cx, phi, e, how, ty, goal, &mut |el, cx, goal| {
        self.unwrapping(cx, at, out, found)
        self.visited.len()
        self.visited.truncate(mark);
        self.wait(
        self.with_ambient(cx, |it| it.assumed = at)
        self.with_ambient(cx, |it| it.assumed = at)
        sides: &mut dyn FnMut(&mut Self, Subst) -> [Val; 3],
        since.for_each(|it| it.1 = None);
        Some(self.assumed(cx).filter(|it| it.of > 1).last()?.first)
        std::iter::successors(row(self.ambient(cx).assumed), move |it| row(it.outer))
        terms.iter().for_each(|&t| self.all_open(t, &mut open));
        terms: &[Tm],
        ty.tag() == Tag::Obj && self.m.kind(ty) == Kind::Sub
        ty.val
        ty: TypeAt,
        ty: TypeAt,
        ty: TypeAt,
        ty: TypeAt,
        ty: TypeAt,
        ty: TypeAt,
        ty: Val,
        ty: Val,
        ty: Val,
        ty: Val,
        use BoundaryMismatch::*;
        use KernelRejected::*;
        waited: bool,
        wanted: Val,
        what: &dyn Fn(Val) -> Meeting,
        what: Meeting,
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
        } else {
        })
        })
        })
        })
        });
        });
        });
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
        }?;
    #[cold]
    #[expect(clippy::disallowed_methods, reason = "the set was made by held_of")]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    ) -> Finding {
    ) -> Res {
    ) -> Res {
    ) -> Res<(Out, Val)> {
    ) -> Res<(Out, Val)> {
    ) -> Res<(Out, Val)> {
    ) -> Res<(Vec<[Tm; 2]>, Vec<Val>)> {
    ) -> Res<(Vec<Subst>, Vec<Tm>)> {
    ) -> Res<Option<Out>> {
    ) -> Res<Out> {
    ) -> Res<Out> {
    ) -> Res<Out> {
    ) -> Res<Tm> {
    ) -> Res<Tm> {
    ) -> Res<Tm> {
    ) -> Res<Tm> {
    ) -> Res<Vec<Tm>> {
    ) -> Tm {
    ) {
    /// [`El::under`], where the text is checked as it stands.
    /// `alone`: no system stands around that answers for the comparisons that wait.
    /// `bare`: of several branches of ψ, those on which no face holds.
    /// `body` is built under the proof's binder, with nothing assumed yet.
    /// `Face` in a function's clause, with the function at the clause's arguments
    /// `first`: what `next_assumed` gave before the first branch.
    /// A blank for the type of a term that waits for `on`.
    /// A check that takes apart the head form of its type: it waits while that is open, and at the last `go` refuses.
    /// A line in a branch, at a dimension that is read there too.
    /// A partial element in a branch of its face.
    /// A step of synthesis that cannot be made before `on`; until then a new blank stands for its type (s4 §4.5).
    /// A system as a term: last, a face must hold.
    /// A system at `[ψ] → A`; `cx` has the proof.
    /// A term in hand meets the goal as a written variable would: subtypes and partial types are entered, then `meet` is asked.
    /// A type under φ (s4 §4.1); a disagreement of the branches is told at `at`.
    /// An element of the goal, an extension type in head form (s4 §4.4). `read` builds the body under dimensions of
    /// Applies a term of the type `[φ] → B` to the proof of φ (s4 §4.5).
    /// Boundaries go inward, since a hole or an `unfold … in` may ask for them.
    /// Carries the last of the pieces, which stand under ψ.
    /// Compares the parts of a split where their clauses meet. Returns the clauses as terms.
    /// Compares two values in each branch of φ. `sides` gives their type (`NONE` for two types), the value found and the value wanted.
    /// Enters a goal that is a subtype or a partial type. None: it is neither, or the text is a hole at a subtype.
    /// Enters such a goal and lets `read` go on at what is left; `e` is the text that refusals and notes name.
    /// how many in a row, up to this one, have its term
    /// If φ cannot hold, binders in `whole` are passed over with the text `e`.
    /// Notes the texts that every visit has passed over.
    /// Of `goal`, all but the type counts.
    /// Of the outermost face around that splits: the number under which its first branch was assumed.
    /// on this face it is this partial element
    /// One more step of a boundary, where a hole may ask for it.
    /// One term for both, if they differ only in what one of them has passed over.
    /// Reads each face under ψ and its own formula, which `formula` reads, and compares it with those before (s4 §4.8).
    /// Reads the text `e` in each branch of φ, at the type that `ty` gives there, and joins the terms (s4 §4.1).
    /// Refuses if a comparison of `f` still waits: nothing stands for the faces of a type (s4 §4.3).
    /// Runs `read` in each branch of φ and tells it how many there are. With none, the text `e` is passed over.
    /// texts under faces; with the face and the place of the note, if the visit passed the text over
    /// The carried faces that can hold, clause by clause, each with its value and the call that it is, or `NONE`.
    /// The clauses of φ that can hold here.
    /// The context in branch number `branch` of `of`.
    /// The hypotheses with which the type begins can hold together.
    /// The new piece agrees with each earlier one, where ψ and their faces hold.
    /// the number under which the first branch was assumed
    /// The split goes inside the function types that all the terms begin with.
    /// The term at the proofs of its faces and out of its subtypes, and its type then.
    /// The term with the proofs and `out`s that it needs to meet `wanted`, and its type then.
    /// The text beneath is read `of` times, under faces that are yet to be assumed.
    /// The text has been passed over for its face, and never read.
    /// The text is read, or passed over for this face, to be noted at this place.
    /// The type behind the last proof that a term of this type is given, through subtypes.
    /// these names; the body is then compared with the type's faces.
    /// What is assumed here, the innermost first.
    /// what is carried so far, at an argument
    /// what is carried so far, at the dimensions of this tuple, and the faces of this extension type there
    /// what is carried so far, out of its subtype
    /// What is not read of the branches may come to what has been passed over.
    /// with the dimension at which the tube starts
    /// with the earlier part's face
    /// with the first reading, and the first that is another
    /// with the level from which on no text writes the binders
    /// φ, if the type as it stands is `[φ] → B`.
    alike: usize,
    Alternatives(Val),
    assumed: Vec<Assumed>,
    At(Val),
    Binder, BlankId, FIRST_BLANK, Kind, Machine, Name, Node, Ren, Subst, Tag, Tm, Val, View,
    BlankOrigin, BoundaryMismatch, CannotInfer, KernelRejected, Meets, Shown, Thing, TypeMismatch,
    Boundary(Meets, u32),
    Cap(Former, Val),
    CapOfAPair,
    carried: Vec<(u32, Carried)>,
    Cube(Val, Val),
    Equivalence,
    Face(Val, Val),
    first: u32,
    fn can_hold(&mut self, ty: Val) -> bool {
    fn enter_partial(
    fn in_branches(
    fn may_be_reached_later(&mut self, (visits, holes): (usize, usize)) {
    fn merged(&mut self, a: Tm, b: Tm, known: &mut Map<(Tm, Tm), Option<Tm>>) -> Option<Tm> {
    fn not_covered(&mut self, cx: Cx, e: TmId, psi: Val, bare: &[Subst], faces: usize) -> Finding {
    fn partial_element(
    fn parts_agree(
    fn refusal(
    fn split(&mut self, clauses: &[Tm], terms: &[Tm]) -> Tm {
    fn split_inside(
    fn unwrapping(&mut self, cx: Cx, at: Place, mut out: Out, mut ty: Val) -> Res<(Out, Val)> {
    OfACase(Val, Val, Val),
    Out,
    Parts(Former, Val),
    pub branch: u32,
    pub clause: Subst,
    pub face: Val,
    pub fn agree(
    pub fn assume(&mut self, cx: Cx, clause: Subst, [branch, of, first]: [usize; 3]) -> Cx {
    pub fn assumed(&self, cx: Cx) -> impl Iterator<Item = Assumed> {
    pub fn at_its_head(
    pub fn at_its_proof(
    pub fn back_to(&mut self, mark: usize) {
    pub fn binders_passed_over(
    pub fn branches(&mut self, phi: Val) -> Vec<Subst> {
    pub fn carried(&mut self, faces: u32) -> Vec<[Val; 3]> {
    pub fn carries(&self) -> bool {
    pub fn carry(&mut self, faces: u32, step: Carried) -> u32 {
    pub fn carry_last(&mut self, faces: u32, psi: Val, pieces: &[Piece]) -> u32 {
    pub fn check_system(&mut self, cx: Cx, e: TmId, faces: List<Face>, goal: Goal) -> Res<Out> {
    pub fn check_under(
    pub fn coerced_for(
    pub fn covered(&mut self, cx: Cx, e: TmId, phis: &[Val]) -> Res {
    pub fn enter_by(&mut self, cx: Cx, e: TmId, goal: Goal, read: Read) -> Res<Option<Out>> {
    pub fn enter_goal(&mut self, cx: Cx, e: TmId, goal: Goal) -> Res<Option<Out>> {
    pub fn faces(
    pub fn faces_of_a_type<T>(&mut self, f: impl FnOnce(&mut Self) -> Res<T>) -> Res<T> {
    pub fn first_branch(&self, cx: Cx) -> Option<u32> {
    pub fn is_subtype(&self, ty: Val) -> bool {
    pub fn mark(&self) -> usize {
    pub fn meet_as_written(
    pub fn meets_earlier(
    pub fn never_holds(&self, e: TmId) -> bool {
    pub fn next_assumed(&self) -> usize {
    pub fn note_dead_text(&mut self) {
    pub fn of_cube(
    pub fn on(&mut self, partial: Val, s: Subst) -> Val {
    pub fn on_at(&mut self, line: Val, r: Val, s: Subst) -> Val {
    pub fn one_reading(&mut self, cx: Cx, which: [usize; 3]) -> Cx {
    pub fn partial(&mut self, ty: Val) -> Option<Val> {
    pub fn passed_over(&mut self, cx: Cx, phi: Val, e: TmId, how: Dead) {
    pub fn past_its_proofs(&mut self, ty: Val) -> Val {
    pub fn synth_waits(
    pub fn type_that_waits(&mut self, cx: Cx, at: Place, on: Option<BlankId>) -> Val {
    pub fn type_under(
    pub fn under(
    pub fn unwrapped(&mut self, cx: Cx, at: Place, out: Out, ty: Val) -> Res<(Out, Val)> {
    pub fn visits(&mut self, e: TmId, dead: Option<(Cx, Val, Place, Dead)>) {
    pub of: u32,
    pub outer: u32,
    pub partial: Val,
    pub row: [Tm; 2],
    SidesOfAPair(Val),
    Subtype,
    Types([Tm; 2]),
    Under(Subst),
    Unsupported, Why,
    Vin,
    visited: Vec<(TmId, Option<(Shown, Place, Dead)>)>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Text and comparisons under faces; the forms that no text writes (s4 §4.1, §4.8).
/// A clause that is assumed: number `branch` of `of`.
/// A step of what a hole reports of its boundary.
/// A term under a face: both as terms, the face, and the partial element.
/// A type, as it reads in a branch.
/// What a rule goes on to read, at the goal that is left.
/// What two values are that must agree on a face.
impl El<'_, '_> {
impl Meeting {
impl State {
pub enum Carried {
pub enum Meeting {
pub struct Assumed {
pub struct Piece {
pub struct State {
pub type Read<'a> = &'a mut dyn FnMut(&mut El<'_, '_>, Cx, Goal) -> Res<Out>;
pub type TypeAt<'a> = &'a dyn Fn(&mut El<'_, '_>, Subst) -> Val;
use antt_tree::finding::parts::{ForTheKernel, Former};
use antt_tree::finding::{
use antt_tree::made::{Dead, NoteKind};
use antt_tree::syntax::{Face, List, Tm as Text, TmId};
use antt_tree::{Finding, Place};
use antt_values::hash::Map;
use antt_values::{
use crate::rules::of_a_term;
use crate::unify::through_face;
use crate::wait::{Ends, Late, On, Role, Site, Speaks, Until};
use crate::{Called, Cx, El, Goal, Out, Res, text, told};
use std::rc::Rc;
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
