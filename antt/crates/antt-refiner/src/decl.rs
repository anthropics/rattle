






































                            .at(label.label.at),
                        && let Pat::Blank = self.tree[p]
                        && x.is_some_and(|x| self.tree[x].name == it.label.name)
                        block: !clause.wheres.is_empty(),
                        cx = self.mark_cx(cx, Marked::PassedOver(level, self.tree.pat_at(p)));
                        TypeMismatch::DimensionBoundByAnImplicitPattern { arity, written }
                    (self.m.scope_of(goal.ty), self.m.text_in(goal.ty))
                    (self.place_named(d, clause, pats, label, goal.ahead)? == 0).then_some(p)
                    );
                    ..Goal::part(ty)
                    .enter_by(cx, clause.body, goal, rest)?
                    .expect("a partial type")
                    .push(hidden.then_some(Implicit { name, instance }));
                    .tm;
                    _ => Called::Hint(Name(0)),
                    ahead,
                    arity,
                    el.peel(cx, d, clause, pats.skip(n as usize), goal)
                    expected: self.show(cx, ty),
                    if let (ArgPat::Explicit(p), true) = (pat, self.tells())
                    inner = self.mark_cx(inner, passed);
                    kind != BinderKind::Explicit
                    left_a_level && moves && self.holes_met() > 0,
                    let how = Dead::Patterns {
                    let l = self.m.level_param(FIRST_BLANK + k);
                    let l = self.m.solved_level(l);
                    let passed = Marked::PassedOver(cx.depth(), self.tree.pat_at(p));
                    let put = self.by_signatures(Role::Assumed, &all, made);
                    let written = Thing::Label(label.label.name, label.instance);
                    Pat::Var(x) => Called::Var(x),
                    put.inspect_err(|_| made.signature = Signature::Rejected)?;
                    return Err(
                    self.ask_the_first_dropped(owed)?;
                    self.binders_passed_over(cx, phi, [clause.body; 2], how, [].into_iter());
                    self.block_out_of_reach(cx, phi, clause.wheres);
                    self.block_out_of_reach(cx, phi, clause.wheres);
                    self.check_forms()?;
                    self.forget_the_clauses();
                    self.holes_out_of_reach(cx, phi, clause.body);
                    self.m.terms.has_blank(l) && self.is_stated_at_a_blocks_level(k)
                    self.note(self.tree.at(ty), NoteKind::SignatureNotAdmitted, Vec::new());
                    self.put_plain(it, body, made.uses.as_deref())?
                    self.tree[group].kind,
                    vec![self.unread(|el| el.body(cx, group, typed[0].1, &el.decls.first.clone()))?]
                    writes: pats.len() as u32,
                    {
                    }
                    };
                ) {
                *body = Some(closed);
                .collect::<Res<Vec<(u32, _)>>>()
                .iter()
                .iter()
                .map(each)
                .map(|l| Thing::Text(l.name))
                _ => Called::Hint(self.m.terms.binder(pi)),
                _ => kind == BinderKind::Explicit,
                _ => self.put_sealed(it, body, &guard, symbol)?,
                ArgPat::Explicit(p) => match self.tree[p] {
                ArgPat::Explicit(p) => place.is_none().then_some(p),
                ArgPat::Named(it, _) => {
                ArgPat::Named(label, _) => {
                ArgPat::Named(label, p) => {
                ArgPat::PassedOver { .. } => unreachable!("beneath a constructor"),
                ArgPat::PassedOver { .. } => unreachable!("beneath a constructor"),
                before_the_next_explicit: next < binders.len(),
                binder: thing(other),
                binds: true,
                break self
                break self.check(cx, clause.body, goal)?.tm;
                break self.of_cube(cx, goal, &names, meets, rest)?.tm;
                cases,
                cx = self.before_the_argument(cx, self.m.terms.binder(pi));
                declared,
                declared,
                Err(ExpectedType::SignatureIsABinderSort { signature_is }.at(self.tree.at(ty)))
                Err(found.at(self.tree.pat_at(first)))
                false => Scope::MutualBlockMarkedUnfoldableAndUnfoldsAlready.at(at),
                false => self.unread(|el| el.clauses_together(cx, &typed))?,
                first,
                first,
                first_levels,
                first_levels,
                for (level, &pat) in (cx.depth()..).zip(&self.tree[pats][..n as usize]) {
                for clause in &self.tree[clauses] {
                found.map(|it| it.tm)
                goal.ty = self.goal_by_the_names(cx, goal.ty);
                goal.ty = self.m.eval_in(at, t);
                here,
                if let (true, DeclKind::Function { ty, .. }) = (
                if self.branches(phi).is_empty() {
                if self.holes_met() > 0 {
                if self.mode.allow_holes && !holes && stand {
                if self.tells() {
                implicit: written,
                inner
                instance: label.instance,
                let (clause, ahead) = (self.tree[clauses][0], self.skeleton_of(d));
                let all = self.tree[clauses].iter().map(|it| it.at);
                let blank = antt_tree::made::Hovered::Token(self.tree.pat_at(p));
                let closed = self.computed_for_a_twin(closed);
                let closed = self.lam_shared(&shared, read);
                let closed = self.m.zonk(top.k, closed);
                let closed = self.with_types_named(&guard, closed, self.tree[it.d].name.at)?;
                let cx = self.where_block(cx, clause.wheres)?;
                let found = ExpectedFunctionType::ClauseBindsTooFewDimensions {
                let found = self.peel(cx, d, clause, clause.pats.unwrap_or_default(), goal);
                let goal = Goal {
                let line = (&guard[..], sealing.unfoldable, it.ty);
                let meets = (Meets::ClausesBody, self.tree.at(clause.body), u32::MAX);
                let name = self.name(self.tree[x].name);
                let names = self.dimensions_named(cx, pats, n, goal.ty)?;
                let own = |p| matches!((name(p), self.tree[y]), (Some(Pat::Var(x)), Text::Var(y)) if x == y);
                let rest = &mut |el: &mut El, cx, goal| el.peel(cx, d, clause, pats, goal);
                let rest = &mut |el: &mut El, cx, goal| {
                let stand = made.unsolved.is_empty() && !moves;
                levels,
                levels,
                made.lifted = Some(stands);
                made.signature = Signature::Admitted;
                motives,
                name,
                None => return Err(self.nothing_to_bind(cx, pat, [stated, goal.ty])),
                None if goal.ty.tag() == Tag::Pi => {
                nth,
                of,
                of,
                pats.iter().any(own) && !self.built_as_a_dimension(y)
                return Ok(());
                return Ok(());
                self.a_candidate(inner, cx.depth())
                self.a_pattern_binds(x, dom, [true, false]);
                self.carry(goal.faces, Carried::At(x)),
                self.clauses(cx, d, ty)
                self.holes_out_of_reach(cx, phi, ty);
                self.holes_out_of_reach(cx, phi, value);
                self.horizon(mark, Ends::ForLater)?;
                self.hover_name(inner, blank, dom);
                self.lift_solutions(closed)?;
                self.m.former(goal.ty)
                self.note_closed_type(closed, it.ty, cx.k.held());
                self.place(goal.ahead).1,
                self.shows_nothing_hidden(it.d, (&[body], &private), Some(line))?;
                self.told.stands_at = all.reduce(crate::told::up_to);
                self.told.stands_at = None;
                self.told.stands_at = Some(self.tree.pat_at(p));
                Some(body) if !sealing.opaque && guard.is_empty() => {
                Some(it) => it,
                Some(Pat::Var(x)) => Called::Var(x),
                subject: Some(y),
                to.at.push(self.tree.at(b.ty));
                to.at.push(self.tree[x].at);
                to.implicit
                to.implicit.push(None);
                true => Scope::MarkedUnfoldableAndUnfoldsAlready { definition }.at(at),
                true => {
                unfolded |= self.m.open(goal.ty).tag() != Tag::Pi;
                unreachable!("a Π")
                Val::NONE
                written,
                || !(shared_levels..self.mark().levels).any(|k| {
                }
                }
                }
                }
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
                },
                };
                };
                };
            && !absurd
            && !self.calls_a_member(clause.body, pats.is_empty())
            && (open.is_empty()
            && (shared.sortless.is_some() || as_written)
            && self.no_clause_is_noted()
            && self.nothing_is_read_again()
            && self.nothing_is_told()
            &self.tree[clause.pats.unwrap_or_default()],
            (goal.faces, goal.ahead) = (
            (made.signature, made.unsolved) = (Signature::HasHoles, open);
            );
            ..
            .0;
            .all(|p| matches!(name(p), Some(Pat::Var(_) | Pat::Blank)))
            .collect::<Res<Vec<_>>>()?;
            .extend((skeleton != 0).then_some((x, skeleton)));
            .fields
            .iter()
            .map(stated)
            .shared_with(&self.looks.around().blocks)
            .unwrap_or_default()
            .zip(read)
            // (what fills a hole may decide or move a level that the signature leaves to the body)
            0 => self.determined_signature(empty, d, ty, &places, shared.len())?,
            _ => [prefix, self.tree.name(self.tree[d].name.name)].concat(),
            _ => d,
            _ => false,
            _ => false,
            _ => false,
            _ => name.into(),
            _ => None,
            _ => None,
            _ => Ok(names),
            _ => TypeMismatch::MutualFunctionsDifferInLevelParameters {
            _ => unreachable!("a function"),
            _ => Vec::new(),
            all.iter_mut().for_each(|it| it.ty = self.finished(it.ty));
            ArgPat::Explicit(first) if pats.len() < arity as usize => {
            ArgPat::Explicit(p) | ArgPat::Named(_, p) => Some(self.tree[p]),
            ArgPat::PassedOver { .. } => None,
            bound.push((self.binder_name(called), dom));
            cx = if unnamed {
            d,
            DeclKind::Data { .. } => TypeMismatch::MutualDataDifferInLevelParameters {
            DeclKind::Function { clauses, .. } => {
            DeclKind::Function { clauses, .. } if self.is_direct(d) => {
            DeclKind::Function { ty, .. } => Some(ty),
            DeclKind::Mutual(members) => self.tree[members][0],
            determined,
            determined: determined.to_vec(),
            expected: self.show(cx, stated),
            false => Signature::Admitted,
            false => Thing::Implicit(crate::told::sym(it.name)),
            for &x in &self.tree[b.vars] {
            for ((body, read), it) in bodies.iter_mut().zip(read).zip(&all) {
            goal.ty = if shown.is_some() {
            head: Thing::Item(g),
            if !alone {
            if !unfolded {
            if b.vars.is_empty() {
            if left_a_level && made.unsolved.is_empty() && !(moves && self.holes_met() > 0) {
            if let (None, Some((at, t))) = (shown, rest) {
            if let (View::Ext(n, ..), ArgPat::Explicit(_)) = (self.m.view(goal.ty), pat) {
            if let ArgPat::Explicit(p) | ArgPat::Named(_, p) = pat {
            if let Called::Var(x) = called {
            if let DeclKind::Function { ty, clauses } = self.tree[g].kind {
            if let Some(body) = body.filter(|_| shown) {
            if let Some(p) = taken.filter(|&p| matches!(self.tree[p], Pat::Blank)) {
            if let Some(phi) = self.partial(goal.ty) {
            if self.guessing && !sealing.pattern {
            if self.holes_met() > 0 || !made.unsolved.is_empty() || self.decls.apart {
            implicit(b) && b.1.is_some_and(|x| self.tree[x].name == label.label.name)
            it == Some(Implicit {
            its_type.inspect_err(|_| made.signature = Signature::Rejected)?;
            kernel,
            Kernel::Def(id) => self.looks.stands_by_its_signature(id),
            kernels.push(kernel);
            let (at, pi) = match shown {
            let (definition, at) = (Thing::Decl(group), self.tree[group].name.at);
            let (kernel, stands_for) = match body {
            let (mut inner, x) = self.bind(cx, called, dom);
            let (name, instance) = (self.m.text_of(it.as_ref()?.name), it.as_ref()?.instance);
            let (nth, here) = (next as u32 + 1, run.iter().map(thing).collect());
            let axiom = Thing::Decl(group);
            let called = match taken.map(|p| self.tree[p]) {
            let cx = self.with_ambient(cx, |it| it.decl = d);
            let dom = self.m.eval_in(at, dom);
            let each = |&(k, l)| Ok((k, self.level(cx, l, at)?));
            let found = ExpectedType::TypeOfAnAxiomIsAPretype { axiom, as_written };
            let hidden = instance || b.kind == BinderKind::Implicit;
            let instance = b.kind == BinderKind::Instance;
            let its_type = self.shows_nothing_hidden(it.d, (&[it.ty], &[]), None);
            let moves = self.m.terms.hole(all[0].ty) || left_a_level && self.tree.calls() > 0;
            let Node::Pi(dom, cod) = self.m.node(pi) else {
            let own = |it: &Stated| (it.d, self.eval(cx, self.beneath(it.ty, shared.len()).1));
            let place = self.place(goal.ahead).0;
            let put = self.by_signatures(Role::Declared, &all, made);
            let read = match alone {
            let shown = rest.filter(shows).filter(|_| !pats.is_empty());
            let shows = |&(_, t): &(antt_values::Scope, Tm)| matches!(self.m.node(t), Node::Pi(a, _) if !matches!(self.m.node(a), Node::PrfSort(_)));
            let sig = self.m.zonk(shared.cx.k, it.0.tm);
            let Some(&pat) = self.tree[pats].first() else {
            let stated = goal.ty;
            let taken = match pat {
            let takes = |&(kind, x): &(BinderKind, Option<Var>)| match p {
            let ty = self.beneath(it.ty, shared.len()).1;
            let typed = Vec::from_iter(all.iter().map(own));
            let unnamed = place.is_some_and(|it| it.instance) && matches!(called, Called::Hint(_));
            let whole = self.whole_name(it.d);
            made.unsolved = self.unsolved_in_a_body(mark, own_text);
            made.uses = self.uses(&shared, all[0].ty, body);
            names(d).collect(),
            names(first).collect(),
            names.push(match pat {
            None => Ok((out, sort, places)),
            of: Thing::Item(g),
            Origin::Generated => [prefix, &*self.own_name(d)].concat(),
            Origin::Generated if Generated.above(name).is_none() => Generated.below(name),
            param,
            param,
            Pat::Var(x) => Some(Thing::Var(x)),
            pats = pats.skip(usize::from(taken.is_some()));
            pattern,
            place,
            places,
            reached += binders.iter().skip(reached).position(takes).unwrap_or(0) + 1;
            read.push(self.signature(shared.cx, d)?);
            rest = Some((self.m.push_on(at, x), cod));
            return Err(found.at(self.tree.at(ty)));
            return Err(match alone {
            return false;
            return false;
            return Ok(());
            return Ok(());
            return Ok(());
            return Ok(k);
            return put.inspect_err(|_| made.signature = Signature::Rejected);
            row.kernel = Kernel::Def(self.put_own(role, &whole, it.ty, Body::Axiom, row.place)?.0);
            self.a_clause_was_left_open()?;
            self.add_places(binders, to);
            self.all_open(sig, &mut named);
            self.ask_dropped()?;
            self.check_forms()?;
            self.decls.typed = Vec::from_iter(typed.iter().map(|it| (cx, it.1)));
            self.guard(self.tree[d].sealing.unfolding)?,
            self.in_phase(Phase::Confirmation, |el| el.check_clauses(cx, &stand_for))?;
            self.is_a_pattern(&all[0], shared.len(), f)?;
            self.m.forget_values();
            self.m.hand_ages_on();
            self.m.hold_these_first();
            self.phase(Phase::Zonking);
            self.same_levels(shared.cx, d, members[0])?;
            self.shows_nothing_hidden(d, (&[], &[]), Some((&guard, true, bound)))?;
            self.shows_nothing_hidden(it.d, (&[it.ty], &[]), None)?;
            self.text_ends(mark)?;
            self.tree[d].name.at,
            self.tree[self.tree[d].levels]
            Some(rows::Implicit { name, instance })
            Some(signature_is) => {
            stand_for.push((it.d, [self.at_shared(&shared, stands_for), ty]));
            telescope: places.implicit.iter().map(each).collect(),
            Text::App(head, _) | Text::Section(head, _) => member(head),
            Text::Elim {
            Text::Elim { subject, .. } => subject.is_none() && self.names_a_member(t),
            Thing::Decl(d),
            Thing::Decl(d),
            Thing::Decl(first),
            Thing::Label(label.label.name, label.instance),
            tree[tree[d].bounds]
            true => Signature::HasHoles,
            true => Thing::Instance(crate::told::sym(it.name)),
            ty = cod;
            ty,
            TypeMismatch::ImplicitNamedAgain {
            TypeMismatch::InOtherBrackets {
            TypeMismatch::PatternNamesNoImplicit {
            unreachable!("a function")
            unreachable!("a function")
            unreachable!("a function")
            unreachable!("beneath a constructor")
            |name: &String| matches!(param, Thing::Bare(it) if self.m.text_of(Name(it.0)) == *name);
            |p: &&ArgPat| matches!(p, ArgPat::Named(it, _) if it.label.name == label.label.name);
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if let DeclKind::Open { value, .. } = self.tree[g].kind {
            } else {
            } else {
            } if motives.is_empty() && cases.is_empty() => {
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
            };
            };
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &self,
        (made.rows.iter_mut().zip(kernels)).for_each(|(row, kernel)| row.kernel = kernel);
        );
        );
        );
        *no_pattern = self.write_out_the_patterns().err();
        // (a `[φ]` does not end the run)
        // (nor may a constructor's have become another blank)
        // (signatures with no hole may stand, so they are read as finished text)
        // (the kernel's room is not added to ours)
        // (the universe of a hole is owed by no one, but a signature that names it is not determined)
        // (what is left of the type stays a text as long as it shows the next binder)
        ahead: u32,
        arity: u32,
        at: Place,
        body: Body,
        clause: Clause,
        clause: Clause,
        cx: Cx,
        d: DeclId,
        d: DeclId,
        Declared {
        determined: &[Option<How>],
        else {
        Err(found.at(label.label.at))
        Err(found.at(self.tree[d].name.at))
        for &d in members {
        for &g in &self.tree[members] {
        for &pat in self.tree[pats].iter().take(arity as usize) {
        for (it, body) in all.iter().zip(&bodies) {
        for (it, body) in all.iter().zip(bodies) {
        for (it, row) in all.iter().zip(&mut made.rows) {
        for b in &self.tree[binders] {
        for it in all {
        for it in read.iter().filter(|_| holes) {
        for p in earlier {
        found
        found.at(self.tree.pat_at(p)).waiting_on(self.waits_on(ty))
        found.map_or(0, |it| it.1)
        found.map_or(0, |it| it.1)
        group: DeclId,
        if !(determined || by_the_body && own) {
        if !bodiless {
        if !bodiless {
        if !self.has_a_hole_on_its_line(d) {
        if holes && (bodiless || !alone) || no_pattern.is_some() {
        if let (true, DeclKind::Function { ty, .. }) = (sealing.axiom, self.tree[group].kind)
        if let (true, Kernel::Def(f) | Kernel::Sealed(f)) = (sealing.pattern, kernels[0]) {
        if let (true, Some(body)) = (alone, bodies[0]) {
        if let Some(k) = run.iter().position(|&it| {
        if made.signature == Signature::Admitted {
        if quiet
        if same && names(d).eq(names(first)) {
        if sealing.axiom {
        if sealing.unfoldable && !sealing.opaque && sealing.unfolding.is_empty() {
        if self.tree.calls() > 0 || (0..self.tree.tms()).any(elim) {
        kernel: Kernel,
        label: ArgLabel,
        let &[clause] = &self.tree[clauses] else {
        let (ArgPat::Explicit(p) | ArgPat::Named(_, p)) = pat else {
        let (binders, mut reached) = (self.written_binders(ty), 0);
        let (declared, levels, first, first_levels) = (
        let (empty, mut places) = (self.empty_cx(), shared.places.clone());
        let (guard, at) = (
        let (LevelOrigin::Argument {
        let (mut bodies, owed) = (vec![None; all.len()], self.owed_so_far());
        let (mut bound, mut rest, mut unfolded) = (Vec::new(), None, false);
        let (mut kernels, mut stand_for) = (Vec::new(), Vec::new());
        let (mut no_pattern, sketch) = (None, self.sketch);
        let (open, holes) = (self.unsolved(mark), self.holes_met() > 0);
        let (out, sort) = self.ty_declared(cx, ty)?;
        let (own_text, mut read) = (self.mark(), Vec::new());
        let (sealing, mark, alone) = (self.tree[group].sealing, self.mark(), group == members[0]);
        let (stands, cx) = (self.looks.mark(), self.under_guard(&shared, top, all[0].ty));
        let (tree, at) = (self.tree, self.tree[d].name.at);
        let (tree, sketch) = (self.tree, self.sketch);
        let (wire, d) = self.put_def(role, whole, ty, body, at)?;
        let (written, of, all) = (
        let absurd = match self.tree[clause.body] {
        let again =
        let as_written = read[0].1 == Sort::Pre;
        let bodiless = sealing.axiom || self.mode.ask == Ask::Statement;
        let body = loop {
        let bound = self.conjunction(&guard);
        let by_the_body = alone && plain && settled && !holes && !self.group_holds(ITSELF);
        let call = |t| match self.tree[t] {
        let cx = self.with_ambient(cx, |it| it.declared_type = true);
        let d = self.ambient(cx).decl;
        let DeclKind::Function { clauses, .. } = self.tree[d].kind else {
        let DeclKind::Function { ty, .. } = self.tree[d].kind else {
        let DeclKind::Function { ty, .. } = self.tree[d].kind else {
        let determined = match self.holes_met() {
        let determined = open.is_empty() && !named.iter().any(|it| matches!(it, On::Level(_)));
        let each = |it: &Option<Implicit>| {
        let earlier = &all[..all.len() - pats.len()];
        let elim = |t| matches!(self.tree[TmId::new(t)], Text::Elim { .. });
        let found = ExpectedFunctionType::PatternAtNoFunctionType {
        let found = if let Some(other) = run.iter().find(|it| it.name == name) {
        let found = match self.tree[d].kind {
        let found = match self.tree[d].kind {
        let found = self.declare(group, members, made, &mut no_pattern);
        let found = self.decls.fields.iter().find(|it| it.0 == x);
        let found = self.decls.skeletons.iter().find(|it| it.0 == d);
        let from = ahead.saturating_sub(self.skeleton_of(d)) as usize;
        let guard = self.guard(sealing.unfolding)?;
        let holds = |from: u32| (from..from + self.places(from).count() as u32).contains(&ahead);
        let holed = |it: &Named| match self.looks.row(it.item).kernel {
        let implicit = |b: &&(BinderKind, Option<Var>)| b.0 != BinderKind::Explicit;
        let it = self.put_symbol(&self.whole_name(d), bound, at)?;
        let kernel = Kernel::Symbol(self.m.outer_id(it.0).1);
        let kinds = self.written_binders(ty).into_iter().skip(from);
        let lam = |body, &(x, dom): &(Name, Val)| self.m.out().lam(x, binder_at(dom), body);
        let left_a_level = !open.is_empty();
        let levels = self.own_levels();
        let member = |t| matches!(self.tree[t], Text::Sibling(_));
        let mut all = members
        let mut bounds = |d: DeclId| {
        let mut named = Vec::new();
        let mut names = Vec::new();
        let mut places = Places::default();
        let n = self.level_names().len() as u32;
        let name = self.name(label.label.name);
        let name = self.tree.name(self.tree[d].name.name);
        let name = |p: &ArgPat| match *p {
        let named =
        let names = |d: DeclId| {
        let next = reached + binders.iter().skip(reached).take_while(implicit).count();
        let origin = self.level_origin(FIRST_BLANK + k).1;
        let outer = std::mem::replace(&mut self.lifts.path, whole.into());
        let own = open.iter().all(own)
        let own = |it: &Unsolved| matches!(it.open, Meta::Level(k) if k >= shared_levels && !self.is_at_a_blocks_level(k));
        let params = tree[tree.blocks].iter().flat_map(|it| &tree[it.params]);
        let pats = &self.tree[clause.pats.unwrap_or_default()];
        let pattern = match self.tree[p] {
        let plain = !sealing.opaque && sealing.unfolding.is_empty() && !sealing.axiom;
        let prefix = &self.looks.around().prefix;
        let private = all.iter().filter(|it| self.tree[it.d].private);
        let private = Vec::from_iter(private.map(|it| it.ty));
        let quiet = !(self.wording || self.sketch || self.mode.hovers || sealing.pattern);
        let root = self.tree.root();
        let row = self.looks.row(g);
        let run = (self.places(ahead).zip(kinds)).take_while(|it| it.1.0 != BinderKind::Explicit);
        let run = Vec::from_iter(run.into_iter().flatten());
        let run = Vec::from_iter(run.map(|it| it.0));
        let same = d == first || bounds(d)? == bounds(first)?;
        let settled = (shared.binders.iter()).all(|it| self.m.first_in_term(it.1).is_none());
        let shared = row
        let shared = self.shared()?;
        let shared_levels = own_text.levels;
        let shown = (!sealing.opaque || sealing.unfoldable) && !self.has_a_hole_on_its_line(group);
        let skeleton = self.skeleton(&places.implicit);
        let skeleton = self.skeleton(&places.implicit);
        let so_named = |b: &&(_, Option<Var>)| {
        let stated = |(&d, (sig, _, own)): (_, (Out, _, _))| self.stated(&shared, d, sig.tm, own);
        let symbol = self.own_symbol(group, members, &guard)?;
        let takers = binders.iter().take(next).filter(so_named).count();
        let texts = Vec::from_iter(params.map(|it| it.ty).chain(types));
        let thing = |it: &Implicit| match it.instance {
        let top = self.empty_cx();
        let top = self.unfolding(top, &guard);
        let ty = self.computed_for_a_twin(ty);
        let ty = self.finished(ty);
        let ty = self.pi_shared(shared, ty);
        let types = members.iter().filter_map(|&d| match tree[d].kind {
        made.rows = vec![self.declared(at, kernel, &Places::default(), &[])];
        made.rows = Vec::from_iter(all.iter().map(|it| self.row(it, Kernel::Unadmitted)));
        made.signature = match holes || left_a_level {
        made.signature = Signature::Admitted;
        made: &mut Made,
        match binder_sort(sort) {
        match self.tree[d].kind {
        match self.tree[d].origin {
        match self.tree[d].origin {
        match self.tree[pats][0] {
        matches!(origin, LevelOrigin::StatedByCon { .. }) && self.is_at_a_blocks_level(k)
        members: &[DeclId],
        mut cx: Cx,
        mut goal: Goal,
        mut pats: List<ArgPat>,
        no_pattern.map_or(found, Err)
        no_pattern: &mut Option<Finding>,
        Ok(())
        Ok(())
        Ok(())
        Ok((wire, self.m.reference(Node::Def(d, levels))))
        Ok(Out::term(bound.iter().rev().fold(body, lam)))
        Ok(Stated {
        pats.iter()
        pats: List<ArgPat>,
        pats: List<ArgPat>,
        place: Place,
        places.at.extend(own.at);
        places.implicit.extend(own.implicit);
        places: &Places,
        role: Role,
        row.level_names.iter().take(shared as usize).any(named)
        self.add_leading_places(ty, &mut places);
        self.ask_dropped()?;
        self.check_forms()?;
        self.declared(self.tree[it.d].name.at, kernel, &it.places, &it.determined)
        self.decls
        self.decls.first = self.whole_name(root);
        self.decls.holds = Holds::of(self.tree);
        self.decls.line = guard.clone();
        self.decls.skeletons.iter().any(|it| holds(it.1))
        self.decls.skeletons.push((d, skeleton));
        self.decls.skeletons.retain(|it| it.0 != d);
        self.horizon(mark, Ends::TheWhole)?;
        self.leaves = !self.sketch;
        self.levels_hold(mark)
        self.lifts.for_a_twin &= !self.sketch && self.body_may_be_short(group);
        self.lifts.for_a_twin = alone && self.may_have_a_twin(group);
        self.lifts.path = outer;
        self.lifts.states = false;
        self.lifts.states = self.lifts.for_a_twin;
        self.m.meter.probe();
        self.m.meter.probe();
        self.m.names_atoms = self.wording || self.sketch;
        self.m.out().identity(n)
        self.may_be_a_pattern(group, !alone)?;
        self.names_a_member(e) && (!applied || self.find_text(e, call).is_some())
        self.phase(Phase::Terms);
        self.read.by_signatures = true;
        self.reads_a_statement(None);
        self.reads_a_statement(None);
        self.reads_a_statement(Some(&texts));
        self.sketch &= self.group_holds(HOLE);
        self.sketch &= texts.iter().any(|&t| self.has_a_hole(t));
        self.sketch = sketch;
        self.sketch = sketch;
        self.text_ends(mark)?;
        self.tree[self.tree[d].sealing.unfolding].iter().any(holed)
        Sort::Cof => Some(BinderSort::Cofibrations),
        Sort::Interval => Some(BinderSort::Interval),
        Sort::Kan(_) | Sort::Pre => None,
        Sort::Proof => Some(BinderSort::Proofs),
        ty: Tm,
        ty: Val,
        use antt_tree::names::Made::Generated;
        while let Text::Pi(binders, cod) = self.tree[ty] {
        whole: &str,
        {
        {
        | LevelOrigin::StatedByCon {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if takers > 0 && earlier.iter().filter(again).count() == takers {
        } else {
        })
        }) = self.level_origin(FIRST_BLANK + k).1
        }) {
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
    ) -> Declared {
    ) -> Res {
    ) -> Res<(u32, Tm)> {
    ) -> Res<Out> {
    ) -> Res<usize> {
    ) -> Res<Vec<Called>> {
    /// `applied`: no argument is in sight that a bare name could leave out.
    /// `is_at_a_blocks_level`, of a constructor that states its type.
    /// `no_pattern`: the refusal of a definition that heads a pattern. It comes first, and the signature is read all the same.
    /// `unfolding K = (f, g)`: the symbol alone (s4 §4.14).
    /// A function's signature, in the context where it is declared.
    /// A function, or those of the `mutual` block `group`: one task, one symbol (s4 §4.9, §4.12).
    /// As it is declared, without its module.
    /// Before anything of the group is read.
    /// each member of the block has its own tree
    /// Each pattern takes a binder of the goal (s4 §4.9).
    /// For which of the run of implicit places ahead `{x}` is, the first of `pats`.
    /// Of a function of the group, past the blocks' parameters.
    /// of a record's fields
    /// Of a variable that stands for an earlier field of the record that is declared.
    /// of functions, past the blocks' parameters
    /// The body of a function at its type. `whole`: the name under which its `where` functions are lifted.
    /// the data type or record stands, though what is derived from it was refused
    /// The declaration whose level parameters are in scope: of a block, the first member.
    /// The end of a text after which nothing can decide what is open in it.
    /// The group's level parameters, standing for themselves.
    /// the indices of terms in faces against those of their positions, which the kernel compares
    /// The level blank stands for a parameter that its head has from the blocks around.
    /// The names that the patterns give the dimensions of an extension type.
    /// The places of the leading Πs of a type.
    /// The signature closed over the blocks' parameters, and what determines its implicit places.
    /// the types of the functions whose bodies are read; whether all are statements, once that is asked
    /// the whole name of the group's first declaration
    /// Under the group's level parameters.
    /// What a name on the line opens is not known while it has a hole.
    /// what the group's `unfolding` lines assume
    /// where each is bound
    /// Whether the function is read without the compiler of matches (s4 §4.9).
    ArgLabel, ArgPat, Binder as Written, BinderKind, Clause, DeclId, DeclKind, List, Named, Origin,
    ExpectedFunctionType, ExpectedType, LevelOrigin, Mark as Marked, Meets, Meta, Scope, Thing,
    fields: Vec<(Var, u32)>,
    fn block_out_of_reach(&mut self, cx: Cx, phi: Val, members: List<DeclId>) {
    fn calls_a_member(&self, e: TmId, applied: bool) -> bool {
    fn declare(
    fn dimensions_named(
    fn is_at_a_blocks_level(&self, k: u32) -> bool {
    fn nothing_to_bind(&mut self, cx: Cx, pat: ArgPat, [stated, ty]: [Val; 2]) -> Finding {
    fn peel(
    match sort {
    Pat, Tm as Text, TmId, Var,
    pub apart: bool,
    pub at: Vec<Place>,
    pub d: DeclId,
    pub determined: Vec<Option<How>>,
    pub first: String,
    pub fn add_leading_places(&mut self, mut ty: TmId, to: &mut Places) {
    pub fn add_places(&mut self, binders: List<Written>, to: &mut Places) {
    pub fn are_of_a_signature(&self, ahead: u32) -> bool {
    pub fn begin_group(&mut self) {
    pub fn body(&mut self, cx: Cx, d: DeclId, ty: Val, whole: &str) -> Res<Tm> {
    pub fn bundle(&mut self, d: DeclId, made: &mut Made) -> Res {
    pub fn by_signatures(&mut self, role: Role, all: &[Stated], made: &mut Made) -> Res {
    pub fn declare_functions(&mut self, group: DeclId, members: &[DeclId], made: &mut Made) -> Res {
    pub fn declared(
    pub fn field_has_skeleton(&mut self, x: Var, places: &Places) {
    pub fn has_a_hole_on_its_line(&self, d: DeclId) -> bool {
    pub fn has_the_levels(&self, cx: Cx) -> DeclId {
    pub fn is_direct(&self, d: DeclId) -> bool {
    pub fn is_stated_at_a_blocks_level(&self, k: u32) -> bool {
    pub fn own_levels(&mut self) -> Levels {
    pub fn own_name(&self, d: DeclId) -> String {
    pub fn place_named(
    pub fn put_own(
    pub fn row(&self, it: &Stated, kernel: Kernel) -> Declared {
    pub fn same_levels(&mut self, cx: Cx, d: DeclId, first: DeclId) -> Res {
    pub fn signature(&mut self, cx: Cx, d: DeclId) -> Res<(Out, Sort, Places)> {
    pub fn skeleton_of(&self, d: DeclId) -> u32 {
    pub fn skeleton_of_var(&self, x: Var) -> u32 {
    pub fn stated(&mut self, shared: &Shared, d: DeclId, ty: Tm, own: Places) -> Res<Stated> {
    pub fn text_ends(&mut self, mark: Mark) -> Res {
    pub fn whole_name(&self, d: DeclId) -> String {
    pub holds: Holds,
    pub implicit: Vec<Option<Implicit>>,
    pub landings: Vec<(Cx, [Val; 2], Place)>,
    pub line: Vec<antt_values::SymId>,
    pub places: Places,
    pub proves: Option<bool>,
    pub stands: bool,
    pub ty: Tm,
    pub typed: Vec<(Cx, Val)>,
    skeletons: Vec<(DeclId, u32)>,
    TypeMismatch, Unsolved,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Functions: signature, skeleton, body, items (s4 §4.9).
/// A signature that has been read, closed over the blocks' parameters.
/// The places of a declared telescope, as they are written.
impl El<'_, '_> {
pub fn binder_sort(sort: Sort) -> Option<BinderSort> {
pub struct Places {
pub struct State {
pub struct Stated {
use antt_tree::finding::parts::BinderSort;
use antt_tree::finding::{
use antt_tree::made::{Ask, Dead, Declared, Made, NoteKind, Phase, Role, Signature};
use antt_tree::rows::{self, How, Kernel};
use antt_tree::syntax::{
use antt_tree::{Finding, Place};
use antt_values::{FIRST_BLANK, Levels, Name, Node, Tag, Tm, Val, View};
use crate::block::Shared;
use crate::face::Carried;
use crate::items::Body;
use crate::lam::binder_at;
use crate::skeleton::Implicit;
use crate::text::{HOLE, Holds, ITSELF};
use crate::wait::{Ends, Mark, On};
use crate::{Called, Cx, El, Goal, Out, Res, Sort};
}
}
}
}
}
};
};
