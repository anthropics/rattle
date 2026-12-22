




























                        ..l
                        binders,
                        body,
                        e: l.body,
                        tm: self.quote_or_name(cx, ty, Val::NONE, self.tree.at(e)),
                        val: ty,
                    (self.tree[xs][l.var], xs.len())
                    ..goal
                    ..l
                    ..l
                    .0
                    .collect();
                    .map(implicit_thing)
                    .map_while(|it| it)
                    .places(ahead)
                    .tm
                    _ => None,
                    arity: n,
                    binds: names.len() as u32,
                    bound: l.bound + 1,
                    bound: l.bound.max(1),
                    continue;
                    cx: bound,
                    cx: inner,
                    el.wait(cx, ty, at, Until::Head(head), Speaks::Refuses, go_on)
                    expected: self.show(cx, goal.ty),
                    l = Lam {
                    LamBinder::Typed(_, a) | LamBinder::Pattern(_, Some(a)) => Some(a),
                    let at = self.tree.at(a);
                    let it = TypeMismatch::ImplicitBinderAtAnExtensionType { written };
                    let written = Thing::Label(label.label.name, label.instance);
                    None => CannotInfer::PatternOfARecordAtAnOpenType { undetermined },
                    None => Err(no),
                    Out {
                    pat,
                    pat,
                    return Err(it.at(label.label.at));
                    return Err(TypeMismatch::DimensionBinderAnnotatedOtherwise.at(at));
                    return Err(TypeMismatch::PatternAtABinderSort { domain_is }.at(at));
                    return Err(TypeMismatch::PatternAtAnExtensionType.at(self.tree.at(l.e)));
                    return no_type();
                    return refuse(binds, false, self.tree.at(val));
                    return refuse(binds, true, self.tree.at(ty));
                    return self.pattern_waits(cx, todo, head, (at, spoke), then);
                    self.mark_read(a);
                    self.mark_read(l.body);
                    Some(_) => CannotInfer::TuplePatternAtAnOpenType { undetermined },
                    Some(hole) => Ok((hole, first = Some(no)).0),
                    tm: self.m.out().var(0),
                    todo.push(part);
                    ty: a.val,
                    ty: dom,
                    v,
                    val: v.val,
                    want: false,
                    When::Last => Err(el.no_function_type(cx, l, goal.ty)),
                    When::Ready => el.lam(cx, l, goal),
                    whole,
                    whole: Out { tm, val: x },
                    written: Thing::Var(x),
                    },
                    };
                "the type at an implicit place is no function type",
                (
                (a, v.or_else(past)?)
                (out, _) => (out, Val::STAR),
                (out, Sort::Kan(l)) => (out, self.m.universe_at(l)),
                )
                ..self
                .at(at));
                .at(whole));
                .err()
                .filter(|no| no.open.is_none() && !no.is_declined());
                .map(|()| out)
                // (with nothing to say, it waits as any check does)
                _ => (AtBinder::PatternOfARecord, self.tree.at(l.e)),
                _ => go_on(el, when),
                _ => return self.tree.pat_at(p),
                actual,
                at: binder,
                AtBinder::Name {
                binders,
                binders: self.binders.skip(1),
                body,
                body,
                bound,
                bound,
                bound_already: l.bound,
                Called::Hint(Name(0))
                doms.push((self.binder_name(Called::Var(x)), dom.tm));
                e,
                Err(CannotInfer::NamesNoImplicitOfTheSignature { written, here }.at(at))
                Err(refuse(self, None))
                Err(TypeMismatch::InOtherBrackets { binder, binds }.at(at))
                expected,
                expected: self.show(cx, ty),
                Goal {
                if let Some(binds) = self.binder_sort(ty) {
                if let Some(binds) = sort.binder() {
                if let Some(domain_is) = self.binder_sort(dom) {
                if let Text::Lam(binders, body) = self.tree[l.body] {
                if self.m.blocker(head).is_some() {
                if sort.binder().is_some() {
                inner = self.bind(inner, Called::Var(x), dom.val).0;
                known,
                known: None,
                LamBinder::Implicit(label, _) => {
                LamBinder::Pattern(..) => {
                LamBinder::Typed(_, a) => {
                LamBinder::Typed(xs, a) if matches!(self.tree[a], Text::I) => {
                LamBinder::Var(x) => (x, 1),
                let (a, sort) = self.type_of_a_value(cx, ty, true)?;
                let (binder, binds) = (implicit_thing(found), true);
                let (dom, sort) = self.type_of_group(inner, a, &mut known)?;
                let (v, ty) = self.synth(value, val, true)?;
                let (whole, ty) = self.unwrapped(cx, at, Out { tm, ..part.whole }, part.ty)?;
                let at = self.first_name(pat);
                let at = self.tree.at(l.e);
                let blank = antt_tree::made::Hovered::Token(self.tree.pat_at(part.pat));
                let go = move |el: &mut El, when| match when {
                let head = self.m.former(ty);
                let here = self
                let it = CannotInfer::ImplicitBinderAnswersNothing { written };
                let l = Lam {
                let l = Lam {
                let l = self.level_blank(at, LevelOrigin::Written);
                let on = self.m.blocker(head);
                let part = Part {
                let part = Part {
                let parts = self.parts_of(cx, pat, whole, ty, at)?;
                let past = |no| match self.past_a_no(cx, a.val, &no) {
                let tm = self.m.out().var(0);
                let types = self.tree[l.binders].iter().filter_map(written);
                let v = self.check(value, val, Goal::wanted(a.val));
                let value = self.for_a_value(value, a.val);
                let whole = Out {
                let written = Thing::Label(label.label.name, label.instance);
                let written = Thing::Label(label.label.name, label.instance);
                let written = |b: &LamBinder| match *b {
                Ok(None)
                Pat::Record { parts, .. } if !parts.is_empty() => self.tree[parts][0].1,
                Pat::Tuple(_) => (AtBinder::TuplePattern, self.tree.at(l.e)),
                Pat::Tuple(parts) => self.tree[parts][0],
                Pat::Var(x) => return self.tree[x].at,
                reason,
                return Err(ExpectedFunctionType::LambdaBindsTooFewDimensions {
                return Err(it.at(label.label.at));
                return Err(match tuple {
                return no_type();
                return Ok(out);
                return self.insert(cx, l.e, it, goal, &mut |el, cx, g| el.lam(cx, l, g));
                return self.take_apart(cx, todo, (at, spoke), then);
                return self.wait(cx, goal.ty, at, Until::Head(pi), Speaks::Refuses, go);
                self.binders_passed_over(cx, phi, [l.body, l.e], Dead::Binders, types);
                self.check_form(cx, e, goal)
                self.hover_name(cx, blank, part.ty);
                self.m.universe_at(l)
                self.take_apart(inner, vec![part], (at, false), Then::Lam(l, goal))?
                self.take_apart(inner, vec![part], (self.tree.at(e), false), then(body))
                self.tree.at(e),
                self.tree[x].at,
                self.type_that_waits(cx, at, on)
                Some(n) if when == When::Last && !refine_to_product(el, head, n, at)? => {
                todo.extend(parts.into_iter().rev());
                undetermined: told::blank(b),
                var,
                var: 0,
                }
                }
                }
                }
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
                };
                };
                };
                };
                };
                };
                };
                };
            && !self.now.can_wait_for(undetermined.0)
            && let site = Site::new(cx, at, Late::Types)
            && self.asked_at(site, |el| refine_to_product(el, head, n, at))?
            &mut |el, cx, goal| el.lam(cx, l, goal),
            &names,
            (
            (cx, Vec::new(), tree[binders].to_vec(), body);
            (None, LamBinder::Implicit(label, _)) => {
            (Some(it), _) => {
            (Some(it), LamBinder::Implicit(label, _)) if self.answers(label, it, goal.ahead)? => {}
            )
            )
            ));
            .at(at)
            [written.val, dom],
            _ => Called::Hint(Name(0)),
            _ => None,
            _ => Ok((out, Sort::Pre)),
            _ => return Err(self.no_function_type(cx, l, goal.ty)),
            _ => self.insert(cx, e, it, goal, &mut |el, cx, goal| el.check(cx, e, goal)),
            _ => self.lam(inner, l, goal)?.tm,
            _ => {
            _ => {}
            _ if self.m.blocker(pi).is_some() => {
            _ if self.places(ahead).flatten().any(fits) => Ok(fits(it)),
            ahead: self.place(goal.ahead).1,
            all.extend(&tree[more]);
            binder_at(dom),
            body = further;
            body = self.m.out().let_in(Name(0), a, x, body);
            body.tm,
            called
            Called::Hint(name)
            cx,
            cx,
            el.meets_the_domain(cx, a, dom, known)
            el.now.annotates = true;
            el.same_types(cx, at, [found, ty], false, of_a_term)
            Err(ExpectedType::LetBindsABinderSort { binds, annotated }.at(at))
            faces: self.carry(goal.faces, Carried::At(x)),
            false => Lam { var, bound, ..self },
            false => self.with_ambient(cx, |it| it.in_a_value = true),
            false,
            for &x in &self.tree[xs] {
            Goal { ty, ..goal },
            goal,
            if let Some(out) = self.enter_by(cx, e, goal, &mut |el, cx, g| el.lam(cx, l, g))? {
            if let Some(phi) = phi {
            if let Some(undetermined) = el.stuck_on(head) {
            inner = self.a_candidate(inner, cx.depth());
            inner = self.define(inner, Called::Hint(Name(0)), a.val, x);
            it.name,
            l = l.next(group);
            Lam {
            LamBinder::Pattern(_, a) => (Called::Hint(Name(0)), a, 1),
            LamBinder::Pattern(p, _) => match self.tree[p] {
            LamBinder::Pattern(pat, _) => {
            LamBinder::Typed(xs, _) => name(self.tree[xs][l.var]),
            LamBinder::Typed(xs, a) => (Called::Var(self.tree[xs][l.var]), Some(a), xs.len()),
            LamBinder::Var(x) | LamBinder::Implicit(_, x) => (Called::Var(x), None, 1),
            LamBinder::Var(x) | LamBinder::Implicit(_, x) => name(x),
            let (a, x) = (self.weaken(a.tm, cx, bound), self.m.out().var(0));
            let (expected, actual) = (el.show(cx, dom), el.show_tm(cx, written.tm));
            let (LamBinder::Typed(xs, a), mut known) = (binder, None) else {
            let (out, found) = el.take_apart(cx, todo, (at, spoke || when == When::Last), then)?;
            let (x, group) = match binder {
            let dom = self.m.pi_dom(ty);
            let e = if phi.is_some() { l.body } else { l.e };
            let head = el.m.former(head);
            let later = read
            let phi = self.partial(ty);
            let Some(&binder) = self.tree[l.binders].first() else {
            let ty = self.m.open(goal.ty);
            let x = self.m.fresh_variable(level, dom).1;
            match refines {
            Name(0) => self.m.terms.binder(self.m.text_in(pi)),
            names.push(Called::Var(x));
            None => ExpectedFunctionType::LambdaAtNoFunctionType {
            None => None,
            None => {
            None => {
            None,
            Out::term(self.mk(antt_values::Node::The(ty, tm))),
            p = match self.tree[p] {
            pat => {
            Pat::Blank => {
            Pat::Tuple(parts) => Some(parts.len() as u32),
            Pat::Var(_) | Pat::Blank => self.go_on_with(inner, then(body)),
            Pat::Var(x) => Called::Var(x),
            Pat::Var(x) => Called::Var(x),
            refuse,
            return Err(CannotInfer::PatternOfARecordAtAnOpenType { undetermined }.at(at));
            return Err(Finding::internal(
            return Err(first.and_also(later));
            return Err(TypeMismatch::BinderAnnotatedAsAProof.at(at));
            return if written.val == dom {
            return no_type();
            return Ok(Some(written));
            return self.check(cx, l.body, goal);
            return self.go_on_with(cx, then);
            return self.meets_the_domain(cx, a, dom, known);
            return self.take_apart(cx, todo, (at, true), then);
            return true;
            self.a_pattern_binds(x, part.ty, [false; 2]);
            self.binder_name(called),
            self.define(cx, called, a.val, v.val),
            self.eval(cx, ty),
            self.mark_read(body);
            self.serves_another(first);
            self.settle()?;
            Site::new(cx, at, late),
            Some(a) => self.annotation(cx, (a, l.var + 1 < names), dom, &mut l.known)?,
            Some(b) => ExpectedFunctionType::LambdaAtAnOpenType {
            Some(found) => {
            Some(ty) => {
            Speaks::OfItsType
            Speaks::Refuses
            Text::Elim { subject: None, .. } if !self.is_bound_outside(cx, goal) => {
            Text::Lam(..) => self.check_form(cx, e, goal),
            Then::Check(
            Then::Check(e, goal) => (self.check(cx, e, goal)?, goal.ty),
            Then::Lam(_, goal) | Then::Check(_, goal) => goal.ty,
            Then::Lam(l, goal) => (self.lam(cx, l, goal)?, goal.ty),
            Then::Synth(..) => {
            Then::Synth(e, want) => self.synth(cx, e, want)?,
            Then::Type(_) => {
            Then::Type(e) => match self.type_or_pretype(cx, e)? {
            true => cx,
            true => Lam {
            ty = self.m.former(ty);
            ty = self.m.pi_cod(ty, x);
            ty: self.m.pi_cod(pi, x),
            TypeMismatch::AnnotationAgainstTheDomain {
            unreachable!()
            View::Ext(n, ..) => return self.lam_into_cube(cx, l, (n, pi), goal),
            View::Pi(..) => {}
            View::Type(l) => Ok((out, Sort::Kan(l))),
            want: false,
            what,
            written => written,
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (a, shared): (TmId, bool),
        (at, spoke): (Place, bool),
        (at, spoke): (Place, bool),
        (binders.iter().rev()).fold(t, |t, &(x, a)| self.m.out().lam(x, binder_at(a), t))
        (self.now.began, self.now.inside) = (began, outer);
        )
        )
        ))
        )))
        );
        )?;
        .at(at)
        // (an entry of a tactic's list says nothing of its type: its refusal need not end the declaration)
        // (no blank could stand for what is synthesized, if that is a pretype)
        // (the comparison with the domain may wake the calls that wait in the annotation, for all names that share it)
        _ => Binder::Term,
        a: (TmId, bool),
        binders: List<LamBinder>,
        binders: List<LamBinder>,
        body: TmId,
        body: TmId,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        dom: Val,
        dom: Val,
        e: TmId,
        e: TmId,
        false => Thing::Implicit(told::sym(it.name)),
        for binder in all {
        for level in cx.depth()..cx.depth() + run {
        found
        Goal {
        goal: Goal,
        head: Val,
        if !matches!(self.m.view(pi), View::Pi(..)) {
        if it.instance {
        if l.bound > 0 {
        if let (None, Then::Synth(..), Some(undetermined)) = (tuple, then, self.stuck_on(head))
        if let (Some(n), Then::Synth(..), 0) = (refines, then, self.now.around)
        if let (true, Some((Some(_), first, _))) = (shared, *known) {
        if let Called::Var(x) = called {
        if let Some(a) = kept {
        if let Some(a) = kept {
        if let Some(first) = first {
        if run.clone().any(|it| it.instance) {
        if self.binder_sort(cod).is_some() {
        if self.now.around > 0 || self.now.inside {
        if sort == Sort::Proof {
        if sort.binder().is_some() {
        if stays {
        known: &mut Known,
        known: &mut Known,
        let (a, v) = match ty {
        let (at, (written, sort)) = (self.tree.at(a), read?);
        let (binder, at) = match self.tree[l.binders][0] {
        let (bound, var) = (self.bound + 1, self.var + 1);
        let (bound, x) = self.bind(cx, Called::Hint(Name(0)), dom);
        let (bound, x) = self.bind_shown(cx, called, name, dom);
        let (called, written, names) = match binder {
        let (dom, x) = (self.quote(cx, dom), self.m.out().var(0));
        let (goal, l) = (self.past_binder(pi, x, goal), l.next(names));
        let (late, stays) = (Late::Types, !self.ambient(cx).declared_type);
        let (mut first, mark) = (None, self.mark());
        let (mut inner, mut doms, mut all, mut body) =
        let (mut inner, x) = self.bind(cx, Called::Hint(it.name), dom);
        let (name, at) = (self.name(label.label.name), label.label.at);
        let (name, inner) = (
        let (out, found) = read?;
        let (out, found) = self.take_apart(inner, todo, (at, spoke), then)?;
        let (out, sort) = found?;
        let (t, cod) = self.synth(inner, body, false)?;
        let (tree, of) = (self.tree, CheckedOnly::Lambda);
        let (var, known, bound) = (0, None, 0);
        let (whole, mut names) = (self.tree.at(l.e), Vec::new());
        let [inside, further] = [bound, held].map(|to| self.weaken(written.tm, cx, to));
        let a = self.quote_or_name(cx, part.ty, Val::NONE, at);
        let began = self.now.began;
        let body = read(self, inner, goal)?;
        let called = if let Called::Hint(_) = called {
        let called = match self.tree[part.pat] {
        let called = match self.tree[pat] {
        let cod = self.quote(inner, cod);
        let cx = self.before_the_place(cx, goal.ahead, it.name);
        let cx = self.before_the_place(cx, goal.ahead, self.m.terms.binder(self.m.text_in(pi)));
        let cx = self.for_a_lambda(cx, goal.ty);
        let dom = self.m.pi_dom(pi);
        let dom = self.m.pi_dom(pi);
        let fits = |it: Implicit| (it.name, it.instance) == (name, label.instance);
        let found = self.let_in(cx, e, Then::Type);
        let found = self.let_in(cx, e, |body| Then::Synth(body, want));
        let go_on = move |el: &mut El, when| {
        let goal = self.past_binder(pi, x, goal);
        let head = self.m.former(ty);
        let held = self.define(bound, Called::Hint(Name(0)), written.val, x);
        let held = self.m.out().let_in(Name(0), inside, x, further);
        let inner = self.define(cx, called, part.ty, part.whole.val);
        let kept = match written {
        let mut body = match binder {
        let mut inner = bound;
        let mut run = self.places(ahead).map_while(|it| it);
        let mut ty = self.m.former(goal.ty);
        let name = match self.binder_name(called) {
        let name = self.binder_name(called);
        let name = |x| {
        let no_type = || Err(CannotInfer::NoTypeIsKnownHere { of }.at(tree.at(e)));
        let out = self.wait(cx, ty, at, Until::Head(head), speaks, move |el, when| {
        let outer = std::mem::replace(&mut self.now.in_a_let, true);
        let outer = std::mem::replace(&mut self.now.inside, true);
        let pi = self.m.former(goal.ty);
        let pi = self.m.former(goal.ty);
        let question = self.m.out().pi(Name(0), dom, held);
        let read = match self.tree[pat] {
        let read = self.type_of_group(cx, a, known);
        let refines = tuple.filter(|_| !self.in_an_entry(cx));
        let refuse = |binds, annotated, at| {
        let refuse = |el: &mut Self, reason| {
        let run = run.count() as u32;
        let run = self.places(goal.ahead).map_while(|it| it);
        let Some(&binder) = self.tree[l.binders].first() else {
        let Some(part) = todo.pop() else {
        let speaks = if refines.is_some() || spoke {
        let Text::Let { pat, ty, val, body } = self.tree[e] else {
        let then = |body| {
        let tm = (doms.iter().rev()).fold(t.tm, |t, &(x, _)| self.m.out().lam(x, Binder::Term, t));
        let tm = self.m.out().let_in(name, a, tm, out.tm);
        let tm = self.m.out().let_in(name, a.tm, v.tm, out.tm);
        let tm = self.weaken(part.whole.tm, part.cx, cx);
        let tuple = match self.tree[todo[todo.len() - 1].pat] {
        let ty = (doms.iter().rev()).fold(cod, |b, &(x, a)| self.m.out().pi(x, a, b));
        let ty = match then {
        let value = match self.ambient(cx).in_a_value {
        let what = (Meets::LambdasBody, self.tree.at(l.body), u32::MAX);
        loop {
        match (self.place(goal.ahead).0, binder) {
        match run.find(|it| it.name == name) {
        match self.m.blocker(head) {
        match self.m.view(pi) {
        match self.m.view(sort) {
        match self.tree[e] {
        match var == names {
        matches!(self.m.view(ty), View::Pi(dom, _) if matches!(self.m.node(dom), crate::Node::PrfSort(_)))
        mut todo: Vec<Part>,
        Ok((
        Ok((Out { tm, ..out }, found))
        Ok((Out { tm, ..out }, found))
        Ok((out, ty))
        Ok(match then {
        Ok(None)
        Ok(Out::term(self.m.out().lam(
        Ok(Out::term(self.m.out().lam(name, binder_at(dom), body)))
        Ok(self.let_in(cx, e, then)?.0)
        self.as_written(inner, None, tm);
        self.as_written(inner, ty.map(|_| a.tm), v.tm);
        self.determined_if_it_lists_arguments(e, mark)?;
        self.lam(
        self.m.deeper();
        self.m.deeper();
        self.note_written_let(inner, antt_values::At { tm: v.tm, cx: cx.k });
        self.now.annotates = false;
        self.now.began.get_or_insert(0);
        self.now.in_a_let = outer;
        self.of_cube(
        self.owe_type(cx, question, at);
        self.part_ends(mark, false)?;
        self.same(
        self.until_it_ends(|el| {
        then: Then,
        then: Then,
        todo: Vec<Part>,
        true => Thing::Instance(told::sym(it.name)),
        Val::COF_SORT => Binder::Cof,
        Val::INTERVAL => Binder::Dim,
        while let Text::Lam(more, further) = tree[body] {
        while names.len() < n as usize {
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
        } else {
        } else {
        })
        })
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
    ) -> Res<(Out, Val)> {
    ) -> Res<(Out, Val)> {
    ) -> Res<(Out, Val)> {
    ) -> Res<Option<Out>> {
    ) -> Res<Option<Out>> {
    ) -> Res<Out> {
    /// (s4 §4.4).
    /// `e` at a goal whose next place is an implicit one of the signature (s4 §4.11)
    /// `shared`: the annotation `a` serves more names than one.
    /// `spoke`: the pattern has had a last word, so what is left of it is heard first.
    /// A `let` against a type (s4 §4.2).
    /// A λ against a type (s4 §4.4).
    /// A λ that the text does not write.
    /// A λ whose binders all have types, and its type (s4 §4.4).
    /// Among the implicit places that are next is an instance, or behind them stands `[φ]`.
    /// Binds the names of the patterns, the last of the list first, each as a `let` of its projection (s4 §4.4, §4.6).
    /// Compares the type written on a binder, perhaps for later names too, with the domain. Returns that type if it stays in the term
    /// of the first binder's names
    /// The term `t` under these names and types, the outermost first.
    /// The term, and its type; of a type, its universe, or `STAR` for a pretype.
    /// Under the Π `pi`, at the variable `x`.
    /// Whether `{x}` binds this place. If not, it must name a later one.
    binders: List<LamBinder>,
    body: TmId,
    bound: u32,
    CannotInfer, ExpectedFunctionType, ExpectedType, LevelOrigin, Meets, Thing, TypeMismatch,
    Check(TmId, Goal),
    e: TmId,
    fn annotation(
    fn answers(&mut self, label: ArgLabel, it: Implicit, ahead: u32) -> Res<bool> {
    fn first_name(&self, mut p: PatId) -> Place {
    fn go_on_with(&mut self, cx: Cx, then: Then) -> Res<(Out, Val)> {
    fn is_bound_outside(&mut self, cx: Cx, goal: Goal) -> bool {
    fn lam(&mut self, cx: Cx, mut l: Lam, goal: Goal) -> Res<Out> {
    fn lam_into_cube(&mut self, cx: Cx, mut l: Lam, (n, ty): (u32, Val), goal: Goal) -> Res<Out> {
    fn let_in(&mut self, cx: Cx, e: TmId, then: impl FnOnce(TmId) -> Then) -> Res<(Out, Val)> {
    fn meets_the_domain(
    fn next(self, names: usize) -> Lam {
    fn no_function_type(&mut self, cx: Cx, l: Lam, ty: Val) -> Finding {
    fn pattern_waits(
    fn take_apart(
    known: Known,
    Lam(Lam, Goal),
    match dom {
    match it.instance {
    pub cx: Cx,
    pub fn check_ahead(&mut self, cx: Cx, e: TmId, it: Implicit, goal: Goal) -> Res<Out> {
    pub fn check_lam(
    pub fn check_let(&mut self, cx: Cx, e: TmId, goal: Goal) -> Res<Out> {
    pub fn insert(&mut self, cx: Cx, e: TmId, it: Implicit, goal: Goal, read: Read) -> Res<Out> {
    pub fn lams(&mut self, binders: &[(Name, Val)], t: Tm) -> Tm {
    pub fn past_binder(&mut self, pi: Val, x: Val, goal: Goal) -> Goal {
    pub fn synth_lam(
    pub fn synth_let(&mut self, cx: Cx, e: TmId, want: bool) -> Res<(Out, Val)> {
    pub fn type_let(&mut self, cx: Cx, e: TmId) -> Res<(Out, Sort)> {
    pub pat: PatId,
    pub ty: Val,
    pub whole: Out,
    Synth(TmId, bool),
    Type(TmId),
    var: usize,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! λ, `let`, and the patterns that they bind (s4 §4.2, §4.4, §4.11).
/// A pattern, and what it takes apart: a term with its value, the term's context and its type.
/// A λ, from one of its binders on.
/// The binder that a domain asks of a λ.
/// What is read when a pattern's names are bound.
enum Then {
impl El<'_, '_> {
impl Lam {
pub fn binder_at(dom: Val) -> Binder {
pub fn implicit_thing(it: Implicit) -> Thing {
pub struct Part {
struct Lam {
use antt_tree::finding::parts::{AtBinder, CheckedOnly};
use antt_tree::finding::{
use antt_tree::made::Dead;
use antt_tree::syntax::{ArgLabel, LamBinder, List, Pat, PatId, Tm as Text, TmId};
use antt_tree::{Finding, Place};
use antt_values::{Binder, Name, Tm, Val, View};
use crate::face::{Carried, Read};
use crate::former::Known;
use crate::rules::of_a_term;
use crate::skeleton::Implicit;
use crate::unify::refine_to_product;
use crate::wait::{Late, Site, Speaks, Until, When};
use crate::{Called, Cx, El, Goal, Out, Res, Sort, told};
}
}
}
}
}
}
}
};
