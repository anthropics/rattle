














































































                            at
                            decl: g,
                            fields: std::mem::take(&mut self.told.fields_opened),
                            self.origin(b).at
                            self.waits_for(b)?.first().copied()
                            ty,
                            value: value.tm,
                        "the definition that antt made for a blank's value differs from the value",
                        && let Some(ty) = self.uncounted(|el| el.quote(cx, ty))
                        .about(open))
                        .any(|&it| terms.var(it).is_some_and(|x| !named.contains(&x))),
                        .at(at)
                        .filter_map(blank)
                        .into_iter()
                        .map_or(on, On::Blank);
                        .max()
                        .tm)
                        .wait(cx, goal, at, Until::Solved(on), Speaks::Never, go)?
                        _ => None,
                        at,
                        cx = self.mark_cx(cx, line);
                        el.body(inside, g, goal, &whole).map(Out::term)
                        el.lift_helper(cx, g, whole, [ty, tm], mark).map(Out::term)
                        function,
                        if let On::Blank(b) = on {
                        let line = antt_tree::finding::Mark::Opened {
                        mentions,
                        On::Blank(b) => el.role(b) == Blanks::Free,
                        On::Blank(b) => Some(b),
                        On::Blank(b) if self.role(b) == Blanks::StandIn => {
                        On::Level(_) => None,
                        On::Level(p) => matches!(el.level_origin(p).1, LevelOrigin::Written),
                        outer,
                        return Err(no);
                        self.m.stays_a_name(b);
                        told::meta(on),
                        }
                        } else {
                        },
                        };
                    && match on {
                    &it,
                    (self.m).hold_always(values::hold::Held::Solved(cx.depth(), all));
                    (self.m).hold_closed((cx.k.env, cx.depth()), [body, tm, ty], &args);
                    (self.told.determined).extend((!how.is_empty()).then_some((g, how)));
                    ));
                    );
                    .tm
                    // (of several blanks the last that was made: it is as a rule the one that is written)
                    [empty].into_iter().chain(under).find_map(sort)
                    _ => self.mk(Node::Eq(x, value)),
                    continue;
                    early.extend(named.map(|x| l - 1 - x));
                    Err(CannotInfer::NotDeterminedByTheWhereBlock { function, open }
                    found.map(|t| (t, cx))
                    if found.is_none() {
                    if let Some(no) = self.a_call_waits(&all) {
                    if self.tells()
                    it.binders.len() + usize::from(kind == Entry::Fixed),
                    kind = Entry::Let;
                    l => c.keeps(l),
                    l,
                    let (open, at) = (
                    let (value, ty) = self.opened_value(cx, g)?;
                    let all = [kept, tm, ty].map(|t| self.later(cx, t));
                    let behind = |on: &On| match *on {
                    let blank = |it| match self.cause_of(it) {
                    let found = CannotInfer::TypeOfAWhereFunctionMentionsSomethingOpen {
                    let found = self.computed_reading(cx, v, ty).ok();
                    let go = move |el: &mut El, _| {
                    let goal = self.eval(cx, ty);
                    let here = m.instantiate(inner, with);
                    let how = self.determined_signature(cx, g, ty, &places, 0)?;
                    let l = self.m.level_nat(n);
                    let mentions = told::meta(on.expect("itself"));
                    let mut all = Vec::new();
                    let named = [ty].into_iter().chain(value).flat_map(|t| self.free_in(t));
                    let on = all
                    let on = std::iter::successors(Some(on), behind).take(8).last();
                    let outer = Thing::Decl(self.tree.root());
                    no
                    no.aside(Aside::WasKept(at))
                    Node::Top => x,
                    Ok(self
                    return Err(Finding::internal(
                    return Err(found.at(self.tree.at(written)));
                    self.all_open(tm, &mut all);
                    self.guarded(cx, goal, at, |el| {
                    self.mk(Node::Type(l))
                    self.owe_type(cx, ty, self.tree.at(written));
                    Some(in_place(m, here))
                    Some(it.1)
                    t,
                    u32::MAX => (c.args.iter())
                    value
                    {
                    }
                    }
                    }
                    }
                    })?
                    };
                    };
                    };
                    };
                !el.born_before(mark, on)
                "this text was left out of the term, and the kernel did not check it",
                && !(here.in_a_form || self.lifts.for_a_twin);
                && found
                && let Ok(k) = levels.binary_search_by(|it| l.cmp(it))
                && let Some((cx, values::Sort::Kan(level))) =
                && names[k].is_none()
                &Vec::from_iter(ty.into_iter().chain([tm])),
                (&[], &[]),
                (it.binders).push((psi, self.mk(Node::PrfSort(phi)), None));
                (it.in_where, it.calls, it.case_outside, it.reading) = outer
                (it.in_where, it.case_outside, it.reading) = (true, it.case, reading)
                (k, x) = m.assume(k, dom);
                (names[k], left) = (Some(name), left - 1);
                (Some(_), Some(&At { tm, cx })) => Some((self.computed_in(tm, named, read), cx)),
                (Some(v), None) if !guard => {
                (v, ty) = (m.app(v, x), m.pi_cod(ty, x));
                )
                .filter(|&it| self.free_in(it) != self.free_in(ty))
                .flatten()
                .is_some_and(|&l| to as u32 - 1 - l == x)
                .m
                .m
                .push((name, ty, value.filter(|_| kind == Entry::Let)));
                .renamed(t, [from, to as u32], &|l| c.to.get(&l).copied()))
                .type_text(self.m.terms.def(head).expect("a definition").0);
                0 => self.text_ends(mark)?,
                _ => it.args.push(self.m.out().var(depth - 1 - l)),
                _ => None,
                _ => None,
                _ => None,
                _ => self.closed_reading(outer, of, false)?,
                _ => self.horizon(mark, Ends::ForNow)?,
                _ => {
                _ => {
                _ if !m.terms.hole(t) => Some(t),
                _ if computed => self.computed_reading(outer, of, Val::NONE)?,
                _ if let Some(it) = given.iter().find(|it| it.0 == l) => {
                _ if read.contains_key(&b) => None,
                About::Dropped,
                at,
                break;
                break;
                break;
                continue;
                continue;
                continue;
                cx,
                DeclKind::Function { .. } => cx = self.where_function(cx, g, members)?,
                dom = m.pi_dom(ty);
                Entry::Dead => return Err(Unclosed::Dead(l)),
                Entry::Let => {}
                Entry::Let if computed => Some(self.computed_reading(outer, value, of)?),
                Entry::Let | Entry::Fixed => Some(self.closed_reading(outer, value, false)?),
                Entry::Proof => it.args.push(star),
                Entry::Var | Entry::Proof if !in_order => self.closed_reading(outer, of, true)?,
                Err(Unclosed::Open(_))
                false => last(it.0.0, it.0.1),
                false => self.unread(|el| el.body(inside, g, goal, &whole))?,
                found.push((k, t, body));
                if !late(l, kind) || early.contains(&l) {
                if !self.m.conv(cx.depth() as usize, ty, named, written) {
                if c.is_ok_and(|c| short[from..to].iter().any(|it| lacks(it, &c))) {
                if kept {
                it.1 += 1;
                it.args.push(star);
                it.at,
                kind = Entry::Var;
                l < cx.depth() && self.m.terms.mentions(whole, cx.index(l), cx.index(l) + 1)
                let (dom, x);
                let (its, value) = (self.eval(cx, ty), self.later(cx, tm));
                let (x, value) = (self.m.out().var(0), value.expect("its value"));
                let [named, written] = [call, whole].map(|t| self.eval(cx, t));
                let [zero, one] = [0, 1].map(|n| {
                let argument = Thing::Bare(told::sym(self.names_at(cx, &[level])[0]));
                let binder = self.binder_for(a);
                let body = self.m.body_text(d, values::Held::NONE).expect("a body");
                let c = self.closing(cx, &[], &[stated, whole], false);
                let d = terms.def(lifts.heads[k]).expect("a definition").0;
                let found = self.lift_shared(cx, universe, short, at)?;
                let lacks = |&(_, l): &(_, u32), c: &Closing| match l {
                let named = self.free_in(whole);
                let phi = match self.m.node(value) {
                let rest = self.without_helpers(ty);
                let terms = self.m.terms;
                let tm = self.m.term_for(cx.k, its, value);
                let ty = self.m.out().pi(Name(0), ty, one);
                let universe = self.mk(Node::Type(level));
                Made::Again(k).below(&name)
                name.clone()
                named.extend(found.map(|it| (t, it)));
                Node::Moved(inner, with) => {
                Node::Pi(..) | Node::RecTy(..) | Node::Data(..) | Node::Record(..)
                None
                None => ty,
                None => {
                None if !open.is_empty() => {}
                NotYetSupported::MentionsAnArgumentNotShared { argument }.at(at)
                Ok(self.mk(Node::The(ty, tm)))
                on => {
                on @ On::Level(_) if self.born_before(mark, on) => {
                Question::Has(ty, self.m.out().lam(Name(0), values::Binder::Term, zero))
                return Err(CannotInfer::NotDeterminedByTheOpenedValue { open }.at(at));
                return it.0;
                return m.terms.weight(t).into();
                return Ok(Err(Unclosed::Open(on)));
                return Some(b);
                return Some(lifts.helpers[*places.next()? as usize - 1].1);
                self.all_open(rest, &mut open);
                self.all_open(ty, &mut open);
                self.closing(it.cx, &[], &terms, true),
                self.lifts.heads.len(),
                self.lifts.lines.len(),
                self.lifts.names.len(),
                self.lifts.solutions.len(),
                self.lifts.solutions.push((b, term));
                self.m.out().lam(x, binder, t)
                self.m.respell(b, At { tm: call, cx: cx.k });
                self.moved(
                Some(&(_, [_, body])) if self.m.terms.lams(body).0 as usize >= args.len() => {
                Some(b)
                Some(on) => {
                Some(value) => {
                terms.node(terms.app(t).map_or(t, |it| it.0)),
                true => Default::default(),
                true => {
                ty = m.force(ty);
                values::view::within(self, |el| el.m, FOR_A_TWIN, |el| el.all_computed(k, v, ty))?
                wanted.extend(self.free_in(t).into_iter().map(|x| l - 1 - x));
                work.extend((all && seen.insert(body)).then_some(body));
                work.extend(terms.kids(t).map(|it| it.0).filter(|&it| seen.insert(it)));
                |&l: &u32| matches!(self.m.entry_at(cx.k, l), Entry::Proof | Entry::Fixed);
                }
                }
                }
                }
                }
                }
                }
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
                });
                };
                };
            !el.m.terms.hole(t) && el.m.terms.loose(t) == 0
            !matches!(
            && !c.args.is_empty()
            && !seen.contains(&first)
            && (self.mode.ask == Ask::UpToTheOpen || self.tree[block].iter().any(opens_it));
            && let Some(&[first, ..]) = self.waits_for(b).as_deref()
            && matches!(self.tree[written], Text::Blank)
            && self.group_holds(crate::text::UNFOLD);
            &[]
            (!open.iter().any(hole)).then_some(())?;
            (by.closed_too, by.stamp, by.anywhere) = (true, self.m.stamp(), 0);
            (it.binders).push((psi, self.mk(Node::PrfSort(phi)), None));
            (origin.role == Blanks::Free || named) && !here.declared_type
            (self.lifts.called.len() as u64) << 32 | through as u64,
            (self.lifts.repetitions.get_mut(&name)).map(Vec::pop);
            (self.m).hold_closed((c.env, c.depth), [closed, t, ty], &c.args);
            (self.quote(cx, ty), out.tm)
            (ty, tm)
            )
            )
            )),
            );
            ..values::Ren::own(k)
            .any(|x| c.to[&(c.depth - 1 - x)] as usize >= bound);
            .binders
            .chain(far.iter().copied())
            .collect()
            .collect();
            .count();
            .expect("it is closed over all that it names"),
            .filter(|_| role == Role::Shared);
            .filter(|_| self.nothing_open() && self.holes_met() == 0)
            .first()
            .free_in(t)
            .get(&[ty, tm])
            .into_iter()
            .iter()
            .lifts
            .lifts
            .map(|(k, node, _)| (node, self.lifts.heads[k]))
            .map_err(|no| {
            .map_or(Ok(t), |on| Err(Unclosed::Open(on)))
            .map_or(Ok(t), |on| Err(Unclosed::Open(on)))
            .owed
            .parts
            .rev()
            .take_while(|it| it.2.is_some())
            // (a `let` that a binder's type still names keeps its place)
            // (a reading up to a later line has the function without its own)
            // (a type that was found stands behind a blank that only names it)
            // (beside a hole it may be computed with before the kernel has seen it)
            // (it takes what the value of its type names, and no `let`)
            // (its name may ask for no more than each of its places gives)
            // (nor is that named which would stay folded to whoever opens the body)
            // (what holds a recursive call as it is written stays where the function is in scope)
            // A hole in the signature answers for no blank of the signature, but in an argument that an earlier function drops.
            0
            1 + self.lifts.heads.len()
            [a, b] => Question::Equal(a, b, ty),
            [called, c.terms[1]].map(|t| m.eval_in(c.env, t))
            [m.along(whole, args, false), m.eval_in(c.env, c.terms[0])]
            [t] => Question::Has(ty, t),
            [ty, tm] = [ty, tm].map(|t| self.with_computed_solutions(cx, t, false));
            ],
            _ => (!m.terms.hole(t)).then_some(t),
            _ => false,
            _ => Finding::internal(at, what),
            _ => None,
            _ => tm,
            _ => {
            all
            all.extend(if let Node::Blank(b) = n {
            all.sort_by_key(|it| match early.contains(&it.0.0) {
            anywhere,
            args: Vec::new(),
            as_it_is: given.is_empty(),
            at,
            at,
            at,
            at_data: true,
            binders,
            binders: Vec::new(),
            bodies.extend([(self.lifts.heads[k], body), (named_by, body)]);
            c.to.get(&(from - 1 - x))
            clauses,
            cx = self.outside_the_clause(cx);
            cx = self.with_ambient(cx, |it| {
            cx = self.with_ambient(cx, |it| {
            cx,
            cx,
            cx,
            cx,
            decl: g,
            DeclKind::Mutual(members) => tree[members].iter().find(has),
            DeclKind::Open { value, .. } => matches!(self.tree[value], Text::Where(it) if it == g),
            depth,
            done.insert(head, typed);
            env: cx.k.env,
            Err(Unclosed::Open(_)) if self.holes_met() > 0 => {
            Err(Unclosed::Open(on)) => match self.cause_of(on) {
            Err(why) => Err(self.not_closed(cx, why, at, |_| unreachable!())),
            Err(why) => return Ok(Err(why)),
            false
            false => (self
            false => (self.m).rewrite(body, &mut |_, it, _| named.get(&it).copied()),
            false => cx,
            false => self.all_computed(k, v, ty),
            false => self.lifts_back_to(mark),
            false => self.m.short_somewhere(),
            false => self.stamp_of_the_computed(self.m.outer(k, 0)),
            for &((l, kind, ty, value), _) in all.iter().rev() {
            for t in [ty].into_iter().chain(value) {
            forms: self.lifts.forms.mark(),
            found.push((l, kind, ty, value));
            if !former || met[&t].1 < 2 || terms.loose(t) > 0 {
            if !open.iter().any(|&on| self.hangs_on_a_hole(on)) {
            if !self.lifts.wheres.contains_key(&d) {
            if **places.peek()? >= first {
            if from < to {
            if k == 1 {
            if kind == Entry::Fixed {
            if kind == Entry::Let && variables(l) {
            if left == 0 {
            if let Named::Level(l) = named
            if let Node::Blank(b) = self.m.node(t) {
            if let Some(&k) = named.or(lifts.written_out.get(&t)) {
            if let Some((open, at)) = self.first_unsolved(mark) {
            if let Some(call) = self.lift_shared(cx, stated, term.tm, at)? {
            if let Some(it) = met.get_mut(&t) {
            if levels.last() == Some(&l) {
            if m.terms.weight(t) < u8::MAX {
            if self.functions_around(cx).iter().any(calls) || self.ends_in_cases(cx, whole, ty) {
            if self.sketch {
            if terms.weight(short) >= 64
            if values::data::any_node(self.m.terms, c.terms[1], &mut Default::default(), gap) {
            it.args.push(star);
            it.binders
            it.to.insert(l, it.binders.len() as u32);
            k.depth.into(),
            k.held().0.into(),
            k.lets = Val::NONE;
            kept,
            kept: !self.nothing_open(),
            kept: kept || !self.nothing_open(),
            last = lifts.helpers[first as usize - 1].0;
            let (cx, ty, guard, value) = (row.cx, row.ty, row.guard, self.m.solution(b));
            let (f, args) = values::data::spine(self.m.terms, kept);
            let (mut early, late) = (Vec::new(), |l, kind| kind == Entry::Let || variables(l));
            let (mut k, mut v, mut ty) = (cx.k, m.eval_in(cx.k.env, t), m.force(ty));
            let (mut kind, outer) = (self.m.entry_at(cx.k, l), self.m.outer(cx.k, l));
            let (names, k, ty, at) = (origin.cx, row.cx, row.ty, origin.at);
            let (of, value) = (self.m.type_at(cx.k, l), self.m.value_at(cx.k, l));
            let (origin, here) = (self.origin(b), self.ambient(self.origin(b).cx));
            let (out, ty) = self.synth(inside, value, false)?;
            let (row, origin) = (self.m.row(b), self.origin(b));
            let (sig, _, places) = self.signature(cx, g)?;
            let (stated, term) = (self.quote(cx, ty), self.m.own_term(b));
            let (terms, lifts) = (self.m.terms, &self.lifts);
            let (whole, args) = (m.eval_in(c.env, ty), m.run_of(&args));
            let [from, to] = [b.0, b.0 + 1].map(|b| short.partition_point(|it| it.0.0 < b));
            let all = parts.fold(1, |n: u64, &it| n.saturating_add(size(m, it, met, order)));
            let all = self.m.read_at(&by, v, ty, k.depth).ok();
            let args = Vec::from_iter(c.args.iter().map(|&t| m.eval_in(c.env, t)));
            let assumed =
            let began = self.mark();
            let body = out(self.m, &bodies, body);
            let body = self.sketch.then(|| [began, self.mark()]);
            let called = m.out().app(tm, &c.args);
            let calls = |&(_, l): &(_, u32)| {
            let cx = self.with_values(names, k);
            let d = self.m.terms.def(f).map(|it| it.0);
            let first = lifts.runs[last as usize - 1];
            let former = matches!(
            let found = self.m.row(b).origin != u32::MAX && self.m.is_a_link(b);
            let function = Thing::Decl(g);
            let gap = |it: Node| matches!(it, Node::The(a, b) if [a, b] == [star; 2]);
            let goal = self.eval(cx, ty);
            let head = self.lifts.heads[k];
            let head = self.m.principal_of(v);
            let here = self.ambient(cx);
            let hole = |&on: &On| matches!(on, On::Blank(b) if self.role(b) == Blanks::Hole);
            let it = match (value, self.lifts.waited.get(&b)) {
            let last = |l, kind| (kind == Entry::Let, variables(l));
            let mut open = Vec::new();
            let mut open = Vec::new();
            let named = (terms.def(t)).and_then(|it| lifts.wheres.get(&it.0).or(part(it.0)));
            let named = origin.role == Blanks::Unknown
            let names = !self.m.terms.hole(ty) && self.m.terms.loose(ty) > 0;
            let outer = (here.in_where, here.calls, here.case_outside, here.reading);
            let owed = |&&on: &&On| own(self, on) || !(self.sketch && self.is_left_to_a_hole(on));
            let own = |el: &Self, on| {
            let part = |d| lifts.called.get(&d).filter(|_| all);
            let parts = m.terms.children(t).iter();
            let phi = self.mk(Node::Sym(p));
            let reading = self.lifts.readings;
            let row = self.m.row(b);
            let short = (self.m).rewrite(t, &mut |_, it, _| named.get(&it).copied());
            let sort = |cx: Cx| Some((cx, self.m.sort_in(cx.k, short).ok()?));
            let star = self.mk(Node::Star);
            let t = el.m.quote_at(k, v, ty);
            let terms = Vec::from_iter(it.ty.into_iter().chain([it.tm]));
            let tm = match self.sketch {
            let ty = match kind {
            let ty = match value
            let ty = self
            let ty = self.computed_ahead(cx, sig.tm);
            let ty = self.m.zonk(cx.k, ty);
            let ty = self.moved(&it, ty, l, it.binders.len());
            let typed = self.mk(Node::The(ty, body));
            let v = m.force(v);
            let value = match kind {
            let value = names.then(|| self.computed_reading(cx.k, goal, Val::NONE).ok());
            let value = self.tree[clauses][0].body;
            let value = value.map(|t| {
            let values::View::Call(d, ..) = self.m.view(head) else {
            let whole = self.m.zonk(cx.k, term.tm);
            levels.push(l);
            list,
            lists: [
            m.meter.probe();
            m.meter.probe();
            m.rewrite(t, &mut |_, it, _| bodies.get(&it).copied())
            m.rewrite(t, &mut |m, t, _| match m.node(t) {
            made: self.told.made.len(),
            match kind {
            match open.iter().find(owed).copied() {
            match self.holes_met() {
            match self.told.made.iter().find(|it| Some(it.0) == d) {
            match self.tree[g].kind {
            mentioned: self.items.mentioned,
            met.insert(t, (all, 1));
            Meta::Blank(b) => (open, self.origin(BlankId(b.0)).at),
            Meta::Level(k) => (open, self.level_origin(FIRST_BLANK + k).0),
            Node::Blank(b) if let Some(&it) = read.get(&b) => Some(m.in_place_of(t, it)),
            None => Ok(()),
            None => self.m.out().pi(x, a, t),
            None if lam => {
            Ok(c) => c,
            Ok(call) => self.check_clauses(cx, &[(g, [call, ty])]).map(|()| call),
            Ok(call) if self.is_not_to_be_admitted() => Ok(call),
            on = first;
            open.sort_by_key(|&on| self.rank_in_words(on));
            order.push(t);
            out(self.m, &bodies, t)
            owed: self.lifts.owed.len(),
            own: self.items.own.len(),
            put: self.looks.mark(),
            read.extend(it.map(|(tm, cx)| (b, At { tm, cx })));
            read: self.lifts.read_in_a_type.len(),
            return Err(DependsOnUnadmitted::WhereFunctionWasNotElaborated { function }.at(at));
            return Err(Unclosed::Open(on));
            return Err(Unclosed::Open(On::Blank(gone)));
            return Ok((out, ty, self.skeleton_of(g)));
            return Ok(body);
            return Ok(self.m.out().app(head, &c.args));
            return Some(t);
            return t;
            return t;
            return t;
            return terms.all_free(t);
            return v;
            return v;
            Role::Where => self.with_types_named(&c.symbols, tm, at)?,
            seen.push(first);
            self.ask_kernel(
            self.eval(cx, written)
            self.horizon(mark, Ends::ALocalSignature)?;
            self.levels_hold(mark)?;
            self.lifts.bodies.extend(body);
            self.lifts.called.insert(d, self.lifts.heads.len());
            self.lifts.parts.insert([ty, tm], self.lifts.heads.len());
            self.lifts.readings += 1;
            self.lifts.wheres.insert(d, self.lifts.heads.len());
            self.lifts.written_out.insert(typed, k);
            self.m.forget_spellings();
            self.m.meter.walk(1);
            self.m.respell(b, term);
            self.m.stays_open(d);
            self.m.stays_open(d);
            self.m.stays_open(self.told.made[k].0);
            self.open_in_value(v, &mut open);
            self.text_ends(mark)?;
            shared: self.lifts.shared,
            skeleton: self.skeleton_of(g),
            Some(it) => Err(Finding::internal(
            Some(value) => self.m.out().let_in(x, a, value, t),
            stamp,
            symbols: symbols.to_vec(),
            t
            t = (self.m.terms.kids(t).map(|it| it.0)).find(|&it| self.m.terms.hole(it))?;
            t = all.map_or(t, |it| self.m.as_computed(it));
            terms,
            terms.far(t).expect("listed")
            through,
            tm,
            tm,
            tm,
            tm: self.lift_helper(cx, g, whole, [ty, tm], mark)?,
            to: Default::default(),
            true => 0,
            true => body,
            true => Default::default(),
            true => self.lifts.owed.truncate(mark.owed),
            true => self.mark_cx(cx, antt_tree::finding::Mark::Helper { decl, call }),
            true => t,
            true => {
            ty,
            ty,
            ty: None,
            ty: Some(ty),
            ty: written,
            Unclosed::Dead(level) => {
            Unclosed::Open(on) => open(told::meta(on)),
            Unclosed::Open(On::Blank(b)) => self.holds_what_is_gone(Ok(b), at),
            Unclosed::Open(On::Level(p)) => self.holds_what_is_gone(Err(p), at),
            unreachable!("a function")
            v
            v = self.m.open(v);
            v = self.m.step(v);
            v.stuck() && m.is_eliminated(v)
            wanted.extend(self.free_in(t).into_iter().map(|x| depth - 1 - x));
            wanted.extend(self.m.cube_levels(cx.k).filter(assumed));
            way,
            while places.next_if(|&&at| at > last).is_some() {}
            while ty.tag() == values::Tag::Pi {
            {
            {
            {
            |on, [from, to]: [Since; 2]| !self.born_before(from, on) && self.born_before(to, on);
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            } else {
            })
            });
            });
            });
            });
            });
            })?;
            },
            };
            };
            };
            };
            };
            };
            };
            };
        !self.helpers_in(t, true).is_empty()
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &self.lifts.helpers
        &self.lifts.owed
        (depth, at): (u32, Place),
        (given, first): (&[(u32, Tm)], &[DefId]),
        (in_order, computed): (bool, bool),
        (it.cx, it.tm, it.ty) = (cx, tm, Some(ty));
        (open.iter()).all(|&on| self.lifts.bodies.iter().any(|&it| within(on, it)))
        (self.cx, self.tm, self.ty, self.at)
        (self.items.withdrawn).extend(self.items.own.drain(mark.own..));
        (self.lifts.places_of.entry(it.decl).or_default()).push(members);
        (self.lifts.repetitions.entry(name.clone()).or_default()).push(k);
        (self.m).audit("a lifted term", c.depth, Val::NONE, both, &[tm, c.terms[1]]);
        (self.m).audit("a lifted type", c.depth, Val::NONE, both, &[ty, c.terms[0]]);
        (self.m.first_in_term(t)).map(|it| it.map_or_else(On::Level, On::Blank))
        (self.told.withdrawn).splice(..0, self.told.made.drain(mark.made..));
        *(self.lifts.stamps.entry(key)).or_insert_with(|| self.m.stamp())
        // (a run up to a later line has the function without its line)
        // (a shared part that names no variable takes no face)
        // (beside a hole no one waits for it)
        // (elsewhere only what it names counts, and whether a twin may hold it)
        // (equal parts are admitted once)
        // (what a form takes turns on shares of the steps)
        // (what an inner mark withdrew may name these)
        // (what names no variable decides no twin's parameters)
        [mut ty, mut tm]: [Tm; 2],
        [ty, tm]: [Tm; 2],
        ];
        about: About,
        about: About,
        all.iter().rev().fold(t, |t, &(x, a, value)| match value {
        all.retain(|&b| named || !self.lifts.solutions.iter().any(|it| it.0 == b));
        all.retain(|&b| {
        all.retain(|it| {
        assert!(!self.m.terms.hole(t), "nothing is open in what is closed");
        at: Place,
        at: Place,
        at: Place,
        closed
        closed
        const FOR_A_TWIN: u64 = 1 << 16;
        const LONG: u64 = if cfg!(antt_all_shared) { 300 } else { 100_000 };
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        else {
        fn in_place(m: &mut values::Machine, t: Tm) -> Tm {
        fn size(m: &mut values::Machine, t: Tm, met: &mut Met, order: &mut Vec<Tm>) -> u64 {
        for &(b, term) in respelled.iter().rev() {
        for &g in &self.tree[members] {
        for &p in symbols {
        for &t in &terms {
        for ((l, kind, ty, value), name) in all {
        for (_, named, name) in self.names_of(cx) {
        for (k, _, body) in self.helpers_in(t, false) {
        for (k, named_by, body) in named {
        for b in all {
        for b in all {
        for k in mark.made..self.told.made.len() {
        for name in self.lifts.names.drain(mark.lists[0]..) {
        for Owed {
        for t in order {
        found
        g: DeclId,
        given: &[(u32, Tm)],
        given: (&[(u32, Tm)], &[DefId]),
        if !(twin || self.infers_by_value(cx) && self.group_holds(crate::text::UNFOLD)) {
        if !in_order {
        if !respelled.is_empty() {
        if !self.sketch && !self.m.terms.hole(kept) {
        if bare {
        if bodies.is_empty() {
        if c.as_it_is {
        if computed && [ty, tm].iter().all(|&t| self.left_open(t).is_none()) {
        if computed || self.ambient(cx).assumed != 0 {
        if done.is_empty() {
        if let Some(&head) = known.and_then(|&k| self.lifts.heads.get(k)) {
        if let Some((d, _)) = self.m.terms.def(head).filter(|_| beside_a_form) {
        if let Some((d, _)) = self.m.terms.def(head).filter(|_| role == Role::Where) {
        if let Some((out, ty)) = self.where_again(cx, g) {
        if let Some(gone) = gone.or_else(|| terms.iter().find_map(|&t| self.given_up_in(t))) {
        if let Some(on) = self.lifts.left_out.filter(|_| self.holes_met() > 0) {
        if let Some(on) = terms.iter().find_map(|&t| self.left_open(t)) {
        if role == Role::Shared {
        if self.lifts.for_a_form {
        if self.lifts.wheres.is_empty() {
        if self.lifts.written_out.is_empty() {
        if self.m.terms.hole(body) || size(self.m, body, &mut met, &mut order) <= LONG {
        if self.sketch && self.m.open_in(v) == values::Open::Terms {
        if terms.flags(t) & FUZZY != 0 {
        if twin && self.m.terms.weight(t) < u8::MAX && !self.is_short(t) {
        if written == t {
        in_order: bool,
        k.lets = Val::NONE;
        k.lets = Val::NONE;
        let (decl, call) = (it.decl, it.tm);
        let (decl, mark) = (self.tree[g], self.mark());
        let (depth, mut wanted) = (cx.depth(), BinaryHeap::new());
        let (empty, terms) = (self.empty_cx(), self.m.terms);
        let (function, at) = (Thing::Decl(g), decl.name.at);
        let (function, at) = (Thing::Decl(g), self.tree[g].name.at);
        let (k, whole) = k.map(|k| (k, named(k))).expect("a free name");
        let (lifts, mut last) = (&self.lifts, self.ambient(cx).members);
        let (list, binders) = (k.env.list.0, self.m.binders_of(k, k.depth).0);
        let (mask, near) = (terms.mask(t), 0..terms.loose(t).min(63));
        let (mut found, mut levels) = (Vec::new(), Vec::new());
        let (mut found, mut work, mut seen) = (Vec::new(), vec![t], values::Set::default());
        let (mut met, mut order) = Default::default();
        let (mut named, mut bodies) = (self.helpers_in(t, true), values::Map::default());
        let (mut names, mut left) = (vec![None; levels.len()], levels.len());
        let (star, psi) = (self.mk(Node::Star), self.m.name("ψ"));
        let (symbols, what) = (self.symbols(cx), "a question that cannot be closed");
        let (t, mut all) = (in_place(self.m, t), Vec::new());
        let (ty, tm) = (self.pi_over(c, c.terms[0]), self.over(c, c.terms[1], true));
        let (ty, tm) = if of_an_open {
        let (val, ty) = (self.m.eval_in(there, it.tm), self.m.eval_in(there, it.ty));
        let (way, stamp) = (values::Way::Normal, self.stamp_of_the_computed(k));
        let alike = |&it: &Tm| it == t || !twin || self.is_short(it) || !self.is_short(t);
        let all = &c.binders[..if named || lam { c.binders.len() } else { bound }];
        let anywhere = match self.group_holds_a_form() {
        let asked = match Vec::from_iter(c.terms[1..].iter().map(|&t| self.lam_over(&c, t)))[..] {
        let before = self.lifts.heads.len();
        let before = self.lifts.repetitions.get(&name).and_then(|it| it.last());
        let beside_a_form = matches!(role, Role::Call | Role::Shared)
        let both = |m: &mut values::Machine| {
        let both = |m: &mut values::Machine| {
        let bound = c.binders.len() - lets;
        let c = c.map_err(|why| match why {
        let c = match self.closing_with(cx, &symbols, &[ty, tm], (false, computed), &|_| false, &[])
        let c = self.closing_with(cx, &symbols, terms, (true, false), &|l| l < depth, given);
        let closed = self.over(c, t, false);
        let closed = self.over(c, t, true);
        let closed = |el: &mut Self| {
        let computed = role == Role::Where || role == Role::Shared && named && open;
        let cx = match self.tells() {
        let DeclKind::Function {
        let far = if mask >> 63 == 1 {
        let first = Vec::from_iter(first.iter().map(|d| self.m.outer_id(d.0).1));
        let form = self.ambient(cx).in_a_form;
        let found = self.lift(cx, Role::Shared, &whole, [ty, tm], at)?.ok();
        let gone = self.m.given_up_met.take();
        let has = |d: &&DeclId| matches!(tree[**d].kind, DeclKind::Function { clauses, .. } if tree[clauses].iter().any(|c| tree[c.wheres].contains(&g)));
        let head = self.put_own(role, whole, ty, Body::Defined(tm), at)?.1;
        let inner = self.with_helper(cx, it);
        let inside = self.with_ambient(cx, |it| it.in_a_value = true);
        let is_new = |it: Node| matches!(it, Node::Def(d, _) if made.iter().any(|it| it.0 == d));
        let it = &mut self.lifts.owed[k];
        let it = Helper {
        let k = (before.map_or(1, |it| it + 1)..).find(|&k| !self.looks.name_taken(&named(k)));
        let kept = self.helper(inner, g).expect("kept").tm;
        let key = [
        let known = self
        let lets = c
        let made = &self.items.own[mark.own..];
        let member = match tree[tree.root()].kind {
        let members = self.lifts.helpers.len() as u32;
        let mut all = self.m.applied_twice(body);
        let mut all = std::mem::take(&mut self.lifts.owed);
        let mut all = Vec::from_iter(found.into_iter().zip(named).rev());
        let mut by = values::Ren {
        let mut done = values::Map::default();
        let mut done = written
        let mut it = Closing {
        let mut named = values::Map::default();
        let mut open = Vec::new();
        let mut places = lifts.places_of.get(&g)?.iter().rev().peekable();
        let mut seen = Vec::new();
        let mut t = self.m.as_computed(t);
        let named = self
        let named = self.infers_by_value(cx) && self.group_holds(crate::text::UNFOLD);
        let named = self.names_at(cx, &levels);
        let named = |k| {
        let none = self.lifts.wheres.is_empty() && self.lifts.called.is_empty();
        let of_an_open = decl.origin == Origin::Generated
        let Ok(t) = self.m.read(&values::Ren::own(cx.k), v) else {
        let open = [ty, tm].iter().any(|&t| self.m.terms.loose(t) > 0);
        let open = open.map(|it| it.map_or_else(On::Level, On::Blank));
        let open = self.m.first_in_term(tm);
        let open = self.unsolved(since).first()?.open;
        let opens_it = |&line: &DeclId| match self.tree[line].kind {
        let out = |m: &mut values::Machine, bodies: &values::Map<Tm, Tm>, t| {
        let outer = self.ambient(cx).members;
        let outer = std::mem::replace(&mut self.lifts.for_a_form, form);
        let plain = plain.filter(|&it| self.free_in(it) == self.free_in(t));
        let plain = plain.map(|it| self.m.as_computed(it));
        let plain = plain.map(|it| self.m.zonk(k, it));
        let plain = self.m.read_at(&values::Ren::own(k), v, ty, k.depth).ok();
        let respelled = self.lifts.solutions.split_off(mark.lists[3]);
        let run = self.lifts.runs.last().filter(|_| outer + 1 == members);
        let short = match all.is_empty() {
        let Some(it) = self.helper(cx, g) else {
        let star = self.mk(Node::Star);
        let stays = |x: u32| {
        let stuck = |m: &mut values::Machine| {
        let symbols = self.symbols(cx);
        let t = (self.computed(k, v, ty)).unwrap_or_else(|| self.m.quote_at(k, v, ty));
        let t = self.computed_in(t, false, &mut Default::default());
        let t = self.computed_in(t, named, &mut Default::default());
        let t = self.m.quote(k, v);
        let t = self.m.read_at(&by, v, ty, k.depth).ok()?;
        let t = self.moved(c, t, c.depth, all.len());
        let terms = self.m.terms;
        let terms = Vec::from_iter(terms.iter().map(|&t| self.m.zonk(cx.k, t)));
        let there = self.m.outer(cx.k, it.cx.depth()).env;
        let through = if self.lifts.for_a_form {
        let through = through.chain(self.lifts.called.sorted());
        let through = through.map(|it| *it.0).collect();
        let through = wheres.into_iter().flatten();
        let tm = match role {
        let tm = self.weaken(it.tm, it.cx, cx);
        let tree = self.tree;
        let twin = self.lifts.for_a_twin;
        let twin = self.lifts.for_a_twin;
        let ty = self.pi_over(&c, c.terms[0]);
        let typed = c.terms.get(1) == Some(&t);
        let under = (!symbols.is_empty()).then(|| self.unfolding(empty, symbols));
        let wheres = self.lifts.for_a_form.then(|| self.lifts.wheres.sorted());
        let whole = Made::Shared(self.lifts.shared[0]).below(&self.decls.first);
        let whole = self.free_name(where_bound(&self.lifted_under(g), &self.own_name(g)));
        let within =
        let written = self.helpers_in(t, false).into_iter();
        let written = self.helpers_written_out(t);
        m.out().remake(t, &new)
        Made::Call(self.lifts.shared[1]).below(&self.decls.first)
        Mark {
        mark: Since,
        match self
        match self.free_in(t).into_iter().all(stays) {
        match self.lift(cx, Role::Where, &whole, [ty, tm], at)? {
        match self.lifts.states && !self.lifts.for_a_form && closed(self) {
        match values::data::any_node(self.m.terms, ty, &mut Default::default(), is_new) {
        match why {
        member.map_or_else(|| self.lifts.path.clone(), |&d| self.whole_name(d))
        named.sort_unstable();
        names.into_iter().map(Option::unwrap_or_default).collect()
        near.filter(|x| mask >> x & 1 == 1)
        None
        None
        Ok(())
        Ok(())
        Ok((Out { tm, val }, ty, it.skeleton))
        Ok(cx)
        Ok(found)
        Ok(inner)
        Ok(it)
        Ok(match named.is_empty() {
        Ok(self.m.out().app(head, &c.args))
        on
        open: impl FnOnce(Meta) -> Finding,
        return known;
        role: Role,
        self.ask_dropped()
        self.ask_dropped()
        self.ask_dropped_from(0)
        self.ask_kernel_past_lets(cx, about, terms, given, (0, at))
        self.calls_gave_one_type()?;
        self.calls_in_types_agree()?;
        self.closing_with(cx, symbols, terms, (in_order, false), &|_| false, &[])
        self.env = inner.k.env;
        self.hold_closed(c, closed, t, if typed { c.terms[0] } else { Tm(0) });
        self.hold_closed(c, closed, t, Tm(0));
        self.hold_closed(c, tm, c.terms[1], c.terms[0]);
        self.items.mentioned = mark.mentioned;
        self.items.writer.mentions.truncate(mark.mentioned);
        self.left_open(t)
        self.left_open(t)
        self.lifts.called.retain(|_, k| *k < mark.lists[1]);
        self.lifts.for_a_form = outer;
        self.lifts.forms.back_to(mark.forms);
        self.lifts.heads.is_empty() && self.no_form_is_read()
        self.lifts.heads.len()
        self.lifts.heads.len() + self.lifts.forms.how_many()
        self.lifts.heads.push(head);
        self.lifts.heads.truncate(mark.lists[1]);
        self.lifts.helpers.push((outer, it));
        self.lifts.left_out = self.lifts.left_out.or(open);
        self.lifts.lines.truncate(mark.lists[2]);
        self.lifts.names.push(name);
        self.lifts.owed = all;
        self.lifts.owed.len()
        self.lifts.owed.push(Owed {
        self.lifts.owed.push(Owed {
        self.lifts.owed.truncate(mark.owed);
        self.lifts.owed.truncate(so_many);
        self.lifts.parts.retain(|_, k| *k < mark.lists[1]);
        self.lifts.read_in_a_type.truncate(mark.read);
        self.lifts.runs.push(run.copied().unwrap_or(members));
        self.lifts.shared = mark.shared;
        self.lifts.shared[0] += u32::from(self.lifts.heads.len() > before);
        self.lifts.shared[1] += 1;
        self.lifts.stamps.clear();
        self.lifts.wheres.retain(|_, k| *k < mark.lists[1]);
        self.lifts.written_out.retain(|_, k| *k < mark.lists[1]);
        self.looks.back_to(mark.put);
        self.m.given_up_met = None;
        self.m.meter.probe();
        self.m.meter.probe();
        self.m.meter.probe();
        self.m.meter.probe();
        self.m.rewrite(t, &mut |m, t, _| match m.node(t) {
        self.m.within(1 << 14, stuck) != Some(false)
        self.m.zonk(cx.k, t)
        self.mk(Node::The(star, star))
        self.open_of_level(l, &mut open);
        self.put_closed(&c, role, whole, at).map(Ok)
        self.put_question(about, &first, asked, at)
        self.to.contains_key(&level)
        self.to.sorted().into_iter().map(|it| *it.0).collect()
        self.with_ambient(cx, |it| it.members = members)
        Some(match open {
        Some(plain.filter(alike).unwrap_or(t))
        symbols: &[SymId],
        symbols: &[SymId],
        t
        t
        terms: &[Tm],
        terms: &[Tm],
        terms: &[Tm],
        terms: &[Tm],
        type Met = values::Map<Tm, (u64, u32)>;
        v
        values::data::any_node(self.m.terms, t, &mut Default::default(), |n| {
        variables: &dyn Fn(u32) -> bool,
        while !self.lifts.wheres.is_empty() && v.waits() {
        while last > 0 {
        while let On::Blank(b) = on
        while let Some(l) = wanted.pop() {
        while let Some(t) = work.pop().filter(|_| !none) {
        while self.m.terms.hole(t) {
        whole
        whole: &str,
        whole: String,
        why: Unclosed,
        with_closed(self.m, t, &mut done)
        with_closed(self.m, t, &mut done)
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
        } = decl.kind
        } else {
        } else {
        } else {
        } else {
        } else {
        } in self.lifts.owed.split_off(first)
        })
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
    ) -> Finding {
    ) -> Res<bool> {
    ) -> Res<bool> {
    ) -> Res<Result<Tm, Unclosed>> {
    ) -> Res<Tm> {
    ) -> Result<Closing, Unclosed> {
    ) -> Result<Closing, Unclosed> {
    /// `ask_kernel`, with the `let`s beneath that depth as variables.
    /// `bare`: it names no `let`.
    /// `closing`, with the `let`s at `variables` taken as variables.
    /// `computed`: the entries are read so, and their spelling decides nothing. `given`: variables that become `let`s of these terms, in their places.
    /// `kept`: something was open where it was read.
    /// A blank that was given up, in a term in which nothing is open.
    /// A clause's block, member by member; returns the context of its right side (s4 §4.12).
    /// A finished body that is very long as a tree, with names for the large closed types that it holds twice. It stands under `symbols`.
    /// A finished term names them again.
    /// A group that is admitted owes nothing.
    /// A term of the context, closed.
    /// A term that has waited is text, with solutions of its own.
    /// A term under the first `from` entries of the context, under the first `to` binders.
    /// A term with its type becomes a definition over what they need; returns its call.
    /// A type of the context, closed.
    /// A use of a `where` function: the term, its type and its skeleton.
    /// A value as a blank takes it: a call of a `where` function of the declaration in hand is opened at its head.
    /// A value that a call has found for an argument, with each `where` function written out.
    /// All `where` functions that were elaborated, in order.
    /// and no binder's type names one.
    /// Asks the kernel about the texts that are in no term, once nothing is open.
    /// At the group's end, a body that would outgrow its parts calls the functions that were found for it, so that conversion
    /// At variables it comes to an eliminator that is stuck, or to nothing soon.
    /// For a signature that stands without its body: asks about the first of the dropped texts, and forgets the rest.
    /// for each of them the first of the run in which each follows the one before; their places by declaration
    /// how many shared parts, and terms of calls, have names
    /// how many texts with such an end were begun, and the numbers of those that are being read
    /// how often a `where` function was read
    /// in a sketch, where the body of each `where` function began and ended
    /// In place of number `k`.
    /// it names the entry of this level, which a match has left behind
    /// may go by their arguments, and names the links of a chain of types.
    /// name and type, and the value of a `let`
    /// no variable was given a value
    /// None: it holds a hole, computing has left a part without its type, or it is a closed part of a twin's statement and takes long.
    /// of names, heads, lines and solutions
    /// or the second and third are equal at it. `given`: as to `closing_with`. `first`: what it unfolds first.
    /// Readings in one context share what they have read.
    /// something was open where it was read
    /// Text that names an open blank is dropped with the blank.
    /// that is what the run was made for
    /// The `computed` term, or else the value as it is written.
    /// the blanks that are written as calls, with their terms
    /// the calls and forms that were read, each with the text at whose end it would stop waiting
    /// The definition of the second term at the first; returns its call.
    /// the fields that each line has named
    /// The first name of this kind that is free.
    /// The free variables of a term that holds no blank.
    /// the heads of all that was lifted, in order
    /// The kernel's word on terms of `cx`: whether the one is a type, the second has the first for its type,
    /// The lift waits for a level that is older than `levels`: an `abbrev`'s body may decide those of its signature.
    /// The lifted `where` functions that the term names or holds written out, each with that node and its body; `all`: and those that
    /// The name of the function to whose clause `g` belongs.
    /// the name under which `where` functions are lifted
    /// the names of `where` functions, and of each the numbers of its repetitions
    /// The names of the entries of these levels, which descend.
    /// the new level of each entry
    /// the places in `heads` of `where` functions
    /// the places in `heads` of `where` functions that solutions hold written out, by the term
    /// the places in `heads` of shared parts, by type and term
    /// The same for a part that is finished before the form, helper or twin around it; nothing else is put in.
    /// the same of calls' terms and shared parts, in a group that holds a form
    /// The same; but what was put stays if the type that is to stand names some of it.
    /// The support of the terms in `cx`, behind a proof of each of `symbols`. `in_order`: `let`s keep their places; else they come last,
    /// The term `tm` of type `ty` was read and goes into no term.
    /// The term with each `where` function written out, as a solution holds it: tactics go by that (s4 §4.13, "The matcher").
    /// The term with its solutions put in, each read in that way; `named`: also those that have names.
    /// The term with the `where` functions of the declaration in hand, and their parts that have names, written out.
    /// The terms that follow stand where more symbols hold.
    /// the terms that have waited in the text of a form, as they were built
    /// the terms, solutions put in, in the context
    /// the text in hand is a statement, whose body may rule the twin out
    /// the text in hand is that of a twin or `use` line that a form may name
    /// The type `tm` was read and goes into no term.
    /// The value with the values of `let`s, and all computed but calls (of what is not a name for a tactic's term or a shared part nor, for a form, a `where` function), and coercions and compositions that stand by themselves in what is no data type.
    /// they name, and the names of parts.
    /// those of which the first binders are proofs
    /// Under the binders; unlike `pi_over` and `lam_over`, it owes `antt_values::hold` nothing.
    /// What a stand-in waits for in the end.
    /// What a text that must be determined where it stands leaves open.
    /// what constructors and sections in types have not said, where, and why their text is read again
    /// what is computed now is for a form, which names no `where` function
    /// What is open in the level was left so by the bodies of `where` functions, whose types tell their universes.
    /// what stands for a call in a type that is not yet made, and whose text is names alone; if names share it, where their type began
    /// what stands for a form that cannot be lifted yet, with the form's type and term
    /// What stands for a term that a compiled match cannot hold. It is as open as the term.
    /// what stands for a term that waits no longer than the type around it is read
    /// what the closed term is applied to, in the context
    /// what the last `open` line names
    /// What the members of a block share. None: something in it is open.
    /// what was open in a term that a compiled match has left out
    /// What was put, named and owed since the mark is withdrawn.
    /// where a constructor last stated its type
    /// while one is read, the projections
    as_it_is: bool,
    Aside, CannotInfer, DependsOnUnadmitted, LevelOrigin, Meta, NotYetSupported, Thing,
    at: Place,
    binders: Vec<(Name, Tm, Option<Tm>)>,
    bodies: Vec<[Since; 2]>,
    called: values::Map<DefId, usize>,
    cx: Cx,
    Dead(u32),
    depth: u32,
    done.insert(t, new);
    env: values::Scope,
    fn all_computed(&mut self, k: values::Cx, v: Val, ty: Val) -> Option<Tm> {
    fn closed_reading(&mut self, mut k: values::Cx, v: Val, bare: bool) -> Result<Tm, Unclosed> {
    fn computed_in(&mut self, t: Tm, named: bool, read: &mut values::Map<BlankId, At>) -> Tm {
    fn ends_in_cases(&mut self, cx: Cx, t: Tm, ty: Val) -> bool {
    fn free_name(&mut self, name: String) -> String {
    fn given_up_in(&self, mut t: Tm) -> Option<BlankId> {
    fn helpers_in(&mut self, t: Tm, all: bool) -> Vec<(usize, Tm, Tm)> {
    fn hold_closed(&mut self, c: &Closing, closed: Tm, t: Tm, ty: Tm) {
    fn left_open(&mut self, t: Tm) -> Option<On> {
    fn lift_helper(
    fn lifted_under(&self, g: DeclId) -> String {
    fn moved(&mut self, c: &Closing, t: Tm, from: u32, to: usize) -> Tm {
    fn stamp_of_the_computed(&mut self, k: values::Cx) -> u32 {
    fn where_function(&mut self, cx: Cx, g: DeclId, block: List<DeclId>) -> Res<Cx> {
    forms: crate::seal::FormsMark,
    helpers: Vec<(u32, Helper)>,
    if let Some(&known) = done.get(&t) {
    kept: bool,
    left_out: Option<On>,
    let kids = m.terms.children(t);
    let new = if new == kids {
    let new = Vec::from_iter(kids.iter().map(|&it| with_closed(m, it, done)));
    lists: [usize; 4],
    m.deeper();
    made: usize,
    mentioned: usize,
    Name,
    names: Vec<String>,
    new
    Open(On),
    Option<antt_tree::Item>,
    Option<antt_tree::rows::Fixity>,
    owed: usize,
    owed: Vec<Owed>,
    own: usize,
    parts: values::Map<[Tm; 2], usize>,
    places_of: values::Map<DeclId, Vec<u32>>,
    pub answered: bool,
    pub args: Vec<Tm>,
    pub begun: u32,
    pub calls_that_wait: Vec<(BlankId, antt_tree::syntax::TmId, Option<Since>)>,
    pub cx: Cx,
    pub decl: DeclId,
    pub end_with_their_type: Vec<(BlankId, antt_tree::syntax::TmId, crate::seal::AtTheEnd)>,
    pub fn a_gap_for(&mut self, tm: Tm) -> Tm {
    pub fn all_text_is_asked_about(&self) -> Res {
    pub fn as_a_solution(&mut self, mut v: Val) -> Val {
    pub fn ask_dropped(&mut self) -> Res {
    pub fn ask_dropped_from(&mut self, first: usize) -> Res {
    pub fn ask_dropped_that_is_closed(&mut self) -> Res {
    pub fn ask_kernel(
    pub fn ask_kernel_past_lets(
    pub fn ask_the_first_dropped(&mut self, so_many: usize) -> Res {
    pub fn cause_of(&self, mut on: On) -> On {
    pub fn closing(
    pub fn closing_with(
    pub fn computed(&mut self, mut k: values::Cx, v: Val, ty: Val) -> Option<Tm> {
    pub fn computed_ahead(&mut self, cx: Cx, t: Tm) -> Tm {
    pub fn computed_reading(&mut self, mut k: values::Cx, v: Val, ty: Val) -> Result<Tm, Unclosed> {
    pub fn first_unsolved(&mut self, since: Since) -> Option<(Meta, Place)> {
    pub fn free_in(&self, t: Tm) -> Vec<u32> {
    pub fn has_lifted_nothing(&self) -> bool {
    pub fn helper(&self, cx: Cx, g: DeclId) -> Option<Helper> {
    pub fn helpers(&self) -> &[(u32, Helper)] {
    pub fn helpers_named(&mut self, t: Tm) -> Tm {
    pub fn helpers_written_out(&mut self, t: Tm) -> Tm {
    pub fn how_many_lifted(&self) -> usize {
    pub fn is_left_by_helpers(&mut self, l: values::Level) -> bool {
    pub fn keeps(&self, level: u32) -> bool {
    pub fn lam_over(&mut self, c: &Closing, t: Tm) -> Tm {
    pub fn levels(&self) -> Vec<u32> {
    pub fn lift(
    pub fn lift_shared(&mut self, cx: Cx, ty: Tm, tm: Tm, at: Place) -> Res<Option<Tm>> {
    pub fn lift_solutions(&mut self, body: Tm) -> Res {
    pub fn lifted_so_far(&self) -> usize {
    pub fn lifts_back_to(&mut self, mark: Mark) {
    pub fn lifts_back_to_but_for(&mut self, ty: Tm, mark: Mark) {
    pub fn lifts_mark(&mut self) -> Mark {
    pub fn name_of_a_call(&mut self) -> String {
    pub fn names_a_helper(&mut self, t: Tm) -> bool {
    pub fn names_at(&self, cx: Cx, levels: &[u32]) -> Vec<Name> {
    pub fn not_closed(
    pub fn owe_anew(&mut self, k: usize, cx: Cx, tm: Tm, ty: Tm) {
    pub fn owe_term(&mut self, cx: Cx, [tm, ty]: [Tm; 2], at: Place, kept: bool) {
    pub fn owe_type(&mut self, cx: Cx, tm: Tm, at: Place) {
    pub fn owed(&self) -> &[Owed] {
    pub fn owed_so_far(&self) -> usize {
    pub fn parts(&self) -> (Cx, Tm, Option<Tm>, Place) {
    pub fn pi_over(&mut self, c: &Closing, t: Tm) -> Tm {
    pub fn put_closed(&mut self, c: &Closing, role: Role, whole: &str, at: Place) -> Res<Tm> {
    pub fn stands_in(&mut self, inner: Cx) {
    pub fn where_block(&mut self, mut cx: Cx, members: List<DeclId>) -> Res<Cx> {
    pub fn where_head(&mut self, cx: Cx, g: DeclId, at: Place) -> Res<(Out, Val, u32)> {
    pub fn with_computed_solutions(&mut self, cx: Cx, t: Tm, named: bool) -> Tm {
    pub fn with_helper(&mut self, cx: Cx, it: Helper) -> Cx {
    pub fn with_helpers_written_out(&mut self, cx: Cx, v: Val) -> Val {
    pub fn with_types_named(&mut self, symbols: &[SymId], body: Tm, at: Place) -> Res<Tm> {
    pub fn without_helpers(&mut self, t: Tm) -> Tm {
    pub for_a_form: bool,
    pub for_a_twin: bool,
    pub forms: crate::seal::Forms,
    pub forms_that_wait: Vec<(BlankId, [Tm; 2])>,
    pub heads: Vec<Tm>,
    pub lines: Vec<(DeclId, Vec<Option<antt_tree::Item>>)>,
    pub opened: Option<Vec<Opened>>,
    pub path: String,
    pub read_in_a_type: Vec<(antt_tree::syntax::TmId, u32)>,
    pub skeleton: u32,
    pub states: bool,
    pub stating_in: Option<Cx>,
    pub steps: Option<Vec<Projected>>,
    pub terms: Vec<Tm>,
    pub tm: Tm,
    pub ty: Tm,
    pub unended: Vec<u32>,
    pub unsaid: Vec<(On, Thing, Place, Option<ReadAgain>)>,
    pub waited: values::Map<BlankId, At>,
    pub(crate) fn over(&mut self, c: &Closing, t: Tm, lam: bool) -> Tm {
    put: looks::Mark,
    read: usize,
    readings: u32,
    repetitions: values::Map<String, Vec<u32>>,
    runs: Vec<u32>,
    shared: [u32; 2],
    shared: [u32; 2],
    solutions: Vec<(BlankId, At)>,
    stamps: values::Map<[u64; 5], u32>,
    symbols: Vec<SymId>,
    tm: Tm,
    to: values::Map<u32, u32>,
    ty: Option<Tm>,
    wheres: values::Map<DefId, usize>,
    written_out: values::Map<Tm, usize>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    };
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Default)]
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What is closed over its context: `where` functions, shared parts, questions about dropped text (s4 §4.12, §4.16).
/// A `where` function, at the variables of its clause: a term and its type in the context of its block.
/// A field's label, its row, and the fixity of the nearest line through which it was found.
/// Text that is in no term: a type, or a term with its type.
/// The entries of a context that some terms need, as a telescope of their own.
/// The term with what `done` has for its closed parts. No variable moves.
/// What keeps a term from being closed.
fn with_closed(m: &mut values::Machine, t: Tm, done: &mut values::Map<Tm, Tm>) -> Tm {
impl Closing {
impl El<'_, '_> {
impl Owed {
pub enum Unclosed {
pub struct Closing {
pub struct Helper {
pub struct Mark {
pub struct Owed {
pub struct State {
pub type Projected = (
use antt_tree::finding::parts::ReadAgain;
use antt_tree::finding::{
use antt_tree::made::{About, Ask, Opened, Role};
use antt_tree::names::{Made, where_bound};
use antt_tree::syntax::{DeclId, DeclKind, List, Origin, Tm as Text};
use antt_tree::{Finding, Place, looks};
use antt_values::At;
use antt_values::level::FIRST_BLANK;
use antt_values::term::FUZZY;
use antt_values::{self as values, BlankId, DefId, Entry, Name, Node, SymId, Tm, Val};
use crate::items::{Body, Question};
use crate::wait::{Ends, Mark as Since, On, Role as Blanks, Speaks, Until};
use crate::{Cx, El, Named, Out, Res, told};
use std::collections::BinaryHeap;
}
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
