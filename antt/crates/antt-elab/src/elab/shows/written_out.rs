




























                            again = true;
                            NoPattern::StopsAtALiteral { at }
                            Part::Again(k)
                        (0..fields.len() as u32).filter(|&k| fields[k as usize].implicit.is_none());
                        .collect(),
                        .directory()
                        .global_of_conref(c)
                        .into_iter()
                        .into_iter())
                        _ => None,
                        _ => NoPattern::Stops { at },
                        false => Part::Argument(k),
                        Form::Nat(_) | Form::Big | Form::Char(_) | Form::Str => {
                        return Err(NoPattern::Stops { at: shown(st, v) });
                        true => {
                        View::Pi { dom, cod, .. } => Some((dom, cod)),
                        }
                        }
                    (0..fields.len()).map(|n| ts.field(fields, n)).unzip();
                    (fields.iter().zip(&info.fields)).filter(|it| it.1.implicit.is_none());
                    (self.patterns.iter()).find_map(|it| self.call_for(k, st, (it, 0), at))
                    ..
                    .collect()
                    .collect(),
                    .constructors(sort)
                    .directory()
                    .iter()
                    .map(ArgPat::Explicit)
                    .map(each)
                    args.push(a);
                    con: PatHead::Con(g),
                    con: PatHead::Con(vec![c.global]),
                    fields.push((x, ty));
                    fields.to_vec()
                    head = f;
                    head = ts.add(K::App(head, arg));
                    K::Var(_) | K::Def(..) | K::DataTy(..) | K::RecordTy(..)
                    let (ArgPat::Explicit(p) | ArgPat::Named(_, p)) = &mut pats[*k];
                    let (written, _) = ArgPat::written_and_passed_over(pats);
                    let arg = self.folded(k, st, (arg, pi.map(|(dom, _)| dom)), until);
                    let at = shown(st, stuck);
                    let c = st.con(c);
                    let con = data.global_of_conref(c).expect("a constructor has a row");
                    let fields = &data.constructors_of_any(con).expect("and fields").fields;
                    let found = explicit.iter().position(|(x, _)| *x == stuck);
                    let part = self.pattern(el, st, p.pattern(), ty)?;
                    let pi = of.and_then(|of| match view(st, of) {
                    let Some(k) = found else {
                    let target = st.m.eval_with(at, &all, target);
                    let ty = tele.next_type(st)?;
                    let under = written.iter().map(|&k| args.get(k as usize)).collect();
                    let value = k.lazy(st, arg);
                    let written =
                    let written: Vec<u32> = written.collect();
                    let x = any(self, st, ty);
                    of = pi.map(|(_, cod)| st.inst(cod, value));
                    p
                    parts.push(match std::mem::replace(&mut explicit[k].1, true) {
                    parts.push(Part::Con(c, con, written));
                    parts.push(Part::Tuple(fields.len()));
                    pats,
                    pats: (blanks(c.fields.iter().filter(|f| f.implicit.is_none()).count())
                    return Err(match form {
                    return self.folded(k, st, (call, None), until);
                    self.equation(st, [part, x])?;
                    self.equation(st, [target, index])?;
                    self.equation(st, [x, y])?;
                    self.seen
                    span: *span,
                    tele = tele.advance(self.pattern(el, st, p, ty)?);
                    tele = tele.advance(x);
                    todo.extend(written.iter().rev().map(ArgPat::pattern));
                    ts.get(head),
                    under
                    unreachable!("written out")
                    Vec::new()
                    });
                    });
                    });
                    };
                && (all.iter().enumerate()).all(|(k, &it)| st.m.text_of(it) == k.to_string())
                && let Ok(it) = self.known_as_a_pattern(cx, st, g, nowhere)
                && matches!(it.parts[0], Part::Con(..))
                (c == d).then_some(())?;
                (Part::Argument(k), arg) => args[*k] = arg,
                (Part::Con(..), Pat::Con { pats, .. }) => {
                (Part::Tuple(0) | Part::Again(_), _) => {}
                (Part::Tuple(_), Pat::Tuple(parts)) => todo.extend(parts.iter().rev()),
                ),
                );
                ..
                .call_for(&any.k, st, (it, shared), (t, ty, &app))
                .expect("in scope");
                .is_some(),
                .k
                .lookup(st, self.k.lvl().0 - 1 - level)
                _ => return None,
                _ => self.anon(),
                _ => unreachable!("the way leads to a blank"),
                args[n] = args[n].or(Some(other));
                at,
                break dom;
                break;
                break;
                con: PatHead::Con(
                con: PatHead::Con(c),
                crate::matter::depends_on_unadmitted::Finding::NotAdmitted { item }
                el.seen
                Err(NoPattern::Leaves { argument })
                explicit.push((x, false));
                for (&target, &index) in st.m.con_of(its).3.target.iter().zip(indices) {
                for ((&(x, ty), _), p) in written.zip(pats) {
                for (x, y) in xs.to_vec().into_iter().zip(ys.to_vec()) {
                for arg in args.into_iter().rev() {
                for p in parts {
                form => {
                Form::Con(c, args) => {
                Form::Lam(..) => st.name(st.m.terms.binder(st.m.text_in(lambda))),
                Form::Rec(labels, fields) if is_a_tuple(st, labels) => {
                Form::Var(_) if !parts.is_empty() => {
                format!("the type of this pattern's head was not found ({no})"),
                found.push((name, g, it));
                head
                if let Some(call) =
                let (c, info) = (data.con_ref(g[0])?, data.constructors_of_any(g[0])?);
                let (its, all) = (st.m.con_id(c.data.0, c.con), [params, &xs].concat());
                let (mut head, mut args) = (t, Vec::new());
                let (mut tele, mut fields) = (Tele::of_con(app.whole, c), Vec::new());
                let (names, parts): (Vec<_>, _) =
                let (params, indices) = app.args.split_at(decl.nparams());
                let [(c, xs), (d, ys)] = [a, b].map(|v| st.m.as_con(v).expect("built"));
                let argument = k as u32 + 1;
                let at = (t, ty.expect("viewed"), &app);
                let at = Env::empty(antt_values::Lenv::of(st.m.part(app.whole, 0)));
                let both = parts(p).into_iter().zip(parts(n)).enumerate().rev();
                let crate::scope::GlobalKind::Con { sort } = el.seen.row(c[0]).kind else {
                let decl = el.data_read(c.data).filter(|_| c.data == sort.data)?;
                let dom = self.folded(k, st, (dom, None), until);
                let each = |c: &crate::directory::ConInfo| Pat::Con {
                let fields: Vec<_> = names.into_iter().zip(along(st, tele, parts)).collect();
                let item = self.named_bare(row.name, None);
                let mut of = named.then(|| k.infer(st, head).ok()).flatten();
                let n = args.len() - 1 - i.0 as usize;
                let named = matches!(
                let parts = (0..fields.len()).map(|n| ts.arg(fields, n)).collect();
                let tele = Tele::of_con(app.whole, c);
                let ty = self.put(st, it.ty);
                let ty = tele.next_type(st);
                let under = k.bind(st, x, value);
                let value = k.eval(st, dom);
                let value = k.lazy(st, part);
                let written =
                let xs = Vec::from_iter(fields.iter().map(|it| it.0));
                Pat::Con {
                Pat::Con { pats, .. } => {
                Pat::Tuple(parts) => &mut parts[*k],
                pats: each(under).into_iter().map(ArgPat::Explicit).collect(),
                return None;
                return None;
                self.folded(k, st, (part, ty), until)
                self.k = self.k.bind(st, el.anon(), ty);
                self.solved.push([x, self.k.value(st, 0)]);
                Some(st.m.con_value(its, &xs))
                Some(tele.record(st))
                span,
                span: Span::default(),
                tele = tele.advance(value);
                todo.extend((0..*n).rev().map(|k| ts.field(fields, k).1));
                todo.extend((0..xs.len()).map(|n| (ts.arg(xs, n), ts.arg(ys, n))));
                todo.extend(both.map(|(k, (p, n))| (p, n, [&way[..], &[k]].concat())));
                todo.extend(explicit.iter().rev().map(|k| ts.arg(fields, *k as usize)));
                todo.push(whole);
                ts.add(K::Con(c, ts.args(&along(st, tele, parts))))
                ts.add(K::Pi(x, dom, self.folded(&under, st, (cod, None), until)))
                ts.add(K::Proj(self.folded(k, st, (of, None), until), field))
                ts.add(K::Rec(ts.fields(&fields)))
                View::Data { sort, app },
                while let K::App(f, a) = ts.get(head) {
                while let Some(ty) = tele.next_type(st) {
                {
                || self.seen.names_a_part_at(&place, &name);
                }
                }
                }
                }
                }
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
                };
                };
            (
            (_, Pat::Tuple(blank)) if blank.is_empty() => {}
            (_, true) => self.solved.push([b, a]),
            (call, ty) = (st.m.app(call, x), st.inst(cod, x));
            (K::App(..), _) => {
            (K::App(f, a), K::App(g, b)) => todo.extend([(f, g), (a, b)]),
            (K::Con(c, fields), Some(View::Data { app, .. })) => {
            (K::Con(c, xs), K::Con(d, ys)) if c == d => {
            (K::Pi(x, dom, cod), _) => {
            (K::Proj(of, field), _) => {
            (K::Rec(fields), Some(View::RecTy(tele))) if tele.remaining(st) == fields.len() => {
            (K::Var(i), _) if (i.0 as usize) < args.len() => {
            (known.or_else(|| self.what_it_stands_for(cx, st, g, at).ok())).map(Rc::new)
            (Part::Argument(k), _) => args[*k] = t,
            (Part::Con(c, _, explicit), K::Con(its, fields)) if *c == its => {
            (Part::Tuple(0) | Part::Again(_), _) => {}
            (Part::Tuple(n), K::Rec(fields)) if fields.len() == *n => {
            (Pat::Con { con, .. }, Pat::Con { con: its, .. }) if con != its => return None,
            (Pat::Tuple(blank), _) if blank.is_empty() => _ = more.get_or_insert((way, n)),
            (Pat::Tuple(parts), View::RecTy(mut tele)) if tele.remaining(st) == parts.len() => {
            (t, None),
            (true, _) => self.solved.push([a, b]),
            (under.into_iter().map(|it| self.as_a_pattern(st, it, at))).collect()
            (under.quote(st, one), k.quote(st, other)),
            )
            ) => {
            *arg = Some(ts.add(K::Var(Ix(k.lvl().0.checked_sub(level + 1)?))));
            *way.iter().fold(&mut whole, |p, k| match p {
            ..
            .all(|p| !super::termmap::alike_where_read(ts, &mut free, zero, at(Some(p))))
            .collect();
            .def_read(def)
            .filter(|declared| k.conv_tp(st, *declared, ty));
            .filter(|def| def.level_params == 0 && left > 0)?;
            .map(|is| is.then(|| given.next()).flatten())
            .map_err(|why| self.no_pattern(g, at, why))?;
            .map_or(0, |it| it.1);
            .module_prefix_of(&self.seen.row(g))
            // (shown by the name that the clause gives it)
            // (under a face the call computes only where the face holds)
            _ => None,
            _ => return None,
            _ => Some(any(self, st, ty)),
            _ => t,
            _ => unreachable!("written out"),
            _ => {
            _ => {}
            _ => {}
            _ if a == b => {}
            _ if built(a) && built(b) => {
            all.len() != 1
            at(None),
            at_levels: def.level_params > 0,
            con: PatHead::As(g, _),
            continue;
            cx = cx.bind_unwritten(st, name, dom);
            def: d,
            each.collect::<Vec<TmId>>()
            ElabError::internal(
            false => self
            from + left.min(share).min(st.steps_left() / 16),
            given,
            Holds::Anything | Holds::Itself => Pat::Tuple(Vec::new()),
            Holds::Con(c, under) => Pat::Con {
            Holds::Tuple(under) => Pat::Tuple(each(under)),
            if !hidden
            if (under.lvl().0 - k.lvl().0) as usize == place {
            if AnyOf::over(k).pattern(el, st, &whole, ty).is_some() {
            if given {
            if let View::PrfType(_) = view(st, dom) {
            if self.put(st, x) == x {
            implicit.is_none() && k >= of_its_blocks
            its = st.inst(cod, x);
            its = st.inst(cod, x);
            k,
            KernelRef::Def(d) | KernelRef::Sealed(d) => Some(d).filter(|d| checked(*d)),
            let all = st.m.terms.labels(labels);
            let each = parts.into_iter().map(|part| {
            let hidden = self.seen.means_something_of_the_declaration(&place, &name)
            let it = self
            let its = match st.m.view(lambda) {
            let known = self.known(g).cloned();
            let lambda = st.peek(call);
            let mut puts = antt_values::Puts::default();
            let mut whole = case.clone();
            let name = if its == self.anon() { name } else { its };
            let stuck = st.head_by_a_direct_run(v);
            let under: Vec<Val> = match st.m.view(stuck) {
            let v = self.put(st, v);
            let View::Pi { name, dom, cod } = view(st, its) else {
            let View::Pi { name, dom, cod } = view(st, its) else {
            let View::Pi { name, dom, cod } = view(st, ty) else {
            let x = cx.k.value(st, 0);
            let x = self.k.value(st, self.k.lvl().0 - 1 - level);
            let x = under.value(st, 0);
            let x = under.value(st, 0);
            match (part, todo.pop()?) {
            may |= (self.patterns.iter()).any(|it| arguments_in(&it.parts, ts, node).is_some());
            None => Ok((parts, again)),
            of.k = of.k.bind(st, el.anon(), ty);
            of.k.value(st, 0)
            parts,
            Pat::Con {
            Pat::Con { pats, .. } => pats.iter().map(ArgPat::pattern).collect(),
            Pat::Tuple(parts) => vec![Pat::Tuple(blanks(parts.len()))],
            Pat::Tuple(parts) | Pat::Record(.., parts) => parts.iter().collect(),
            Pat::Var(_) | Pat::Anon(_) | Pat::Hyp(..) => Vec::new(),
            puts.add(st.m, x, to);
            return Err(self.finds_to_rest_on(at, row.name, || {
            return false;
            return false;
            return false;
            return None;
            return None;
            return None;
            return None;
            return Ok(known.clone());
            return t;
            return t;
            return t;
            self.seen.limit_felt(super::error::Limit::Steps);
            self.seen.row(g).pattern.then_some(())?;
            Some(k) => {
            st,
            st.head_in_a_share(v)
            st.m.put(v, &mut puts, &mut Default::default())
            st.step();
            super::termmap::Uncounted::in_a_task(self.seen.stack()),
            todo.extend(under.into_iter().rev());
            todo.push((under.quote(st, one), k.quote(st, other)));
            true => self.type_names_each_level(st, it.def),
            under = under.bind(st, name, dom);
            under = under.bind(st, name, dom);
            used.extend(Some(whole).filter(|k| !used.contains(k)));
            vec![None; place],
            Vec::from_iter((0..def.level_params).map(|p| Level::constant((Some(p) == one).into())))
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
            } => {
            }) = part;
            }));
            });
            },
            };
            };
            };
            };
            };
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
        (0..def.level_params)
        (g, it): (GlobalId, &StandsFor),
        (head, at): (&crate::ast::Head, Span),
        (head, mut ty): (TmId, Val),
        (it, shared): (&StandsFor, u32),
        (k.conv_at(st, ty, one, other)).then_some(call)
        (self.folding_left).set(left.saturating_sub(st.steps() - from));
        (self.folding_left).set(left.saturating_sub(st.steps() - from));
        (self.solved.iter()).fold(v, |v, &[x, to]| {
        (t, ty): (TmId, Option<Val>),
        (t, ty, app): (TmId, Val, &App),
        );
        );
        );
        *self.not_admitted.borrow_mut() = noted;
        // (`*` for an argument that was not read off: the check refuses a type that needs it)
        // (as `tidy`: no more than a sixteenth of what the declaration has left)
        // (the refusal rests on none of them)
        any.at_their_types(self, st);
        AnyOf { k, first, solved }
        at: &dyn Fn(P) -> Holds<P>,
        at: Span,
        at: Span,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        cx: &Cx,
        declared
        ElabError::of(at, Finding::DefinitionIsNoPattern { definition, why })
        else {
        folded
        for &given in given {
        for (&one, &other) in its.args.iter().zip(&app.args) {
        for (arg, level) in args.iter_mut().zip(0..shared) {
        for (name, g) in self.seen.patterns_by_name() {
        for _ in &args {
        for level in self.first.0..self.k.lvl().0 {
        for part in &it.parts {
        for part in split.into_iter().rev() {
        found
        found.sort_by_key(|it| it.2.parts.len());
        g: GlobalId,
        g: GlobalId,
        given: &[bool],
        if !self.may_be_folded(t) {
        if left == 0 || self.patterns.is_empty() {
        if let Some(known) = self.known(g) {
        if let Some(whole) = beside.iter().position(|it| matches!(it, Some(None))) {
        if share < left {
        if st.steps() > until {
        it.clone()
        k.check(st, call, ty).ok()?;
        k: &KCxt,
        k: &KCxt,
        k: &KCxt,
        k: &KCxt,
        let &(_, def, place) = (self.arguments_of_patterns.iter()).rfind(|it| it.0 == x)?;
        let &crate::ast::Head::Global(g, _) = head else {
        let (both, mut args) = (
        let (definition, why) = (self.named_by_its_row(g), Box::new(why));
        let (from, left) = (st.steps(), self.folding_left.get());
        let (k, first, solved) = (k.clone(), k.lvl(), Vec::new());
        let (KernelRef::Def(d) | KernelRef::Sealed(d)) = self.seen.kernel_of(g) else {
        let (mut cx, mut call, mut explicit) = (cx.clone(), cx.k.eval(st, head), Vec::new());
        let (mut parts, mut todo, data) = (Vec::new(), vec![call], self.seen.directory());
        let (mut todo, mut args) = (vec![p.within_its_name()], vec![p; it.takes()]);
        let (mut under, mut its) = (k.clone(), k.eval(st, def.ty));
        let (mut under, mut its) = (k.clone(), k.eval(st, self.def_read(it.def)?.ty));
        let (nowhere, place, mut found) = (Span::default(), self.place(), Vec::new());
        let (one, other) = (k.eval(st, call), k.eval(st, t));
        let (parts, _) = (self.parts_of(cx, st, (head, ty), &given))
        let (ts, def) = (self.terms(), self.def_read(d).expect("admitted"));
        let (ts, from, left) = (self.terms(), st.steps(), self.folding_left.get());
        let (ts, mut may) = (self.terms(), false);
        let (ts, Some(def)) = (self.terms(), self.def_read(d)) else {
        let (ty, data) = (self.put(st, ty), el.seen.directory());
        let (View::Data { app, .. }, t) = (view(st, ty), any.k.quote(st, value)) else {
        let (way, more) = beside.into_iter().flatten().flatten().next()?;
        let (zero, mut free) = (
        let [a, b] = both.map(|v| {
        let [one, other] = [dom, ty].map(|v| st.head_in_a_share(v));
        let [value, ty] = [value, ty].map(|v| any.put(st, v));
        let along = |st: &mut Reader<'_, '_>, mut tele: Tele, parts: Vec<TmId>| {
        let any = |of: &mut AnyOf, st: &mut Reader<'_, '_>, ty| {
        let args: Vec<TmId> = (args.into_iter().map(|a| a.unwrap_or(ts.add(K::Prf)))).collect();
        let at = |one| {
        let beside: Vec<_> = names.iter().map(|name| beside(&case, name)).collect();
        let built = |v| matches!(st.m.view(v), Form::Con(..) | Form::Nat(_));
        let call = (args.into_iter()).try_fold(head, |f, a| Some(ts.add(K::App(f, a?))))?;
        let checked = |d| self.seen.stands_by_its_signature(d).is_none();
        let declared = (is_a_type.then(|| k.eval(st, declared)))
        let declared = super::termmap::instantiate(ts, st, declared, &args);
        let declared = under.quote(st, dom);
        let def = self
        let dom = loop {
        let each = |(k, implicit): (usize, &Option<ImplicitBinder>)| {
        let folded = self.folded(
        let given: Vec<bool> = row.telescope.iter().enumerate().map(each).collect();
        let head = ts.add(K::Def(d, levels));
        let head = ts.add(K::Def(it.def, ts.level_args(&[])));
        let is_a_tuple = |st: &Reader<'_, '_>, labels| {
        let is_a_type = matches!(k.check_sort(st, declared), Ok(Sort::Kan));
        let it = met.entry(g).or_insert_with(|| {
        let it = self.known(*g)?;
        let it = self.what_it_stands_for(cx, st, g, at)?;
        let levels = ts.level_args(&vec![zero; def.level_params as usize]);
        let mut again = false;
        let mut any = AnyOf::over(k);
        let mut args: Vec<_> = (it.given.iter())
        let mut at = |one| super::termmap::at_levels(ts, st, def.ty, &at(one));
        let mut each = |under: Vec<P>| -> Vec<Pat> {
        let mut given = (arguments_in(&it.parts, ts, t).filter(|_| !it.at_levels)?).into_iter();
        let mut todo = Vec::new();
        let noted = self.not_admitted.borrow().clone();
        let of_its_blocks = row.module.parameters() as usize;
        let own = |v| st.var_lvl(v).is_some_and(|l| l >= self.first);
        let Pat::Con {
        let row = self.seen.row(g);
        let share = self.seen.max_steps().saturating_sub(from) / 16;
        let shared = self
        let shown = |st: &mut Reader<'_, '_>, v: Val| ShownTerm::of(&self.show_val(&cx, st, &v));
        let Some(d) = (match row.kernel {
        let Some(value) = any.pattern(self, st, &it.at_blanks(), ty) else {
        let split = match more {
        let t = todo.pop()?;
        let ts = self.terms();
        let ts = self.terms();
        let ty = (cx.k.infer(st, head)).map_err(|no| {
        let View::Data { app: its, .. } = view(st, its) else {
        let zero = ts.level(antt_terms::level::Level::constant(0));
        match (own(a), own(b)) {
        match (p, n) {
        match (p, view(st, ty)) {
        match (part, ts.get(t)) {
        match (ts.get(one), ts.get(other)) {
        match (ts.get(t), ty.map(|ty| view(st, ty))) {
        match at(place) {
        match explicit.iter().position(|(_, met)| !met) {
        match it.at_levels {
        match p {
        may
        met: &mut BTreeMap<GlobalId, Option<Rc<StandsFor>>>,
        Ok(it)
        Ok(StandsFor {
        place: P,
        read_off(ts, todo, &mut args);
        read_off(ts, vec![both], &mut args);
        self.patterns = self.patterns.iter().chain([&it]).cloned().collect();
        self.patterns.iter().find(|it| it.def == d)
        Some(())
        Some(args)
        st.m.meter.probe();
        st.probe_stack();
        st.probe_stack();
        st.step();
        st.step();
        st.step_by(names.len() as u64);
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        st: &mut Reader<'_, '_>,
        ts.for_each_reachable(&[t], |node, _| {
        ty: Val,
        ty: Val,
        until: u64,
        use antt_terms::level::Level;
        while let Some(v) = todo.pop() {
        x: BinderId,
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } = p
        })
        })
        }) else {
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
    (case, ty): (Pat, Val),
    (used.iter().all(|a| used.iter().all(|b| apart(a, b)))).then_some(used)
    ) -> bool {
    ) -> EResult<StandsFor> {
    ) -> EResult<StandsFor> {
    ) -> Option<Rc<StandsFor>> {
    ) -> Option<TmId> {
    ) -> Option<Val> {
    ) -> Pat {
    ) -> Result<(Vec<Part>, bool), NoPattern> {
    ) -> TmId {
    ) -> Vec<(String, GlobalId, StandsFor)> {
    /// [`Self::known`], where it is put if it is not there yet.
    /// `g` among [`Elab::patterns`].
    /// `None`: it has no value at `ty`.
    /// `None`: two constructors clash.
    /// `t`, which is to be shown, with the call of one of [`Elab::patterns`] for each constructor that the kernel finds equal to it, at the type that its place gives it.
    /// A pattern gives no level arguments, so each has to follow from the type.
    /// A pattern gives the explicit arguments of `g`, but for the parameters of its blocks.
    /// For a proposal: the marked definitions that the file can write bare, each with its name, the shorter patterns first.
    /// If `p` is what a definition was written out to: the patterns that the text gave the definition.
    /// The call of `it` that is equal to `t` at the type `ty`, which is `app`. The first `shared` arguments are the first entries of `k`; the others that no pattern gives are read off `app`.
    /// The case at `place` as a pattern, with a blank for whatever is no constructor and no tuple.
    /// The new variables that stay are bound again, at what the equations have made of their types.
    /// The type that a definition declares for the argument which the binder `x` stands for in a pattern, if that converts with `ty`, the variable's own. For a goal's lines.
    /// What `head`, in the argument at `at` of a recursive call, stands for: none if it is not marked `pattern`, or could head no pattern here. `met`: the answers so far.
    /// What the function `head`, of type `ty`, computes to at a variable for each argument; and whether an argument stands in it again.
    /// Whether what the pattern `it`, which `g` heads, matches at `ty` is its call, at the parameters of the blocks that it shares with this place.
    el: &Elab<'_>,
    first: Lvl,
    fn at_their_types(&mut self, el: &Elab<'_>, st: &mut Reader<'_, '_>) {
    fn call_for(
    fn equation(&mut self, st: &mut Reader<'_, '_>, both: [Val; 2]) -> Option<()> {
    fn folded(
    fn known_as_a_pattern(
    fn may_be_folded(&self, t: TmId) -> bool {
    fn over(k: &KCxt) -> AnyOf {
    fn parts(p: &Pat) -> Vec<&Pat> {
    fn parts_of(
    fn pattern(&mut self, el: &Elab<'_>, st: &mut Reader<'_, '_>, p: &Pat, ty: Val) -> Option<Val> {
    fn put(&self, st: &mut Reader<'_, '_>, v: Val) -> Val {
    fn type_names_each_level(&self, st: &mut Reader<'_, '_>, d: antt_terms::syntax::DefId) -> bool {
    for part in parts {
    k: &KCxt,
    k: KCxt,
    let (mut todo, mut args) = (vec![t], vec![t; takes.count()]);
    let (mut todo, mut more) = (vec![(case, name, Vec::new())], None);
    let (mut todo, mut used) = (vec![case], Vec::new());
    let apart = |a: &usize, b: &usize| a <= b || beside(&names[*a], &names[*b]).is_none();
    let blanks = |n: usize| vec![Pat::Tuple(Vec::new()); n];
    let takes = parts.iter().filter(|it| matches!(it, Part::Argument(_)));
    names: &[Pat],
    pub(crate) fn arguments_as_written<'p>(&self, p: &'p Pat) -> Option<Vec<&'p Pat>> {
    pub(crate) fn as_a_pattern<P: Copy>(
    pub(crate) fn fits_at(
    pub(crate) fn patterns_to_propose(
    pub(crate) fn what_a_call_passes(
    pub(super) fn as_declared(
    pub(super) fn known(&self, g: GlobalId) -> Option<&StandsFor> {
    pub(super) fn no_pattern(&self, g: GlobalId, at: Span, why: NoPattern) -> ElabError {
    pub(super) fn what_it_stands_for(
    pub(super) fn with_patterns_folded(&self, k: &KCxt, st: &mut Reader<'_, '_>, t: TmId) -> TmId {
    solved: Vec<[Val; 2]>,
    Some(args)
    Some(more)
    st: &mut Reader<'_, '_>,
    while let Some((one, other)) = todo.pop() {
    while let Some((p, n, way)) = todo.pop() {
    while let Some(case) = todo.pop() {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
) -> Option<Vec<usize>> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A definition at the head of a pattern (spec §4.10): what it stands for, for the words of matches and for proposals.
/// For a proposal: those of the patterns `names` that share out all the values of `case`, a pattern at `ty`, each value to one; `None` if they do not. `case` is split
/// The arguments that a pattern gives, at which the call computes to `t`, as far as its text shows.
/// The steps that [`Elab::with_patterns_folded`] has for all the prints of a declaration. Past them it begins nothing more.
/// The values of a pattern, with new variables, some of which index equations solve.
/// Where the first term of a pair has one of the `args.len()` innermost variables, records what the second has there. It walks the applications and constructors that the two share.
/// wherever a name has more, and a part whose index equations clash has no values.
/// Whether the patterns `case` and `name` agree; if so, the first blank (a tuple of no parts) of `case` at which `name` has more: the way to it, and what `name` has.
fn arguments_in(parts: &[Part], ts: &Terms, t: TmId) -> Option<Vec<TmId>> {
fn beside<'n>(case: &Pat, name: &'n Pat) -> Option<Option<(Vec<usize>, &'n Pat)>> {
fn read_off(ts: &Terms, mut todo: Vec<(TmId, TmId)>, args: &mut [Option<TmId>]) {
impl AnyOf {
impl Elab<'_> {
impl Elab<'_> {
impl Elab<'_> {
pub(crate) fn names_that_cover(
pub(crate) use crate::elab::written_out::*;
pub(super) const FOLDING_STEPS: u64 = 16 * super::SHOWN_STEPS;
struct AnyOf {
use antt_terms::syntax::{Ix, Terms, Tm as K, TmId};
use crate::ast::{ArgPat, BinderId, GlobalId, ImplicitBinder, Pat, PatHead};
use crate::directory::DataInfo as _;
use crate::elab::shows::kcx::*;
use crate::matter::scope::{Finding, NoPattern};
use crate::matter::ShownTerm;
use crate::span::Span;
use std::collections::BTreeMap;
use std::rc::Rc;
use super::error::{EResult, ElabError};
use super::{Cx, Elab, KernelRef};
}
}
}
}
}
}
}
}
}
