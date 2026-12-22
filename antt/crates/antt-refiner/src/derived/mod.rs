


































                            .eval_with(antt_values::Scope::empty(cx.k.env.lv), &other, types[k]);
                            .eval_with(antt_values::Scope::empty(cx.k.env.lv), &other, types[k]);
                            definition,
                            definition,
                            limit: refused.limit,
                            sentence,
                            sentence,
                        .1;
                        .at(self.at)
                        .at(self.at)
                        .m
                        .variable(cx.depth(), self.m.type_at(cx.k, l as u32))
                        asked,
                        data,
                        data.params.len() + d,
                        definition,
                        definition,
                        KernelRejected::DerivedDefinitionAtTooLargeALevel {
                        KernelRejected::DerivedDefinitionMetALimit {
                        limit,
                        limit: Some(limit),
                        m.conv_ty(cx.depth() as usize + 1, here, there)
                        self.m
                        self.m
                        sentence,
                        sentence: Said::NOTHING,
                        Some(env[l as usize])
                        tele.push((*hyps.next().expect("a hypothesis"), pis(&doms, top.clone())));
                        values[..data.params.len() + k].to_vec(),
                        }
                        }
                    (_, sentence) => Internal::DerivedDefinitionRejectedByTheKernel {
                    (KernelKind::LevelTooLarge, sentence) => {
                    (KernelKind::ResourceLimit, sentence) => {
                    (self.env(c, &vars(&xs)), Tele::new(), all.iter().skip(1));
                    );
                    *asked = Some((c as u32, (k as u32, d as u32)));
                    .at(self.at),
                    .fields
                    .filter_map(external),
                    .iter()
                    .m
                    .moved_by(field, [env.len() as u32, n + 1, 0], &|_, l| {
                    .zip(fields)
                    [lams(&ys, first), var(h)]
                    [pis(&doms, first), pis(&doms, h_at)]
                    all[d].depended_on = !self.m.by_spelling(same);
                    depended_on: false,
                    false => KernelRejected::PreparingTheDerivedDefinitionsMetALimit {
                    hyps.next();
                    if let Some((doms, ..)) = self.recursive(c, k, &env) {
                    let (l, mut other) = (
                    let here =
                    let same = |m: &mut antt_values::Machine| {
                    let there =
                    level,
                    m,
                    named: false,
                    other[l] = self
                    pis(&tele, top.clone()),
                    std::mem::replace(&mut methods[c], var(m)),
                    tele.push(x);
                    true => KernelRejected::DerivedDefinitionMetALimit {
                    under,
                    unreachable!("a type")
                    }
                    }
                    }
                    }
                    }))
                    },
                    },
                    };
                &self.derived(it.below_ty.expect("derived"), true),
                (self
                (tree[cons].iter()).map(|c| antt_tree::names::bare(tree.name(c.name.name)).into())
                ));
                ..Derived::default()
                ..Derived::default()
                .at(at))
                .chain(kappa.then_some(self.kappa.0)),
                .copied()
                .expect("a variable of the term was given no value"),
                .filter_map(|x| k.checked_sub(x as usize + 1))
                .free_in(types[k])
                .into_iter()
                .iter()
                .put_def_with(Role::Derived, whole, more, ty, Body::Defined(body), self.at);
                all.push(Of {
                all[d].named = true;
                app(&var(steps[t as usize]), args.into_iter().chain([h]))
                args.push(x);
                body = self.m.out().lam(x, antt_values::Binder::Term, body);
                Err(Finding::internal(at, "making a projection function failed"))
                Err(KernelRejected::ElaborationMetALimit { met, stopped }.at(at))
                Err(match prepared {
                for (k, x) in self.field_tele(c, &xs).into_iter().enumerate() {
                if !all[d].depended_on {
                it.fields.push(fields);
                kappa: self.kappa.1.clone(),
                let (data, limit) = (wire, crate::drive::limit_of(it));
                let (env, mut tele, mut hyps) =
                let [x, h_at] = [xs[k], h].map(|f| app(&var(f), vars(&ys)));
                let antt_values::view::Sort::Kan(level) = self.m.sort_of(cx.depth(), ty) else {
                let fields = it.el.fields_of(data, c, &mut it.asked);
                let first = first(sort, args, h_at.clone());
                let m = self.v("m");
                let met = crate::drive::limit_of(it);
                let stopped = Box::new(self.stopped(self.mode.steps));
                let ys = bound(&doms);
                level_names,
                level_names,
                match (refused.kind, refused.sentence) {
                parts.extend(if types {
                pis(&family, app(&var(ps[t as usize].0), args)),
                pis(&self.family(s, "x"), self.universe(self.kappa.0)),
                Rc::new(X::Times(parts))
                self.by_fields(s, &mut found[s as usize])?;
                self.data.cons[c]
                self.looks.felt(crate::drive::limit_of(it));
                self.looks.felt(met);
                self.memo(c, "B", true, |s, args, _| app(&var(ps[s as usize].0), args));
                self.mk(Node::Proj(it, label)),
                self.no_confusion(s, &mut found[s as usize])?;
                self.unit(self.top)
                self.v("P"),
                shared.push((
                steps[t as usize],
                ty = self.m.out().pi(x, a, ty);
                under += usize::from(matches!(data.cons[c].fields[k], Field::Ext(_)));
                vars(&bound(ps)),
                }
                }
                }
                }
                } else {
                });
                });
                };
            &format!("{name}.rec_below"),
            &former,
            &tele,
            &whole,
            (
            (&Field::Ext(t), _) => Rc::new(X::At(t, env.clone(), self.fields[c][k].under)),
            (0..).map(|sort| ids::Sort { data: wire, sort }),
            (0..sorts).map(|s| (self.v("_"), pis(&self.family(s, "x"), top.clone()))),
            (0..sorts).map(|s| self.elim(s, high, motives.clone(), methods.clone())),
            (_, Some((doms, sort, indices))) => pis(&doms, self.sort(sort, &indices)),
            )
            )
            )
            ));
            );
            *sort,
            .chain(
            .collect()
            .collect()
            .collect()
            .collect();
            .enumerate()
            .filter(|&c| self.data.cons[c].sort == s)
            .iter()
            .map(|(n, (&y, &a))| (y, at(a, n)))
            .map(|k| (xs[k], self.field_type(c, k, &env)))
            .zip(doms)
            _ => no,
            _ => unreachable!("a data type"),
            _ => unreachable!(),
            all.extend([x].into_iter().chain(h));
            app(
            app(&var(ps[s as usize].0), args),
            asked: None,
            at,
            body,
            cx = self.bind(cx, Called::Hint(Name(0)), ty).0;
            data,
            DeclKind::Data { cons, .. } => {
            Derived {
            doms,
            el: self,
            env.push(body);
            Err(Stopped::Broke) => Err(Finding::internal(at, "deriving a definition failed")),
            Err(Stopped::Broke) => {
            Err(Stopped::Limit(it @ Limit::Body)) => antt_values::limit::limit(it),
            Err(Stopped::Limit(it @ Limit::Body)) => antt_values::limit::limit(it),
            Err(Stopped::Limit(it)) => {
            Err(Stopped::Limit(it)) => {
            false => lams(&bound(&self.family(t, "_")), self.unit(level)),
            false => lams(&self.method(c, "_").0, tuple([])),
            family.push((self.v("_"), app(&below[t as usize], args.clone())));
            fields: Vec::new(),
            for (&x, &a) in record.names.iter().zip(&record.params).rev() {
            for c in 0..data.cons.len() {
            for d in self
            found[s as usize].below_ty = Some(self.put(&whole, true, &ps, ty, body)?);
            hyps.push(h);
            id,
            if let (Some(h), Some((doms, sort, mut args))) = (h, self.recursive(c, k, &env)) {
            if let Some(k) = k.checked_sub(data.params.len()) {
            if self.data.info().plain {
            if sorts > 1 {
            in_hand: Thing::Decl(sorts[0]),
            indices,
            indices.iter().map(|&e| at(e, doms.len())).collect(),
            it.all()
            it.el.looks.mark(),
            kappa.push('\'');
            kappa: (more, kappa),
            lams(&all, tuple(parts))
            lams(&family, app(&below[t as usize], vars(&family)))
            let (all, _, parts) = self.memo(c, "b", false, |t, args, h| {
            let (all, xs, parts) =
            let (ty, body) = (
            let args = vars(&bound(&family));
            let body = if parts.is_empty() {
            let each = |sort| (ids::Sort { data: wire, sort }, none.clone());
            let family = bound(&self.family(t, "x"));
            let h = matches!(self.data.cons[c].fields[k], Field::Rec { .. }).then(|| self.v(name));
            let level_names = Vec::from_iter(self.level_names().into_iter().map(String::from));
            let mut body = self.m.out().lam(r, antt_values::Binder::Term, body);
            let mut family = self.family(t, "x");
            let mut ty = self.m.out().pi(r, dom, ty);
            let name = format!("{whole}.{}", self.m.text_of(label));
            let none = Derived {
            let parts = Tele::from_iter(parts.into_iter().map(|a| (self.v("_"), a)));
            let put = self.put_def(Role::Projection, &name, ty, Body::Defined(body), at);
            let ty = pis(&self.family(s, "x"), self.universe(self.top));
            let ty = self.eval(cx, a);
            let whole = format!("{}.Below", self.names.0[s as usize]);
            lets(&shared, tuple(each)),
            Matter::KernelRejected(KernelRejected::RefusedByTheKernel { refused }) => {
            methods.push(lams(&all, body));
            names,
            names,
            Ok(found) => found,
            Ok(found) => Ok(sorts.zip(found?).collect()),
            own: (0..data.levels).map(|p| self.m.level_param(p)).collect(),
            pad,
            params: ps.iter().zip(&data.params).enumerate().map(at_k).collect(),
            prim,
            ps,
            Rc::new(X::Times(types)),
            record.params.len() as u32,
            return None;
            return Ok((0..sorts.len() as u32).map(each).collect());
            return Ok(each);
            return Ok(Vec::new());
            return Ok(Vec::new());
            row.kernel = Kernel::Field(put?.0);
            self,
            self.data.sorts.len() as u32,
            self.el
            self.elim(s, self.top, motives, methods),
            self.family(s, "x"),
            self.looks.back_to(mark);
            self.m.meter.anew();
            self.m.reference(Node::Record(id, levels)),
            self.m.terms.labels(record.labels),
            self.mk(Node::Var(0)),
            self.own
            self.ps().into_iter().chain(indices.iter().cloned()),
            self.succ(self.top),
            self.universe(self.top),
            sort,
            sorts as usize
            sorts.iter().flat_map(cons).collect(),
            sorts.iter().map(|&d| self.whole_name(d)).collect(),
            tele,
            tele.push((
            top: self.m.level_max(more, data.universe),
            true => method(self, c),
            true => motive.clone(),
            true,
            true,
            Vec::from_iter((0..sorts).map(|s| lams(&bound(&self.family(s, "_")), top.clone())));
            {
            |el| el.each_projection(wire, whole, at, rows),
            |el| el.m,
            }
            }
            }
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
            };
        &mut self,
        &mut self,
        &mut self,
        (0..data.sorts.len() as u32).map(each).collect()
        (0..self.data.cons.len())
        (0..sorts).try_for_each(|s| self.below(s, &ps, &mut found))?;
        (0..xs.len())
        (all, xs, hyps)
        (all, xs, parts)
        (found[s as usize].below, found[s as usize].rec) = (Some(memo), Some(rec));
        (self.ps().into_iter())
        )
        ))
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        )?;
        )?;
        // (what is derived holds no text)
        // (with the nodes that bind and name it)
        ];
        all
        all.iter().map(|&x| self.pad.fresh(x)).collect()
        app(
        app(&head, self.ps().into_iter().chain(motives).chain(methods))
        app(&self.def(id, &levels), self.ps())
        asked: &mut Option<(u32, (u32, u32))>,
        c: usize,
        c: usize,
        closed(self.el.m.reference(Node::Def(d, levels)))
        closed(self.el.m.reference(Node::Record(r, levels)))
        data: &Data,
        else {
        first: impl Fn(u32, Vec<E>, E) -> E,
        for ((&field, &label), row) in record.fields.iter().zip(labels).zip(rows) {
        for (k, &a) in data.params.iter().chain(types).enumerate() {
        for (k, &x) in xs.iter().enumerate() {
        for (k, h) in hyps.into_iter().enumerate() {
        for (s, body) in (0..sorts).zip(below) {
        for c in 0..self.data.cons.len() {
        for k in (0..n).filter(|_| data.info().plain) {
        for t in (0..sorts).filter(|&t| t != s).chain([s]) {
        found[0].belows = Some(all);
        if !matches!(found, Ok(Ok(_))) {
        if data.cons.iter().any(|c| c.dims > 0) {
        if sorts == 1 {
        if tree[tree.root()].sealing.derives_nothing {
        it.el.m.meter.back(before);
        let (all, xs, hyps) = self.method(c, name);
        let (args, name) = (vars(&bound(&family)), self.names.0[s as usize].clone());
        let (before, mentioned) = (it.el.m.meter.apart(), it.el.items.mentioned);
        let (body, family) = (
        let (d, levels) = (self.el.m.def_id(id), self.el.m.levels(levels));
        let (data, Some(prim)) = (self.m.data(id), self.looks.prim()) else {
        let (data, sorts) = (self.data, self.data.sorts.len() as u32);
        let (definition, asked) = (it.in_hand, it.asked);
        let (env, mut parts) = (self.env(c, &vars(&xs)), Vec::new());
        let (former, it) = (
        let (id, levels, r) = (self.m.record_id(wire), self.own_levels(), self.m.name("r"));
        let (mark, sorts) = (
        let (mut all, mut under, n) = (Vec::new(), data.params.len(), types.len());
        let (mut cx, types) = (self.empty_cx(), &data.info().cons[c].fields);
        let (mut methods, mut shared) = (Vec::new(), Vec::new());
        let (mut pad, mut kappa) = (Pad::default(), String::from("κ"));
        let (n, labels) = (
        let (r, levels) = (self.el.m.record_id(self.prim.unit), self.el.m.levels(&[l]));
        let (sorts, high, top) = (
        let (sorts, ps) = (self.data.sorts.len() as u32, self.motives());
        let (steps, mut tele) = (Vec::from_iter((0..sorts).map(|_| self.v("F"))), ps.clone());
        let (tree, at, id) = (self.tree, self.tree[sorts[0]].name.at, self.m.data_id(wire));
        let (ty, body) = (pis(&all, ty), lams(&bound(&all), body));
        let (xs, mut all, mut hyps) = (self.field_vars(c), Vec::new(), Vec::new());
        let [ty, body] = [ty, body].map(|e| self.el.written_out(&mut self.pad, &e));
        let all = &self.data.cons[c].names[..self.fields[c].len()];
        let all = [&self.params[..], tele].concat();
        let all = app(&self.derived(all, true), vars(&bound(ps)));
        let all = self.put(
        let all = |it: &mut Gen| {
        let at = app(&self.derived(memo, true), vars(&bound(&tele)));
        let at = |t, n| Rc::new(X::At(t, env.clone(), under + n));
        let at_k = |(k, (&x, &a)): (usize, (&V, &Tm))| (x, Rc::new(X::At(a, env.clone(), k)));
        let before = self.m.meter.apart();
        let below = self.below_types(&ps, &mut found)?;
        let below = Vec::from_iter(found.iter().map(each));
        let body = app(&var(steps[s as usize]), args.iter().cloned().chain([at]));
        let cons = |&d: &DeclId| match tree[d].kind {
        let data = self.data;
        let data = self.data;
        let definition = self.in_hand;
        let dom = self.m.out().app(former, &params);
        let each = Vec::from_iter(
        let each = |(k, (&i, &a))| (i, Rc::new(X::At(a, env.clone(), self.params.len() + k)));
        let each = |c: usize| match self.data.cons[c].sort == s {
        let each = |it: &Derived| {
        let each = |s| {
        let each = |t| match t == s {
        let env = self.env(c, &vars(xs));
        let env: Rc<[E]> = env[..under].iter().cloned().chain(vars(&ys)).collect();
        let env: Rc<[E]> = self.ps().into_iter().chain(vars(&is)).collect();
        let env: Rc<[E]> = vars(&ps).into();
        let external = |(f, x): (&Field, &E)| matches!(f, Field::Ext(_)).then(|| x.clone());
        let Field::Rec {
        let former = closed(self.el.m.reference(Node::Data(self.id, s, levels)));
        let found = catch(
        let found = catch(&mut it, |it| it.el.m, all);
        let head = closed(self.el.m.elim_node(self.id, s, levels));
        let is = Vec::from_iter(sort.names.iter().map(|&i| self.pad.fresh(i)));
        let level_names = Vec::from_iter(self.el.level_names().into_iter().map(String::from));
        let levels = self.el.m.levels(&[&self.own[..], &[level]].concat());
        let levels = self.el.m.levels(&self.own);
        let levels = Vec::from_iter(
        let memo = self.put(&format!("{name}.below"), true, &tele, ty, body)?;
        let method = |c| {
        let methods = (0..data.cons.len()).map(each).collect();
        let methods = (0..data.cons.len()).map(method).collect();
        let more = kappa.then_some(&*self.kappa.1);
        let more = self.m.level_param(data.levels);
        let motive = |t: u32| {
        let motives =
        let motives = (0..data.sorts.len() as u32).map(each).collect();
        let motives = (0..sorts).map(motive).collect();
        let mut env = Vec::from_iter((1..=n).rev().map(|x| self.mk(Node::Var(x))));
        let mut found = vec![
        let mut it = Gen {
        let mut tele = Tele::from_iter(is.iter().zip(&sort.indices).enumerate().map(each));
        let name = self.el.m.name(name);
        let names = (
        let params = Vec::from_iter((0..n).rev().map(|x| self.mk(Node::Var(x))));
        let prepared = it.fields.len() == data.cons.len();
        let ps = Vec::from_iter(data.names.iter().map(|&x| pad.fresh(x)));
        let put =
        let rec = self.put(
        let record = self.m.record(id);
        let sort = &self.data.sorts[s as usize];
        let tele = ys
        let ty = pis(&family, app(&below[s as usize], args.clone()));
        let types = Tele::from_iter(
        let under = self.fields[c][k].under;
        let values = self.m.entries_from(cx.k.env.list, 0);
        let whole = antt_tree::names::Made::Belows.below(&self.names.0[0]);
        let ys = Vec::from_iter(names.iter().map(|&y| self.pad.fresh(y)));
        level: Level,
        match (&self.data.cons[c].fields[k], self.recursive(c, k, env)) {
        match found {
        match found {
        motive: E,
        mut method: impl FnMut(&mut Self, usize) -> E,
        name: &str,
        Ok(())
        Ok(())
        Ok((0..sorts as usize).map(|s| proj(&all, s)).collect())
        Ok(found)
        put.map(|it| it.0).map_err(|no| match &no.matter {
        Rc::new(X::Con(ConId(self.data.first_con.0 + c as u32), fields))
        s: u32,
        self.begins(whole);
        self.el.m.holds_beside(192);
        self.el.m.level_succ(l)
        self.el.m.meter.anew();
        self.el.m.meter.charge(fields.len() as u64);
        self.el.m.price_terms_anew();
        self.el.universe_text(l)
        self.elim(s, level, motives, methods)
        self.in_hand = Thing::Bare(crate::told::sym(self.el.m.name(whole)));
        self.items.mentioned = mentioned;
        self.items.writer.mentions.truncate(mentioned);
        self.m.meter.back(before);
        self.pad.fresh(name)
        Some((
        tele
        tele.extend(family);
        tele.push((self.v(name), self.sort(s, &vars(&is))));
        types: bool,
        vars(&bound(&self.params))
        while self.level_names().contains(&&*kappa) {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } = &self.data.cons[c].fields[k]
        })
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
    ) -> (Vec<V>, Vec<V>, Vec<E>) {
    ) -> E {
    ) -> Vec<Of> {
    /// `R.f` for each field, in order (s4 §4.9).
    /// A derived definition at the parameters.
    /// a later field's type names it; depends on it
    /// All or none (s6 §6.7).
    /// before that: the constructor and the two fields that are being compared
    /// Each is work of its own; those before one that is refused stand.
    /// For each recursive field y two parts: `first` at its sort, indices, `y ȳ` and `h ȳ`, and the hypothesis h.
    /// how many parameters and external fields its type stands under
    /// Of a recursive field: its arguments, its sort and its indices.
    /// the declaration's levels; one more; its join with the universe
    /// the definition that is being written
    /// The eliminator of a sort that computes nothing at the other sorts.
    /// The fields with a hypothesis called `name` after each recursive one: all binders, the fields, the hypotheses by field.
    /// The indices of a sort, and an element called `name`.
    /// The levels of a constructor's fields, and which of them later ones name and depend on (s6 §6.7).
    /// the whole names of the sorts, and the names of the constructors
    /// What the types of a constructor's fields stand under, where these are the fields.
    asked: Option<(u32, (u32, u32))>,
    at: Place,
    data: &'h Data,
    depended_on: bool,
    el: &'e mut El<'a, 'h>,
    fields: Vec<Vec<Of>>,
    fn all(&mut self) -> Res<Vec<Derived>> {
    fn begins(&mut self, whole: &str) {
    fn below(&mut self, s: u32, ps: &Tele, found: &mut [Derived]) -> Res {
    fn below_types(&mut self, ps: &Tele, found: &mut [Derived]) -> Res<Vec<E>> {
    fn con(&self, c: usize, fields: Vec<E>) -> E {
    fn cons_of(&self, s: u32) -> Vec<usize> {
    fn def(&mut self, id: u32, levels: &[Level]) -> E {
    fn derived(&mut self, id: u32, kappa: bool) -> E {
    fn each_projection(&mut self, wire: u32, whole: &str, at: Place, rows: &mut [Declared]) -> Res {
    fn elim(&mut self, s: u32, level: Level, motives: Vec<E>, methods: Vec<E>) -> E {
    fn elim_alone(
    fn env(&mut self, c: usize, fields: &[E]) -> Rc<[E]> {
    fn family(&mut self, s: u32, name: &str) -> Tele {
    fn field_tele(&mut self, c: usize, xs: &[V]) -> Tele {
    fn field_type(&mut self, c: usize, k: usize, env: &Rc<[E]>) -> E {
    fn field_vars(&mut self, c: usize) -> Vec<V> {
    fn fields_of(
    fn memo(
    fn method(&mut self, c: usize, name: &str) -> (Vec<V>, Vec<V>, Vec<Option<V>>) {
    fn motives(&mut self) -> Tele {
    fn ps(&self) -> Vec<E> {
    fn put(&mut self, whole: &str, kappa: bool, tele: &[(V, E)], ty: E, body: E) -> Res<u32> {
    fn recursive(&mut self, c: usize, k: usize, env: &Rc<[E]>) -> Option<(Tele, u32, Vec<E>)> {
    fn sort(&mut self, s: u32, indices: &[E]) -> E {
    fn succ(&mut self, l: Level) -> Level {
    fn unit(&mut self, l: Level) -> E {
    fn universe(&mut self, l: Level) -> E {
    fn v(&mut self, name: &str) -> V {
    id: DataId,
    in_hand: Thing,
    kappa: (Level, String),
    level: Level,
    named: bool,
    names: (Vec<String>, Vec<String>),
    own: Vec<Level>,
    pad: Pad,
    params: Tele,
    prim: Prim,
    pub fn derive(&mut self, wire: u32, sorts: &[DeclId]) -> Res<Vec<(ids::Sort, Derived)>> {
    pub fn projections(&mut self, wire: u32, whole: &str, at: Place, rows: &mut [Declared]) -> Res {
    top: Level,
    under: usize,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The definitions that are derived from a data declaration (s6 §6.7), and a record's projection functions.
/// What is known of a constructor's field beside its type.
impl El<'_, '_> {
impl Gen<'_, '_, '_> {
mod by_fields;
mod confusion;
mod text;
struct Gen<'e, 'a, 'h> {
struct Of {
use antt_tree::finding::{Internal, KernelKind, KernelRejected, Matter, Said, Thing};
use antt_tree::ids;
use antt_tree::looks::Prim;
use antt_tree::made::{Declared, Role};
use antt_tree::rows::{Derived, Kernel};
use antt_tree::syntax::{DeclId, DeclKind};
use antt_tree::{Finding, Place};
use antt_values::globals::{Data, Field};
use antt_values::view::catch;
use antt_values::{ConId, DataId, Level, Limit, Name, Node, Stopped, Tm};
use crate::items::Body;
use crate::{Called, El, Res};
use std::rc::Rc;
use text::*;
}
}
}
}
