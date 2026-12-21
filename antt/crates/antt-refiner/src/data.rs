




























                            actual: self.show(it.cx, ty.val),
                            declared,
                            el.constructor(&mut sig, cx, sort, con.name, con.ty)
                            expected: self.show(it.cx, theirs),
                            first: Thing::Decl(first.d),
                            nth: it.cx.depth() + 1,
                            shown.extend(doms.iter().map(|it| it.1).chain(indices.iter().copied()))
                        ..it.clone()
                        d,
                        doms,
                        FieldOf::Ext(_, ty) => shown.push(*ty),
                        FieldOf::Rec(_, doms, _, indices) => {
                        indices,
                        its.nth(k as usize).expect("a constructor of this type"),
                        last = Some((con.ty, self.first_reading(con.ty, cx, &read.terms(), mark)));
                        let (cx, mark) = (self.once_more(cx, first)?, self.mark());
                        let found = TypeMismatch::MutualDataDifferInTheTypeOfAParameter {
                        let read = self.until_it_ends(|el| {
                        name: con.name,
                        parameter,
                        parameter_is,
                        read
                        return Err(found.at(place));
                        self.type_ends(cx, mark)?;
                        sort,
                        ty,
                        }
                        })?;
                        };
                    && let (Thing::OwnCon(d, k), Thing::Implicit(Sym(0))) = (head, binder)
                    &Field::Ext(ty) => FieldOf::Ext(x, self.settled(ty)),
                    (doms.iter().map(|it| it.1).chain(indices.clone())).collect()
                    )?;
                    .at(place));
                    .boundary
                    .collect(),
                    .cons
                    .filter(|_| first.is_some_and(|it| it.serves))
                    .iter()
                    .last()
                    .map(|it| it.map(|at| self.settled(at)))
                    .push((self.name(self.tree[x].name), (it.cx.k, ty.tm)));
                    .push(self.declared(con.name.at, Kernel::Unadmitted, &con.places, &[]));
                    con: con.next().expect("a number"),
                    con: head,
                    data,
                    declared,
                    ends_in,
                    field: binder,
                    Field::Rec {
                    first,
                    first_ends_in,
                    if self.ask(it.cx, None, ty.val, theirs) != Asked::Yes {
                    index,
                    index_is,
                    let (parameter, ty) = (x.map(Thing::Var), Some(self.show_tm(it.cx, ty.tm)));
                    let mut its = sig.cons.iter().filter(|c| sorts[c.sort as usize] == d);
                    let theirs = self.eval(it.cx, theirs);
                    let theirs = self.m.quote(there, theirs);
                    let theirs = self.m.type_at(first.params.cx.k, it.cx.depth());
                    let there = self.m.outer(first.params.cx.k, it.cx.depth());
                    match field {
                    None => {
                    return Err(ExpectedType::ParameterInNoUniverse {
                    self.former_row(it.d, &it.params, (&it.indices, &it.places), universe)?;
                    self.no_field_is_out_of_reach(
                    self.owe_type(it.cx, ty.tm, place);
                    Some(it) => Con {
                    ty.val = theirs;
                    ty: Some(ty),
                    }
                    }
                    }
                    }
                    } => FieldOf::Rec(x, self.all_settled(doms), *sort, terms(self, indices)),
                    },
                "{}{}",
                &it.params,
                (&it.indices, &it.places),
                (place.map(|it| it.name), con.fields.get(k))
                .at(at));
                .chain(indices.iter().map(|it| it.1))
                .collect(),
                .collect(),
                .fold(self.m.level_nat(0), |all, &l| self.m.level_max(all, l));
                .into_iter()
                .iter()
                .iter()
                .map(each)
                .map(|it| it.filter(|it| matches!(it, How::ByArguments(1..)))),
                .position(|(a, b)| a != b)
                .read_in
                .zip(&shared.binders)
                actual,
                at,
                at: Vec::new(),
                boundary: con
                continue;
                declared,
                declared,
                declared,
                dims: con.dims.clone(),
                expected,
                Field::Ext(ty) => vec![*ty],
                Field::Rec { doms, indices, .. } => {
                fields: con.fields.iter().map(field).collect(),
                first,
                first: Thing::Decl(first.d),
                first: Thing::Decl(first.d),
                first_takes,
                for field in &con.fields {
                if !self.m.terms.hole(ty) {
                if let BlankOrigin::Implicit { head, binder, .. }
                if let Err(parameter_is) = sort.kan() {
                if let Some(first) = first {
                implicit,
                indices.extend(self.kan_binder(&mut cx, b, sig, refuse)?);
                indices: terms(self, &con.indices),
                instance: false,
                it.0 = self.m.name(&name);
                it.cx = self.bind(it.cx, Called::Var(x), ty.val).0;
                it.d,
                it.tele
                it.vars.push(x);
                l,
                let (declared, first) = (Thing::Decl(d), Thing::Decl(sorts[0]));
                let (ends_in, first_ends_in) = (self.show_level(l), self.show_level(sig.universe));
                let (mut ty, sort) = self.type_of_group(it.cx, b.ty, &mut known)?;
                let (t, index) = (self.m.zonk(cx, t), cx.depth - 1 - own.0.depth);
                let end = self.mk(Node::Type(universe));
                let first = last.filter(|it| it.0 == con.ty).map(|it| it.1);
                let more = (&it.indices, &it.places);
                let of = Thing::Decl(d);
                let read = match sig
                let refuse = |index, index_is, ty| ExpectedType::IndexInNoUniverse {
                let ty = self.m.type_at(cx.k, k as u32);
                let ty = self.pis(&[&it.params.tele[..], &it.indices].concat(), end);
                let x = x.map_or(Name(0), |x| self.name(self.tree[x].name));
                let x = x.ok_or_else(|| TypeMismatch::ParameterWithoutAName.at(place))?;
                made.rows
                match field {
                member: Thing::Decl(d),
                Meta::Blank(b) => Some(self.origin(BlankId(b.0)).what),
                Meta::Level(_) => None,
                name.push('\'');
                name: it.0,
                nth,
                nth: k as u32 + 1,
                parameter,
                parameter_is,
                places: &places,
                places: &places,
                places: &places,
                reads: Reads::AConstructor,
                reads: Reads::AConstructorForPrints,
                reads: Reads::AFunction,
                return Err(ImplicitNotDetermined::WithNoName { of }.at(at));
                return Err(TypeMismatch::MutualDataInDifferentUniverses {
                rows.next().expect("a row").kernel = Kernel::Con(ids::Con {
                self.former_row(it.d, &it.params, more, sig.universe)?;
                self.looks.around().prefix,
                self.m.terms.hole(t) || self.m.terms.mentions(t, index, index + 1)
                self.no_member(b.ty)?;
                self.no_member(b.ty)?;
                self.show(cx, ty)
                self.tree.name(c.name.name)
                shown.extend(con.indices.iter().chain(con.boundary.iter().flatten()));
                sig.cons.push(read);
                sig.sorts[sig.sorts.len() - 1].params.cx,
                Some(&mut blank),
                Some(self.show_tm(shared.read_in[k], ty)),
                Some(Thing::Var(x)),
                sort: con.sort,
                takes,
                ty,
                ty,
                ty,
                ty,
                universe,
                Vec::from_iter(params.iter().chain(&sorts[sort as usize]).map(|it| it.1));
                {
                {
                | BlankOrigin::Field {
                |is| refuse(x.map(Thing::Var), is, self.show_tm(*cx, ty.tm)).at(self.tree.at(b.ty));
                }
                }
                }
                }
                }
                }
                }
                }
                } = it
                });
                };
                };
            && let Some(k) = (it.places.implicit.iter().zip(&first.params.places.implicit))
            &cons,
            &determined,
            &params,
            &places,
            &sorts,
            &Telescope {
            &Telescope {
            &Telescope {
            (&levels, universe),
            )
            );
            )?);
            )?;
            *cx = self.bind(*cx, x, ty.val).0;
            .any(|it| it.name == Name(0))
            .at(at));
            .at(self.tree.at(t))),
            .chain(more)
            .chain(self.boundary.as_flattened())
            .chain(sig.cons[k].places.implicit.iter().copied())
            .collect()
            .collect();
            .flat_map(|it| it.1.terms())
            .flatten()
            .flatten()
            .implicit
            .indices
            .iter()
            .iter()
            .iter()
            .iter()
            .m
            .map(hidden)
            .map(|it| it.1);
            .map(|t| (t, self.tree[t]))
            .names_a_member(ty)
            .out()
            .pis(&[&data.params[..], &info.fields].concat(), end)
            .places
            .reserve_data(wire, sorts.iter().map(|&d| cons_of(self, d).len()).sum());
            .then(|| self.find_text(ty, member))
            // (an implicit place that no use can give is at fault, and not the use that left it open)
            _ => Ok(()),
            _ => unreachable!("a data type"),
            all.push((self.binder_name(x), (cx.k, ty.tm)));
            at: [&params.at[..], &con.places.at].concat(),
            ConOf {
            cons,
            cx: self.with_ambient(shared.cx, |it| (it.declared_type, it.decl) = (true, d)),
            d,
            DeclKind::Data { cons, .. } => cons,
            else {
            empty,
            empty,
            empty,
            false => self.tree[b.vars].iter().copied().map(Some).collect(),
            Field::Ext(ty) => vec![ty.1],
            Field::Rec { doms, indices, .. } => (doms.iter().map(|it| it.1.1))
            for &b in &self.tree[binders] {
            for _ in sig.cons.iter().filter(|c| c.sort == sort) {
            for con in all {
            for con in cons.iter().filter(|it| it.sort == sort) {
            for con in sig.cons.iter().filter(|c| c.sort == sort) {
            for it in &sig.sorts {
            for it in Vec::from_iter(open) {
            for x in self.names_of_binder(b) {
            format!(
            found
            if !later.chain(con.indices.clone()).any(names) {
            if d != sorts[0] && l != sig.universe {
            if types.all(|&(_, a)| !self.m.terms.hole(a.1)) {
            implicit,
            indices,
            it.0 = self.m.name(&name);
            Kernel::Unadmitted,
            let (cx, mut last) = (sig.sorts[sort as usize].params.cx, None::<(TmId, First)>);
            let (declared, first, nth) = (Thing::Decl(d), Thing::Decl(first.d), k as u32 + 1);
            let (l, at) = self.sort_declared(&shared, d, &mut sig)?;
            let (mut known, place) = (None, self.tree.at(b.ty));
            let (parameter, ty) = (
            let (Some(Name(0)), Some((_, Field::Ext(own)))) =
            let (takes, first_takes) = (it.places.at.len() as u32, first.params.tele.len() as u32);
            let (ty, sort) = self.type_of_group(*cx, b.ty, &mut known)?;
            let (x, ty) = shared.binders[k];
            let [expected, actual] = [shared.cx, again.cx].map(|cx| {
            let a = self.settled(a);
            let again = self.shared()?;
            let all = &self.tree[cons_of(self, d)];
            let field = |(x, field): &(Option<Var>, Field)| {
            let found = TypeMismatch::MutualDataDifferInImplicitParameters {
            let found = TypeMismatch::MutualDataDifferInTheNumberOfParameters {
            let found = TypeMismatch::MutualDataDifferInTheTypeOfAParameter {
            let join = holds
            let join = self.m.solved_level(join);
            let l = self.level_over(
            let later = con.fields[k + 1..].iter().flat_map(|it| match &it.1 {
            let mut name = format!("p{k}");
            let mut shown =
            let mut types = it.params.tele.iter().chain(&it.indices);
            let names = |(cx, t): At| {
            let no =
            let open = made.unsolved.iter().filter_map(|it| match it.open {
            let x = x.map_or(Called::Hint(Name(0)), Called::Var);
            levels,
            m.data_is_kept(sig.wire, head, &params, &sorts, &cons)
            made.derived = self.derive(data, sorts)?;
            made.rows.push(self.former_row(
            of,
            own,
            params,
            Places {
            places,
            places: shared.places.clone(),
            return Err(ExpectedType::ParameterOfABlockInNoUniverse {
            return Err(ExpectedType::TypeOfADataDeclarationEndsOtherwise.at(self.tree.at(ty)));
            return Err(found.at(at));
            return Err(found.at(at));
            return Err(found.at(at));
            return Ok(());
            return Ok(());
            return Ok(());
            row.determined = self.told_by_fields(&sig, k);
            rows.next().expect("a row").kernel = Kernel::Sort(ids::Sort { data, sort });
            self.add_places(binders, &mut places);
            self.declaration_ends(mark, made)?,
            self.empty_cx(),
            self.empty_cx(),
            self.empty_cx(),
            self.look_for_the_fault_in_a_face(sig, no.kind(), bytes);
            self.m,
            self.m.data_id(sig.wire),
            self.m.out().pi(x, a, t)
            self.m.solve_level(p, join);
            self.m.solved_level(sig.universe),
            self.mark_read(ty);
            self.own_levels(),
            self.pis(&[&params.tele[..], more.0].concat(), end),
            self.same_levels(shared.cx, d, sorts[0])?;
            self.shows_nothing_hidden(it.d, (&shown, &[]), None)?;
            self.text_ends(mark)?;
            self.tree[d].name.at,
            self.type_of_con(sig, k),
            self.type_of_con(sig, k),
            sig.cons.iter().map(whole).collect(),
            sig.levels.push(sort.kan().map_err(no)?);
            sig.sorts.iter().map(|s| self.whole_name(s.d)).collect(),
            sig.sorts[0].params.tele.len() as u32,
            sig.universe = l;
            sig.wire,
            Some((t, Text::Sibling(d))) => Err(Unsupported::InductionInduction {
            Some(Implicit {
            sorts: Vec::new(),
            spelled,
            tele: shared
            Thing::Decl(d),
            Thing::Decl(sig.sorts[con.sort as usize].d),
            true => vec![None],
            ty = cod;
            universe,
            unreachable!("a data type")
            vars: Vec::new(),
            while tele.iter().chain(taken).any(|x| x.0 == it.0) || levels.contains(&&*name) {
            wire,
            }
            }
            }
            }
            }
            }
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
            });
            });
            });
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
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (0..sig.cons.len()).try_for_each(|k| self.fields_determined(&sig, k))?;
        (made.signature, made.unsolved) = (Signature::HasHoles, self.unsolved(mark));
        )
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
        )?;
        .map(drop)
        // (a place that no use can give is told before a constructor uses the type)
        // (each member reads the blocks' parameters, and two blanks are not equal)
        _ => NotExplicit::Implicit,
        all
        b: Binder,
        BinderKind::Cof => NotExplicit::Proofs,
        BinderKind::Instance => NotExplicit::Instance,
        cx: &mut Cx,
        d: DeclId,
        d: DeclId,
        d: DeclId,
        doms: Tele,
        first: Option<&SortOf>,
        for &b in &self.tree[written] {
        for &d in sorts {
        for (&d, sort) in sorts.iter().zip(0..) {
        for (it, sort) in sig.sorts.iter().zip(0..) {
        for (k, (place, &at)) in places.enumerate() {
        for (k, it) in (1..).zip(&mut all).filter(|it| it.1.0 == Name(0)) {
        for (row, k) in cons.zip(0..) {
        for (sort, it) in (0..).zip(&sig.sorts) {
        for it in &sig.sorts {
        for sort in 0..sorts.len() as u32 {
        for x in self.names_of_binder(b) {
        found.rotate_left(params.len());
        if !con
        if !whole {
        if let (Some(first), Some((k, at))) = (first, shared.open) {
        if let Ask::Derived(data) = self.mode.ask {
        if let Err(no) = &said {
        if let Some((k, at, parameter_is)) = shared.sortless {
        if let Some(first) = first
        if let Some(first) = first.filter(|f| f.params.tele.len() != it.places.at.len()) {
        if let Some(p) = blank {
        indices: Vec<At>,
        let (con, params) = (&sig.cons[k], &sig.sorts[0].params.places);
        let (cons, levels) = (Vec::from_iter(sig.cons.iter().map(con)), self.level_names());
        let (cons, levels, spelled) = Default::default();
        let (data, mut rows, mut con) = (sig.wire, made.rows.iter_mut(), 0..);
        let (declared, at) = (Thing::Decl(d), self.tree[d].name.at);
        let (id, levels, params) = (
        let (mark, cons_of) = (self.mark(), |el: &Self, d: DeclId| match el.tree[d].kind {
        let (mut all, levels) = (self.all_settled(tele), self.level_names());
        let (mut cx, mut indices, mut places) = (params.cx, Vec::new(), Places::default());
        let (mut known, mut all) = (None, Tele::new());
        let (mut places, end) = (params.places.clone(), self.mk(Node::Type(universe)));
        let (name, at) = (self.decls.first.clone(), self.tree[sig.sorts[0].d].name.at);
        let (params, hidden) = (&sig.sorts[0].params.tele, |it: &(Name, At)| {
        let (places, ty, empty) = (
        let (shared, mut blank, universe) = (self.shared()?, None, self.m.level_nat(0));
        let (ty, empty) = (
        let (ty, empty, of) = (
        let (whole, universe) = (
        let at = Vec::from_iter((0..params).map(|l| self.mk(Node::Var(depth - 1 - l))));
        let bytes = (self.items.writer).data(
        let con = |con: &Con| {
        let cons = (made.rows.iter_mut()).filter(|row| matches!(row.kernel, Kernel::Con(_)));
        let data = self.m.data(id);
        let DeclKind::Data { params, mut ty, .. } = self.tree[d].kind else {
        let depth = params + info.fields.len() as u32;
        let determined = self.determined(
        let each = |(cx, &(x, ty)): (&Cx, &(Var, Tm))| (self.name(self.tree[x].name), (cx.k, ty));
        let end = self.m.out().app(former, &[&at, &info.target[..]].concat());
        let former = self.m.reference(Node::Data(id, data.cons[k].sort, levels));
        let head = (levels.len() as u32, universe);
        let implicit = [&vec![None; params.at.len()], &con.places.implicit[..]].concat();
        let implicit = params
        let info = &data.info().cons[k];
        let member = |t| matches!(self.tree[t], Text::Sibling(_));
        let more = self
        let mut found = self.how_determined(
        let mut it = Params {
        let mut sig = Sig {
        let own = self
        let params = self.named_params(&sig.sorts[0].params.tele, &Tele::new());
        let params = self.params(shared, d, params, sig.sorts.first())?;
        let places = con.places.implicit.iter().zip(&con.places.at);
        let places = Places {
        let said = self.put_part(what, &name, bytes.clone(), at);
        let sorts = Vec::from_iter(sig.sorts.iter().map(|s| self.all_settled(&s.indices)));
        let terms = |el: &mut Self, all: &[At]| Vec::from_iter(all.iter().map(|&t| el.settled(t)));
        let Text::Type(l) = self.tree[ty] else {
        let what = What::Data(
        let whole = |c: &Con| {
        let wire = self.looks.new_item(Table::Data, &self.decls.first).0;
        made.derived = (self.derive(data, sorts)).inspect_err(|_| self.decls.stands = true)?;
        made.signature = Signature::Admitted;
        match b.vars.is_empty() {
        match self
        match self {
        more: (&Tele, &Places),
        Ok(())
        Ok(())
        Ok(())
        Ok((l, self.tree.at(ty)))
        Ok(all)
        Ok(it)
        Ok(self.declared(
        Ok(self.holes_met() == 0 && made.unsolved.is_empty())
        params: &Params,
        places.at.extend(&more.1.at);
        places.implicit.extend(&more.1.implicit);
        refuse: impl Fn(Option<Thing>, Sortless, Shown) -> ExpectedType,
        said?;
        self.add_places(written, &mut it.places);
        self.ask_dropped()?;
        self.check_forms()?;
        self.determined(
        self.families_lie_in(&mut sig)?;
        self.fields
        self.is_kept(at, |m| {
        self.m
        self.m.zonk(k, t)
        self.mark_read(ty);
        self.nothing_is_passed_over()?;
        self.put_data(&sig, universe)?;
        self.text_ends(mark)?;
        self.universe_is_joined(mark, blank, &sig.levels)?;
        shared: &Shared,
        shared: &Shared,
        sig.sorts.push(SortOf {
        sig: &mut Sig,
        sig: &mut Sig,
        sort: u32,
        tele.iter().map(|&(x, t)| (x, self.settled(t))).collect()
        tele.iter().rev().fold(end, |t, &(x, a)| {
        universe: Level,
        Vec::from_iter(
        while let Text::Pi(binders, cod) = self.tree[ty] {
        written: List<Binder>,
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
    ) -> Res<(LevelId, Place)> {
    ) -> Res<antt_tree::made::Declared> {
    ) -> Res<Params> {
    ) -> Res<Tele> {
    /// `false`: it is not put.
    /// `fields_determined` for fields that nothing names and a face has left open.
    /// A blank in a declaration's universe is the join of what it has to hold.
    /// An implicit field with no name is determined by what follows it (s4 §4.9).
    /// Constructor number k as the function of its type's parameters and its fields that it is.
    /// its own
    /// of the faces' terms
    /// of what the universe has to hold
    /// One for each position.
    /// One signature: a data type, or those of a block.
    /// path types, each with the universe in which it takes its family, its place and that of its level
    /// The names of a binder whose type lies in a universe, bound in turn; `refuse` says what else it is.
    /// The parameters as the kernel has them: `_` is `p<k>`, primed past the names that are taken.
    /// The parameters of a declaration (s4 §4.9). `first`: those of the block's first member, which these repeat.
    /// The row of a type former.
    /// Which fields tell a constructor's implicit fields exactly, and its type's parameters (s4 §4.11).
    Binder, BinderKind, DeclId, DeclKind, Label, LevelId, List, Tm as Text, TmId, Var,
    BlankOrigin, ExpectedType, ImplicitNotDetermined, Meta, Shown, Sym, Thing, TypeMismatch,
    Ext(At),
    fn fields_determined(&mut self, sig: &Sig, k: usize) -> Res {
    fn no_field_is_out_of_reach(&mut self, d: DeclId, con: &Con) -> Res {
    fn no_member(&self, ty: TmId) -> Res {
    fn put_data(&mut self, sig: &Sig, universe: Level) -> Res {
    fn sort_declared(
    fn terms(&self) -> Vec<Tm> {
    fn told_by_fields(&mut self, sig: &Sig, k: usize) -> Vec<Option<How>> {
    fn type_of_con(&mut self, sig: &Sig, k: usize) -> Tm {
    match kind {
    pub boundary: Vec<[At; 2]>,
    pub cons: Vec<Con>,
    pub cx: Cx,
    pub d: DeclId,
    pub dims: Vec<Name>,
    pub faces_at: Vec<Place>,
    pub fields: Vec<(Option<Var>, Field)>,
    pub fn all_settled(&mut self, tele: &Tele) -> Named {
    pub fn data(&mut self, sorts: &[DeclId], made: &mut Made) -> Res {
    pub fn declaration_ends(&mut self, mark: Mark, made: &mut Made) -> Res<bool> {
    pub fn former_row(
    pub fn kan_binder(
    pub fn named_params(&mut self, tele: &Tele, taken: &Tele) -> Named {
    pub fn names_of_binder(&self, b: Binder) -> Vec<Option<Var>> {
    pub fn params(
    pub fn pis(&mut self, tele: &[(Name, At)], end: Tm) -> Tm {
    pub fn settled(&mut self, (k, t): At) -> Tm {
    pub fn terms(&self) -> Vec<Tm> {
    pub fn universe_is_joined(&mut self, mark: Mark, blank: Option<u32>, holds: &[Level]) -> Res {
    pub indices: Tele,
    pub indices: Vec<At>,
    pub levels: Vec<Level>,
    pub name: Label,
    pub own: (DataId, ConId),
    pub params: Params,
    pub places: Places,
    pub places: Places,
    pub places: Places,
    pub sort: u32,
    pub sorts: Vec<SortOf>,
    pub spelled: Vec<(Thing, Level, Place, Option<Place>)>,
    pub tele: Tele,
    pub universe: Level,
    pub vars: Vec<Var>,
    pub wire: u32,
    Rec {
    Unsupported,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone)]
#[derive(Clone)]
#[derive(Clone)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `data` declarations (s4 §4.9).
/// A signature, as far as it has been read.
/// A term with the context in which it was read.
/// The parameters of a declaration, those of the blocks first.
impl Con {
impl El<'_, '_> {
impl Field {
pub enum Field {
pub fn not_explicit(kind: BinderKind) -> NotExplicit {
pub struct Con {
pub struct Params {
pub struct Sig {
pub struct SortOf {
pub type At = (values::Cx, Tm);
pub type Tele = Vec<(Name, At)>;
use antt_tree::finding::parts::{NotExplicit, Sortless};
use antt_tree::finding::{
use antt_tree::ids::{self, Table};
use antt_tree::made::{Ask, Made, Signature, What};
use antt_tree::Place;
use antt_tree::rows::{How, Kernel};
use antt_tree::syntax::{
use antt_values::write::{ConOf, FieldOf, Named};
use antt_values::{self as values, BlankId, ConId, DataId, Level, Name, Node, Tm};
use crate::block::Shared;
use crate::decl::Places;
use crate::determined::{Reads, Telescope};
use crate::seal::First;
use crate::skeleton::Implicit;
use crate::unify::Asked;
use crate::wait::Mark;
use crate::{Called, Cx, El, Res};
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
