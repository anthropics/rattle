













                                .until_it_ends(|el| el.recursive_field(sig, reading, sort, b.ty))?;
                            .into_iter()
                            .map(|(x, it)| (x, Field::Ext(it.1))),
                            .zip(all)
                            field
                            field,
                            field_is,
                            it_is,
                            last = Some(self.first_reading(b.ty, reading, &field.terms(), mark));
                            let (reading, mark) = (self.once_more(cx, last)?, self.mark());
                            let field = self
                            of,
                            self.type_ends(reading, mark)?;
                            ty: Some(ty),
                        .at(self.tree[x].at));
                        .fields
                        .filter(|_| last.is_some_and(|it| it.serves))
                        .last()
                        .then_some(e)
                        argument,
                        argument_is,
                        binder,
                        declared,
                        declared,
                        given: l,
                        is_in,
                        is_in,
                        let (of, it_is) = (declared, NeverInferred::RecursiveField);
                        names
                        None => {
                        not_explicit(b.kind),
                        path_type,
                        path_type,
                        return Err(ImplicitNotDetermined::ArgumentThatIsNeverInferred {
                        self.names_of_binder(b)[0].map(Thing::Var),
                        Some(it) => it.1.clone(),
                        takes_it_in: l,
                        ty,
                        written,
                        |field, field_is, ty| ExpectedType::FieldOfAConstructorInNoUniverse {
                        }
                        }
                        };
                    ((self.name(it.label.name), it.instance) == (place.name, place.instance))
                    );
                    );
                    .at(at));
                    .at(at),
                    .at(at),
                    .chain(&it.places.implicit)
                    .collect::<Vec<At>>();
                    .flatten(),
                    .implicit
                    .iter()
                    .iter()
                    .map(|it| (cx.k, it.tm))
                    .target(sig, cx, (of, of), t)?
                    binder,
                    binds: false,
                    con.fields.extend(
                    con.fields.push((x, field));
                    continue;
                    declared,
                    DependsOnUnadmitted::TypeOfAConstructorEndsInIt { item: path_type }.at(at),
                    ExpectedType::ArgumentOfARecursiveFieldInNoUniverse {
                    given: ls.len() as u32,
                    head: path_type,
                    if let Some(x) = x.filter(|_| b.kind != BinderKind::Explicit) {
                    late.push((b, ty, it.name));
                    let (b, out) = self.blank(cx, ty, at, BlankOrigin::StandIn, Role::Instance);
                    let (binder, written) = (
                    let all = self.kan_binder(&mut cx, b, sig, refuse)?;
                    let field = match con
                    let refuse =
                    None => TypeMismatch::FamilyOfAPathTypeInAnotherUniverse {
                    of: path_type,
                    out
                    return Err(NotASignature::BinderOfARecursiveFieldNotExplicit {
                    return Err(NotStrictlyPositive::LeftOfAnArrow.at(at));
                    return Err(self.misplaced_dimension(&self.tree[binders][k..], cod));
                    return self.spelled_path(sig, cx, con, t, g);
                    self.hover(cx, || crate::hover::Noted::Bound(x));
                    self.show_level(l),
                    self.show_level(sig.universe),
                    Some(at) => TypeMismatch::LevelArgumentOfAPathTypeIsAnother {
                    takes,
                    Thing::Decl(sig.sorts[0].d),
                    {
                    }
                    }
                    }
                    }
                    }
                    };
                &dims,
                &mut con,
                (_, Some(it)) if it.instance && self.first_open(ty).is_some() => {
                (None, Some(ArgKind::Explicit(e))) => Some(e),
                (sig, cx),
                (Some(_), _) => None,
                (Some(e), _) => self.check(cx, e, Goal::wanted(ty))?,
                (Some(place), Some(ArgKind::Named(it, e))) => {
                (Thing::Label(it.label.name, it.instance), Vec::new(), None);
                );
                );
                .at(at));
                .at(label.label.at));
                .at(upto));
                .collect();
                .find(|&k| faces.len() == 4 && faces.get(k) == face);
                .find(|b| self.names_a_member(b.ty)),
                .into_iter()
                .iter()
                .iter()
                .map(|it| (cx.k, it.tm))
                .target(sig, cx, (under, sort), t)?
                // (the later indices may tell its type)
                [l, sig.universe].map(|l| self.m.universe_at(l)),
                _ => (Some(t), false),
                _ => return None,
                _ => self.left_out_here(cx, ty, at, sort, place.expect("implicit"))?,
                applied,
                ArgKind::Explicit(e) | ArgKind::Named(_, e) => self.tree.at(e),
                ArgKind::Levels(_) => arg.upto,
                binder,
                con.indices = self
                con: head,
                crate::data_faces::Faces::Written(faces),
                cx = self.with_no_entry(cx, &self.tree[b.vars]);
                declared,
                declared,
                declared,
                declared,
                declared,
                declared_under: declared,
                definition: path_type,
                dimension,
                dimension,
                dimension,
                dimension_at,
                dimension_at,
                dimension_at,
                doms,
                doms.extend(self.kan_binder(&mut cx, b, sig, refuse)?);
                ends,
                ends_in: Thing::Decl(sig.sorts[of as usize].d),
                expected,
                family,
                fault,
                field: binder,
                for &x in &self.tree[b.vars] {
                for x in names {
                given,
                given: after.len() as u32,
                if !self.names_a_member(b.ty) {
                if b.kind != BinderKind::Explicit {
                if let Text::I = self.tree[b.ty] {
                if self.names_a_member(b.ty) {
                indices,
                indices,
                indices: sort.indices.len() as u32,
                inner: names(&self.tree[inner]),
                is_a_dimension: dim(b),
                it,
                Kernel::Sort(_) | Kernel::Record(_) | Kernel::Def(_) | Kernel::Sealed(_)
                let (declared, is_in, l) = (
                let (names, mut last) = (self.names_of_binder(b), None::<First>);
                let at = self.tree.at(b.ty);
                let binder = crate::call::binder(name, !label.instance);
                let d = self.m.def_id(id);
                let refuse = |argument, argument_is, ty| {
                mentions_a_declared_type,
                mentions_a_declared_type,
                named,
                names(&self.tree[b.vars]).first().copied(),
                not_explicit(b.kind),
                nth: (shared + params.len()) as u32 + 1,
                nth: written.len() as u32 + 1,
                operator: Thing::Written(self.tree.at(operator)),
                outer: named,
                own.places
                path_type,
                return Err(
                return Err(CannotInfer::LevelLeftBlank.at(upto));
                return Err(FurtherArguments);
                return Err(match written_at {
                return Err(NotASignature::EndsInAnotherItem {
                return Err(NotASignature::ParameterOfATargetNotUniform { nth }.at(self.tree.at(e)));
                return Err(TypeMismatch::InOtherBrackets {
                return Err(TypeMismatch::WrongNumberOfLevelArguments {
                return Ok(());
                self.compare(Site::new(cx, at, Late::Types), None, a, b, false)?
                self.fill(b, found);
                self.looks.row(g).kernel,
                self.name(label.label.name),
                self.path_shape(d, row.telescope.len(), levels.len() as u32)
                self.settle()?;
                sig.sorts[0].params.cx,
                sort,
                sort,
                Text::Global(g, _) | Text::FromOutside(g) => {
                Text::Var(_) | Text::Times(_) | Text::Ext(..) | Text::Sub(..)
                universe,
                why,
                written,
                }
                }
                }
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
                };
            &[i],
            &mut con,
            (_, Text::Section(operator, _)) => EndsInASection {
            (args, written_at) = (&args[1..], Some(upto));
            (self.tree[first.vars].first()).map_or(self.tree.at(first.ty), |&i| self.tree[i].at),
            (self.tree[t], target.map(|a| self.tree[a]))
            (sig, cx),
            (Some(of), _) => EndsInASibling {
            (Some(of), _) if of == con.sort => {
            ),
            ),
            );
            );
            );
            )?;
            *args = &args[usize::from(given.is_some())..];
            *end = place(self, u).ok_or(EndpointComputed)?;
            ..
            .and_then(negative)
            .at(at)
            .at(at)
            .at(at));
            .at(at));
            .at(it.label.at));
            .at(self.tree.at(a)));
            .at(self.tree.at(b.ty));
            .at(self.tree.at(b.ty));
            .find_text(t, |t| negative(t).is_some())
            .into_iter()
            .shared_with(&self.looks.around().blocks)
            .unwrap_or_default();
            .zip(&it.indices)
            .zip(&it.places.implicit)
            _ => DimensionsWithoutABoundary { dimensions: named },
            _ => DoesNotEndInItsType {
            _ => match self.tree[self.head_and_args(t).0] {
            _ => None,
            _ => None,
            _ => None,
            _ => origin,
            _ => return Err(NotAnExtensionType),
            _ => {
            _ if first.vars.is_empty() => DimensionNotNamed { dimension_at },
            _ if it.stuck() && !vars.contains(&it) => return Err(StuckApplication),
            _ if path => PathInAnotherType {
            all.push(out);
            binder,
            boundary,
            by_result,
            crate::data_faces::Faces::Ends(a, b),
            cx = self.with_no_entry(cx, &self.tree[dims]);
            dims,
            doms.push(self.m.force(dom));
            e.into_iter().for_each(|e| self.mark_read(e));
            faces_at,
            false => Err(OtherLevels),
            false => NotASignature::NotAFieldsForm { written }.at(at),
            false => self.blank(cx, ty, at, origin, Role::Free).1,
            fields,
            for &b in &self.tree[binders] {
            for (k, &b) in self.tree[binders].iter().enumerate() {
            head,
            if all.any(|p| p.name == name && p.instance != label.instance) {
            if blank.is_some() {
            if let Compared::Differs(_) =
            if let Some(e) = e.filter(|&e| !own(e) || self.built_as_a_dimension(e)) {
            if matches!(self.m.view(dom), View::ProofSort(_)) {
            if self.is_open(b) {
            if takes != ls.len() as u32 {
            indices,
            it => matches!(
            it.places.implicit.iter().filter(|p| p.is_none()).count() as u32,
            Kernel::Def(id) | Kernel::Sealed(id) if row.kind == Kind::Def => {
            Kernel::Unadmitted => {
            kind: ArgKind::Levels(ls),
            kind: ArgKind::Named(label, _),
            let ([a, b], cx) = (
            let (binder, written) = (
            let (dimension, dimension_at) = (Some(Thing::Var(first)), self.tree[first].at);
            let (given, expected, applied) =
            let (k, s) = (found.ok_or(NotTheTwoEndpoints)?, self.branches(face)[0]);
            let (name, mut all) = (
            let dims = Vec::from_iter(self.tree[dims].iter().map(|&i| Called::Var(i)));
            let dom = self.m.pi_dom(ty);
            let face = self.m.cof_eq(dims.get(0), r);
            let first = self.tree[dims][0];
            let found = [0, 2]
            let found = self.look_up(cx, ty, at, (sort, name), self.m.solution(b))?;
            let given = match (place, args.first().map(|a| a.kind)) {
            let indices = self
            let mut blank = None;
            let named = after.iter().any(|a| matches!(a.kind, ArgKind::Named(..)));
            let out = match (e, place) {
            let own = |e| matches!(self.tree[e], Text::Var(y) if y == x);
            let place = match arg.kind {
            let ty = self.m.eval_in(scope, ty);
            let u = self.on(faces.get(k + 1), s);
            let v = el.m.force(v);
            level = self.level_over(cx, self.tree[ls][0], upto, Some(&mut blank))?;
            name,
            names(&self.tree[first.vars]).first().copied(),
            NotASignature::EndsInADefinition {
            NotASignature::TargetNotAsDeclared {
            places,
            return DimensionNotExplicit {
            return Err(EndpointNotInTheFamily);
            return Err(FurtherArguments);
            return Err(NotASignature::FamilyLeftImplicit {
            return Err(NotASignature::FieldAfterADimension {
            return Err(NotASignature::TargetTakesNoLevels { sort }.at(arg.upto));
            return Err(NotStrictlyPositive::LeftOfAnArrow.at(self.tree.at(b.ty)));
            return Err(TypeMismatch::EndpointsOfAPathTypeLeftImplicit { path_type }.at(at));
            return Err(TypeMismatch::LevelArgumentsNotAfterTheName.at(arg.upto));
            return Err(TypeMismatch::NoImplicitArgumentOfThatName {
            return Err(TypeMismatch::PathTypeGivenTooFewArguments {
            return Err(TypeMismatch::PathTypeGivenTooManyArguments { path_type }.at(place));
            return Err(TypeMismatch::PathTypeOverTheParametersOfABlock { path_type }.at(at));
            return Err(wrong(TargetsFault::Indices {
            return Err(wrong(TargetsFault::Parameter {
            return FieldAfterADimension {
            return Ok(());
            return Ok(Field::Rec {
            scope = self.m.push_on(scope, out.val);
            self.add_places(binders, &mut con.places);
            self.boundary_of(
            self.families_lie_in(sig)?;
            self.head_and_args(t).0,
            self.mark_read(t);
            self.mark_read(t);
            self.mark_read(t);
            self.tree.at(t),
            Some(given)
            sort,
            t = cod;
            t = cod;
            Text::Ext(_, a, _) => (Some(a), true),
            Text::Ext(inner, ..) => DimensionsInSeveralTelescopes {
            Text::Global(_, passes) => Some(passes),
            Text::Global(g, _) | Text::FromOutside(g) => matches!(
            Text::Pi(..) => FieldAfterADimension {
            Text::Pi(binders, _) => self.tree[binders]
            Text::Sibling(d) => found(d).map(|k| k as u32),
            Text::Sub(..) => BoundaryInParentheses { dimensions: named },
            Thing::Decl(it.d),
            Thing::Decl(sig.sorts[con.sort as usize].d),
            Thing::OwnCon(..) => BlankOrigin::Field {
            true => (NestedRecursion::InsideAnotherType { written }.at(at)).in_text(Some(named)),
            true => Ok(Shape {
            true => self.look_up(cx, ty, at, (head, place.name), None)?,
            ty = self.m.force(ty);
            ty = self.m.pi_cod(ty, vars[l as usize]);
            upto,
            vars.iter().position(|&x| x == v)
            vars.push(self.m.variable(l, dom).1);
            View::Ext(..) => return Err(SeveralDimensions),
            View::Ext(1, ..) => {}
            View::Rigid(..) => return Err(NotRead),
            View::Rigid(d, ..) if self.m.is_sealed(d) => return Err(Sealed),
            {
            || levels == given + 1 && self.m.terms.atom(universe) == Some((given, 0))
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            }));
            }),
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
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        );
        );
        );
        )?;
        .at(at))
        .at(self.tree.at(cod))
        args: &mut &[Arg],
        at: Place,
        cx: Cx,
        Err(match (self.own_sort(sig, head), self.tree[head]) {
        Err(match a_type {
        for ((&x, e), nth) in own.vars.iter().zip(params).zip(shared as u32 + 1..) {
        for ((e, &(_, (_, ty))), &place) in written
        for (b, ty, name) in late {
        for (end, r) in ends.iter_mut().zip([Val::ZERO, Val::ONE]) {
        for (path_type, l, at, written_at) in std::mem::take(&mut sig.spelled) {
        for l in 0..places as u32 {
        head: Thing,
        if !self.m.terms.has_blank(sig.universe) {
        if (0..places).any(|k| k != family && !ends.contains(&k)) {
        if ends.iter().any(|&k| doms[k] != vars[family]) {
        if let (Text::Ext(dims, a, _), Some(Text::Pi(..))) =
        if let Some(&Arg {
        if let Some(&Arg {
        if let Some(arg) = args.first() {
        if let Some(arg) = args.iter().find(|a| matches!(a.kind, ArgKind::Levels(_))) {
        if let Some(arg) = args.iter().find(|a| matches!(a.kind, ArgKind::Levels(_))) {
        if let Some(ArgKind::Named(it, _)) = args.first().map(|a| a.kind) {
        if let Some(b) = later.iter().find(|b| !dim(b)) {
        if let Some(b) = later.iter().find(|b| b.kind != BinderKind::Explicit) {
        if let Some(b) = self
        if let Some(sort) = self.own_sort(sig, head) {
        if let Text::Ext(dims, ..) = self.tree[t] {
        if let Text::Ext(dims, _, faces) = self.tree[t] {
        if params.len() < own.vars.len() {
        if silent.places > 0 {
        if written.len() < it.indices.len() || !args.is_empty() {
        if written.len() < places.len() {
        if written[shape.family].is_none() && !sort.indices.is_empty() {
        let (after, written) = (args, self.assigned(&it.places.implicit, &mut args));
        let (binder, by_result) = (crate::call::binder(place.name, place.instance), false);
        let (dimension, dimension_at) = (
        let (family, faces) = (self.m.family(it, dims), self.m.boundary(it, dims));
        let (family, mut ends) = (place(self, family).ok_or(FamilyComputed)?, [0; 2]);
        let (first, dim) = (later[0], |b: &Binder| matches!(self.tree[b.ty], Text::I));
        let (head, args) = self.head_and_args(t);
        let (head, at, declared) = (
        let (it, own) = (&sig.sorts[of as usize], &sig.sorts[under as usize].params);
        let (mut args, at) = (&self.tree[self.head_and_args(t).1], self.tree.at(t));
        let (mut args, mut written_at) = (&self.tree[args], None);
        let (mut scope, mut all) = (Scope { list, ..cx.k.env }, Vec::new());
        let (mut ty, mut vars, mut doms) = (self.m.def_type(d, lv), Vec::new(), Vec::new());
        let (places, fields, indices, dims, boundary, faces_at) = Default::default();
        let (row, at, path_type) = (self.looks.row(h), self.tree.at(t), Thing::Item(h));
        let (sort, indices) = (
        let (takes, mut level) = ((row.level_names.len() - levels.len()) as u32, sig.universe);
        let (target, path) = match self.tree[t] {
        let (written, at) = (self.tree.at(t), self.tree.at(named));
        let [Some(a), Some(b)] = shape.ends.map(|k| written[k]) else {
        let a_type = match self.tree[head] {
        let declared = Thing::Decl(sig.sorts[sort as usize].d);
        let declared = Thing::Decl(sort.d);
        let dims = self.m.new_dims(places as u32, it);
        let each = |&place: &Option<Implicit>| {
        let found = |d| sig.sorts.iter().position(|s| s.d == d);
        let head = self.head_and_args(t).0;
        let i = Called::Hint(self.m.name("i"));
        let it = self.m.call_value(d, lv, &vars);
        let it = self.m.force(it);
        let level = self.m.inst_level(shape.universe, levels);
        let levels = self.m.levels(&levels);
        let levels = self.m.levels_of(d);
        let list = self.m.cut(cx.k.env.list, own.tele.len() as u32);
        let lv = Lenv::new(self.m.out().identity(levels), Held::NONE);
        let mentions_a_declared_type = self.names_a_member(t);
        let mut con = Con {
        let mut doms = Tele::new();
        let mut late = Vec::new();
        let mut levels = Vec::from_iter((0..silent.shared.0).map(|p| self.m.level_param(p)));
        let mut places = Vec::from_iter(self.places(skeleton));
        let named = if operator { t } else { head };
        let named = Vec::from_iter(later.iter().flat_map(|b| names(&self.tree[b.vars])));
        let names = |all: &[Var]| Vec::from_iter(all.iter().map(|&x| Thing::Var(x)));
        let negative = |t| match self.tree[t] {
        let operator = self.tree.marks(t).has(Marks::OPERATOR);
        let origin = BlankOrigin::Implicit {
        let out = match place.instance {
        let params = self.assigned(&own.places.implicit[shared..], &mut args);
        let passes = match self.tree[head] {
        let place = |el: &mut Self, v| {
        let shape = match row.kernel {
        let shape = shape.map_err(|why| {
        let shared = own.tele.len() - own.vars.len();
        let shared = row
        let silent = self.passed_silently(cx, h, shared, passes, at)?;
        let skeleton = self.skeleton_of_row(h, 0);
        let Some(t) = target else {
        let sort = &sig.sorts[con.sort as usize];
        let told = match head {
        let universe = doms[family].as_universe().ok_or(FamilyNotAType)?;
        let written = self.assigned(&places, &mut args);
        let wrong = |fault| {
        levels.extend(&silent.levels);
        levels.push(level);
        match levels == given
        match self.m.view(it) {
        match self.tree[cod] {
        match self.tree[head] {
        mut cx: Cx,
        mut cx: Cx,
        mut t: TmId,
        mut t: TmId,
        name: Label,
        Ok(())
        Ok(all)
        Ok(con)
        Ok(con)
        Ok(out)
        place: crate::skeleton::Implicit,
        places.iter().map_while(each).collect()
        places.resize(row.telescope.len(), None);
        places: &[Option<Implicit>],
        self.boundary_of(
        self.hover(cx, || crate::hover::Noted::LeftOut(at, told, out.tm));
        self.lands(sig, cx, &mut con, target, path)?;
        self.lands(sig, cx, &mut con, written[shape.family], true)?;
        self.mark_read(t);
        self.mark_read(t);
        sig.spelled.push((path_type, level, at, written_at));
        sig: &mut Sig,
        sig: &mut Sig,
        sort: u32,
        ty: Val,
        under: u32,
        use NoPathType::*;
        use NotASignature::*;
        use NotASignature::*;
        while let Text::Pi(binders, cod) = self.tree[t] {
        while let Text::Pi(binders, cod) = self.tree[t] {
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
        })
        }) = args.first()
        }) = args.first()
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
    ) -> Res<Con> {
    ) -> Res<Field> {
    ) -> Res<Out> {
    ) -> Vec<Option<TmId>> {
    /// `(ȳ : B̄) → X p̄ ē`
    /// `X p̄ ē`, where `X` is sort number `of` and the parameters are those of sort number `under` (s4 §4.9): the indices.
    /// A constructor's type ends in `h ā` (s4 §4.9).
    /// An argument that the text leaves out.
    /// Each path type so far takes its family in the universe of the declaration.
    /// left out.
    /// not write.
    /// The arguments, which are taken off `args`, for the places up to the first explicit one that has none. None: an implicit one is
    /// The constructor's own target; none: the sort at its parameters.
    /// What is wrong with dimensions that stand in a telescope; `later`: the binders from the first dimension on.
    /// Whether the definition's call at its own places comes to a path type over them. `given`: how many of its levels a use here does
    BlankOrigin, CannotInfer, DependsOnUnadmitted, ExpectedType, ImplicitNotDetermined,
    ends: [usize; 2],
    family: usize,
    fn lands(&mut self, sig: &Sig, cx: Cx, con: &mut Con, target: Option<TmId>, path: bool) -> Res {
    fn misplaced_dimension(&self, later: &[Binder], cod: TmId) -> Finding {
    fn path_shape(&mut self, d: DefId, places: usize, given: u32) -> Result<Shape, NoPathType> {
    fn recursive_field(
    fn spelled_path(&mut self, sig: &mut Sig, cx: Cx, mut con: Con, t: TmId, h: Item) -> Res<Con> {
    NestedRecursion, NotASignature, NotStrictlyPositive, Thing, TypeMismatch,
    pub fn assigned(
    pub fn constructor(
    pub fn families_lie_in(&mut self, sig: &mut Sig) -> Res {
    pub fn left_out_here(
    pub fn own_sort(&self, sig: &Sig, head: TmId) -> Option<u32> {
    pub fn target(&mut self, sig: &Sig, cx: Cx, (under, of): (u32, u32), t: TmId) -> Res<Vec<Out>> {
    universe: Level,
    }
    }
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
//! The types of declared constructors: fields, targets, dimensions (s4 §4.9).
/// What a path type's definition has at its places.
impl El<'_, '_> {
struct Shape {
use antt_tree::finding::parts::{NeverInferred, NoPathType, TargetsFault};
use antt_tree::finding::{
use antt_tree::rows::{Kernel, Kind};
use antt_tree::syntax::{Arg, ArgKind, Binder, BinderKind, Label, Marks, Tm as Text, TmId, Var};
use antt_tree::{Finding, Item, Place};
use antt_values::{DefId, Held, Lenv, Level, Scope, Val, View};
use crate::data::{At, Con, Field, Sig, Tele, not_explicit};
use crate::seal::First;
use crate::skeleton::Implicit;
use crate::unify::Compared;
use crate::wait::{Late, Role, Site};
use crate::{Called, Cx, El, Goal, Out, Res};
}
}
};
