










































                        && self.may_leave_out(self.past(known.skeleton, passed)) =>
                        constructor,
                        position,
                    "a global name stands for a constructor or a symbol",
                    .at(at)
                    at,
                    continue;
                    Err(NotASignature::RecursiveFieldInAnExternalArgument.at(at))
                    if let passed = self.passed_places(h, known)
                    Infers::ByItsGoal
                    left_out += 1;
                    let constructor = Thing::Item(c);
                    let stated = self.quote(cx, ty);
                    levels.push(self.m.level_nat(0));
                    None => self.block_parameter(cx, k as usize, at)?.0.val,
                    NotYetSupported::NothingIsDerivedForTheSort { sort }.at(at)
                    out.tm = self.mk(Node::The(stated, out.tm));
                    Scope::NoTailHelperAtThePosition {
                    Some(&it) => it,
                    Unsupported::NoDecisionOverAFunctionField { sort }.at(at)
                    }
                &self.looks.row(of).level_bounds
                (_, Some(j), Some(w)) => self.level(cx, self.tree[w][j as usize], at)?,
                (None, ..) => self.m.level_param(k),
                (Out { val: Val::DEAD, .. }, Val::STAR) => {
                (out, ty, 0, Thing::None, None)
                (out, ty, self.skeleton_of_var(x), Thing::Var(x), after)
                (out, ty, skeleton, Thing::Decl(g), after)
                (Some(j), None, _) => given.levels[j as usize],
                ));
                .skip(silent.places as usize),
                .take(own)
                _ => Infers::Yes,
                _ => NotYetSupported::NoConfusionNotDerivedForAnIndexedFamily { sort }.at(at),
                _ => {
                _ if all.rec.is_none() => {
                DependsOnUnadmitted::DerivedDefinitionsOfWhatWasNotAdmitted { sort }.at(at),
                Derived::Discrete if all.is_set.is_some() => {
                Derived::Tail(c, position) if all.diag.is_some() => {
                false => DependsOnUnadmitted::DerivedDefinitionsWereRefused { sort }.at(at),
                false => Vec::new(),
                found => Ok(found),
                from_outside,
                if !self.m.infers(out.tm) {
                Infers::ByItsGoal
                k.checked_sub(all - takes),
                k.checked_sub(given.shared.0),
                l
                let (con, of) = (head, Thing::Item(sort));
                let (mut out, ty) = self.synth(cx, h, want)?;
                let (out, ty) = self.synth(cx, r, true)?;
                let (out, ty) = self.variable(cx, x, at)?;
                let (out, ty, skeleton) = self.where_head(cx, g, at)?;
                let (ty, tm) = (self.m.eval_in(ty.cx.env, ty.tm), self.m.weaken(tm, cx.k));
                let after = Some(Unleveled::Variable);
                let after = Some(Unleveled::WhereBoundFunction);
                let after = Unleveled::Hole;
                let around = &self.looks.around().blocks[..k as usize - 1];
                let item = Thing::Item(g);
                let k = known.shared.1 - 1 - self.m.terms.var(x).expect("a parameter");
                let member = Thing::Decl(d);
                let node = self.m.reference(Node::Record(r, none));
                let passes = (!from_outside).then_some(passes);
                let ruleset = Thing::Item(g);
                let tactic = Thing::Item(g);
                let tails = all.tails.iter().find(|it| Some(it.0) == con(c));
                let text = self.known(g, at)?.ty;
                let val = self.m.later_in(tm.cx.env, tm.tm);
                LevelOrigin::StatedByCon { con, of, param }
                no.aside(Aside::OfABlocksParameter(self.calls.heads.blocks[k]))
                None => Thing::None,
                Ok((Out { tm, val }, ty))
                Ok(known)
                Ok(known) if args.is_empty() && known.levels > known.shared.0 => Infers::ByItsGoal,
                passes,
                return Err(CannotInfer::DimensionWhereATermIsRead.at(at));
                return Err(CannotInfer::TacticAsATerm { tactic }.at(at));
                return Err(DependsOnUnadmitted::NotAdmitted { item }.at(at));
                return Err(Finding::internal(
                return Err(RewriteNeedsPath::RulesetAsATerm { ruleset }.at(at));
                return Err(TypeMismatch::TakesNoLevelArguments { after }.at(at));
                return Err(Unsupported::RefersToItsOwnDeclarationGroup { member }.at(at));
                return Ok(self.block_parameter(cx, k, at)?.0.val);
                return self.derived(cx, (sort, which), passes, args, at);
                return self.projected(cx, h, out, ty);
                self.joined(g, &levels, l, new)
                self.looks.row(g).shared_with(around).unwrap_or_default()
                self.m.closed(cx.k.env.lv, text)
                self.m.type_of_reference(node).expect("a record's type")
                Some(row) => Thing::Field(row, h),
                sort,
                tails.and_then(|it| Some(it.1.iter().find(|t| t.0 == d)?.1))
                true => NotYetSupported::NothingIsDerivedForTheSort { sort }.at(at),
                true => self.block_parameters_for(cx, g, known.shared.1, at)?,
                values.push(match met.get(k as usize) {
                which,
                written,
                {
                }
                }
                }
                }
                }
                }
                }
                });
            && self.written_levels(args).is_some()
            ) {
            );
            ..State::default()
            .map(|it| antt_values::data::spine(self.m.terms, it));
            .name_taken(&antt_tree::names::Made::Abbrev.below(name))
            .then(|| (ty, self.past(known.skeleton, inside)))
            .then_some(())?;
            .twin
            _ => &self.looks.row(g).level_bounds,
            _ => 0,
            _ => all,
            _ => Err(NotStrictlyPositive::TypeOfAFieldMentionsTheDeclaration.at(at)),
            _ => Infers::Yes,
            _ => LevelOrigin::Argument { head, param },
            _ => no,
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => unreachable!(),
            _ => Val::NONE,
            _ => {
            all,
            at,
            at,
            at,
            at,
            at: self.tree.at(h),
            bare: None,
            bounded,
            bounded: !self.bounds_of(g).is_empty(),
            Const::Data(d, sort) => self.m.data(d).info().sorts[sort as usize].former_ty,
            Const::Def(d) => self.m.type_text(d),
            Const::Record(r) => {
            derived,
            Derived::Ap(c) => all.ap.iter().find(|it| Some(it.0) == con(c)).map(|it| it.1),
            Derived::Below => all.below,
            Derived::BelowTy => all.below_ty,
            Derived::Diag => all.diag,
            Derived::Discrete => all.discrete,
            Derived::IsSet => all.is_set,
            Derived::NoConfusion => all.no_confusion,
            Derived::NoConfusionFn => all.no_confusion_fn,
            Derived::RecBelow => all.rec,
            Derived::Tail(c, d) => {
            for x in kept {
            head = Head::Const(Const::Def(twin), ty, levels, Leading::Passed(kept));
            head,
            head,
            head: Head::Const(Const::Def(d), ty, levels, silent.leading),
            head: Head::Term(out, ty),
            head: Head::Term(out, ty),
            infers: self.infers,
            it => matches!(it, Text::Section(..) | Text::Call(_) | Text::Hole { .. }),
            k @ 1.. if all != (0, 0) => {
            Kernel::Con(_) | Kernel::Symbol(_) => {
            Kernel::Con(c) => Some(c.con),
            Kernel::Def(d) | Kernel::Sealed(d) | Kernel::Field(d) => Const::Def(self.m.def_id(d)),
            Kernel::Record(r) => Const::Record(self.m.record_id(r)),
            Kernel::Set => {
            Kernel::Sort(it) => self.looks.derived(it).map(|it| &it.kappa),
            Kernel::Sort(s) => Const::Data(self.m.data_id(s.data), s.sort),
            Kernel::Tactic(_) => {
            Kernel::Unadmitted => {
            Kind::Con { sort: of } | Kind::Field { record: of, .. } => {
            known: crate::drive::emptied(self.known),
            leading,
            leading: Leading::Blocks(shared.1),
            left_out,
            let (f, kept) = antt_values::data::spine(self.m.terms, call);
            let (of, given) = (Thing::Item(g), written.len() as u32);
            let (twin, mut values) = (self.m.terms.def(f).expect("a twin").0, Vec::new());
            let (ty, kept) = (self.m.type_text(twin), self.m.mk_tuple(values));
            let binders = tree[tree.blocks].iter().flat_map(|b| &tree[b.params]);
            let data = self.m.data_id(kernel.data);
            let dom = self.m.pi_dom(pi);
            let l = match (
            let made = self.m.blanks_made();
            let met = match self.calls.heads.left_open {
            let new = made != self.m.blanks_made();
            let raised = self.raised(earlier[p as usize], by);
            let Some(pi) = ty.some().map(|ty| self.m.former(ty)) else {
            let tree = self.tree;
            let x = self.block_parameter_at(cx, k, dom, at)?;
            levels,
            levels.push(if bounded {
            levels: row.level_names.len() as u32,
            levels: Vec::new(),
            Matter::TypeMismatch(TypeMismatch::OfATerm { .. }) => {
            named = Some(self.matches.outside(case));
            named = Some(self.subject_named(cx, case, at)?);
            Node::Lam(_, body) => Some(body),
            Node::Pi(_, cod) => Some(cod),
            None
            None => (0, 0),
            None => matches!(known.what, Const::Def(it) if it == d).then_some([0; 2]),
            None => self.level_args(cx, (g, known.levels, known.bounded), &silent, written, at)?,
            None => Thing::Position(k as u32),
            Ok(x)
            places,
            places: shared.1,
            return Err(
            return Err(match self.m.data(data).cons.iter().any(|c| c.dims > 0) {
            return Err(match which {
            return Err(TypeMismatch::TakesNoLevelArguments { after }.at(at));
            return Err(TypeMismatch::WrongNumberOfLevelArguments { of, takes, given }.at(at));
            return false;
            return known;
            return l;
            return None;
            return None;
            return None;
            return None;
            return None;
            return None;
            return Ok(it.0.val);
            return Ok(known);
            return Ok(LevelArgs::NONE);
            self.bound_level(p, bound);
            self.calls.heads.blocks = binders.flat_map(|b| &tree[b.vars]).copied().collect();
            self.calls.heads.infers[e.ix()] = self.infers_anew(e) as u8 + 1;
            self.calls.heads.known.get_mut(&g).expect("known").bare = Some(levels);
            self.m.level_max(l, raised)
            self.m.meter.probe();
            self.passed_by_lines(cx, g, passes, &mut it, at)?;
            self.places(known.skeleton)
            shared,
            shared,
            shared,
            skeleton,
            skeleton,
            skeleton: self.past(known.skeleton, silent.places),
            skeleton: self.skeleton(&places),
            skeleton: self.skeleton_of(d),
            skeleton: self.skeleton_of_row(g, 0),
            Some((_, kept)) => Some([known.shared.1 as usize, kept.len()]),
            Some(_) => self.shared_here(cx, g, all),
            Some(it) if let Some([tm, ty]) = it.written(self.m, cx.k) => {
            Some(Kind::Con { sort }) => {
            Some(levels) => levels,
            Some(name) => Thing::Bare(sym(self.m.name(name))),
            Some(Named::Level(l)) => match self.at_level(cx, l) {
            Some(self.looks.row(g))
            Text::Con(cons) => !self.is_applied_whole(cons, args),
            Text::Con(cons) => self.con_infers(cons, args),
            Text::Derived {
            Text::Elim { motives, .. } if motives.is_empty() => Infers::No,
            Text::FromOutside(g) => return self.global(cx, g, None, args, at),
            Text::Global(g, _) | Text::FromOutside(g) => match self.known(g, self.tree.at(h)) {
            Text::Global(g, passes) => return self.global(cx, g, Some(passes), args, at),
            Text::Global(g, passes) => self.terms_given(g, passes).unwrap_or(known.shared.1),
            Text::Hole { .. } if self.written_levels(args).is_some() => {
            Text::Lam(..)
            Text::Let { body, .. } | Text::RecordUpdate(body, _) => self.infers(body),
            Text::Proj(..) | Text::ProjN(..) if self.is_printed_blank(e) => Infers::No,
            Text::Proj(r, _) | Text::ProjN(r, ..) => {
            Text::Section(..) | Text::Derived { .. } => Infers::ByItsGoal,
            Text::Section(h, _) if matches!(self.tree[h], Text::Con(_)) => Infers::No,
            Text::Sibling(d) => {
            Text::Sibling(d) | Text::Where(d) if args.is_empty() && self.skeleton_of(d) != 0 => {
            Text::Var(_) if self.built_as_a_dimension(h) => {
            Text::Var(x) => {
            Text::Where(g) => {
            thing,
            thing: match self.told.field.take() {
            thing: sort,
            thing: Thing::Decl(d),
            thing: Thing::Item(g),
            true if self.looks.row(g).kernel != Kernel::Unadmitted => {
            twin: self.twin_of(row, shared.1),
            ty = self.m.pi_cod(pi, x);
            ty,
            what,
            | Text::Blank
            | Text::Call(_) => Infers::No,
            | Text::End(_)
            | Text::Hcom { .. }
            | Text::Hole { .. }
            | Text::Numeral(_)
            | Text::RecordLit(_)
            | Text::Sys(_)
            | Text::Text(_)
            | Text::Tuple(_)
            | Text::Unfold(..)
            | Text::Vin(_)
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            } else {
            });
            });
            });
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
        &mut self,
        &mut self,
        &mut self,
        (0..n as usize).map(each).collect()
        (0..shared).try_fold(body, |t, _| match self.m.node(t) {
        (g, all, bounded): (Item, u32, bool),
        (g, which): (Item, Derived),
        (Out { tm, val }, self.m.type_at(cx.k, level))
        );
        *args = args.skip(1);
        *self.calls.heads.chooses[e.ix()].insert(found)
        [Infers::Yes, Infers::ByItsGoal, Infers::No][self.calls.heads.infers[e.ix()] as usize - 1]
        all: (u32, u32),
        all: u32,
        args: &mut List<Arg>,
        args: &mut List<Arg>,
        args: &mut List<Arg>,
        at: Place,
        at: Place,
        at: Place,
        at: Place,
        at: Place,
        at: Place,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        d: DeclId,
        dom: Val,
        for k in 0..all {
        g: Item,
        g: Item,
        g: Item,
        given: &Silent,
        h: TmId,
        if !self.calls.heads.left_open {
        if all == 0 {
        if bare && known.bare.is_none() {
        if let Some(&known) = self.calls.heads.known.get(&g) {
        if let Some((p, _)) = self.m.terms.atom(l).filter(|it| open && it.1 == 0) {
        if let Some(after) = after
        if let Some(call) = (known.twin).filter(|_| silent.shared == known.shared) {
        if let Some(known) = self.calls.heads.chooses[e.ix()] {
        if let Some(passes) = passes.filter(|p| !p.steps.is_empty()) {
        if let Some(written) = written.filter(|w| w.len() as u32 != takes) {
        if self.calls.heads.blocks.is_empty() {
        if self.calls.heads.infers[e.ix()] == 0 {
        if shared == 0 || !all || row.axiom {
        it: (Out, Val),
        k: usize,
        kept.into_iter().map(place).collect()
        let ((out, ty, skeleton), at) = (self.project(cx, h, out, ty)?, self.tree.at(h));
        let (_, bound) = bounds.find(|b| b.0 as usize == earlier.len())?.clone();
        let (d, known) = (self.m.def_id(d), self.known(g, at)?);
        let (h, args) = self.head_and_args(e);
        let (head, param) = (Thing::Written(at), Thing::Bare(sym(self.m.name(name))));
        let (levels, leading, places) = (Vec::new(), Leading::Blocks(shared.1), shared.1);
        let (mut levels, mut left_out) = (Vec::new(), 0);
        let (out, ty) = self.at_level(cx, level);
        let (out, ty, skeleton, thing, after) = match self.tree[h] {
        let (row, none) = (self.looks.row(g), antt_values::Levels::NONE);
        let (row, skeleton) = (self.looks.row(g), self.skeleton_of_row(g, 0));
        let (row, sort) = (self.looks.row(g), Thing::Item(g));
        let (Text::Global(g, _) | Text::FromOutside(g)) = self.tree[h] else {
        let (Thing::Item(g) | Thing::Field(g, _)) = head else {
        let (tree, (h, args)) = (self.tree, self.head_and_args(e));
        let (ty, all) = (self.m.type_text(d), self.m.levels_of(d));
        let all = row.blocks.len() <= mine.len() && row.blocks.iter().zip(mine).all(inside);
        let all = self.m.levels(&levels);
        let ArgKind::Levels(levels) = self.tree[*args].first()?.kind else {
        let at = self.tree.at(h);
        let bare = written.is_none() && silent.shared == known.shared && silent.levels.is_empty();
        let body = self.m.body_text(d, Held::NONE)?;
        let bounded = !self.bounds_of(g).is_empty();
        let call = (passes.steps.is_empty()).then(|| self.twin_of(row, shared))??;
        let con = |c| match self.looks.row(c).kernel {
        let d = self.m.def_id(wire);
        let data = self.m.data_id(kernel.data);
        let derived = false;
        let each = |k| {
        let found = match which {
        let given = Silent {
        let head = Head::Term(out, ty);
        let inside = self.passed_places(h, known);
        let inside = |(a, b): (&Block, &Block)| (a.file, a.number) == (b.file, b.number);
        let it = self.block_parameter(cx, k, at)?;
        let its_name = |k| k == h && matches!(tree[h], Text::Con(_));
        let kept = antt_values::data::spine(self.m.terms, known.twin?).1;
        let Kernel::Def(wire) = row.kernel else {
        let Kernel::Def(wire) = row.kernel else {
        let Kernel::Sort(kernel) = row.kernel else {
        let known = *self.calls.heads.known.get(&g)?;
        let known = Known {
        let known = self.calls.heads.known.get(&g)?;
        let known = self.known(g, at)?;
        let known = self.known(g, self.tree.at(h)).ok()?;
        let last = match row.kernel {
        let least = self.m.level(bound.n, Vec::new());
        let level = self.being_compiled(cx, d)?;
        let levels = match known.bare.filter(|_| bare) {
        let met = self.guarded(cx, dom, at, |el| el.meet_or(cx, at, it, dom, of_a_term));
        let mine = &self.looks.around().blocks;
        let mut bounds = self.bounds_of(g).iter();
        let mut found = match tree[h] {
        let mut head = Head::Const(known.what, known.ty, levels, silent.leading);
        let mut it = Silent {
        let mut levels = self.level_args(cx, (g, all, known.bounded), &silent, written, at)?;
        let mut named = self.named(cx, self.calls.heads.blocks[k]);
        let mut named = self.named(cx, x);
        let mut ty = match self.calls.heads.left_open {
        let name = row.level_names.get(k).or(last).expect("it is derived");
        let name = self.looks.name_of(Ref(Table::Def, wire));
        let origin = self.of_a_level_left_out(head, k);
        let own = self.m.data(data).params.len();
        let param = match row.and_then(|row| row.level_names.get(k)) {
        let place = (self.places(skeleton)).position(|it| it.is_some_and(|it| it.name == name));
        let place = |x| Some((known.shared.1 - 1 - self.m.terms.var(x)?) as usize);
        let places = Vec::from_iter(
        let row = if let Thing::Item(g) = head {
        let row = self.looks.row(g);
        let row = self.looks.row(sort);
        let shared = match passes {
        let shared = row.shared_with(&self.looks.around().blocks);
        let shared = row.shared_with(&self.looks.around().blocks)?.1;
        let shared = shared.unwrap_or_default();
        let silent = self.passed_silently(cx, g, known.shared, passes, at)?;
        let silent = self.passed_silently(cx, g, known.shared, passes, at)?;
        let Some(all) = self.looks.derived(kernel) else {
        let Some(bound) = self.bound_at(g, earlier) else {
        let Some(d) = found else {
        let takes = all - given.shared.0 - given.levels.len() as u32;
        let Text::Global(g, passes) = self.tree[name] else {
        let tm = self.m.out().var(cx.index(level));
        let twin = known
        let ty = (0..inside).try_fold(known.ty, |t, _| match self.m.node(t) {
        let ty = match what {
        let val = self.m.value_at(cx.k, level);
        let what = match row.kernel {
        let written = self.written_levels(args);
        let written = self.written_levels(args);
        levels.derived = true;
        match named {
        match row.map(|row| row.kind) {
        match self.ambient(cx).header {
        match self.looks.row(g).kind {
        match self.tree[h] {
        match self.tree[h] {
        match twin.filter(|it| self.m.terms.def(it.0).is_some_and(|it| it.0 == d)) {
        matches!(self.looks.row(g).kernel, Kernel::Def(_) | Kernel::Sealed(_))
        met.map_err(|no| match no.matter {
        Ok(it)
        Ok(known)
        Ok(LevelArgs {
        Ok(Prefix {
        Ok(Prefix {
        Ok(Prefix {
        Ok(Prefix {
        Ok(self.as_block_parameter(cx, k, it, dom, at)?.val)
        passes: Option<Passes>,
        passes: Option<Passes>,
        passes: Option<Passes>,
        place.and_then(|k| *row.determined.get(k)?) == Some(How::ByResult)
        self.as_named(cx, named, at)
        self.as_named(cx, named, at)
        self.calls.heads.blocks = params;
        self.calls.heads.chooses.resize(self.tree.tms(), None);
        self.calls.heads.infers.resize(self.tree.tms(), 0);
        self.calls.heads.known.insert(g, known);
        self.infers.clear();
        self.level_args(cx, (g, all, bounded), &given, None, at)
        self.level_blank(at, LevelOrigin::Argument { head, param })
        self.level_blank(at, origin)
        self.looks
        self.m.level_max(bound, l)
        self.m.meter.probe();
        self.m.out().level_raised(l, by, 0)
        self.mark_read(h);
        self.places(skeleton).flatten().any(|it| !it.instance)
        self.written_levels(args);
        shared: (u32, u32),
        Some((self.m.def_id(wire), shared as usize, call))
        Some(bound.params.iter().fold(least, |l, &(p, by)| {
        Some(levels)
        Some(Prefix {
        State {
        tree.kids(e, |k| found = found || !its_name(k) && self.may_choose(k));
        while let Some(Named::Subject(case)) = named {
        while let Some(Named::Subject(case)) = named {
        written: Option<List<LevelId>>,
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
        } else {
        })
        })
        })
        })
        })
        })
        })
        })
        }))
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
    ) -> Option<Prefix> {
    ) -> Res<LevelArgs> {
    ) -> Res<LevelArgs> {
    ) -> Res<Out> {
    ) -> Res<Prefix> {
    ) -> Res<Prefix> {
    ) -> Res<Silent> {
    /// A level argument that is left out of a definition derived for `sort`, whose name stands at `at`.
    /// A level argument that is left out.
    /// A parameter with a bound is passed its join with the bound. `open`: `l` is a new blank.
    /// A use of `g` has `d` at its head: itself, or its twin, which takes so many arguments in place of so many parameters.
    /// A written variable, with its value and type.
    /// Block parameter `k`, which is `it`, at the type `dom`.
    /// for each of them: more than a level was open when it had been read
    /// From this place on there is an implicit one that no look-up fills.
    /// further levels
    /// How far the text can do without a type to be checked against. It orders work and decides nothing.
    /// How many places a use of the name fills with nothing written.
    /// how many places of the telescope that fills
    /// Of a definition that is no field: its type as it is written, and its implicit places.
    /// of a use that writes no level, in the group's blocks
    /// of each text; 0 until it is asked
    /// Only the result type determines the implicit argument of this name.
    /// parameters, a section, a tactic's call, a hole. Such text is not read before its domain.
    /// Takes the level arguments off the front.
    /// The bound of the parameter that comes after these arguments.
    /// The bounds of the level parameters that the item takes; a member's are those of its type.
    /// The call of its twin that the body of an abbreviation is, if it leaves some of its blocks' parameters unused.
    /// The entry of this level.
    /// The first `n` block parameters, as the item takes them.
    /// The function that is being compiled, as the variable that stands for it.
    /// The head `h`, which is no constructor, with the level arguments taken off `args`. `want`: its value.
    /// The level arguments where the text writes none and no line passes any.
    /// the levels and parameters of shared blocks
    /// the levels and parameters of the blocks that the group shares with it
    /// The levels and parameters of the blocks that this place shares with the item; `all`: of the group's.
    /// The levels of the item `g`, which takes `all`: the given ones, then what is written or unknown.
    /// The name as a use of it stands here, if it has a twin: itself, the parameters that it is passed, and the call of the twin.
    /// the parameters of the blocks around
    /// The parameters of the blocks that a use of the name passes, if it has a twin here.
    /// The projection `h` of a term in hand.
    /// The text holds what goes by the type that it meets, where that is open: a constructor that would state a type or its block's
    /// The value of block parameter `k` where `dom` is wanted, which may decide what the blocks have left open.
    /// their types leave something for each declaration to decide
    /// what a use from inside all its blocks stands for: its body, under their parameters
    /// What a use here passes without writing it. `passes`: none for a use from outside the blocks.
    Arg, ArgKind, DeclId, Derived, LevelId, List, Passes, Tm as Text, TmId, Var,
    Aside, CannotInfer, DependsOnUnadmitted, LevelOrigin, Matter, NotASignature,
    bare: Option<LevelArgs>,
    blocks: Vec<Var>,
    bounded: bool,
    chooses: Vec<Option<bool>>,
    fn as_named(&mut self, cx: Cx, named: Option<Named>, at: Place) -> Res<(Out, Val)> {
    fn bounds_of(&self, g: Item) -> &[(u32, antt_tree::ids::Level)] {
    fn derived(
    fn global(
    fn infers_anew(&mut self, e: TmId) -> Infers {
    fn known(&mut self, g: Item, at: Place) -> Res<Known> {
    fn level_args(
    fn passed_places(&mut self, h: TmId, known: Known) -> u32 {
    fn twin_of(&mut self, row: &Row, shared: u32) -> Option<Tm> {
    fn written_levels(&self, args: &mut List<Arg>) -> Option<List<LevelId>> {
    infers: Vec<u8>,
    known: Map<Item, Known>,
    levels: u32,
    NotStrictlyPositive, NotYetSupported, RewriteNeedsPath, Scope, Thing, TypeMismatch,
    pub fn again(mut self) -> State {
    pub fn as_block_parameter(
    pub fn at_level(&mut self, cx: Cx, level: u32) -> (Out, Val) {
    pub fn block_parameter(&mut self, cx: Cx, k: usize, at: Place) -> Res<(Out, Val)> {
    pub fn block_parameter_at(&mut self, cx: Cx, k: usize, dom: Val, at: Place) -> Res<Val> {
    pub fn block_parameters_for(&mut self, cx: Cx, g: Item, n: u32, at: Place) -> Res<Vec<Val>> {
    pub fn bound_at(&mut self, g: Item, earlier: &[Level]) -> Option<Level> {
    pub fn by_result(&mut self, head: Thing, name: Name) -> bool {
    pub fn cited_by(&mut self, g: Item, d: DefId) -> Option<[usize; 2]> {
    pub fn compiled_head(
    pub fn declared_type(&mut self, h: TmId) -> Option<(Tm, u32)> {
    pub fn derived_level_left_out(&mut self, sort: Item, k: usize, at: Place) -> Level {
    pub fn head(&mut self, cx: Cx, h: TmId, args: &mut List<Arg>, want: bool) -> Res<Prefix> {
    pub fn infers(&mut self, e: TmId) -> Infers {
    pub fn joined(&mut self, g: Item, earlier: &[Level], l: Level, open: bool) -> Level {
    pub fn kept_by_its_twin(&mut self, g: Item) -> Option<Vec<usize>> {
    pub fn level_left_out(&mut self, head: Thing, k: usize, at: Place) -> Level {
    pub fn levels_left_out(
    pub fn may_choose(&mut self, e: TmId) -> bool {
    pub fn may_leave_out(&self, skeleton: u32) -> bool {
    pub fn of_a_level_left_out(&mut self, head: Thing, k: usize) -> LevelOrigin {
    pub fn passed_silently(
    pub fn projected(&mut self, cx: Cx, h: TmId, out: Out, ty: Val) -> Res<Prefix> {
    pub fn raised(&mut self, l: Level, by: u64) -> Level {
    pub fn set_block_parameters(&mut self, params: Vec<Var>) {
    pub fn shared_here(&mut self, cx: Cx, g: Item, all: (u32, u32)) -> (u32, u32) {
    pub fn twin_here(&mut self, name: TmId) -> Option<(DefId, usize, Tm)> {
    pub fn variable(&mut self, cx: Cx, x: Var, at: Place) -> Res<(Out, Val)> {
    pub leading: Leading,
    pub left_open: bool,
    pub levels: Vec<Level>,
    pub of_no_known_type: Vec<bool>,
    pub places: u32,
    pub shared: (u32, u32),
    shared: (u32, u32),
    skeleton: u32,
    twin: Option<Tm>,
    ty: Tm,
    Unsupported,
    what: Const,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a name stands for at the head of a call (s4 §4.2, §4.11, §4.12; s6 §6.7).
/// What a call needs of an item.
/// What a use of a name passes without writing it.
impl El<'_, '_> {
impl State {
pub struct Silent {
pub struct State {
struct Known {
use antt_tree::finding::parts::Unleveled;
use antt_tree::finding::{
use antt_tree::ids::{Ref, Table};
use antt_tree::rows::{Block, How, Kernel, Kind, Row};
use antt_tree::syntax::{
use antt_tree::{Finding, Item, Place};
use antt_values::hash::Map;
use antt_values::{DefId, Held, Level, Name, Node, Tm, Val};
use crate::call::{Const, Head, Infers, Leading, Prefix};
use crate::fit::LevelArgs;
use crate::rules::of_a_term;
use crate::told::sym;
use crate::{Cx, El, Named, Out, Res};
}
}
}
}
}
};
};
