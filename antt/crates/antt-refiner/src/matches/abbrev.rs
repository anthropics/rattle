


































                        .any(|it| matches!(*it, Shape::Arg(j, false) if j == k)) =>
                        .iter()
                        .map(drop)
                        all.get(k),
                        at,
                        binder: Thing::None,
                        by_result: false,
                        cx,
                        head,
                        left.cx = el.rename(left.cx, x, crate::Named::Level(level));
                        let (its, matched) = (el.show(left.cx, its), el.show(left.cx, matched[1]));
                        let its = el.head_of_a_pattern(left.cx, (item, at))?.ty;
                        name: el.unwritten(names[k]),
                        return Err(no(item, NoPattern::OfAnotherType { its, matched }, at));
                        self.m.entry_type(ty, which, k, |_, j| all.get(j)),
                        unreachable!("headed by a definition")
                    && !row.telescope.iter().flatten().any(|it| it.instance)
                    && matches!(row.kernel, Kernel::Def(_))
                    && self.shows_its_parameters(g, tree.pat_at(p))?;
                    (
                    (0..fields.len()).filter(|&k| self.hidden_field(c, k).is_none()),
                    (0..names.len()).filter(|&k| el.hidden_field(*c, k) == Some(true)),
                    (cx, dom, Val::NONE),
                    (inner, self.m.pi_cod(v, x), Val::NONE),
                    )
                    ..it
                    .as_con(v)
                    .collect::<Option<Vec<_>>>()?;
                    .collect::<Option<Vec<_>>>()?;
                    .enumerate()
                    .iter()
                    .iter()
                    .m
                    .map(each)
                    .map(each)
                    .map_or(FIELDS, |it| self.m.con_ref(it.0).at);
                    .zip(fields.iter())
                    // (an argument of another type is told after the type of the whole)
                    // (what is matched has no place for one of them)
                    after: 0,
                    apart |= written;
                    at,
                    at,
                    cons: vec![*c],
                    el.is_the_call(left.cx, (item, at), matched, &given)
                    explicit: parts.iter().map(|it| it.1.pattern(el, args, at)).collect(),
                    fields.iter().map(each).collect::<Result<_, _>>()?,
                    if let View::Var(level) = el.m.view(v) {
                    if parts
                    labels: Labels::places(),
                    let (given, at) = (given.collect::<Option<Vec<_>>>(), tree.pat_at(p));
                    let arg = |k| left.spelled.iter().find(|it| (it.0, it.1) == (p, Some(k)));
                    let call = self.eval(cx, call);
                    let given = (0..args.len()).map(|k| Some(arg(k)?.2));
                    let name = self.m.terms.binder(self.m.text_in(whole));
                    let Some(given) = given else {
                    let syntax::Pat::Con(PatHead::Def(item), args) = tree[p] else {
                    let what = BlankOrigin::Implicit {
                    name_at: at,
                    named: instances.into_iter().map(each).collect(),
                    None => self.el.m.read(&Ren::own(cx), field).ok(),
                    of = self.m.force(of);
                    of = self.m.pi_cod(of, arg);
                    of_the_line: self.looks.row(*g).block_params() as usize,
                    parts,
                    parts.push((cx, arg, self.m.pi_dom(of)));
                    parts.push((k, self.shape_of(cx, fields.get(k), args, false)?));
                    passed_over: true,
                    pat: Pat::Variable {
                    positions: vec![Some(k)],
                    return Err(no);
                    return self.m.out().pi(name, all[0], all[1]);
                    return Some(self.m.open(call));
                    return true;
                    self.blank(cx, dom, at, what, Role::Free).1.val
                    shared: Vec::new(),
                    Some(it) => self.over_texts(cx, &it.1, field, args),
                    tm: el.quote(cx, val),
                    ty: self.m.def_type(it.d.0, it.d.1),
                    val,
                    }
                    },
                    };
                    };
                    };
                && self.m.only_element(k.depth, ty).is_some()
                && self.role(b) == Role::Free
                (all, FIELDS, Vec::from_iter(parts.iter().enumerate()))
                (name, body) = (self.m.terms.binder(t), Some(rest));
                ))
                );
                );
                ..
                ..
                .find_map(|g| Some((g, el.cited_by(g, d)?)))?;
                .into_iter()
                .map(|(it, new)| new.unwrap_or_else(|| self.quote(it.0, it.1)));
                // (a parameter that the types do not show stays out of the goal)
                [vec![Wanted::Nothing; before], vec![Wanted::Pat(pat)]].concat(),
                ];
                _ => None,
                _ => self.m.constant_node(whole),
                _ => {
                _ if self.binder_sort(dom).is_some() => return Err(no(NoPattern::CannotBeHeld)),
                _,
                all,
                all.extend(plain.then_some((g, tree.pat_at(p), it)));
                argument: k as u32 + 1,
                at,
                at: self.show(cx, v),
                at: self.show(cx, v),
                break;
                break;
                Called::Hint(self.m.terms.binder(self.m.text_in(pi))),
                clauses,
                cx,
                determined: true,
                dom,
                el.same(site(), None, [its, found], false, other)?;
                false => more(self, None),
                false => self.level_blank(at, origin),
                for &(x, v, _) in &left.names {
                for arg in all.iter() {
                for k in explicit {
                if fields.len() != 1 && labels == self.positions(fields.len()) =>
                if let (Ok(call), true) = (call.inspect_err(|no| self.passes_over(no)), held) {
                if parts.len() == all.len() =>
                item: Thing::Item(item),
                let (inner, x) = self.bind(cx, Called::Hint(Name(0)), dom);
                let (its, matched) = (el.show(cx, declared), el.show(cx, found));
                let (mut of, all) = self.m.function(whole);
                let (trial, mark) = (self.begin_trial(), self.mark());
                let (whole, none) = (&clauses[*whole_from..], Vec::new());
                let all = fields
                let all = parts
                let call = call.map(|call| self.quote(cx, call));
                let call = head.and_then(|it| self.call_is(cx, it, [v, ty], &given, mark));
                let dom = self.m.pi_dom(v);
                let each = |(k, field)| match parts.iter().find(|it| it.0 == k) {
                let each = |(part, field)| self.over_texts(cx, part, field, args);
                let each = |k: usize| Named {
                let each = |k| {
                let each = |part| self.shape_of(cx, part, args, false);
                let explicit = Vec::from_iter(
                let fields = self.el.m.as_con(v)?.1;
                let head = self.head_of_a_pattern(cx, (*g, *at)).map(|it| Head {
                let held = self.drop_trial(trial).is_nothing();
                let instances = Vec::from_iter(
                let it = self.spelled_for(p, g, args)?;
                let mut parts = Vec::with_capacity(explicit.len());
                let mut whole = left.spelled.iter().filter(|it| it.1.is_none());
                let names = &el.m.con_of(*c).2.names;
                let parts = parts.iter().map(|it| it.pattern(el, args, at)).collect();
                let plain = row.level_names.is_empty()
                let row = self.looks.row(g);
                let which = self
                no(NoPattern::OfAnotherType { its, matched })
                Ok(Out {
                Ok(self.m.def_id(d))
                Ok(Shape::Arg(k, std::mem::replace(&mut args[k].1, true)))
                Ok(Shape::Con(c, parts))
                Ok(Shape::Tuple(
                parts = (0..all.len()).map(each).collect();
                parts = vec![
                Pat::Con {
                Pat::Tuple {
                return Err(no(NoPattern::CannotBeHeld));
                return whole.iter().find_map(|it| self.held(it.id, &none).err());
                self.el.mk(Node::Con(*c, &all))
                self.el.mk(Node::Rec(labels, &all))
                self.m.con_ref(d).at,
                Shape::Arg(..) => {}
                Shape::Arg(..) => {}
                Shape::Arg(_, true) => return true,
                Shape::Con(_, parts) => todo.extend(parts.iter().map(|it| &it.1)),
                Shape::Con(_, parts) => todo.extend(parts.iter().map(|it| &it.1)),
                Shape::Tuple(parts)
                Shape::Tuple(parts) => todo.extend(parts),
                Shape::Tuple(parts) => todo.extend(parts),
                Some(Err(no)) if !self.wording || !matches!(no.matter, Matter::Scope(_)) => {
                Some(Ok(it)) => it,
                true => no(NoPattern::CannotBeHeld),
                true => self.m.level_param(k),
                ty,
                unreachable!("headed by a definition")
                Vec::from_iter(parts.iter().map(|it| (it.0, &it.1))),
                View::App(..)
                View::App(f, _) => self.quote(cx, f),
                View::Con(c, _) => return self.mk(Node::Con(c, &all)),
                View::Data(d, sort, ..) => Some((d.0, sort + 1)),
                View::Pi(..) => {
                View::Proj(_, label) => return self.mk(Node::Proj(all[0], label)),
                View::Rec(labels, _) => return self.mk(Node::Rec(labels, &all)),
                View::Record(r, ..) => Some((r.0, 0)),
                View::RecTy(..) => Some((u32::MAX, 0)),
                whole.try_for_each(|&(p, _, matched)| {
                whole_from,
                why: NoPattern::MatchesMore { matched },
                {
                | View::Call(..)
                | View::Data(..)
                | View::Record(..),
                | View::Rigid(..)
                }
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
                };
                };
                };
            && !tree[args].iter().enumerate().any(hypothesis)
            && tree[args].iter().all(explicit)
            (
            (
            (&Shape::Arg(k, _), _) => args[k],
            (cx, x) = self.bind(
            (el.tree.pat_at(p) == at && head(el, matched)? != head(el, ends_in)?).then_some(())?;
            (inner, x) = self.bind(inner, Called::Hint(name), dom);
            (Shape::Con(c, parts), _) => {
            (Shape::Con(c, parts), View::Con(d, all), View::Data(..)) if *c == d => (
            (Shape::Tuple(none), ..) if none.is_empty() => return true,
            (Shape::Tuple(none), _) if none.is_empty() => self.el.m.read(&Ren::own(cx), v).ok()?,
            (Shape::Tuple(parts), View::Rec(_, all), View::RecTy(..) | View::Record(..))
            (Shape::Tuple(parts), View::Rec(labels, fields)) => {
            (ty, Left::of_a_clause(el, d, pats, columns as usize))
            (ty, under) = (rest, under + 1);
            (View::Con(_, all), View::Data(..)) | (View::Rec(_, all), View::RecTy(..)) => {
            (View::Pi(..), _) if self.partial(v).is_none() => {
            (View::Proj(r, _), _) => parts.push((cx, r, Val::NONE)),
            )
            ) => {
            ),
            );
            .at(at)),
            .iter()
            .map(|&(cx, v, ty)| self.by_the_names(cx, [v, ty], puts, done));
            .map_err(|why| no(item, why, at))?;
            .ok();
            .shared_with(&self.looks.around().blocks)
            .spelling(cx, d, &places)
            .unwrap_or_default();
            // (a clause that stands whole in an overlap and is not held would not pass without it)
            // (by the name that the clause gives it)
            _ => Err(DependsOnUnadmitted::NotAdmitted {
            _ => Err(NoPattern::Stops {
            _ => no,
            _ => return false,
            _ => return None,
            _ => return None,
            _ => {}
            _ if let Some(k) = args.iter().position(|it| it.0 == v).filter(|_| !head) => {
            _ if self.m.is_native(v) => Err(NoPattern::StopsAtALiteral {
            args.push(arg);
            args.push(self.block_parameter_at(cx, k, dom, at)?);
            args.push(x);
            args.push(x);
            d: (d, lv),
            d: (d, lv),
            ends_in: ty,
            Err(_) => Err(no(item, NoPattern::CannotBeHeld, at)),
            explicit.extend(written.then_some((x, false)));
            false => Err(no(item, NoPattern::Takes { arguments }, at)),
            false => Err(no(NoPattern::CannotBeHeld)),
            given[k] = if again { given[k] } else { [v, ty] };
            head,
            if let Some((t, Node::Lam(_, rest))) = body.take().map(|t| (t, self.m.node(t))) {
            if let syntax::Pat::Con(PatHead::Def(g), args) = tree[p] {
            if matches!(self.m.view(dom), View::ProofSort(_)) {
            if matches!(self.m.view(dom), View::ProofSort(_)) {
            if self.is_open(b)
            if self.shows(&it.shape, v, ty, &mut given) {
            it,
            it: (head, at),
            Kernel::Def(d) | Kernel::Sealed(d) if !self.looks.stands_by_its_signature(d) => {
            let (d, ty) = text.members[member as usize];
            let (g, [left_out, kept]) = all
            let (its, matched) = (el.show(cx, its), el.show(cx, matched));
            let (k, ty) = (self.m.row(b).cx, self.m.row(b).ty);
            let (pi, x);
            let (ty, before) = text.over[sort.min(text.over.len() - 1)];
            let all = (parts.iter().zip(new))
            let all = Vec::from_iter(all);
            let all = Vec::from_iter(el.matches.spelled.sorted().into_iter().map(|it| *it.0));
            let arg = match fits {
            let args = (it.places.iter()).map(|&k| args.get(k - left_out + kept).copied());
            let d = el.m.terms.def(head)?.0;
            let dom = self.m.pi_dom(pi);
            let dom = self.m.pi_dom(pi);
            let dom = self.m.pi_dom(ty);
            let dom = self.m.pi_dom(ty);
            let ends_in = el.spelled_out(item, at).ok()?.ends_in;
            let fits = written.then(|| at_its(self, *given.next().expect("an argument"), dom));
            let head = match self.m.view(whole) {
            let it = el.matches.spelled[&g].clone();
            let its = el.head_of_a_pattern(cx, (item, at)).ok()?.ty;
            let l = match k < shared.0 {
            let late = Late::Says(Rc::new(move |_, _| no(NoPattern::CannotBeHeld)));
            let matched = el.show(cx, matched[0]);
            let mut given = vec![[Val::NONE; 2]; it.takes];
            let mut name = self.m.terms.binder(self.m.text_in(ty));
            let other = |el: &mut Self, _| {
            let out = el.guarded(cx, its, at, |el| {
            let pi = self.m.former(ty);
            let sort = cases_of.map_or(0, |c| el.m.con_of(c).2.sort as usize);
            let syntax::Pat::Con(PatHead::Def(item), _) = el.tree[p] else {
            let ty = el.m.former(ty);
            let ty = self.m.entry_type(of, which, k, |_, j| all.get(j));
            let x;
            levels.push(self.joined(item, &levels, l, k >= shared.0));
            match el.m.view(ty) {
            match it {
            match it {
            matches!(it, &ArgPat::Explicit(_))
            Matter::Scope(Scope::DefinitionIsNoPattern {
            no(NoPattern::MatchesMore { matched })
            numbered: Default::default(),
            of_the_line: 0,
            of_the_line: Block::to_the_last_named(&row.blocks).1 as usize,
            Ok(mut left) => {
            out.map(|it| it.val)
            param: Thing::None,
            parts(&mut it, &mut todo);
            pi = self.m.former(ty);
            places: (0..args.len()).filter(|&k| places[k]).collect(),
            return Err(match open(self) {
            return Err(more(self, None));
            return Err(NoPattern::Leaves {
            return goal;
            return goal;
            return known;
            return None;
            return Ok(());
            return Ok(());
            return Ok(());
            return Ok(());
            return Ok(());
            return Ok(known.clone());
            return Some((tm, cx));
            return true;
            self.drive.member = member as usize;
            self.m.out().app(head, &all)
            self.shows(part, all.get(k), ty, given)
            shape,
            Shape::Arg(..) => {}
            Shape::Arg(_, true) => Pat::Blank {
            Shape::Arg(k, false) => args[*k].clone(),
            Shape::Con(_, parts) => todo.extend(parts.drain(..).map(|it| it.1)),
            Shape::Con(c, parts) => {
            Shape::Tuple(parts) => todo.append(parts),
            Shape::Tuple(parts) => {
            shared: args,
            shared: args,
            Site::new(cx, at, late)
            Some((args.collect::<Option<Vec<_>>>()?, it))
            Some(no(item, NoPattern::OfAnotherType { its, matched }, at))
            takes: explicit.len(),
            tm = inner;
            true => Ok(call),
            true => Ok(it),
            ty = self.m.former(ty);
            ty = self.m.former(ty);
            ty = self.m.pi_cod(pi, args[k]);
            ty = self.m.pi_cod(pi, x);
            ty = self.m.pi_cod(ty, arg);
            ty = self.m.pi_cod(ty, x);
            ty,
            ty,
            View::Con(c, fields) => {
            View::Rec(labels, fields)
            whole = self.as_a_call(cx, v, ty).unwrap_or(v);
            Why::Overlap {
            Why::WrongConstructor { place: at, .. }
            written,
            written: row.telescope.iter().enumerate().map(written).collect(),
            {
            {
            {
            | Why::ExpectedRecord { pattern: at, .. }
            | Why::NotData { pattern: at, .. }
            | Why::TupleArity { pattern: at, .. } => *at,
            |(k, place): (usize, &Option<_>)| place.is_none() && k >= row.block_params() as usize;
            |(k, place): (usize, &Option<_>)| place.is_none() && k >= row.block_params() as usize;
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            }) => none(it.0, NoPattern::Twice { matched }, it.1),
            }),
            }),
            });
            });
            });
            },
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
        (d, spelled): (DefId, Spelled),
        (written, shared): (Vec<bool>, usize),
        // (a `use` line may give what the module takes, so that is not read off the value)
        // (a host may give several one place)
        // (a value that is shared is written out)
        // (an argument that the match does not tell is not told by its type)
        // the value at the type that the definition has for it, or a stand-in while the types are compared
        [v, ty]: [Val; 2],
        all.dedup_by_key(|it| it.0);
        all.into_iter().find_map(|k| self.misfit_in(k, at))
        all.sort_by_key(|it| (size(&it.2), &self.looks.row(it.0).name));
        args: &[Tm],
        args: &mut [(Val, bool)],
        cx: antt_values::Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        done.insert((v, ty, cx.depth()), found);
        done: &mut Map<(Val, Val, u32), Option<Tm>>,
        el.m.deeper();
        el.m.holds_beside(2 * size_of::<Pat<K>>());
        el.pass_over_no_case(text.clauses[clause.0 as usize].body);
        false
        false
        for &written in &it.written[shared..] {
        for &written in places {
        for (g, at, it) in &*self.matches.named.clone() {
        for _ in 0..shared {
        for b in (mark.blanks..self.mark().blanks).map(BlankId) {
        for k in 0..row.level_names.len() as u32 {
        for k in 0..shared.1 as usize {
        for p in (0..tree.pats()).rev().map(PatId::new) {
        found
        found.map_or(goal, |t| self.eval(cx, t))
        given: &[[Val; 2]],
        given: &[[Val; 2]],
        head: bool,
        held.map(drop).map_err(|no| match no.matter {
        if !puts && (done.len() > GOAL_PARTS || done.insert((v, ty, cx.depth()), None).is_some()) {
        if !self.shows(&spelled.shape, v, of, &mut given) {
        if !spelled.shape.repeats() {
        if apart {
        if let (true, View::Con(..), View::Data(..)) = (puts, self.m.view(v), self.m.view(ty)) {
        if let Left_::Clause(member, ..) = self.text.clauses[clause.0 as usize].left {
        if let Shape::Arg(k, again) = *shape {
        if let Some(&known) = done.get(&(v, ty, cx.depth())).filter(|_| puts) {
        if let Some(k) = explicit.iter().position(|it| !it.1) {
        if let Some(known) = self.matches.spelled.get(&item) {
        if parts.len() > GOAL_PARTS {
        if self.drive.dry {
        if self.matches.named.is_empty() {
        if untold {
        it: (Item, At),
        it: (Thing, At),
        it: Head,
        left.heads(el).into_iter().find_map(|(p, cx, matched)| {
        left.state(el, ty, &wanted, text.under_a_motive.is_some())
        Left_::Case(pat) => {
        Left_::Clause(member, pats, columns) => {
        let ((head, at), (d, lv), mut args) = (it.it, it.d, it.shared);
        let (all, which, parts) = match (shape, self.m.view(v), self.m.view(of)) {
        let (arguments, tree) = (it.takes as u32, self.tree);
        let (cx, line) = (self.empty_cx(), self.decls.line.clone());
        let (d, row) = (self.defined(item, at)?, self.looks.row(item));
        let (d, row) = (self.defined(item, at)?, self.looks.row(item));
        let (d, row, mut under) = (self.defined(g, at)?, self.looks.row(g), 0);
        let (declared, shared, mut given) = (it.ty, args.len(), given.iter());
        let (found, call) = (at_its(self, matched, ty)?, self.m.call_value(d, lv, &args));
        let (head, args) = antt_values::data::spine(self.el.m.terms, tm);
        let (it, explicit) = (self.spelled_out(item, at)?, |it| {
        let (mut args, mut explicit) = (Vec::new(), Vec::new());
        let (mut ty, mut apart) = (declared, false);
        let (mut ty, mut args) = (self.m.def_type(d, lv), Vec::new());
        let (mut ty, mut args, mark) = (self.m.def_type(d, lv), Vec::new(), self.mark());
        let (mut ty, mut inner) = (self.m.def_type(d, lv), cx);
        let (mut whole, mut parts) = (v, Vec::new());
        let (text, el) = (self.text, &mut *self.el);
        let (text, el, none) = (self.text, &mut *self.el, Vec::new());
        let (tm, cx) = self.text_of(v)?;
        let (tree, cx, motive) = (el.tree, text.outer, text.under_a_motive.is_some());
        let (tree, mut all) = (self.tree, Vec::new());
        let (ty, wanted) = left_of(el, text, self.drive.cases_of, clause);
        let (ty, wanted) = left_of(el, text, self.drive.cases_of, clause.0 as usize);
        let (v, of) = *left.columns.last().expect("what is matched");
        let (zero, levels) = (self.m.level_nat(0), self.m.levels_of(d));
        let all = Vec::from_iter((0..self.text.uses.len()).filter(here));
        let at = match why {
        let at = self.tree.pat_at(p);
        let at_its = |el: &mut Self, [val, found]: [Val; 2], its| {
        let built = matches!(self.m.view(v), View::Con(..) | View::Rec(..));
        let call = self.m.call_value(d, lv, &args);
        let call = |el: &mut El| {
        let cx = self.unfolding(cx, &line);
        let found = (whole != v || new.iter().any(Option::is_some)).then(|| {
        let found = self.by_the_names(cx, [goal, Val::NONE], true, &mut Map::default());
        let head = Head {
        let head = self.head_of_a_pattern(cx, it)?;
        let head = Thing::Item(item);
        let head = |el: &mut El, ty| {
        let held = self.call_is(left.cx, head, [v, of], &given, mark);
        let held = self.held(clause, covers);
        let here = |&k: &usize| self.text.uses[k].iter().any(|it| it.1 == at);
        let hypothesis = |(k, arg): (usize, &ArgPat)| matches!(*arg, ArgPat::Explicit(p) if matches!(tree[p], syntax::Pat::Hyp(..)) && it.shape.has_in_a_tuple(k));
        let left = Left::new(cx, &Vec::new()).state(self, ty, &wanted, false);
        let levels = (0..self.m.levels_of(d)).map(|k| self.m.level_param(k));
        let levels = Vec::from_iter(levels);
        let lv = Lenv::new(self.m.levels(&levels), cx.k.held());
        let lv = Lenv::new(self.m.levels(&levels), cx.k.held());
        let lv = Lenv::new(self.m.levels(&vec![zero; levels as usize]), cx.k.held());
        let made = Rc::new(made);
        let made = self
        let mark = self.mark();
        let more = |el: &mut Self, _| {
        let mut body = self.m.body_text(d, cx.k.held());
        let mut given = vec![[Val::NONE; 2]; spelled.takes];
        let mut left = Left::new(text.outer, &none);
        let mut levels = Vec::new();
        let mut parts = Map::default();
        let mut tm = self.el.m.zonk(cx, tm);
        let mut todo = vec![self];
        let mut todo = vec![self];
        let mut todo = Vec::new();
        let mut ty = self.m.type_text(d);
        let mut wanted = vec![Wanted::Nothing; written.len() - shared];
        let named = |k| k < under && self.m.terms.mentions(ty, under - 1 - k, under - k);
        let new = parts
        let new = Vec::from_iter(new);
        let no = move |why| none(head, why, at);
        let of = self.m.force(ty);
        let Ok(left) = left else {
        let open = |el: &mut Self| passed.iter().any(|&it| el.first_open(it).is_some());
        let origin = LevelOrigin::Argument {
        let parts = |it: &mut Shape, todo: &mut Vec<Shape>| match it {
        let passed = args.get(shared..it.of_the_line).unwrap_or_default();
        let places = Vec::from_iter(row.telescope.iter().enumerate().map(written));
        let shape = self.shape_of(inner, call, &mut explicit, true)?;
        let shared = row
        let site = || {
        let size = |it: &Spelled| Reverse(super::stated::size(&it.shape));
        let Some(&(item, at)) = text.uses[clause.0 as usize].first() else {
        let Some((args, it)) = call(self.el) else {
        let spelled = Rc::new(spelled);
        let ty = if built { self.m.force(ty) } else { Val::NONE };
        let untold = open(self);
        let v = self.amb(v.val);
        let v = self.el.m.force(v);
        let v = self.m.force(v);
        let v = self.m.open(v);
        let v = self.m.open(v);
        let written =
        let written =
        mark: Mark,
        match (self.m.view(whole), self.m.view(ty)) {
        match args.len() == it.takes
        match Left::new(cx, covers).state(el, ty, &wanted, motive) {
        match self {
        match self.looks.row(item).kernel {
        match self.m.view(v) {
        match self.unsolved(mark).is_empty() {
        matched: [Val; 2],
        matched: [Val; 2],
        mut cx: Cx,
        no(item, NoPattern::NoConstructorForACase, at)
        None
        Ok(())
        Ok((0..row.block_params()).all(named))
        Ok(Head {
        Ok(made)
        Ok(Spelled {
        parts(self, &mut todo);
        parts.into_iter().all(|(k, part)| {
        puts: bool,
        self.by_the_names(cx, [goal, Val::NONE], false, &mut parts);
        self.call_is(cx, head, matched, given, mark)
        self.el.m.meter.probe();
        self.going()?;
        self.horizon(mark, Ends::ItsOwn)?;
        self.m.deeper();
        self.m.deeper();
        self.m.holds_beside(size_of::<(usize, Shape)>());
        self.m.meter.probe();
        self.m.meter.walk(4);
        self.matches.marked = None;
        self.matches.marked = Some(spelled.clone());
        self.matches.named = all.into();
        self.matches.spelled.insert(item, made.clone());
        self.outside(held)
        self.same(site(), Some(ty), [call, found], false, more)?;
        self.settle()?;
        self.told.in_a_copy = held.is_err() && !covers.is_empty();
        shape: &Shape,
        Some((self.over_texts(cx, &it.shape, v, &args)?, cx))
        Some(match (shape, self.el.m.view(v)) {
        v: Val,
        v: Val,
        wanted.push(Wanted::Marked(0));
        while let (true, Node::Pi(_, rest)) = (under < row.telescope.len() as u32, self.m.node(ty))
        while let Node::The(_, inner) | Node::InS(inner) = self.el.m.node(tm) {
        while let Some(it) = todo.pop() {
        while let Some(it) = todo.pop() {
        while let Some(mut it) = todo.pop() {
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
        })
        })
        })
        })
        })
        })
        });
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
    ) -> Option<Tm> {
    ) -> Option<Tm> {
    ) -> Res {
    ) -> Res<Val> {
    ) -> Res<Val> {
    ) -> Result<Shape, NoPattern> {
    /// `places`: which of them a pattern writes.
    /// `spelled_out` of the definition that heads this pattern, which is to give it its explicit arguments.
    /// A definition's name stands at another data or record type than the definition ends in.
    /// An argument stands in it a second time.
    /// at these
    /// Before the group is read.
    /// Each definition that heads a pattern of the clause is its call in this case.
    /// None: as it stands. `ty`: `NONE` if it is not known. Without `puts` the parts are only counted.
    /// stuck here, that is left to each use.
    /// The call of the first such name that the value is.
    /// the explicit argument of this number, and whether it has stood before
    /// The first place of argument `k` is a component.
    /// the places of these arguments among all
    /// the places that only the types may tell: a `use` line may give them
    /// The text of the value; of a call of a `pattern abbrev`, what it stands for over the texts of its arguments.
    /// The type in which the definition ends, as it is written, names each parameter of its blocks.
    /// The type that a body is checked against, with calls for the constructors that the group's patterns name so.
    /// What the definition's call at variables computes to under the group's line.
    /// What was matched, with the arguments that were read off it, is the definition's call.
    /// Where an argument stands again, what the pattern matches at the definition's own type is its call. Where an index equation is
    /// which places of its telescope a pattern writes
    /// with its explicit fields, each by its position
    Arg(usize, bool),
    Con(ConId, Vec<(usize, Shape)>),
    d: (DefId, Lenv),
    ends_in: Val,
    fn as_a_call(&mut self, cx: Cx, v: Val, ty: Val) -> Option<Val> {
    fn by_the_names(
    fn call_is(
    fn defined(&mut self, item: Item, at: At) -> Res<DefId> {
    fn drop(&mut self) {
    fn has_in_a_tuple(&self, k: usize) -> bool {
    fn head_of_a_pattern(&mut self, cx: Cx, (item, at): (Item, At)) -> Res<Head> {
    fn held(&mut self, clause: ClauseId, covers: &Covers<K>) -> Res {
    fn is_the_call(
    fn misfit_in(&mut self, clause: usize, at: At) -> Option<Finding> {
    fn over_texts(
    fn repeats(&self) -> bool {
    fn shape_of(
    fn shows(&mut self, shape: &Shape, v: Val, ty: Val, given: &mut [[Val; 2]]) -> bool {
    fn shows_its_parameters(&mut self, g: Item, at: At) -> Res<bool> {
    it: (Thing, At),
    match text.clauses[clause].left {
    none(Thing::Item(item), why, at)
    of_the_line: usize,
    places: Vec<usize>,
    pub fn goal_by_the_names(&mut self, cx: Cx, goal: Val) -> Val {
    pub fn heads_no_case(&self, item: Item, at: At) -> Finding {
    pub fn misfit_of_a_definition(&mut self, why: &Why<K>) -> Option<Finding> {
    pub fn pattern(&self, el: &mut El, args: &[Pat<K>], at: At) -> Pat<K> {
    pub fn repeats_are_forced(
    pub fn spelled_for(&mut self, p: PatId, item: Item, args: List<ArgPat>) -> Res<Rc<Spelled>> {
    pub fn spelled_out(&mut self, item: Item, at: At) -> Res<Rc<Spelled>> {
    pub fn spelling(&mut self, cx: Cx, d: DefId, places: &[bool]) -> Result<Spelled, NoPattern> {
    pub fn takes(&mut self, clause: ClauseId, covers: &Covers<K>) -> Ask<()> {
    pub fn text_written_out(&mut self, v: V) -> Option<(Tm, antt_values::Cx)> {
    pub fn write_out_the_patterns(&mut self) -> Res {
    pub numbered: super::stated::Numbered,
    pub shape: Shape,
    pub takes: usize,
    Scope::DefinitionIsNoPattern { definition, why }.at(at)
    shared: Vec<Val>,
    Tuple(Vec<Shape>),
    ty: Val,
    written: Vec<bool>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
//! Patterns that a definition heads: written out as what its call computes to, and held to be that call (s4 §4.10).
/// A definition at its levels, with the parameters of the blocks that it shares with the place.
/// A goal of more parts stays as it is.
/// Frees by a loop, since a call may come to a value of any depth.
/// The type over which a clause's left side is stated, and what it writes there.
/// What the call comes to.
const GOAL_PARTS: usize = 4096;
fn left_of(el: &mut El, text: &Text, cases_of: Option<ConId>, clause: usize) -> (Val, Vec<Wanted>) {
fn no(item: Item, why: NoPattern, at: At) -> Finding {
fn none(definition: Thing, why: NoPattern, at: At) -> Finding {
impl Drop for Shape {
impl El<'_, '_> {
impl Judge<'_, '_, '_> {
impl Shape {
pub enum Shape {
pub struct Spelled {
struct Head {
use antt_matches::sem::*;
use antt_matches::text::{ClauseId, Labels, Named, Pat};
use antt_matches::why::Why;
use antt_tree::finding::parts::NoPattern;
use antt_tree::finding::{BlankOrigin, DependsOnUnadmitted, LevelOrigin, Matter, Scope, Thing};
use antt_tree::rows::{Block, Kernel};
use antt_tree::syntax::{self, ArgPat, List, PatHead, PatId};
use antt_tree::{Finding, Item, Place as At};
use antt_values::cube::FIELDS;
use antt_values::hash::Map;
use antt_values::{BlankId, ConId, DefId, Lenv, Name, Node, Ren, Tm, Val, View};
use crate::wait::{Ends, Late, Mark, Role, Site};
use crate::{Called, Cx, El, Out, Res};
use std::cmp::Reverse;
use std::rc::Rc;
use super::drive::{Left as Left_, Text};
use super::stated::{Left, Wanted};
use super::{Judge, K, V};
}
}
}
}
}
}
}
}
}
}
