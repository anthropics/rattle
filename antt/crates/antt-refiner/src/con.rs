






















































                                actual,
                                actual,
                                expected,
                                expected,
                                reason,
                                reason,
                            ..
                            _ => TypeMismatch::OfAPathConstructorApplication {
                            binds,
                            binds,
                            constructor,
                            constructor,
                            constructor: Thing::Item(known.item),
                            field: level - outer.depth(),
                            has: self.show(cx, found),
                            reaching: self.show(cx, ty),
                            remaining: cx.depth() - level,
                            Some(Solvers::OutOfScope { .. }) => TypeMismatch::OfATerm {
                            wants,
                            wants,
                            },
                            },
                        && el.is_a_function(cx, goal.ty, takes, at)? =>
                        (self.m.moves(), self.check(cx, e, goal(ty, info.named[k])));
                        ..Ren::own(cx.k)
                        .at(at)
                        .at(at));
                        .at(at),
                        .expect("a binder"),
                        .map(|(x, a)| (Give::Have(x, a), at))
                        .next()
                        _ => no,
                        _ => terms += 1,
                        _ if dims > 0 => break,
                        applied: false,
                        at,
                        call,
                        con,
                        constructor,
                        el.m.family(ty, el.m.parts(corner))
                        expected,
                        expected,
                        expected,
                        head: Head::Term(out, pi),
                        let (expected, actual) = (el.show(cx, ty), el.show(cx, found));
                        let corner = el.m.mk_tuple(vec![r; n as usize]);
                        let so_far = (at, self.m.mk_tuple(values.iter().copied()));
                        match reason.as_deref() {
                        Matter::TypeMismatch(TypeMismatch::ConstructorUsedAsAFunction {
                        own,
                        part,
                        return Err(TypeMismatch::ExpectedTypeBindsMoreThanTheConstructorTakes {
                        self.in_a_field(cx, (call, e), known, so_far, moves, no)
                        skeleton: 0,
                        src,
                        stamp,
                        thing: Thing::Item(known.item),
                        TypeMismatch::PointConstructorAtATypeEndingInAPath { expected, binders }
                        undetermined,
                        undetermined,
                        View::CofSort | View::ProofSort(_) => break,
                        View::Interval => dims += 1,
                        }
                        }
                        }
                        }) => TypeMismatch::ConstructorUsedAsAFunction {
                    &Ren {
                    (Meets::PathConstructorExpanded, at, outer.depth()),
                    (out, found) = (next.out, next.ty);
                    .any(|f| self.m.eval_with(at, &[r], f[0]) == Val::TOP)
                    .at(at))
                    .con_value(known.con, &Vec::from_iter(fields.chain([last.val]))),
                    .filter_map(|&g| self.known_con(g))
                    .find(|it| it.sort == (d, sort) && it.dims == 0 && it.explicit == it.fields),
                    .iter()
                    .m
                    .map_err(|no| self.in_a_field(cx, (call, e), known, so_far, moves, no))?;
                    [found, ty],
                    [m.keep_term(ty).0.into(), 0]
                    _ => break,
                    _ => unreachable!(),
                    actual,
                    behind.end,
                    Binder::Dim
                    Binder::Term
                    builds: actual,
                    constructor: Thing::Item(known.item),
                    dims += n;
                    el.check_point(cx, w, known, goal, takes)
                    el.con_at(known, ty, w.name)
                    el.expanded(outer, inner, e, known, it, goal)
                    el.in_its_blocks(cx, known, ty, w.name)?;
                    Err(CannotInfer::ConstructorAtAnOpenType {
                    Err(it.at(w.name))
                    expected,
                    expected,
                    false => self.check_path_con(cx, w, known, goal, behind),
                    false => {
                    Goal { ty, ..goal },
                    Head::Term(_, whole) => whole,
                    if !matches!(self.m.view(pi), View::Pi(..)) {
                    if let Some((known, takes)) = short
                    let (call, expected) = (at, expected(el));
                    let (line, given) = (self.line_type(known), self.m.parts(part));
                    let (moves, found) =
                    let (text, more) = (List::EMPTY, &[(Give::Have(x, a), at)][..]);
                    let (x, a) = self.at_level(cx, level);
                    let args = Vec::from_iter((0..params).map(param));
                    let at = self.m.new_dims(depth, end);
                    let dom = self.m.data(known.sort.0).params[k];
                    let dom = self.m.pi_dom(end);
                    let expected = expected(el);
                    let it = CannotInfer::SharedConstructorAtAnOpenType {
                    let levels = m.out().identity(data.levels);
                    let next = next.map_err(|no| match no.matter {
                    let next = self.apply(cx, e, prefix, Gives { text, more }, End::Keep, true);
                    let out = found.map_err(|no| {
                    let param = |k| m.out().var(params + fields - 1 - k);
                    let pi = self.m.former(found);
                    let prefix = Prefix {
                    let sort = m.reference(Node::Data(d, own.sort, levels));
                    let target = m.out().app(sort, &[&args[..], &info.target].concat());
                    let ty = find(m);
                    let whole = self.m.closed(Lenv::of(given.get(0)), line);
                    let x = self.m.variable(depth, dom).1;
                    match self.m.view(dom) {
                    None => BlankOrigin::StatedByCon {
                    None => bound
                    None,
                    over_fields(m, con, target)
                    reason,
                    reason,
                    return Ok(None);
                    return self.meet(cx, w.e, it.out, it.ty, goal);
                    self.left_unsaid(cx, On::Blank(b), (con, at));
                    self.m.along(whole, given.from(1), false)
                    self.m.eval_with(Scope::empty(lv), &args[..k], dom)
                    self.m.family(end, at)
                    self.m.pi_cod(end, x)
                    Site::new(cx, at, late),
                    Some(e) => (Give::Text(*e), at),
                    Some(from) => BlankOrigin::Refined { from, part },
                    terms.push(out.tm);
                    true => self.check_point(cx, w, known, goal, behind.terms),
                    true => TypeMismatch::PointConstructorAtAPath {
                    true,
                    unreachable!()
                    values.push(out.val.some().unwrap_or(Val::STAR));
                    View::Ext(n, ..) => {
                    View::Pi(a, _) if matches!(el.m.node(a), Node::Interval) => el.m.pi_cod(ty, r),
                    |el, reason| {
                    }
                    }
                    }
                    }
                    }
                    })?;
                    })?;
                    },
                    },
                    },
                    },
                    };
                    };
                && (direct || point && w.open + self.missing(known, written) == behind.terms);
                && (known.explicit == known.fields || !point && w.open == 0);
                && self.known_con(g).is_some_and(|it| it.fields + it.dims == 0)
                (e, ty) = (field, self.m.eval_with(at, &values, info.fields[k]));
                (self.m.params(form).to_vec(), Vec::new(), e, ty);
                (Text::Con(cons), View::Data(d, sort, ..)) => (self.tree[cons].iter())
                )
                );
                )?;
                ..w
                .at(at));
                .filter(|&it| self.m.kind_of(it) == Some(antt_values::Kind::PathConPart))
                .filter_map(explicit)
                .iter()
                .nth(known.explicit as usize);
                .ok()?;
                _ => break,
                _ => None,
                _ => None,
                _ => self.m.open(ty),
                all[k] = Val::STAR;
                antt_tree::finding::Unsupported::RefersToItsOwnDeclarationGroup { member }.at(name),
                ArgKind::Explicit(e) => Some(self.tree.at(e)),
                at_a_corner(self, Val::ZERO).or_else(|| at_a_corner(self, Val::ONE))
                behind.dims > 0 || behind.terms + written.saturating_sub(known.explicit) >= takes;
                break found
                call: at,
                constructor,
                constructor,
                constructor,
                constructor: Thing::Item(known.item),
                constructor: Thing::Item(known.item),
                continue;
                continue;
                cx = self.arrived(cx, e);
                el.apply(inner, w.e, prefix, gives, End::Keep, false)?;
                el.builds((inner, at), known, (cx, goal.ty), [ty, own])?;
                el.m.read(
                expected,
                expected,
                expected: el.show(cx, ty),
                expected: self.show(cx, goal.ty),
                faces
                false => direct && (known.plain && known.dims == 1 && prefix || w.open > 0),
                false => self.m.former(shown),
                false => TypeMismatch::ConstructorBuildsAnotherType {
                false => Val::NONE,
                false => Val::NONE,
                for level in outer.depth()..cx.depth() {
                gives: Gives { text, more: &more },
                if k + 1 < args.len() {
                if k < self.of_its_blocks(con).1 {
                if known.plain {
                kept.map_or_else(|| find(self.m), |it| Tm(it[0] as u32))
                known.filter(|it| it.fields > 0 && whole(it) && self.m.indices(form).is_empty());
                left.add(k);
                left.add(k);
                let (b, out) = self.blank(cx, dom, at, origin, Role::Free);
                let (constructor, binders) = (Thing::Item(known.item), behind.terms + behind.dims);
                let (constructor, call) = (Thing::Item(g), self.tree.at(e));
                let (d, sort) = known.sort;
                let (dom, name) = (self.m.pi_dom(ty), self.m.terms.binder(self.m.text_in(ty)));
                let (goal, what) = (
                let (inner, x) = self.bind(cx, Called::Hint(name), dom);
                let (lv, args) = el.stated_anew(inner, known, (indices, from), at)?;
                let (lv, args) = self.stated_anew(cx, known, (indices, Some(blank(b))), at)?;
                let (moves, found) = (self.m.moves(), self.check(cx, e, goal(ty, false)));
                let (mut out, mut found) = (Out { tm, ..it.out }, it.ty);
                let (t, here) = (self.quote(cx, p), cx.depth());
                let ArgKind::Explicit(field) = arg.kind else {
                let binder = if dom == Val::INTERVAL {
                let body = self.expanded(outer, inner, e, known, it, cod)?.tm;
                let cod = Goal::part(self.m.pi_cod(ty, x));
                let expected = self.show(cx, goal.ty);
                let find = |m: &mut Machine| {
                let from = el.m.blocker(ty).map(blank);
                let indices = &el.m.data(d).sorts[sort as usize].indices;
                let indices = &self.m.data(d).sorts[sort as usize].indices;
                let it = (Thing::Item(known.item), known.skeleton, known.ty);
                let it = self.synth_written(cx, w, goal.want)?;
                let it = self.synth_written(cx, w, goal.want)?;
                let it = TypeMismatch::TooManyArgumentsForThisConstructor { constructor, call };
                let keep = |m: &mut Machine, _| {
                let kept = of_item(self.m, |m| m, (TYPE_OF_CON, DefId(con.0), Held::NONE), keep);
                let late = Late::Types;
                let moved = self.m.moved_by(t, [here, here + depth, here], &|_, _| None);
                let name = |k| Called::Hint(own.get(k).copied().unwrap_or(Name(0)));
                let names = Vec::from_iter((0..n as usize).map(name));
                let origin = match from {
                let own = el.m.data_value(d, sort, lv, &args);
                let own = self.m.data_value(d, sort, lv, &args);
                let own = self.m.terms.dimensions(self.m.text_in(ty));
                let own = Some(self.show(cx, own));
                let part = Thing::Position(k);
                let Some(&(call, known, _, _, so_far, _)) = open.last() else {
                let tm = self.weaken(it.out.tm, outer, cx);
                match place {
                moved.expect("every level stays")
                None => el.stating(cx, known, w.name)?,
                None => match self.function_form(cx, known, w.name)?.head {
                Ok(out)
                Ok(Out::term(self.m.out().lam(name, binder, body)))
                out.val
                own: None,
                reason,
                return Err(it.at(first.upto));
                return Err(match fits || known.plain {
                return Err(no.clone());
                return match point {
                return Ok(it.out);
                return Ok(out);
                return self.check_function_form(cx, w, known, goal);
                return self.check_point(cx, w, known, goal, behind.terms);
                return self.check_point(cx, w, known, goal, takes);
                return self.con_at_an_open_type(cx, w, goal, behind, b);
                return self.meet(cx, w.e, self.as_checked(w.e, it.out), it.ty, goal);
                Scope::empty(Lenv::of(self.m.part(form, 0))),
                self.block_parameter_at(cx, k as usize, dom, at)?
                self.builds((cx, at), known, (cx, goal.ty), [goal.ty, it.ty])?;
                self.hover_link((cx, e), it, (at, so_far), &terms);
                self.hover_node(cx, e, Shows::Checked, last.tm, ty);
                self.hover_node(cx, e, Shows::Checked, last.tm, ty);
                self.in_its_blocks(cx, known, form, self.tree.at(h))?;
                self.m.a_rule();
                self.m.con_of(known.con).3,
                self.note_the_goal(cx, e, ty);
                self.of_cube(cx, goal, &names, what, &mut |el, inner, goal| {
                self.same(
                Some(part) => {
                Some(ty) => {
                Text::Con(_) => self.m.former(ty),
                true => prefix || w.explicit < known.explicit,
                true => self
                true => self.m.open(shown),
                true => TypeMismatch::PlainConstructorBuildsAnotherType {
                true => {
                ty = el.m.former(ty);
                ty = match el.m.view(ty) {
                ty = own;
                unreachable!("a constructor")
                View::Ext(n, ..) => {
                View::Pi(..) => {
                When::Last
                When::Last => {
                When::Last if only.is_none() && direct => {
                When::Ready => el.check_written(cx, w, goal),
                x.tm = self.weaken(x.tm, cx, inner);
                {
                |it: &Known| args.len() as u32 == it.fields && self.tree[args].iter().all(written);
                }
                }
                }
                }
                }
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
            && !matches!(self.tree[w.e], Text::Section(..))
            && let (None, Kind::Con { sort }) = (self.known_con(g), self.looks.row(g).kind)
            && let pi = self.m.former(ty)
            && let View::Pi(..) = self.m.view(pi)
            && w.explicit < known.explicit
            &own.names[own.fields.len()..],
            &self.m.con_of(known.con).2.boundary,
            &self.m.data(known.sort.0).params,
            (cx, x) = self.bind(cx, Called::Hint(Name(0)), dom);
            (cx, x) = self.bind(cx, Called::Hint(name), dom);
            (data && el.m.open_in(ty) == Open::Nothing).then_some(ty)
            (self.function_form(cx, known, w.name)?, end)
            (self.m.out()).named(Node::ExtLam(body), &names[known.fields as usize..])
            (self.m.variables_in(dom).iter()).for_each(|x| named.add(k - 1 - x));
            (self.past_binders(cx, goal.ty, binders), self.tree.at(w.e));
            (self.stating(cx, known, w.name)?, End::Synth)
            (Text::Con(_), Node::The(_, tm)) => Out { tm, ..out },
            );
            );
            *leading = Leading::Shown(self.m.mk_tuple(all));
            *what = Const::Short(known.con);
            ..Goal::part(ty)
            ..LevelArgs::NONE
            ..w
            ..w.gives
            .at(at)
            .at(at)
            .at(at));
            .at(first.unwrap_or(at)));
            .chain(std::iter::repeat(false))
            .collect::<Option<Vec<_>>>();
            .filter(|_| all.len() == 1)
            .filter(|a| matches!(a.kind, ArgKind::Explicit(_)));
            .filter(|a| matches!(a.kind, ArgKind::Explicit(_)));
            .filter(|a| matches!(a.kind, ArgKind::Levels(_)))
            .find(|it| it.sort == (d, sort) && it.dims == 0)?;
            .first()
            .iter()
            .iter()
            .iter()
            .looks
            .map(drop)
            .map(|&g| self.known_con(g))
            .map(|it| w.here(it)))
            .ok_or_else(unadmitted)?
            .out
            .pop()
            .row(sort)
            .shared_with(&self.looks.around().blocks);
            .take(known.fields as usize);
            .tm;
            // (it has its type only at those before it as they are shown)
            // (it has one type if it leaves nothing out beneath a binder, as no path constructor does but in a section)
            // (what differs is told of the whole type)
            // (what does not name the binder does not hold it)
            // (what is compared with one that is stuck on a blank would wait)
            // what is written is told before the count
            0 => Some(behind.end),
            0 if chooses && !dims.clone().all(free) => {
            [end, pi],
            [Val::ZERO, Val::ONE, Val::dim(0)].map(|r| {
            _ => Err(CannotInfer::SectionOfAConstructorStatesNoType.at(self.tree.at(e))),
            _ => None,
            _ => None,
            _ => out,
            _ => Speaks::Refuses,
            _ => unreachable!(),
            _ => unreachable!(),
            _ => {
            _ if behind.end.stuck() || !dims.clone().all(free) => None,
            _ if w.open == 0 => outside(self),
            after = (binders == 0).then_some(written.out.val);
            all,
            all.push(if k < shared {
            all[k] = self.blank(apart, dom, at, origin, Role::Free).1.val;
            ArgKind::Explicit(e) => Some(e),
            args[k] = self.block_parameter_at(cx, k, dom, at)?;
            argument: self.tree.at(field),
            as_a_lambda: false,
            at,
            at,
            behind.terms + behind.dims < binders && self.is_a_holes(behind.end)
            binder: Thing::None,
            binds,
            call: self.tree.at(call),
            con,
            cons,
            Const::Con
            Const::PathCon
            constructor,
            cube = if dims == 0 { end } else { cube };
            cube,
            dims,
            dims: own.dims,
            dom = self.m.pi_dom(end);
            doms.push(dom.tm);
            e,
            el.expanded(cx, cx, w.e, known, written, goal)
            el.in_its_blocks(inner, known, ty, w.name)?;
            end = self.m.former(cod);
            end = self.m.former(next);
            end,
            expected,
            expected: self.show(cx, expected),
            explicit: (explicit.count() + more.count()) as u32,
            explicit: fields - implicit,
            false => Infers::ByItsGoal,
            false => no,
            false => None,
            false => self.check_point(cx, w, known, goal, behind.terms),
            false => self.stating(apart, known, w.name)?,
            false => TypeMismatch::ConstructorDoesNotFitTheBinders {
            false,
            fields,
            for (k, arg) in self.tree[args].iter().enumerate() {
            fresh: self.is_apart_from_its_blocks(h),
            gives,
            gives: Gives { text, more: &[] },
            head: Head::Const(what(self.con), self.ty, levels, leading),
            head: Head::Term(Out::term(tm), ty),
            head: Thing::Item(known.item),
            if !matches!(held, Compared::Held) {
            if !open.is_empty() {
            if !open.is_empty() {
            if !open.is_empty() {
            if !self.is_apart_from_its_blocks(h) {
            if !waits && bare && outside {
            if lacks && behind.terms == takes {
            if let (true, (d, sort)) = (ty.stuck(), known.sort) {
            if let [g] = self.tree[cons]
            if let Err(no) = &fits {
            if let Give::Have(x, _) = give {
            if let Some(b) = self.m.blocker(behind.end) {
            if let Some(out) = found? {
            if point && behind.dims > 0 {
            if refines || !direct && (fits || all || known.plain && (whole || known.dims > 1)) {
            if self.mode.asked.goals && !open.is_empty() {
            if self.mode.hovers {
            if states && one || lacks && behind.terms < takes {
            if states && point && self.is_a_function(cx, goal.ty, takes, at)? {
            if states && point && takes <= behind.terms {
            if waits || stuck.is_some() {
            inner = self.bind(inner, Called::Hint(Name(0)), dom.val).0;
            inner = self.has_open_places(inner, binders);
            item: g,
            known,
            known.ty
            last.tm = self.mk(Node::Con(known.con, &terms));
            last.val = match want {
            Lenv::of(self.m.part(ty, 0)),
            let ((out, ty), skeleton) = (self.synth_section(cx, w.e)?, 0);
            let (call, expected) = (at, self.show(cx, goal.ty));
            let (con, k) = (prefix.thing, all.len() as u32);
            let (con, part) = (prefix.thing, Thing::Position(k as u32));
            let (dom, name) = (self.m.pi_dom(pi), self.m.terms.binder(self.m.text_in(pi)));
            let (dom, x);
            let (expected, actual) = (el.show(whole.0, whole.1), el.show(cx, both[1]));
            let (expected, undetermined) = (|el: &mut El| el.show(cx, goal.ty), blank(b));
            let (h, args) = self.head_and_args(e);
            let (info, at) = (
            let (mut values, mut terms, call, own) =
            let (shown, named) = (all[k], named.has(k));
            let (src, stamp) = (dims.end, el.m.stamp());
            let (written, point) = (w.explicit + w.open, known.dims == 0);
            let after = Unleveled::Constructor;
            let all = !point && w.open == 0 && written >= known.explicit + known.dims;
            let applied = false;
            let args = [Vec::from_iter(params.iter().map(param)), vars].concat();
            let bare = stuck.is_none_or(|it| matches!(self.m.view(it), View::Blank(..)));
            let behind = self.behind_binders(cx, ty);
            let body = self.m.out().app(f, &args);
            let cod = self.m.pi_cod(end, x);
            let data = matches!(el.m.view(ty), View::Data(d, sort, ..) if (d, sort) == known.sort);
            let depth = cx.depth() + terms + dims;
            let dom = match self.calls.heads.left_open {
            let dom = self.m.eval_with(Scope::empty(lv), &all, dom);
            let dom = self.m.eval_with(Scope::empty(lv), &all[..k], dom);
            let dom = self.type_blank(inner, at, what, Role::Free).1;
            let end = End::Check(rest);
            let end = if bare { End::Synth } else { End::More };
            let expected = self.show(cx, goal.ty);
            let explicit = |a: &Arg| match a.kind {
            let f = self.m.reference(Node::PathCon(known.con, lv.levels()));
            let fields = self.m.parts(so_far).from(known.params as usize).iter();
            let first = self.tree[w.gives.text]
            let fits = w.explicit + behind.terms == known.explicit + known.dims
            let form = match self.tree[h] {
            let found = self.chain(cx, e, goal);
            let head = (!named && shown.meta()).then(|| match outside {
            let held = self.compare(site, Some(dom), all[k], shown, false)?;
            let item = Thing::Item(sort);
            let known =
            let known = match (self.tree[h], self.m.view(form)) {
            let lacks = self.lacks_fields(&w, known);
            let member = Thing::OwnCon(d, k);
            let mut ty = behind.cube;
            let mut ty = el.m.former(rest.ty);
            let named = matches!(self.m.view(pi), View::Pi(_, cod) if self.m.names_inner(cod, 1));
            let next = match self.m.view(end) {
            let one = known.levels + known.params == 0
            let origin = BlankOrigin::StatedByCon { con, part, applied };
            let outside = self.m.reach(shown, &mut self.matches.reach) <= from;
            let own = match part
            let param = |&p: &Val| {
            let part = after.map(|it| self.m.force(it));
            let prefix = !self.tree.marks(w.e).has(Marks::OPERATOR);
            let prefix = el.con_at(known, ty, w.name);
            let prefix = match apart {
            let refines = fits && point && !known.plain && self.role(b) != Role::Hole;
            let site = Site::new(inner, at, Late::Types);
            let so_far = (at, self.m.mk_tuple(values));
            let Some(known) = known else {
            let states = match point {
            let stuck = head.filter(|&it| !it.waits() && self.m.blocker(it).is_some());
            let t =
            let takes = w.open + self.missing(known, written) + known.dims;
            let Text::OwnCon(d, k) = self.tree[h] else {
            let ty = el.eval(cx, t);
            let ty = el.m.former(ty);
            let ty = el.read_anew(cx, ty);
            let w = Written {
            let waits = (self.m.variables_in(dom).iter()).any(|x| left.has(k - 1 - x));
            let whole =
            let whole =
            let written = el.apply(cx, w.e, prefix, gives, end, true)?;
            let written = |a: &Arg| matches!(a.kind, ArgKind::Explicit(_));
            let x;
            levels: data.levels,
            loop {
            match known.plain {
            match when {
            matches!(self.m.view(behind.end), View::Data(d, sort, ..) if (d, sort) == it.sort);
            Matter::TypeMismatch(TypeMismatch::OfATerm { .. })
            more.extend(self.tree[places].iter().map(|place| {
            more: &more,
            name,
            names.push(name);
            no.matter,
            Node::Ext(1, target, &own.boundary),
            Node::Pi(_, cod) => cod,
            Node::Pi(_, cod) => cod,
            None => {
            None,
            Ok(el.apply(inner, w.e, prefix, gives, end, rest.want)?.out)
            open,
            open,
            open.push((call, known, cx, terms, so_far, own));
            params,
            plain: data.levels + params == 0 && !indexed,
            reason,
            return (0, 0);
            return (0, 0);
            return Err(
            return Err(CannotInfer::ConstructorNeedsItsType { call: at }.at(w.name));
            return Err(CannotInfer::PathConstructorShortOfItsDimensions.at(at));
            return Err(ConstructorOfWrongType::AtNoDataType { expected }.at(at));
            return Err(ConstructorOfWrongType::OfAnotherDataType { call, expected }.at(w.name));
            return Err(DependsOnUnadmitted::NotAdmitted { item }.at(self.tree.at(e)));
            return Err(of_a_term(self.show(cx, goal.ty), self.show(cx, own), None).at(at));
            return Err(self.leaves_more_open(cx, &w, goal, behind.terms));
            return Err(self.leaves_more_open(cx, &w, goal, binders));
            return Err(self.leaves_more_open(cx, &w, goal, binders));
            return Err(TypeMismatch::PointConstructorAtAPath {
            return Err(TypeMismatch::TakesNoLevelArguments { after }.at(first.upto));
            return Err(TypeMismatch::TooManyArgumentsForAConstructor.at(at));
            return Err(TypeMismatch::TooManyArgumentsForThisConstructor {
            return false;
            return Infers::No;
            return no;
            return no;
            return None;
            return None;
            return Ok(());
            return Ok(());
            return Ok(Applied { out, ty, skeleton });
            return Ok(false);
            return rest(self, cx, w.gives, goal);
            return self.check_path_con(cx, w, known, goal, behind);
            return self.check_point(cx, w, known, goal, left);
            return Some(known);
            Role::Hole if only.is_some() => Speaks::Never,
            Scope::empty(Lenv::NONE),
            self.behind_binders(cx, goal.ty),
            self.fits_the_binders(cx, &w, known, goal, binders),
            self.in_its_blocks(inner, known, end, w.name)?;
            self.left_unsaid(cx, On::Blank(BlankId(b)), (Thing::None, at));
            self.line_type(known)
            self.mark_read(e);
            self.mark_read_as(e, last.tm);
            self.missing(it, w.explicit),
            self.mk(Node::Con(known.con, &vars))
            self.now.around += 1;
            self.now.around -= 1;
            self.open_in_value(end, &mut open);
            self.stands_at(last.tm, self.tree.at(e));
            self.tree.at(w.e),
            shared,
            short = (states && point).then_some((known, takes));
            Site::new(cx, at, Late::Types),
            skeleton: known.skeleton,
            skeleton: self.skeleton,
            skeleton: self.skeleton_of_row(g, 0),
            solved: self.m.moves() != moves,
            Some(el.m.former(ty))
            Some(known) if known.dims == 0 => self.function_form(cx, known, w.name),
            Some(path) => path.ty,
            sort: (d, own.sort),
            target: self.show(cx, target),
            terms,
            terms.push(last.tm);
            thing: Thing::Item(known.item),
            thing: Thing::Item(self.item),
            true => Infers::Yes,
            true => no.aside(Aside::ItsLambdaFits(Thing::Item(it.item), left)),
            true => self.check_function_form(cx, w, known, goal),
            true => self.con_outside([apart, inner], known, (end, cx.depth()), w.name)?,
            true => self.only_con(&w)?,
            true => TypeMismatch::ConstructorGivenTooFewArguments {
            ty = self.m.pi_cod(pi, if named { x } else { Val::ZERO });
            ty,
            ty: self.show(cx, ty),
            TypeMismatch::BareConstructorAtOtherParameters {
            unreachable!()
            unreachable!()
            View::Ext(n, ..) => {
            View::Pi(..) => {
            want: want || named,
            {
            {
            |el, why| of_a_term(el.show(cx, end), el.show(cx, pi), why).at(at),
            |it: Known| it.shared == (0, 0) && written.count() as u32 == it.explicit + it.dims;
            || DependsOnUnadmitted::DataTypeOfAConstructorNotAdmitted { call }.at(w.name);
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if direct && fits {
            } else {
            })
            }));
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
        (at, before): (Scope, Val),
        (call, field): (TmId, TmId),
        (cx, at): (Cx, Place),
        (cx, at): (Cx, Place),
        (cx, names, ty)
        (keeps, want): (bool, bool),
        (more, from): (&[Tm], Option<Blank>),
        (self.told.refined_levels).extend(made.filter_map(|k| Some((k, from?))));
        (ty, from): (Val, u32),
        );
        );
        );
        );
        );
        );
        )?;
        .at(at)
        .at(at))
        .fold(end, |cod, (&x, &dom)| m.out().pi(x, dom, cod))
        // (a signature's implicit places want binders of their own)
        // (all is read at the depth of the term's body, out of the binders' reach)
        // (behind binders, the type may yet choose one of several that is admitted)
        // (its term has no parameters, so the kernel does not compare them)
        // (those that a later type names, and those that are not known to be as they are shown)
        // (what fills a hole may name no binder, so until then it is read as its λ)
        // (what has been read may have told another type)
        // its parameters name no dimension that it takes, so a corner of the cube tells them
        // the data type as it is outside the binders, if it names none of them
        [apart, inner]: [Cx; 2],
        [target, expected]: [Val; 2],
        args: List<Arg>,
        at: Place,
        at: Place,
        b: BlankId,
        Behind {
        behind: Behind,
        behind: Behind,
        binders: u32,
        binders: u32,
        binders: u32,
        both: [Val; 2],
        cons: List<Item>,
        constructor: Thing,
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
        Err(match takes > binders {
        explicit.map_or(0, |it| known.fields - it.0 as u32)
        for &dom in self.m.data(known.sort.0).params.iter().chain(more) {
        for (give, _) in &mut more {
        for (k, &dom) in params.iter().enumerate() {
        for (k, &dom) in params.iter().enumerate() {
        for _ in cx.depth()..depth + takes {
        for b in made..self.m.blanks_made()[0] {
        for k in 0..shared.1 as usize {
        found.map_err(|no| self.as_its_lambda(cx, w, known, goal, no))
        gives: Gives,
        gives: Gives<'g>,
        goal: Goal,
        goal: Goal,
        goal: Goal,
        goal: Goal,
        goal: Goal,
        goal: Goal,
        h: TmId,
        h: TmId,
        if !self.is_applied_whole(cons, args) {
        if !self.wording || !whole || no.at != self.tree.at(w.e) || self.calls.cons.as_a_lambda {
        if (behind.terms, behind.dims) != (left, 0) || !own && !behind.end.stuck() {
        if (open.iter()).any(|&on| matches!(on, On::Blank(b) if self.role(b) == Role::Hole)) {
        if behind.dims > 0 {
        if binders == 0 {
        if cx.depth() >= depth + takes || !self.is_an_applied_blank(end) {
        if gives.more.is_empty() {
        if known.dims > 0 {
        if let (Text::Section(_, places), true) = (self.tree[w.e], more.is_empty()) {
        if let [g] = self.tree[w.cons]
        if let Head::Const(.., leading) = &mut prefix.head {
        if let Head::Const(what, ..) = &mut prefix.head {
        if let Some(&known) = self.calls.cons.known.get(&g) {
        if let Some(first) = text
        if let Some(known) = only {
        if shared == (0, 0) {
        if short && !self.has_its_faces(known, behind.cube) {
        if shown && self.sketch {
        if shown {
        if takes == binders {
        if w.explicit > known.explicit && known.dims == 0 {
        if w.open == binders {
        if w.open > 0 {
        if w.open > behind.terms && (behind.dims > 0 || !behind.end.stuck()) {
        if w.open > binders {
        if w.open > binders {
        if written > known.explicit {
        it.at(self.tree.at(w.e))
        it: Applied,
        Known { shared, ..it }
        known.dims == 0
        known.prefix(levels, Leading::ParamsOf(ty), at)
        known: Known,
        known: Known,
        known: Known,
        known: Known,
        known: Known,
        known: Known,
        known: Known,
        known: Known,
        let ((mut inner, names, ty), at) =
        let (.., own, info) = self.m.con_of(known.con);
        let (all, call) = (&self.tree[w.cons], self.tree.at(w.e));
        let (at, direct) = (self.tree.at(w.e), behind.terms + behind.dims == 0);
        let (at, written) = (self.tree.at(w.e), w.explicit + w.open);
        let (behind, at) = (self.behind_binders(cx, goal.ty), self.tree.at(w.e));
        let (d, data, own, info) = self.m.con_of(con);
        let (depth, names) = (known.fields + known.dims, &self.m.con_of(known.con).2.names);
        let (end, i) = (
        let (fits, at) = (
        let (inner, names, end) = self.past_binders(cx, goal.ty, left);
        let (left, behind) = (
        let (lv, mut all) = (self.instance(&mut c), Vec::new());
        let (lv, params) = (
        let (lv, params) = self.stated_anew(cx, known, (&[], None), at)?;
        let (more, text) = (w.gives.more.to_vec(), w.gives.text);
        let (mut end, depth) = (self.m.former(ty), cx.depth());
        let (mut inner, mut doms, made) = (cx, Vec::new(), self.m.blanks_made()[0]);
        let (mut named, mut left) = (BitSet::NONE, BitSet::NONE);
        let (mut open, mut ty, want) = (Vec::new(), goal.ty, goal.want);
        let (mut prefix, mut all) = (self.con_at(known, ty, at), self.m.params(ty).to_vec());
        let (mut terms, mut dims, mut end) = (0, 0, self.m.former(ty));
        let (open, expected) = (w.open, self.show(cx, goal.ty));
        let (own, at) = (
        let (params, fields) = (data.params.len() as u32, info.fields.len() as u32);
        let (prefix, end) = if w.explicit >= known.explicit + known.dims {
        let (text, more) = (List::EMPTY, &[][..]);
        let (text, more) = (List::EMPTY, &[][..]);
        let (trial, mark) = (self.begin_trial(), self.mark());
        let (ty, at) = (self.m.former(goal.ty), self.tree.at(e));
        let [own, theirs] = [&own[..], theirs].map(|faces| {
        let all = implicit
        let all = places.take(known.fields as usize).map(each).collect();
        let all = self.m.levels_at(ty);
        let all = self.tree[cons].iter();
        let apart = (self.m).restate(inner.k, &Vec::from_iter(cx.depth()..inner.depth()));
        let apart = match behind.terms {
        let apart = self.with_values(inner, apart);
        let at = self.tree.at(w.e);
        let at = self.tree.at(w.e);
        let at_a_corner = |el: &mut Self, r| {
        let bare = behind.terms + behind.dims == 0;
        let before = self.m.blanks_made()[1];
        let before = self.m.parts(before).to_vec();
        let binders = w.open.min(behind.terms);
        let body = (self.apply(apart, w.e, prefix, w.gives, End::Check(goal), false)?)
        let body = if known.dims == 0 {
        let body = rest(self, inner, gives, Goal::part(ty))?.tm;
        let bound = Vec::from_iter((cx.depth()..inner.depth()).map(|l| self.at_level(inner, l)));
        let chooses = args.any(|a| matches!(a.kind, ArgKind::Explicit(e) if self.may_choose(e)));
        let cod = self.type_blank(inner, at, what, Role::Free).1.tm;
        let con = self.m.con_id(id.data, id.con);
        let constructor = Thing::Item(known.item);
        let dims = cx.depth() + behind.terms..cx.depth() + behind.terms + behind.dims;
        let each = |it: Option<_>| if it.is_none() { written.next() } else { None };
        let end = self.m.former(end);
        let end = self.m.out().named(end, i);
        let expected = self.show(cx, goal.ty);
        let explicit = all.enumerate().filter(|it| !it.1).nth(written as usize);
        let explicit = text
        let fits = its.is_none() && self.still_waiting(mark).is_empty() && goal.ahead == 0;
        let found = self.as_its_function(cx, w, known, goal);
        let found = self.under_binders(cx, w, goal, binders, &mut |el, cx, gives, goal| {
        let free = |i| behind.end.flags() & atom_bit(i) == 0;
        let gives = Gives {
        let go = move |el: &mut El<'_, '_>, when| {
        let goal = |ty, named| Goal {
        let Head::Const(_, ty, levels, Leading::Stated(shared, _)) = prefix.head else {
        let held = self.same(
        let implicit = row.telescope.iter().take(fields as usize).flatten().count() as u32;
        let implicit = self.places(known.skeleton).map(|it| it.is_some());
        let indexed = !data.sorts[own.sort as usize].indices.is_empty();
        let it = ExpectedFunctionType::SectionLeavesMoreOpenThanIsBound {
        let it = self.known_con(self.tree[cons][0]).expect("one constructor");
        let its = self.check_point(cx, w, it, goal, left).err();
        let Kernel::Con(id) = row.kernel else {
        let Kind::Con { sort } = self.looks.row(g).kind else {
        let known = (all.filter_map(|&g| self.known_con(g)))
        let known = all
        let known = crate::drive::emptied(self.known);
        let known = Known {
        let lam = |t, &x| self.m.out().lam(x, Binder::Term, t);
        let lam = |t, &x| self.m.out().lam(x, Binder::Term, t);
        let lam = |t, &x| self.m.out().lam(x, Binder::Term, t);
        let late = Late::Types;
        let left = self.missing(known, w.explicit);
        let levels = LevelArgs {
        let levels = self.levels_left_out(cx, known.item, known.levels, shared, at)?;
        let levels = self.m.levels_at(ty);
        let lv = Lenv::new(self.m.levels(&levels), cx.k.held());
        let made = before..self.m.blanks_made()[1];
        let more = (gives.more.iter()).filter(|a| matches!(a.0, Give::Text(_) | Give::Have(..)));
        let mut after = None;
        let mut all = self.tree[w.cons].iter();
        let mut args = self.m.parts(ty).from(2).to_vec();
        let mut args = self.tree[w.gives.text].iter();
        let mut bound = bound.into_iter();
        let mut c = self.call(&prefix, ty, levels, scope, None);
        let mut cube = end;
        let mut last = loop {
        let mut levels = self.m.terms.levels(levels).to_vec();
        let mut more = Vec::from(w.gives.more);
        let mut names = Vec::new();
        let mut open = Vec::new();
        let mut prefix = match shown {
        let mut short = None;
        let mut w = self.written_con(e, h, Gives { text, more }, open)?;
        let mut written = self.tree[args].iter().filter_map(|a| match a.kind {
        let name = self.tree.at(h);
        let no = self.refusal_of(trial, its.filter(blames_the_text), no);
        let of_it = |&g| (self.known_con(g).filter(|it| it.sort == (d, sort))).map(|it| w.here(it));
        let only = match direct || w.cons.len() == 1 {
        let open = self.tree[places].iter().filter(|it| it.is_none()).count() as u32;
        let outside = |el: &mut Self| {
        let own =
        let own = self.levels_left_out(cx, known.item, shared.0, shared, at)?;
        let own = self.m.data_value(known.sort.0, known.sort.1, lv, &args);
        let past = |t, _| match self.m.node(t) {
        let past = |t, _| match self.m.node(t) {
        let pi = self.eval(cx, pi);
        let pi = self.m.out().pis(&doms, cod);
        let places = self.places(known.skeleton).chain(std::iter::repeat(None));
        let prefix = self.stating(cx, known, at)?;
        let refuse = move |el: &mut El<'_, '_>, reason| {
        let refuse = |el: &mut Self, reason| {
        let row = self.looks.row(g);
        let scope = Scope::empty(Lenv::new(levels.all, cx.k.held()));
        let shared = (row.shared_with(&self.looks.around().blocks)).unwrap_or_default();
        let shared = if self.fresh { (0, 0) } else { it.shared };
        let shared = self
        let shared = self.shared_here(cx, known.item, known.shared);
        let shared = self.shared_here(cx, known.item, known.shared);
        let short = known.dims == 1 && behind.dims > 0 && w.explicit + w.open <= known.explicit;
        let shown = matches!(self.m.view(end), View::Data(d, sort, ..) if (d, sort) == known.sort);
        let site = Site::new(cx, at, Late::Says(std::rc::Rc::new(refuse)));
        let Some(known) = all.find_map(of_it) else {
        let Some(known) = self.only_con(&w)? else {
        let speaks = match self.role(b) {
        let stated = self.quote(cx, ty);
        let takes = w.open + self.missing(known, written);
        let target = info.path.as_ref().expect("a path constructor").target;
        let text = &self.tree[gives.text];
        let text = (0..known.params).fold(whole, past);
        let Text::Con(cons) = self.tree[h] else {
        let Text::Section(_, places) = self.tree[e] else {
        let Thing::Item(g) = con else {
        let tm = names[..known.fields as usize].iter().rev().fold(body, lam);
        let tm = self.mk(Node::The(stated, tm));
        let ty = before.iter().fold(known.ty, past);
        let ty = match &info.path {
        let ty = self.m.eval_with(at, &before, ty);
        let ty = self.m.eval_with(Scope::empty(lv), &params, text);
        let unadmitted =
        let vars = Vec::from_iter((0..depth).rev().map(|x| self.m.out().var(x)));
        let View::Data(d, sort, ..) = self.m.view(behind.end) else {
        let View::Data(d, sort, ..) = self.m.view(ty) else {
        let View::Ext(1, _, theirs) = self.m.view(cube) else {
        let w = self.written_con(e, h, Gives { text, more }, 0)?;
        let w = self.written_con(e, h, gives, 0)?;
        let w = self.written_con(e, h, gives, 0)?;
        let w = Written {
        let what = BlankOrigin::TypeOfBinder {
        let what = if self.dims == 0 {
        let whole =
        let whole = if known.dims == 0 {
        let whole = matches!(
        let written = self.tree[args]
        levels[..shared.0 as usize].copy_from_slice(self.m.terms.levels(own.all));
        loop {
        match (self.tree[e], self.m.node(out.tm)) {
        match fits {
        match it.levels + it.params == 0 && !self.may_leave_out(it.skeleton) {
        match self.lacks_fields(&w, known) && self.missing(known, w.explicit) == behind.terms {
        match self.m.view(ty) {
        match self.only_con(&w)? {
        matches!(self.tree[cons], [g] if self.known_con(g).is_some_and(whole))
        matches!(self.tree[cons], [g] if self.known_con(g).is_some_and(|it| it.plain))
        more.extend(bound.map(|(x, a)| (Give::Have(x, a), at)));
        moves: u32,
        no.within(InACall {
        no: Finding,
        Ok((lv, all))
        Ok(found)
        Ok(held)
        Ok(known
        Ok(known.prefix(levels, Leading::Stated(shared.1, known.params), at))
        Ok(Out::term(names.iter().rev().fold(body, lam)))
        Ok(Out::term(names.iter().rev().fold(body, lam)))
        Ok(Prefix {
        Ok(prefix)
        Ok(Some(last))
        Ok(Written {
        open: u32,
        outer: Cx,
        over_fields(self.m, known.con, end)
        own == theirs
        Prefix {
        reason: antt_tree::finding::Why,
        rest: &mut dyn FnMut(&mut Self, Cx, Gives, Goal) -> Res<Out>,
        self.apply(cx, w.e, prefix, w.gives, end, want)
        self.calls.cons.as_a_lambda = false;
        self.calls.cons.as_a_lambda = true;
        self.calls.cons.known.insert(g, known);
        self.check_written(cx, w, goal)
        self.check_written(cx, w, goal)
        self.hover_head(cx, w.e, prefix);
        self.lifts.stating_in = Some(cx);
        self.m.meter.probe();
        self.m.meter.probe();
        self.m.meter.probe();
        self.m.meter.probe();
        self.make_all_levels(&mut c);
        self.same(site, None, [ty, own], false, refuse).map(drop)
        self.same(Site::new(cx, at, late), None, both, false, refuse)
        self.sketch && {
        self.synth_to(cx, w, End::Synth, want)
        self.synth_to(cx, w, if keeps { End::Keep } else { End::Synth }, want)
        self.tree.marks(h).has(Marks::WHOLE_PATH)
        self.under_binders(cx, w, goal, binders, &mut |el, inner, gives, rest| {
        self.wait(cx, goal.ty, at, Until::Head(behind.end), speaks, go)
        shared.unwrap_or_default()
        Some((known.con.0 - self.m.data(d).first_con.0, all))
        Some(known)
        State {
        ty: Val,
        TypeMismatch::IndexOfAConstructor {
        w.explicit = places.len() as u32 - open;
        w: &Written,
        w: Written,
        w: Written,
        w: Written,
        w: Written,
        while (names.len() as u32) < most
        while let Some((e, known, cx, mut terms, (at, so_far), ty)) = open.pop() {
        while let View::Pi(..) = self.m.view(end) {
        whole: (Cx, Val),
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
        } else if known.dims == 0 || known.dims == 1 && !self.tree.marks(w.e).has(Marks::OPERATOR) {
        } else {
        } else {
        } else {
        } else {
        })
        })
        })
        })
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
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    ) -> Finding {
    ) -> Finding {
    ) -> Option<(u32, Vec<Option<TmId>>)> {
    ) -> Res {
    ) -> Res {
    ) -> Res<(Lenv, Vec<Val>)> {
    ) -> Res<Applied> {
    ) -> Res<Out> {
    ) -> Res<Out> {
    ) -> Res<Out> {
    ) -> Res<Out> {
    ) -> Res<Out> {
    ) -> Res<Prefix> {
    ) -> Res<Written<'g>> {
    /// `end`: of its function form.
    /// `Val::STAR` stands for a parameter that is left to be found.
    /// A constructor against a type that is still open (s4 §4.5).
    /// A constructor with no type to go by (s4 §4.5). `keeps`: short of arguments, it keeps the implicit places that are next.
    /// A path constructor at what is written in `outer`, applied to the binders and dimensions of the goal.
    /// A point constructor, in no section, that lacks explicit arguments.
    /// A section of the constructor `h` against a type (s4 §4.5).
    /// a short constructor's λ is being tried, for words
    /// Behind so many binders stands its data type, or an open type, which it says.
    /// Blanks for the levels and parameters of the type that a constructor states, and for `more`.
    /// closed: over the parameters and the fields, to the target, or the dimensions and the target
    /// constructor over them.
    /// Constructors of data types with no index at just their fields, each the last field of the one before.
    /// For words: the refusal that the λ over its missing fields would get; if that λ fits, the refusal says so.
    /// how many explicit arguments, and how many places that a section leaves open, which `gives` does not hold
    /// How many fields there are from the first on that lacks a written argument.
    /// How many levels and parameters a constructor's type has from the blocks around.
    /// It is a loop, however long the literal is. None: the text is no such constructor.
    /// it is not written by its name in the blocks around, so they give it nothing
    /// It is the function of its signature, and meets the goal as a name does. The goal binds the fields that remain, and the term is the
    /// its type has no parameter, level or index
    /// None: its data type was not admitted.
    /// Of a path constructor of one dimension: over the parameters and the fields, to the type of the path that it is.
    /// One constructor, at all its fields and dimensions, to which no block around gives parameters.
    /// The constructor at levels and parameters that are to be found, but for those of the blocks around.
    /// The constructor at the levels and parameters of `ty`, its data type.
    /// The constructor at the parameters of `ty`, its data type, as they are outside the binders, which begin at level `from`.
    /// The constructor of the data type `ty`, by its place there, and what is written for each field.
    /// The data type `ty` has the levels and parameters of the blocks around.
    /// The first binders of the type, so many at most: where they are bound, their names, and what stands behind them.
    /// The function of all its fields, with its type stated.
    /// The head over which a section of the constructor `h` states its type.
    /// the levels and parameters of the blocks that the group shares with it
    /// The one constructor of that name.
    /// The open type is the data type that the constructor builds.
    /// The refusal of a field, with the constructor at the parameters and fields before it.
    /// The term of `e` for a place that has a type: a constructor's name states none there.
    /// The type is a cube of one dimension with a face at just those ends at which the constructor has one, and none between.
    /// The type of what takes so many arguments: the blank behind its binders is a function type over new blanks. `false`: it is no bare blank.
    /// The type shows fewer binders, and what stands behind them is stuck on a hole.
    /// The written arguments and so many binders fill the fields.
    /// Under so many binders of the goal, whose variables fill the open places and follow the written arguments.
    /// what stands behind the binders of terms
    all.rev()
    as_a_lambda: bool,
    Aside, Blank, BlankOrigin, CannotInfer, ConstructorOfWrongType, DependsOnUnadmitted,
    Binder, BitSet, BlankId, ConId, DataId, DefId, Held, Lenv, Machine, Name, Node, Open, Ren,
    con: ConId,
    cons: List<Item>,
    cube: Val,
    dims: u32,
    dims: u32,
    e: TmId,
    end: Val,
    ExpectedFunctionType, Matter, Meets, Thing, TypeMismatch, parts::InACall, parts::Solvers,
    explicit: u32,
    explicit: u32,
    fields: u32,
    fn as_its_function(&mut self, cx: Cx, w: Written, known: Known, goal: Goal) -> Res<Out> {
    fn as_its_lambda(&mut self, cx: Cx, w: Written, it: Known, goal: Goal, no: Finding) -> Finding {
    fn behind_binders(&mut self, cx: Cx, ty: Val) -> Behind {
    fn builds(
    fn chain(&mut self, mut cx: Cx, mut e: TmId, goal: Goal) -> Res<Option<Out>> {
    fn check_function_form(&mut self, cx: Cx, w: Written, known: Known, goal: Goal) -> Res<Out> {
    fn check_path_con(
    fn check_point(
    fn check_written(&mut self, cx: Cx, w: Written, goal: Goal) -> Res<Out> {
    fn con_at(&mut self, known: Known, ty: Val, at: Place) -> Prefix {
    fn con_at_an_open_type(
    fn con_outside(
    fn expanded(
    fn fits_the_binders(
    fn function_form(&mut self, cx: Cx, known: Known, at: Place) -> Res<Prefix> {
    fn has_its_faces(&mut self, known: Known, cube: Val) -> bool {
    fn here(&self, it: Known) -> Known {
    fn in_a_field(
    fn in_its_blocks(&mut self, cx: Cx, known: Known, ty: Val, at: Place) -> Res {
    fn known_con(&mut self, g: Item) -> Option<Known> {
    fn lacks_fields(&self, w: &Written, known: Known) -> bool {
    fn leaves_more_open(&mut self, cx: Cx, w: &Written, goal: Goal, binds: u32) -> Finding {
    fn line_type(&mut self, known: Known) -> Tm {
    fn missing(&mut self, known: Known, written: u32) -> u32 {
    fn only_con(&mut self, w: &Written) -> Res<Option<Known>> {
    fn past_binders(&mut self, mut cx: Cx, mut ty: Val, most: u32) -> (Cx, Vec<Name>, Val) {
    fn prefix(self, levels: LevelArgs, leading: Leading, at: Place) -> Prefix {
    fn stated_anew(
    fn stating(&mut self, cx: Cx, known: Known, at: Place) -> Res<Prefix> {
    fn synth_to(&mut self, cx: Cx, w: Written, end: End, want: bool) -> Res<Applied> {
    fn synth_written(&mut self, cx: Cx, w: Written, want: bool) -> Res<Applied> {
    fn under_binders(
    fn written_con<'g>(
    fresh: bool,
    gives: Gives<'g>,
    item: Item,
    known: Map<Item, Known>,
    let (_, data, own, info) = m.con_of(con);
    let all = (data.names.iter().zip(&data.params)).chain(own.names.iter().zip(&info.fields));
    levels: u32,
    name: Place,
    open: u32,
    params: u32,
    parts::Unleveled,
    plain: bool,
    pub fn a_hole_binds_the_rest(&mut self, cx: Cx, ty: Val, binders: u32) -> bool {
    pub fn again(self) -> State {
    pub fn as_checked(&self, e: TmId, out: Out) -> Out {
    pub fn check_con(&mut self, cx: Cx, e: TmId, h: TmId, gives: Gives, goal: Goal) -> Res<Out> {
    pub fn check_con_section(&mut self, cx: Cx, e: TmId, h: TmId, goal: Goal) -> Res<Out> {
    pub fn con_function(&mut self, cx: Cx, e: TmId, h: TmId) -> Res<Prefix> {
    pub fn con_infers(&mut self, cons: List<Item>, args: List<Arg>) -> Infers {
    pub fn fields_written(
    pub fn is_a_function(&mut self, mut cx: Cx, ty: Val, takes: u32, at: Place) -> Res<bool> {
    pub fn is_apart_from_its_blocks(&self, h: TmId) -> bool {
    pub fn is_applied_whole(&mut self, cons: List<Item>, args: List<Arg>) -> bool {
    pub fn is_plain_con(&mut self, cons: List<Item>) -> bool {
    pub fn lands_elsewhere(
    pub fn of_its_blocks(&self, con: Thing) -> (u32, u32) {
    pub fn synth_con(
    Scope, Tm, Val, View,
    shared: (u32, u32),
    skeleton: u32,
    sort: (DataId, u32),
    terms: u32,
    ty: Tm,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Constructors (s4 §4.5).
/// A constructor as it is written.
/// The function type over the parameters and the fields.
/// What a call needs of a constructor.
/// What the expected type ends in, behind its binders.
fn over_fields(m: &mut Machine, con: ConId, end: Tm) -> Tm {
impl El<'_, '_> {
impl Known {
impl State {
impl Written<'_> {
pub struct State {
struct Behind {
struct Known {
struct Written<'g> {
use antt_tree::finding::{
use antt_tree::made::Shows;
use antt_tree::rows::{Kernel, Kind};
use antt_tree::syntax::{Arg, ArgKind, List, Marks, Tm as Text, TmId};
use antt_tree::{Finding, Item, Place};
use antt_values::hash::Map;
use antt_values::kept::{TYPE_OF_CON, of_item};
use antt_values::value::atom_bit;
use antt_values::{
use crate::call::{Applied, Const, End, Give, Gives, Head, Infers, Leading, Prefix};
use crate::drive::blames_the_text;
use crate::fit::LevelArgs;
use crate::rules::of_a_term;
use crate::told::blank;
use crate::unify::Compared;
use crate::wait::{Late, On, Role, Site, Speaks, Until, When};
use crate::{Called, Cx, El, Goal, Out, Res};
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
