






































































                            .all(|x| matches!(x, LamBinder::Implicit(..))) =>
                            .iter()
                            .map(|it| it.val),
                        ..
                        ..first
                        .expect("its field");
                        .find(|it| it.part == Part::Field(k))
                        .for_each(|(r, s)| _ = self.meet(el, base, r, s, Val::INTERVAL));
                        .iter()
                        .kids(t)
                        .map(|(c, k)| side(m, c, (depth + k, functions, written), done));
                        .telescope
                        .terms
                        [h, ty.expect("a type"), field.0, field.1.expect("a type")]
                        [value, ty].map(|v| self.quote(stated.cx, v)),
                        bridge.found.push((l, value, ty));
                        cases,
                        env = self.m.push_on(env, v);
                        faces: 0,
                        field.held.read(self, &label.trail)?,
                        if tree[xs]
                        let it = bound[(l - base.depth()) as usize];
                        let it = it.filter(|_| variable.is_none_or(|first| l < first));
                        let ty = bridge.over(el, el.m.type_at(noted.cx.k, l));
                        let v = it.map_or(Val::DEAD, |t| self.m.later_in(env, t));
                        let x = self.el.m.var(cx.depth() as usize, Val::NONE);
                        m.out().var(depth - 1 - k)
                        named
                        row.held.read(self, &label.trail)?,
                        self.a_candidate(named, l)
                        self.el.m.principal_of(value)
                        self.mk(Node::Lam(binder, both[1])),
                        self.mk(Node::Pi(ty, both[0])),
                        stated.cx.depth(),
                        subject: None,
                        ty
                        ty,
                        value
                        value
                        value = self.el.m.app(value, x);
                        value = self.el.m.force(value);
                        want: false,
                        work.push(body)
                        |_| "the compiled case of this clause has a variable that its patterns lack",
                    !matches!(met, Compared::Differs(_))
                    "the compiled case of this clause gives one of its names another value",
                    "the equations of these clauses need the prelude, which is not checked yet",
                    && (place.shared == 0 || place.shared_indices().end == depth);
                    && it.around == reading
                    && it.around == reading
                    && it.outer.k.env == outer.k.env
                    && matches!(self.m.node(self.spine(on).0), Node::Blank(_)) =>
                    && place.shared == row.cx.depth
                    && self.m.is_made_from(cx.k, front)
                    && variable.is_none_or(|l| !terms.mentions(b, 0, depth - l));
                    &[(cx.depth(), f)],
                    &steps[..data.params.len() + data.sorts.len() + data.cons.len()],
                    &visit,
                    (it.body, !it.wheres.is_empty())
                    (known..depth).find(|l| bound[(l - base.depth()) as usize].is_none());
                    (level, self.m.shift(it.1[0], level - outer.depth()))
                    (opens, false),
                    (rs.iter().zip(ss.iter()))
                    (text.local, text.at) = (true, el.tree.at(el.text_of_a_form(form)))
                    (value == self.bound(binder?).val).then_some(())?;
                    );
                    );
                    );
                    )?,
                    .1;
                    .all(|&on| el.born_before(mark, on))
                    .any(|it| pats::var(tree, it.name).is_none()),
                    .expect("a member")
                    .expect("a variable of the term was given no value");
                    .find(|it| el.m.kind_of(h).is_some() && el.m.header(it[0]) == el.m.header(h));
                    .find(|it| it.0 == d)
                    .flatten(),
                    .functions
                    .iter()
                    .iter()
                    .iter()
                    .iter()
                    .m
                    .map(|&t| m.later_with(Scope::empty(lv), &before, t)),
                    .map(|l| self.m.level_nat(l))
                    .map(|l| self.mk(Node::Type(l)));
                    .mentions(it.right, it.cx.index(*l), it.cx.index(*l) + 1)
                    .moved_by(t, [depth, depth, l], &put)
                    .names
                    .ok_or("a clause could not be stated")?
                    .terms
                    .then(|| self.bare_elim(self.text_of(Whose::Function(d, 0)).0))
                    .then_some(again)
                    [
                    [vec![Wanted::Nothing; opens], vec![Wanted::Pat(c.pat)]].concat()
                    ]
                    _ => {}
                    alike = alike && self.as_it_was_filled([x.0, y.0], here, at, seen)?;
                    all[0].at,
                    all[params + k],
                    at,
                    both.map(|t| self.mk(Node::Let(ty, value, t)))
                    bound.resize(outer + x.1 as usize, value);
                    bound.truncate(outer);
                    bridge.over(el, ty)
                    c == d && parts(self, el, ty, el.m.con_ref(c).at, &xs.to_vec(), &ys.to_vec())
                    continue;
                    cx,
                    cx.depth(),
                    data.sorts[con.sort as usize].indices.len(),
                    el.as_it_was_filled([now, first], (cx, &mut Vec::new()), at, seen)?;
                    el.horizon(mark, Ends::TheText).map(|_| met)
                    Entry::Dim | Entry::Cof | Entry::Fixed
                    f = self.m.out().app(f, &run[..from]);
                    f = self.mk(Node::ExtApp(f, &run[from..]));
                    f,
                    false => differs(self, noted, it),
                    false => return Err("a name from around a clause is bound again"),
                    fields
                    fields_of.push(
                    for l in known..depth {
                    Goal {
                    head,
                    head,
                    id: ClauseId(k),
                    if tree[x].instance {
                    inner,
                    Left::of_a_clause(self, d, c.pats.unwrap_or_default(), columns)
                    let ((h, ty), field) = (
                    let ([tm, ty], depth) = (
                    let (ty, site) = (row.ty, Site::new(cx, at, Late::Types));
                    let [(at, xs, rs), (_, ys, ss)] = [a, b].map(|v| el.m.path_parts(v));
                    let [a, b] = [again, first].map(|t| el.later(cx, t));
                    let [a, b] = [self.eval(cx, a), self.m.eval_in(env, b)];
                    let binder = self.binder_for(ty);
                    let dims = self.m.run_of(now);
                    let dims = self.m.run_of(now);
                    let field = node
                    let fields = parts(self, el, ty, at, &xs.to_vec(), &ys.to_vec());
                    let here = (base, &mut *bound);
                    let it = stands_for.iter().find(|it| it.0 == g).expect("each member");
                    let it = tree[clauses][k as usize];
                    let kids = m
                    let kids = Vec::from_iter(kids);
                    let met = el.compare(Site::new(cx, at, Late::Types), Some(ty), a, b, false)?;
                    let met = self.compare(site, Some(ty), a, b, false)?;
                    let mut env = self.m.outer(cx.k, known).env;
                    let mut value = self.el.variable(cx, name, clause.at).ok()?.0.val;
                    let named = self.rename(stated.cx, x, Named::Level(l));
                    let noted = &mut self.matches.clauses.noted;
                    let outer = bound.len();
                    let seen = &mut Map::default();
                    let ty = bridge.over(el, it[3]);
                    let ty = el.m.eval_in(ty.cx.env, ty.tm);
                    let value = if binder == its {
                    let value = self.m.quote(at, value);
                    let value = self.m.value_at(it.cx.k, l);
                    let x = el.m.var(depth as usize, Val::NONE);
                    m.entry_type(ty, INDICES, k, |_, j| all[params + j]),
                    m.out().remake(t, &kids)
                    names += 1;
                    Node::App(id, &[ty, it.left, it.right]),
                    Node::Con(refl, &[]),
                    None
                    None => {
                    noted.extend(visit);
                    noted.named_hypotheses.contains(&x),
                    noted.sort_by_key(|it| it.number);
                    one.map_err(
                    return Err("a name stands for the hypothesis of another field");
                    return Ok(own(el).or(Some(first)));
                    run.clear();
                    same(el, &mut bridge, it[2], field, ty)
                    self.define(stated.cx, Called::Var(x), ty, value)
                    self.m.along(ty, args, false),
                    self.m.data(self.m.con_ref(c).data).cons[self.m.con_ref(c).at as usize].sort
                    self.m.entries_from(cx.k.env.list, outer.depth()),
                    self.m.entry_at(it.cx.k, l),
                    self.m.family(former, dims)
                    self.m.family(former, dims)
                    self.m.subst(ty, face),
                    self.matches.clauses.there[there as usize - 1].stated.cx.k,
                    self.outside(found)?.0.val,
                    self.rename(stated.cx, x, Named::Term { tm, ty, depth })
                    Some(if k == l {
                    Some(it)
                    Some(known) => known.2,
                    text,
                    true => continue,
                    true => Ok(()),
                    ty,
                    unreachable!("a function")
                    unreachable!("an elim")
                    value = el.m.app(value, x);
                    value = el.m.force(value);
                    Walk::new(el.m, &mut el.matches.reach, &barred).witness(inner, x, Some(ty));
                    while binder == its && self.kind(value) == Some(Kind::Clo) {
                    Written::Elim {
                    Written::Lam(xs, body)
                    x,
                    {
                    || given.len() > 1 && matches!(tree[t], Written::Where(_))
                    }
                    }
                    }
                    }
                    }
                    } else {
                    } else {
                    } else {
                    } if all.insert(t) => work.extend(tree[cases].iter().map(|c| c.body)),
                    })
                    },
                    };
                "the compiled match uses the body of this clause nowhere",
                "the equations of these clauses name something that is not solved",
                && !(0..it.cx.depth()).any(cube)
                && let Ok(first) = el.carried_over(there, noted.body, noted.cx)
                && self.ask_kernel_past_lets(shared, About::Clause, &it, first, past) == Ok(true)
                && self.m.entry_at(noted.cx.k, l) == Entry::Let
                && self.m.sort_of(it.cx.depth(), ty).level().is_ok()
                && self.m.terms.mentions(t, was.index(l), was.index(l) + 1)
                &[ty, it.left, it.right],
                &mut Map::default(),
                &pairs,
                &self.matches.clauses.forms,
                (
                (
                (
                (&noted.hypotheses, from + more),
                (el.hypothesis(cx, cases, field, of), bridge.over(el, ty))
                (given, &first),
                (helpers || self.group_holds(UNFOLD)) && self.find_text(body, lifts).is_some();
                (if function { head } else { from }, &levels[..]),
                (row.iter().zip(&stated.columns)).all(|(&p, &it)| fits(el, p, it, &[]))
                )
                )
                )
                )
                ));
                ));
                ),
                );
                );
                );
                )?
                )?;
                *con = self.drive.cases_of;
                .all(Pat::is_solved),
                .all(|(c, binders, whole)| self.method_of(form, c, &binders) == Some(whole))
                .all(|x| matches!(x, LamBinder::Implicit(..)))
                .ask_kernel(it.cx, About::Clause, &[ty, body], (&[], &[]), it.at)
                .chain(named.iter().map(|it| &it.pat))
                .check(
                .err();
                .expect("a variable of the term was given no value");
                .filter(|h| used.contains(h)),
                .filter(|it| !it.1)
                .filter(|it| *it.1)
                .find(|it| it.part == Part::Hypothesis(k))
                .for_a_test(antt_tree::looks::ForATest::NoClausesKept))
                .hypotheses
                .into_iter()
                .is_some()
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .iter()
                .looks
                .map(|it| it.0)
                .map(|it| it.0)
                .map(|it| it.1)
                .map(|it| it.was);
                .map(|it| self.mk(it))
                .map(|t| self.carried_over(there, t, inner));
                .map(|v| self.m.quote(bare, v))
                .tm;
                .zip(&kept)
                .zip(&kept)
                // (behind a subtype it is held as any form is)
                // (it is compared with its copy)
                // (what the node shares is the blank's; past that the clause's entries, and the term's own binders)
                [
                [Node::Sub(ty, top, it.right), Node::InS(it.left)].map(|it| self.mk(it))
                ]
                _ = self.levels_equal(l, k);
                _ => &[],
                _ => continue,
                _ => return false,
                _ => self.m.pi_cod(former, now[0]),
                _ => stated.cx,
                _ => unreachable!("a function"),
                _ => unreachable!("an elim"),
                _ => {
                _ => {
                _ if ty == Val::INTERVAL || ty == Val::COF_SORT => {
                _ if used.contains(&x) || tree[x].instance => {
                About::Clause,
                against: leaf.against.val,
                alike
                around,
                at,
                at.lets = Val::NONE;
                at: self.text.clauses[leaf.clause.0 as usize].at,
                bare.lets = Val::NONE;
                base: self.base,
                body,
                bridge.meet(el, base, xs[k], ys[k], of) && all
                c.map(|c| {
                clause,
                ClauseAt {
                continue;
                covers: leaf.covers.clone(),
                cx,
                DeclKind::Function { clauses, .. } => &tree[clauses],
                DeclKind::Function { clauses, .. } => {
                direct
                el.all_open(again, &mut open);
                el.m.reads_empty_types = outer;
                else {
                Entry::Let => {
                Err(Finding::internal(it.at, "a clause was not checked"))
                explicit, named, ..
                false
                for (x, y) in xs.iter().zip(&ys) {
                form,
                functions: functions.clone(),
                given.push((l, self.mk(Node::The(ty, value))));
                height[around as usize] = height[around as usize].max(height[k]);
                home && self.role(id) == crate::wait::Role::Free && {
                hypotheses,
                if !its.is_some_and(|it| {
                if !matches!(met, Compared::Differs(_)) && el.is_settled(again, mark) {
                if !self.takes(cx, ty, &args, goal) {
                if let Part::Hypothesis(k) = row.part {
                if let Some(&on) = terms.cases(f).and_then(|it| args.get(it.1))
                if let Some(name) = name.filter(|&x| self.el.tree[x].origin != Origin::Blank) {
                images.insert(l, self.image(there, l)?);
                info.target
                it.cx,
                it.ty.into(),
                j.binder(ty, Hint::Nothing);
                left,
                let (_, data, con, _) = self.m.con_of(c);
                let (again, mut open) = (el.m.zonk(cx.k, again), Vec::new());
                let (b, ty) = (el.m.force(b), el.m.force(ty));
                let (b, ty) = (el.m.force(b), el.m.force(ty));
                let (cx, row, place) = (self.origin(id).cx, self.m.row(id), self.m.place(a));
                let (f, ty) = self.applied(cx, f, ty, &args);
                let (field, of) = (bridge.over(el, field), bridge.over(el, of));
                let (head, steps) = self.spine(tm);
                let (id, level) = (self.m.data_id(prim.id.data), self.m.levels(&[level]));
                let (inner, x) = el.m.assume(cx.k, ty);
                let (met, again) = (met?, el.m.zonk(cx.k, again));
                let (mut at, value) = (self.m.outer(whole, l), self.m.value_at(whole, l));
                let (mut bare, depth) = (was.k, was.depth());
                let (ty, args) = (
                let (ty, args) = self.m.function(f);
                let (ty, face) = (self.eval(outer, ty), self.faces_since(outer, cx));
                let [left, right] = [it.left, it.right].map(|t| self.later(it.cx, t));
                let [low, high] = [0, 1]
                let [ty, value] = [self.m.type_at(whole, l), value].map(|v| self.m.quote(at, v));
                let [ty, value] = both.map(|v| self.m.quote(bare, v));
                let [xs, ys] = [a, b].map(|t| Vec::from_iter(terms.kids(t)));
                let barred = Barred::of(el.m, [x]);
                let both = [self.m.type_at(was.k, l), self.m.value_at(was.k, l)];
                let both = self.m.out().pis(&[high, high], high);
                let both = self.mk(Node::The(both, one));
                let cases = el.cases_of(noted, cx, self.head, &self.stated.columns);
                let cases = self.eval(cx, cases);
                let cases = self.stepped(
                let columns = of.nodes.label.columns.len();
                let cx = self.with_values(outer, self.m.outer(first.cx.k, first.base));
                let DeclKind::Function { clauses, .. } = tree[d].kind else {
                let f = self.m.elim_part(cases, Some(con.sort));
                let f = self.weaken(f, outer, cx);
                let Form { goal, opens, .. } = self.matches.clauses.forms[form as usize];
                let found = self.el.variable(inner, x, tree[x].at);
                let front = self.m.outer(base.k, base.depth().min(known));
                let given = first.functions.iter().map(|&(g, level)| {
                let given = Vec::from_iter(given);
                let h = el.m.principal_of(value);
                let head = first
                let home = cx.depth() == depth
                let home = home
                let id = self.m.reference(Node::Data(id, 0, level));
                let inner = self.bind(cx, Called::Hint(Name(0)), ty).0;
                let its = fields_of
                let known = place.shared.max(base.depth()).min(depth);
                let leaf = self.read_the_leaf(noted, cx, head)?;
                let meet = |el: &mut Self| {
                let met = meet(el);
                let mut alike = terms.alike_but_children(a, b) && xs.len() == ys.len();
                let mut value = el.m.force(leafs);
                let now = el.m.zonk(cx.k, again);
                let of = el.m.entry_type(ty, which, k, |_, j| ys[j]);
                let one =
                let one = self.m.out().lams(2, low);
                let outer = std::mem::replace(&mut el.m.reads_empty_types, true);
                let put = |m: &mut Machine, k| {
                let refl = self.m.con_id(prim.refl.data, prim.refl.con);
                let row = |c: &syntax::Case| {
                let row = |c: &syntax::Clause| {
                let theirs = (!b.neutral() && b.tag() != Tag::Obj).then(|| el.m.as_con(b));
                let top = self.mk(Node::Top);
                let ty = bridge.over(el, el.m.type_at(noted.cx.k, level));
                let ty = el.m.force(ty);
                let value = if let Node::Let(_, it, _) = self.m.node(b) {
                let value = self.mk(Node::The(ty, value));
                let variable =
                let visit = Vec::from_iter(all.extract_if(.., |it| it.outer.k == cx.k));
                let Written::Elim { cases, .. } = tree[self.matches.clauses.forms[form as usize].e]
                let ys = Vec::from_iter(el.m.terms.labels(labels).iter().map(|&l| el.m.proj(b, l)));
                live,
                local,
                lv.held(),
                m.levels(&m.terms.levels(lv.levels())[..data.levels as usize]),
                match hypothesis {
                match self.m.conv(it.cx.depth() as usize, it.ty, left, right) {
                match tree[t] {
                matches!(
                matches!(el.m.view(b), View::PathCon(d, ..) if c == d) && {
                matches!(it.whose, Whose::Form(k, ..) if Some(forms[k as usize].e) == e)
                matches!(it.whose, Whose::Function(f, _) if f == d)
                matches!(tree[t], Written::Unfold(..))
                named_hypotheses,
                names.push((
                Node::Both(..) if !names(m.variables_in(t)) => t,
                Node::Both(served, call) => side(m, if written { call } else { served }, at, done),
                Node::Var(_) => t,
                nodes: super::calls::lean(&leaf.nodes, &|_| false),
                None
                None
                noted.at,
                noted.nodes.label.rows.len(),
                number,
                open.iter()
                outer: self.text.outer,
                over,
                over_the_leaf(self, noted, cx, &leaf, wanted)
                own: self.own.clone(),
                parts(self, el, ty, FIELDS, &xs.to_vec(), &ys)
                return differs(self, noted, it);
                return Err(
                return Err("an earlier clause has the case of a catch-all");
                return Err(Finding::internal(
                return Err(no);
                return false;
                return known;
                return Ok(());
                return t;
                right,
                self.by_refl(from, it.0)
                self.each_case_is_there(form, &visit)?;
                self.each_is_there(self.tree[clauses].iter().map(|c| c.body), &all)?;
                self.found.push((l, b, ty));
                self.hold(
                self.hold(&all, cx, &given, head, (0, false))?;
                self.m
                self.m.at_levels(a, levels) == b
                self.m.quote(inner, goal),
                self.m.type_at(
                self.m.zonk(cx.k, dom),
                self.m.zonk(inner, body),
                self.mk(Node::Lam(Binder::Term, body)),
                self.mk(Node::Pi(dom, cod)),
                self.puts.add(el.m, a, b);
                self.tree.at(t),
                Some([high, self.each_holds(several, low, both)])
                Some(it) if let Some([_, ty]) = it.written(el.m, noted.cx.k) => {
                Some(Named::Level(l)) => match bridge.found.iter().find(|it| it.0 == l) {
                Some(self.m.force(matched)).filter(|&pi| self.m.kind_of(pi) == Some(Kind::Pi))?;
                Some(x)
                subject: self.text.subject.map(|it| it.0),
                subject: Some(_), ..
                t = self
                t,
                Text::aside(noted.at, noted.outer),
                theirs.flatten().is_some_and(|(d, ys)| {
                tree[cases].iter().map(row).collect()
                tree[clauses].iter().map(row).collect()
                true
                true
                ty,
                unnamed: leaf
                unreachable!("a form")
                Vec::new(),
                View::Ext(..) => {
                View::Ext(..) => {
                View::Pi(..) => self.m.pi_cod(former, now[0]),
                View::Var(l) | View::Dim(l) | View::CofVar(l) if l >= cx.depth() => {
                while el.m.kind_of(value) == Some(Kind::Clo) {
                whose,
                Whose::Form(form, ..) => {
                Whose::Function(d, _) => text.members = vec![(d, el.m.type_at(cx.k, head))],
                Written::Elim { cases, .. } => (tree[cases][k as usize].body, false),
                |it| matches!(it.whose, Whose::Function(_, j) | Whose::Form(_, j, _) if j == k),
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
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
                }) {
                }),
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
            && !self.looks.around().prefix.starts_with("Prim.")
            && (self
            && flat
            && noted.hypotheses.iter().any(named);
            && noted.iter().filter(|it| its(it)).count() == written
            && self.m.kind(now) != Kind::Elim
            && tree[xs]
            &*self.noted,
            &rows[k as usize],
            &self.el.matches.clauses.noted[since..],
            (0..xs.len()).fold(true, |all, k| {
            (_, Some(&[_, ty, field, of])) => {
            (cx, x) = self.m.assume(cx, dom);
            (functions.iter()).any(|l| {
            (it.serving, it.leaf, it.second, it.there) = (was.serving, was.leaf, true, there);
            (j.base, j.own) = (noted.base, noted.own.clone());
            (Node::App(f, args), _)
            (Node::Blank(id), _) => {
            (Node::Type(l), Node::Type(k)) => {
            (None, Some(Parts::Con(c, slots))) => (*c, slots),
            (noted.whose, self.m.type_at(cx.k, head));
            (now, args) = args.split_at(self.m.binds(former));
            (Some(c), _) => (c, &label.columns),
            (Some(it), _) => it,
            (these().next(), self.m.terms.def(self.m.terms.head_of(h)))
            )
            )
            )),
            ),
            );
            );
            );
            );
            );
            );
            );
            );
            )? {
            *kept &= !lifts && self.bare_elim(body).is_none();
            ..
            .0;
            .all(met)
            .all(|(a, &(b, ty))| same(el, &mut bridge, a.0, b, ty))
            .below(self.looks.name_of(Ref(Table::Def, self.m.outer_id(h.0).1)));
            .chain(hypotheses.iter().map(|it| it.1))
            .clauses
            .clauses
            .collect(),
            .count();
            .does_not_count(Because::TheKernelIsAsked);
            .el
            .el
            .enumerate()
            .expect("a variable of the term was given no value");
            .expect("the clause has been read")
            .filter(|&l| self.m.entry_at(cx.k, l) == Entry::Let);
            .filter(|&x| x >= local + more)
            .filter(|_| alone || !self.wording)
            .filter(|_| matches!(noted.whose, Whose::Form(..)))
            .filter(|it| it.whose.is_some())
            .find(|&(t, k)| !self.sketch && !absurd(t) && !there(k))
            .find(|&l| self.m.entry_at(first.cx.k, l) == Entry::Let)
            .find(|it| it.0 == level)
            .flatten();
            .for_each(|(a, &(b, ty))| _ = bridge.meet(el, noted.base, a.0, b, ty));
            .for_each(|e| self.note(self.tree.at(e), NoteKind::NestNotChecked, Vec::new()));
            .for_each(|it| asked[form(it)] = !forms[form(it)].flat);
            .found
            .free_in(t)
            .into_iter()
            .is_none()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .list
            .m
            .m
            .map(level)
            .map(|it| (bridge.over(el, it.0), bridge.over(el, it.1)))
            .map(|it| (it.1, it.2));
            .map(|it| it.0)
            .map(|it| it.cx.k.env.list)
            .map(|it| self.ask_kernel(shared, About::Clause, &it, (given, &first), at))
            .map_err(|_| "the compiled case of this clause could not be read")
            .map_or(noted.cx, |it| it.0);
            .matches
            .moved_by(t, [from + more + local, to + local, noted.base], &put);
            .moved_by(ty, [from, from, 0], &put)
            .nodes
            .noted
            .ok();
            .partition_point(|it| it.number < since);
            .reduce(|a, b| self.m.common(a, b));
            .rev()
            .state(self, ty, wanted, matched)
            .text
            .then(|| self.read_there(there, cx, ty, &hypotheses))
            .unwrap_or(common);
            .where_it_was_read(it.noted.cx)
            .where_it_was_read(noted.cx)
            .zip(0..)
            .zip(flat_names(self.el, pattern, c)?)
            .zip(there)
            .zip(there)
            // (a blank at arguments, or taken apart, is not met part by part)
            // (the body is finished under a variable, so that no solution is written as the `let`'s name)
            // (what a tactic's call or the text around a case has decided is found at the first reading)
            // A form that is all its body, under its binders, stands for its clauses.
            [] => None,
            [one] => Some(one),
            [ty, self.mk(Node::Rec(labels, &proofs))],
            ];
            _ => 0,
            _ => false,
            _ => None,
            _ => Ok(()),
            _ => return None,
            _ => tm,
            _ => true,
            _ => {
            _ => {
            _ if let (Some(_), Some(levels)) = (terms.levels_at(a), terms.levels_at(b)) => {
            _ if matches!(self.m.node(self.spine(a).0), Node::Blank(_)) => false,
            a == b || ty != Val::INTERVAL && el.m.conv(inner, ty, a, b)
            all
            all.extend(
            all.iter().any(
            answer => answer == Some(Ok(true)),
            around,
            assert!(self.m.is_frame(now), "a form is stuck on what it matches");
            at: (u32, &[u32], bool),
            bare.lets = Val::NONE;
            beneath[k] = around.is_some_and(|it| beneath[it] || tall(it));
            binders.extend(recs.get(k).is_some_and(Option::is_some).then_some(its));
            binders.push(Some(own));
            body
            body = inner;
            both = match self.m.entry_at(it.cx.k, l) {
            clause.whose = (it.body == Body::Term).then_some(Whose::Form(form, it.id.0, None));
            columns = (0..all.len() - params).map(index).collect();
            columns,
            columns,
            columns.push((self.con_value(c, levels, &all[..params], &fields), ty));
            columns.push((value.val, ty.map_or(Val::INTERVAL, |ty| ty.val)));
            columns.split_last().expect("one"),
            count.0 + u32::from(!apart),
            count.1 + u32::from(apart && again.is_none()),
            cx = self.no_candidate(cx, l);
            cx = self.rename(cx, h, Named::Term { tm, ty, depth });
            cx,
            cx,
            cx,
            dom = self.m.pi_dom(pi);
            done.insert((t, depth), new);
            done: &mut Map<(Tm, u32), Tm>,
            e,
            e, goal, opens, tm, ..
            el.horizon(mark, Ends::ItsOwn)?;
            el.m.at_level(noted.cx.k.env, l),
            el.m.type_at(noted.cx.k, l),
            equations
            equations
            equations.push(equation.map_err(|what| Finding::internal(noted.at, what))?);
            Err(_) => {
            Err(Judge::new(el, it.cx, &text).short(failed).into())
            Err(no) if crate::drive::at_a_limit(&no) => Err(no),
            false => vec![false; all.len()],
            fields_of,
            Finding::internal(
            flat,
            for (name, binder) in [(x, Some(own)), (h, its)] {
            for row in &node.telescope {
            goal,
            head,
            height[k] += u32::from(asked[k]);
            here(self, it.outer) && self.form_names(it, &|_, on| gone.contains(&on)) == Some(true)
            hypotheses,
            if !function {
            if !matches!(self.el.named(inner, x), Some(Named::Subject(_))) {
            if !same(el, &mut bridge, leafs, value, ty) {
            if !self.ask_kernel(
            if *it.1 {
            if kept || held && asked.is_some() {
            if l >= noted.base && self.m.entry_at(noted.cx.k, l) != Entry::Dead {
            if let (DeclKind::Function { clauses, .. }, false) = (self.tree[d].kind, direct) {
            if let Some(&(field, _)) = hypotheses.iter().find(|it| it.1 == x) {
            if let Some(&known) = done.get(&(t, depth)) {
            if let Some(around) = it.around.checked_sub(1) {
            if let Some(first) = all.first() {
            if let Some(Named::Level(l)) = self.named(noted.cx, h)
            if let Whose::Form(_, _, con) = &mut whose {
            if m.terms.mask(t) & bits(functions, depth) == 0 {
            if may.into_iter().any(|j| has_it(self, &rows[j])) {
            if own(el).is_none()
            if self.m.entry_at(first.cx.k, l) == Entry::Let {
            if together.iter().all(Option::is_some)
            images,
            inner,
            it.hold(self)
            labels.push(self.m.out().position(k));
            leaf,
            left,
            let ((d, data, con, info), lv) = (m.con_of(c), Lenv::of(m.part(cases, 0)));
            let (clause, over, ty) = (
            let (depth, functions, written) = at;
            let (dom, body, cod) = (
            let (dom, x);
            let (e, forms) = (
            let (m, cases) = (&mut *self.el.m, there.k.env);
            let (mark, ty) = (el.mark(), el.goal_by_the_names(cx, ty));
            let (mut work, mut all) = (Vec::from_iter(clauses.map(|c| c.body)), Set::default());
            let (of, most) = (
            let (out, ty) = self.variable(inner, h, noted.at).ok()?;
            let (params, fields) = (all.len(), Vec::from_iter(columns.iter().map(|it| it.0)));
            let (past, first) = ((head, all[0].at), (&[][..], &first[..]));
            let (text, ty) = (
            let (tree, (body, helpers)) = (self.tree, self.text_of(noted.whose));
            let (ty, body) = (self.quote(it.cx, it.against), self.m.zonk(it.cx.k, it.body));
            let (ty, cube) = (self.m.force(it.ty), |l| {
            let (ty, depth) = (ty.ok()?, cx.depth());
            let (value, ty) = label.read(self, slot)?;
            let (value, ty, opens) = self.function_of_a_form(form, cases_of, cx, &levels);
            let (Whose::Form(form, _, cases_of), cx) = (cases[0].whose, cases[0].outer) else {
            let (Whose::Function(_, k) | Whose::Form(_, k, _), at) = (noted.whose, noted.at);
            let [f, ty] = both.map(|t| self.eval(cx, t));
            let [left, right] = [it.left, it.right].map(|t| el.later(it.cx, t).into());
            let [tm, ty] = [out.val, ty]
            let [ty, proof] = self.by_refl(from, it).expect("a Kan type");
            let a = bridge.over(el, a);
            let again = el
            let all = Vec::from_iter(self.matches.clauses.noted.extract_if(.., mine));
            let all_of_them = asked.filter(|_| together.iter().all(Option::is_some));
            let around = it.around.checked_sub(1).map(|it| it as usize);
            let around = self.el.ambient(self.text.outer).reading;
            let at = self.m.outer(it.cx.k, l);
            let before = [&all[..], &fields[..con.fields.len()]].concat();
            let body = self.one_side(body, inner.depth, functions, false);
            let body = self.one_side(body, it.cx.depth(), &levels, false);
            let both = [
            let bound = self.eval(cx, dom);
            let cases = m.at_level(cases, head);
            let cases = m.elim_part(cases, None);
            let cases = m.force(cases);
            let cases = self.m.value_at(cx.k, head);
            let clauses = (0..tree.decls()).flat_map(|d| match tree[DeclId::new(d)].kind {
            let direct = all.is_empty() && self.is_direct(d);
            let equation = self.equation(noted, (&rows, &writes), cx, head);
            let failed = Failed::new(why, Label::empty(Of::Clauses), at, it.cx);
            let former = self.m.force(ty);
            let former = self.m.force(ty);
            let from = run.len();
            let has_it = |el: &mut Self, row: &Vec<_>| {
            let hypotheses = self.left_out(leaf);
            let index = |k: usize| {
            let inner = self.define(cx, Called::Hint(Name(0)), ty, value);
            let inner = self.m.assume(cx.k, bound).0;
            let its = rows
            let levels = m.terms.levels(lv.levels());
            let levels = Vec::from_iter(cases[0].functions.iter().map(|it| it.1));
            let levels = Vec::from_iter(it.functions.iter().map(|f| f.1));
            let lifts =
            let lifts = |t| {
            let live = leaf.live.iter().map(|&x| self.bound(x).level).collect();
            let lv = Lenv::new(
            let may = writes.before(self, k as usize, &stated.columns);
            let mine = |it: &mut Rc<Noted>| {
            let mine = |it: &mut Rc<Noted>| {
            let mut all = m.params(cases).to_vec();
            let mut all = Vec::from_iter(self.matches.clauses.noted.extract_if(.., mine));
            let mut bare = inner.k;
            let mut j = Judge::new(self, noted.cx, &text);
            let mut text = Text::aside(at, noted.outer);
            let named = leaf.names.iter().filter(|it| it.hypothesis);
            let named_hypotheses = named.filter_map(|it| pats::var(tree, it.name)).collect();
            let names = |all: BitSet| functions.iter().any(|l| all.has((depth - 1 - l) as usize));
            let new = match m.node(t) {
            let noted = &mut self.el.matches.clauses.noted;
            let now;
            let number = self.el.matches.clauses.made;
            let own = label.row(slot).own?;
            let own = |el: &mut Self| {
            let pairs = j.as_calls(j.cx, &noted.nodes, of, &noted.hypotheses, (most, false));
            let past = |l| Some(l + u32::from(l >= from));
            let pi =
            let reading = self.ambient(outer).reading;
            let refused = self
            let rows = &leaf.nodes.list.first()?.telescope;
            let Some(&(_, value, _)) = names.iter().find(|it| it.0 == x) else {
            let Some([ty, tm]) = all_of_them else {
            let Some(now) = args.split_off(..self.m.binds(former)) else {
            let sort = self.m.part(ty, 1).as_nat().expect("a sort") as u32;
            let tm = self.mk(Node::The(ty, tm.ok()?));
            let tree = self.el.tree;
            let ty = el.quote(cx, ty);
            let ty = m.data_value(d, con.sort, lv, &all);
            let ty = match el.named(inside, x) {
            let ty = self.m.quote(at, self.m.type_at(it.cx.k, l));
            let ty = self.quote(it.cx, it.ty);
            let value = self.m.open(value);
            let why = Why::ClauseNotConfirmed {
            m.deeper();
            m: &mut Machine,
            match noted.whose {
            matched = if k == 0 { dom } else { self.m.pi_cod(pi, x) };
            matches!(noted.whose, Whose::Form(_, _, Some(_))),
            matches!(noted.whose, Whose::Function(..)),
            names,
            names,
            new
            Node::Let(dom, _, body),
            Node::Moved(..) => self.m.zonk(cx.k, tm),
            Node::Moved(closed, []) if cx.depth() == 0 => closed,
            None => (self.eval(cx, tm), goal, opens),
            None => images.get(&l).map(|&it| m.shift(it, local)),
            None => Ok(()),
            None => Some(m.out().var(from - 1 - l)),
            None => {
            None if l == from => Some(m.out().var(to + local - 1 - head)),
            None,
            noted.at,
            noted.cx.depth(),
            noted.extract_if(since.., |it| its(it)).for_each(drop);
            noted: noted.clone(),
            Ok(())
            Ok(level) => {
            Ok(own(el))
            opens,
            Pat::Con {
            proofs.push(proof);
            put => Ok(kept.into_iter().map(|it| it && put.is_ok()).collect()),
            read.ok()?.filter(|_| lasts)?,
            ref several => {
            refused.filter(|its| its.kind() == no.kind())
            return (f, ty, 0);
            return all.iter().zip(&equations).try_for_each(|(noted, it)| {
            return Err("the compiled case of this clause does not bind one of its names");
            return Err("the compiled case of this clause has other arguments than its patterns");
            return no;
            return None;
            return None;
            return Ok(());
            return Ok(a == b);
            return Ok(body);
            return Ok(body);
            return Ok(known);
            return Ok(known);
            return Ok(vec![false; all.len()]);
            return self.m.elim(sort, cases, self.m.indices(ty), field);
            return self.m.force(cases);
            return self.mk(Node::Let(ty, tm, low));
            return true;
            return;
            right: right?,
            run.extend(now.iter().map(|&v| self.quote(cx, v)));
            self.a_leaf_ends(leaf, cx)?;
            self.begin_second_reading(),
            self.each_case_is_there(function(&cases[0]).0, cases)?;
            self.el.has_calls(cx),
            self.el.m.zonk(cx.k, body)
            self.el.matches.clauses.made += 1;
            self.el.matches.clauses.noted.push(Rc::new(Noted {
            self.find_text(e, |t| t == self.text_of_a_form(it))
            self.function_of_a_form(form, None, noted.outer, &levels).0,
            self.hold(cases, inner, &[], cx.depth(), (opens, owed))?;
            self.leaf.as_mut().expect("held"),
            self.looks.back_to(put);
            self.looks.back_to(put);
            self.m.kind_of(matched) == Some(Kind::Data) && !self.m.indices(matched).is_empty();
            self.m.outer(rest().next().map_or(cx, |it| it.cx).k, from),
            self.m.zonk(was.k, t),
            self.met.insert(a);
            self.note_the_lift(outer, d, [f, ty]);
            self.owe_term(shared, [tm, ty], all[0].at, false);
            self.stated.cx,
            self.text.clauses[leaf.clause.0 as usize].whose,
            self.text_of(noted.whose).0,
            self.with_values(first.cx, self.m.outer(first.cx.k, from)),
            Some((t, _)) => Err(Finding::internal(
            Some(c) => {
            Some(Err(no)) if alone && (crate::drive::at_a_limit(&no) || no.is_declined()) => {
            Some(it) => it,
            Some(it) => Some(m.shift(it.1, from - l)),
            Some(it) if self.mode.ask == Asked::Whole && !self.guessing => {
            Some(k) => Some(m.out().var(local - 1 - k)),
            Some(Whose::Form(form, ..)) => !self.matches.clauses.forms[form as usize].flat,
            Some(Whose::Form(form, ..)) => form + 1,
            stated
            stated,
            stated.cx = match self.m.view(value) {
            stated.cx,
            std::mem::take(&mut self.drive.flat),
            stuck = self.m.part(now, 0);
            t = (self.m.renamed(t, [from + local, from + 1 + local], &past))
            t = self.with_calls(
            t: Tm,
            tm = el.mk(Node::The(ty, tm));
            tm: Tm(0),
            told.extend((tall(k) && !beneath[k]).then_some(it.e));
            true
            true => self.keep(all, &equations, given, head)?,
            ty = match self.m.view(former) {
            ty = match self.m.view(former) {
            ty,
            types.push(self.m.shift(ty, k as u32));
            unreachable!("an elim")
            used.extend(if let Written::Var(x) = tree[t] {
            Vec::from_iter(noted.functions.iter().map(|it| it.1)),
            Vec::from_iter(noted.functions.iter().map(|it| it.1)),
            Vec::from_iter(stated.columns.iter().map(|it| it.0)),
            View::Con(c, xs) => {
            View::PathCon(c, ..) => {
            View::Rec(labels, xs) => {
            View::Var(l) | View::Dim(l) | View::CofVar(l) if l >= base => {
            was.depth() - noted.cx.depth(),
            while crate::unify::give_laws(el, mark, true)? {}
            while let Some((Whose::Form(form, ..), cx)) = all.first().map(|it| (it.whose, it.outer))
            while let Some(t) = work.pop() {
            whose => whose.is_some(),
            Whose::Form(..) => self.one_side(read, cx.depth(), &levels, false),
            Whose::Form(_, _, c) => c,
            Whose::Form(form, ..) => form as usize,
            Whose::Form(form, ..) => {
            Whose::Form(form, _, c) => (
            Whose::Form(form, k, _) => match tree[self.text_of_a_form(form)] {
            Whose::Function(..) => read,
            Whose::Function(..) => unreachable!("a form"),
            Whose::Function(..) => unreachable!("a form"),
            Whose::Function(d, _) => {
            Whose::Function(d, k) => match tree[d].kind {
            Written::Elim {
            {
            {
            {
            {
            {
            |it: &Rc<Noted>| here(self, it.outer) && self.form_names(it, &waits) == Some(false);
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } => explicit
            } else {
            } else {
            })
            }) && self.m.kind_of(ty) != Some(Kind::Ext)
            }));
            });
            });
            });
            });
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
            };
            };
            };
            };
            };
            };
            };
            };
            };
        &leaf.columns,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (!indexed || text.under_a_motive.is_some()).then_some(())
        (base, bound): (Cx, &mut Vec<Option<Tm>>),
        (cases.clauses.iter().all(flat) && !self.is_a_whole_body(e)).then_some(())?;
        (count.0, count.1) = (
        (cx, new) = el.bind(cx, Called::Hint(Name(0)), ty);
        (j.base, j.own) = (noted.base, noted.own.clone());
        (opens, owed): (usize, bool),
        (rows, writes): (&[Vec<Wanted>], &Writes),
        (self.el.named_since(cx, self.text.outer).len() == names + subject).then_some(())?;
        (self.m.out().app(f, &run), ty)
        (told.into_iter())
        ) -> Tm {
        ) = (self.m.node(tm), self.tree[e], cases_of)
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
        );
        );
        );
        );
        );
        .all(|(&p, &it)| fits(el, p, it, &names))
        .fold(0, |all, l| all | 1 << (depth - 1 - l).min(63))
        .iter()
        .iter()
        .then_some(())?;
        .zip(columns)
        // (a form stands as one more variable of its leaf)
        // (a name for a hypothesis stands for its value)
        // (behind many `let`s, the cases of a form often hold whatever their values are)
        // (no `let` stands before the record)
        // (the limit is each clause's own)
        // (what was put goes with the trial)
        // The leaf's variables, by their places.
        // Under a written motive the label has the fields: the columns are the indices and the constructor.
        [a, b]: [Tm; 2],
        all.contains(&e)
        all.iter()
        all.retain(|it| !tall(form(it)));
        all.sort_by_key(function);
        all: &[Rc<Noted>],
        all: &[Rc<Noted>],
        at: At,
        at_the_leaf
        bridge.puts.add(el.m, x, new);
        cases: &Function<K>,
        cases: &Function<K>,
        cases_of: Option<ConId>,
        clause.whose.filter(|&it| !self.el.is_compiled(Some(it)))?;
        columns: columns
        common.map_or(0, |it| self.m.count(it))
        cx,
        cx: Cx,
        cx: Cx,
        cx: Cx,
        e: TmId,
        e: TmId,
        el.m.deeper();
        el.m.put(v, &mut self.puts, &mut el.matches.reach)
        else {
        else {
        equations: &[Equation],
        fn side(
        for &(d, [f, ty]) in stands_for {
        for &(x, leafs, hypothesis) in &read.names {
        for &(x, value, ty) in &stated.names {
        for &h in &noted.named_hypotheses {
        for &h in hypotheses {
        for &slot in &label.columns {
        for (((noted, it), asked), kept) in all.iter().zip(&equations).zip(together).zip(kept) {
        for (clause, it) in text.clauses.iter_mut().zip(&cases.clauses) {
        for (k, (&slot, (x, h))) in slots
        for (k, it) in forms.iter().enumerate() {
        for (k, it) in forms.iter().enumerate().rev() {
        for (k, it) in these().enumerate() {
        for (kept, noted) in kept.iter_mut().zip(all) {
        for cases in all.chunk_by(|a, b| function(a).0 == function(b).0) {
        for cases in Vec::from_iter(all.chunk_by(|a, b| function(a) == function(b))) {
        for k in (0..=opens).rev().filter(|_| subject.is_none()) {
        for l in (from..it.cx.depth()).rev() {
        for l in self
        for l in self.free_in(ty).into_iter().map(|x| from - 1 - x) {
        for node in noted
        for noted in all {
        for x in self.el.named_since(inner, noted.outer) {
        form
        form.is_some_and(|it| {
        form: u32,
        found
        found
        found.unwrap_or(no)
        functions: &[u32],
        given: &[(u32, Tm)],
        given: &[(u32, Tm)],
        goal: Val,
        goal: Val,
        head: u32,
        head: u32,
        head: u32,
        hypotheses: Vec::new(),
        if !at_the_leaf
        if !calls || self.text.local {
        if !el.m.infers(tm) {
        if !function {
        if !held {
        if !names
        if !noted.covers.is_empty() {
        if !self.is_compiled(Some(all[0].whose)) {
        if !self.m.terms.hole(a) {
        if !self.matches.clauses.refused || crate::drive::at_a_limit(&no) {
        if !self.text.local {
        if calls {
        if closed || self.met.contains(&a) {
        if flat.len() == written
        if let &[[ty, tm]] = all {
        if let (
        if let Some(&known) = seen.get(&([a, b], depth)) {
        if let Some(&known) = self.images.get(&level) {
        if let Some(c) = matched {
        if let Some(it) = asked.filter(|_| given.is_empty() && lets == LETS) {
        if let Some(mut whose) = whose.filter(|_| !self.el.sketch) {
        if let Some(Named::Level(l)) = noted.subject.and_then(|x| self.named(cx, x)) {
        if owed {
        if self.el.reads_blanks(self.cx) {
        if self.m.kind(ty) == Kind::Data {
        if whole {
        j.read_off(noted, there, head)
        let (at_the_leaf, fields_of, inside) = (&read.columns, &read.fields_of, read.inner);
        let (c, slots) = match (self.drive.cases_of, last) {
        let (cx, args) = (
        let (cx, both) = (
        let (f, (matched, before)) = (
        let (field, ty) = (self.m.app(field, x), self.m.pi_cod(ty, x));
        let (flat, noted) = (
        let (from, local, t) = (
        let (inner, first) = self.where_it_was_read(noted.cx)?;
        let (inner, x) = self.bind(cx, Called::Hint(Name(0)), dom);
        let (label, tree) = (&noted.nodes.label, self.el.tree);
        let (left, right) = all.split_at(all.len() / 2);
        let (left, ty) = self.applied(cx, f, ty, &args);
        let (lets, put) = (lets.take(LETS).count(), self.looks.mark());
        let (levels, function) = (
        let (mut asked, mut height) = (vec![false; forms.len()], vec![0; forms.len()]);
        let (mut beneath, mut told) = (vec![false; forms.len()], Vec::new());
        let (mut binders, mut names) = (Vec::new(), 0);
        let (mut bridge, inner) = (Bridge::default(), cx.depth() as usize);
        let (mut cx, mut matched) = (text.outer.k, subject.unwrap_or(goal));
        let (mut given, whole) = (given.to_vec(), first.cx.k);
        let (mut types, mut proofs, mut labels) = (Vec::new(), Vec::new(), Vec::new());
        let (noted, cx, (read, bridge)) = (
        let (noted, head, to) = (it.noted.clone(), it.head, it.stated.cx.depth());
        let (noted, leaf, images) = (noted.clone(), None, Map::default());
        let (prim, ty) = (self.looks.prim()?, self.quote(it.cx, it.ty));
        let (read, levels) = (
        let (rows, mut equations) = (self.rows(&all[0], opens), Vec::new());
        let (Some(first), Some((h, _))) =
        let (these, others) = all.partition(built);
        let (tm, mut open) = (self.m.zonk(it.outer.k, tm), Vec::new());
        let (tree, mut used) = (self.tree, Set::default());
        let (tree, noted, depth) = (el.tree, &*self.noted, self.noted.cx.depth() + 1);
        let (trial, text, at) = (
        let (value, ty) = match (known, read.fields_of.iter().find(its)) {
        let (wanted, matched) = (
        let (whose, calls) = (
        let (Whose::Function(_, k) | Whose::Form(_, k, _), ty) =
        let (x, ty) = (
        let a = if closed { a } else { el.m.force(a) };
        let absurd = |t| matches!(self.tree[t], Written::Elim { subject: Some(_), cases, .. } if cases.is_empty());
        let again = apart
        let alike = match (self.m.node(a), self.m.node(b)) {
        let all = self.matches.clauses.whole_bodies.get_or_insert_with(|| {
        let all = std::mem::take(&mut self.matches.clauses.noted).into_iter();
        let all = std::mem::take(&mut self.matches.clauses.noted).into_iter();
        let all = std::mem::take(&mut self.matches.clauses.noted);
        let alone = together.iter().flatten().count() == 1;
        let apart = from_the_text.is_some() && !noted.unnamed;
        let around = self.ambient(text.outer).form;
        let asked = match Vec::from_iter(together.iter().flatten().copied())[..] {
        let at = all[kept.iter().position(|it| *it).expect("one")].at;
        let at = all[together.iter().position(Option::is_some).unwrap_or(0)].at;
        let body = if calls && !self.text.local {
        let body = self.hypothesis(inner, cases, field, ty);
        let body = self.quote(inner, body);
        let built =
        let c = c.map_err(|_| {
        let c = self.closing(cx, &symbols, &both, false);
        let calls = !matches!(noted.whose, Whose::Form(_, _, Some(_)))
        let clause = self.text.clauses[leaf.clause.0 as usize];
        let closed = a.flags() & ATOMS == 0 && el.m.reach(a, &mut el.matches.reach) <= base;
        let common = all
        let common = self.in_common(these());
        let copied = all.iter().any(|it| !it.covers.is_empty());
        let count = &mut self.matches.clauses.carried;
        let cx = self.with_ambient(cx, |it| {
        let depth = base.depth() + bound.len() as u32;
        let differs = |el: &mut Self, noted: &Noted, it: &Equation| {
        let dom = self.m.pi_dom(ty);
        let f = self.mk(Node::Var(cx.index(head)));
        let first = self.first_readings(&|_, _| true);
        let first = self.first_readings(here);
        let first = self.matches.below.first.clone();
        let flat = self.is_flat(e, text, cases, subject, goal, opens).is_some();
        let flat = |c: &Clause<K>| match &c.explicit[0] {
        let form = match whose {
        let form = self.ambient(cx).form.checked_sub(1);
        let form = self.matches.clauses.forms.len() as u32;
        let form = |it: &Noted| match it.whose {
        let Form {
        let forms = &self.matches.clauses.forms;
        let found = all.iter().find_map(|it| {
        let found = if it.leaf.is_none() {
        let found = it.image(self, level);
        let from = (head..common)
        let from = self.in_common(rest());
        let from_the_text = Left::new(cx, &noted.covers)
        let function = matches!(it.noted.whose, Whose::Function(..));
        let function = |it: &Rc<Noted>| match it.whose {
        let functions = self.el.functions_around(cx);
        let functions = Vec::from_iter(given.iter().map(|it| it.0));
        let h = given.iter().find(|it| it.0 == head).expect("given").1;
        let halves = [left, right].map(|it| self.each_holds(it, low, both));
        let held = match asked
        let hypotheses = Vec::from_iter(
        let image = self.carried_over(there, x, leaf).ok()?;
        let indexed =
        let inner = self
        let inner = self
        let it = &self.matches.clauses.there[there as usize - 1];
        let it = &self.matches.clauses.there[there as usize - 1];
        let it = &self.matches.clauses.there[there.checked_sub(1)? as usize];
        let its = |it: &&[Val; 4]| matches!(el.m.view(it[0]), View::Var(l) if l == level);
        let its = |it: &Rc<Noted>| matches!(it.whose, Whose::Form(k, ..) if k == number);
        let keeps = |it: &Equation| {
        let kept = match !given.is_empty()
        let known = bridge
        let label = &leaf.nodes.label;
        let labels = self.m.out().labels(&labels);
        let last = label.columns.last().map(|&it| &label.row(it).parts);
        let lasts = self.lifted_so_far() == lifted;
        let leaf = self.matches.clauses.there[there as usize - 1].noted.cx;
        let lets = (0..head)
        let level = |x: u32| from + more + local - 1 - x;
        let levels = Vec::from_iter(functions.iter().map(|it| it.1));
        let levels = Vec::from_iter(noted.functions.iter().map(|it| it.1));
        let lifted = self.lifted_so_far();
        let matched = match noted.whose {
        let matched = self.m.force(matched);
        let met = |x: Var| tree[x].origin == Origin::Blank || read.names.iter().any(|it| it.0 == x);
        let mine = |it: &mut Rc<Noted>| matches!(it.whose, Whose::Form(..));
        let more = u32::from(!function);
        let mut all = Vec::from_iter(self.matches.clauses.noted.extract_if(.., mine));
        let mut both = match self.m.sort_of(it.cx.depth(), it.ty).level() {
        let mut columns = Vec::new();
        let mut fields_of = Vec::new();
        let mut goes = |it: &Rc<Noted>| {
        let mut images = Map::default();
        let mut it = self.matches.clauses.there.swap_remove(there as usize - 1);
        let mut it = self.matches.clauses.there.swap_remove(there as usize - 1);
        let mut j = Judge::new(self, noted.cx, &text);
        let mut kept = Vec::from_iter(equations.iter().map(keeps));
        let mut names = Vec::new();
        let mut now = self.named_since(cx, it.stated.cx);
        let mut run = Vec::new();
        let mut stated = match from_the_text {
        let mut stuck = self.m.apps(f, before.iter().map(|it| it.0).chain([x]));
        let mut t = self.one_side(t, was.depth(), &levels, function);
        let mut tm = el.quote(cx, value);
        let name = antt_tree::names::Made::Clauses
        let named = |l: &u32| self.m.terms.mentions(t, was.index(*l), was.index(*l) + 1);
        let new;
        let noted = self.matches.clauses.there[there as usize - 1].noted.clone();
        let parts = |bridge: &mut Self, el: &mut El, ty, which, xs: &[Val], ys: &[Val]| {
        let put = self.put_closed(&c, Role::Clauses, &name, at);
        let put = |m: &mut Machine, l: u32| match l.checked_sub(from + more) {
        let put = |m: &mut Machine, l| match given.iter().find(|it| it.0 == l) {
        let read = el.read_the_leaf(noted, self.stated.cx, self.head)?;
        let read = self.unread(|el| {
        let recs = &self.el.m.con_of(c).3.recs;
        let rest = || {
        let right = again.map_or_else(|| self.carried_over(there, noted.body, noted.cx), Ok);
        let same = |el: &mut El, bridge: &mut Bridge, a, b, ty: Val| {
        let shared = self.with_values(
        let since = self
        let Some(Whose::Form(number, ..)) = self.text.clauses.iter().find_map(|it| it.whose) else {
        let Stated {
        let stuck = self.m.force(stuck);
        let subject = usize::from(self.text.subject.is_some());
        let super::drive::Left::Case(pattern) = clause.left else {
        let symbols = self.symbols(cx);
        let t = self
        let tall = |k: usize| asked[k] && height[k] > NEST;
        let terms = self.m.terms;
        let text = Text::aside(noted.at, noted.outer);
        let there = columns;
        let there = self.ambient(cx).there;
        let there = self.matches.clauses.there.len() as u32;
        let there = |k| {
        let these = || {
        let tm = match self.m.node(tm) {
        let tm = self.m.zonk(cx.k, tm);
        let tm = self.one_side(tm, cx.depth(), functions, false);
        let tm = Some(self.matches.clauses.forms[form as usize].tm).filter(|&it| it != Tm(0))?;
        let together = equations.iter().zip(&kept).map(|it| {
        let together = Vec::from_iter(together);
        let tree = self.tree;
        let tree = self.tree;
        let tree = self.tree;
        let tree = self.tree;
        let ty = bridge.over(el, ty);
        let ty = el.variable(leaf.inner, it.0, noted.at).ok()?.1;
        let ty = self
        let ty = self.m.force(ty);
        let ty = self.mk(Node::RecTy(labels, &types));
        let waits = |el: &Self, on| matches!(on, On::Blank(b) if el.role(b) == StandIn);
        let was = self.ambient(noted.cx);
        let whole = match el.m.view(a) {
        let whole = self.mk(Node::Lam(Binder::Term, body));
        let Whose::Form(form, ..) = it.whose else {
        let Whose::Form(form, _, None) = noted.whose else {
        let writes = Writes::of(self, if copied { &rows } else { &[] });
        let written = self
        let Written::Elim { cases, .. } = self.tree[self.matches.clauses.forms[form as usize].e]
        let x = self.m.assume(cx.k, matched.1).1;
        let x = self.m.out().var(leaf.index(l));
        match bodies
        match cases_of {
        match of.whose {
        match put {
        match self.matches.clauses.noted.first() {
        match whose {
        match whose {
        matches!(tree[body], Written::Elim { subject: None, .. }).then_some(body)
        names: typed.collect(),
        noted: &Rc<Noted>,
        now == self.named_since(was, inner)
        now.retain(|x| !it.noted.named_hypotheses.contains(x));
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok(alike)
        Ok(Equation {
        Ok(Read {
        Ok(self.el.one_side(body, cx.depth(), &levels, false))
        Ok(tm)
        opens: usize,
        opens: usize,
        seen.insert(([a, b], depth), alike);
        seen: &mut Map<([Tm; 2], u32), bool>,
        self.all_open(tm, &mut open);
        self.but_the_tall(&mut all);
        self.drive.flat.push((c, binders, whole));
        self.drop_trial(trial)
        self.each_is_there(self.tree[cases].iter().map(|c| c.body), all)
        self.eval(cx, whole)
        self.hold_forms(all, false)?;
        self.hold_forms(these, true)?;
        self.hold_the_leaf(there)?;
        self.images.insert(level, tm);
        self.leaf = Some((read, bridge));
        self.m.conv_ty(cx.depth() as usize, ty, rest)
        self.m.deeper();
        self.m.meter.probe();
        self.m.meter.probe();
        self.m.part(stuck, 1)
        self.m.terms.var(image)
        self.made
        self.matches.again.apart.insert(was.leaf);
        self.matches.again.is_empty()
        self.matches.clauses.forms.push(Form {
        self.matches.clauses.forms[form as usize].e
        self.matches.clauses.forms[form as usize].tm = tm;
        self.matches.clauses.noted = all.filter(|it| !goes(it)).collect();
        self.matches.clauses.noted = others;
        self.matches.clauses.noted.clear();
        self.matches.clauses.noted.is_empty()
        self.matches.clauses.refused = false;
        self.matches.clauses.there.pop();
        self.matches.clauses.there.push(it);
        self.matches.clauses.there.push(it);
        self.matches.clauses.there.push(There {
        self.matches.clauses.there[there as usize - 1].stated.cx
        self.mk(Node::App(both, &halves))
        self.read_again(first)
        self.read_again(first)
        self.with_ambient(cx, |it| it.form = form)
        side(self.m, t, (depth, functions, written), &mut Map::default())
        Some(())
        Some((it.0, bridge.over(el, it.1), bridge.over(el, ty)))
        Some((there, function, [it.noted.cx.depth(), it.stated.cx.depth()]))
        Some(both)
        Some(match noted.whose {
        Some(open.into_iter().any(|on| such(self, on)))
        spelled: Vec::new(),
        stated.names.sort_by_key(|it| tree[it.0].slot);
        subject: Option<Val>,
        subject: Option<Val>,
        t.ok_or("the compiled case of this clause names a variable that is out of scope")
        text: &mut Text,
        text: &Text,
        told.dedup();
        told.sort_unstable();
        tree.walk(self.text_of(noted.whose).0, |t| {
        Vec::from_iter(leaf.names.iter().map(|it| (it.0, it.1))),
        while !args.is_empty() {
        while !args.is_empty() {
        while let now = self.m.force(stuck)
        while let Written::Lam(xs, inner) = tree[body]
        while self.noted.pop_if(|it| it.number >= mark).is_some() {}
        whole
        {
        {
        {
        {
        {
        {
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
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } = &self.stated;
        } = self.matches.clauses.forms[form as usize];
        } else {
        } else {
        })
        })
        })
        })
        });
        });
        });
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
        };
        };
        };
        };
        };
        };
        };
        };
        };
    ) -> (Val, Val, usize) {
    ) -> Option<()> {
    ) -> Res {
    ) -> Res<bool> {
    ) -> Res<Vec<bool>> {
    ) -> Result<Equation, &'static str> {
    ) -> u32 {
    );
    /// `a`, of the leaf, stands where the statement has `b : ty`. `true`: it was gone through to its ends.
    /// `f : ty` at these values, the dimensions of a cube together; and the type that is left.
    /// `λ w̄. elim cases ī (field w̄)`
    /// `Π Δ. Id T left right` and `λ Δ. refl`, Δ being the entries from that level on; at a pretype, `left` in `T [ ⊤ ↦ right ]`.
    /// A case of a flat form, with what stands for it in the method, if its names are the binders of its fields in their order.
    /// A flat form is held if each case stands as the method of its constructor. `since`: how much had been noted before it.
    /// A form in which a check waits for what goes with a call has no term to state.
    /// A function of type `ty` takes these arguments, and is then of type `rest`.
    /// a function's, by its number among them
    /// a hypothesis and its field, with their types
    /// A number for a local form, whose cases are to be checked.
    /// A term of the first reading, from `was`, which extends the leaf's context, to the like extension of the statement's: with each
    /// A type that is well typed if each term has its type. `both` takes two types.
    /// an instance field stands behind a definition's name
    /// call as it is written, and each variable of the leaf at its place.
    /// Each blank and universe that is open in the first term meets what stands at its place in the second, also where no value is read.
    /// False: the terms part here, and what follows may be of other types. `bound`: past `base`, with the value of each `let`.
    /// How many entries their contexts have in common.
    /// how many implicit binders it opens
    /// if the answer is no yes, one by one, since a refusal and a limit are a clause's. Those of a flat form are compared here.
    /// In a statement's context: its number, whether the clause is a function's, and the depths of the leaf and of the statement.
    /// in which the body was read
    /// It is compiled, and not the kernel's own rule.
    /// level, value, type
    /// levels
    /// No clause that has a term for its body is left out.
    /// Nothing of the group is admitted, so no clause is checked.
    /// Of a nest the inner forms are asked of the kernel, so that a text is not asked more often than that; a note tells of the others.
    /// of the local form of this number, a case by its number; under a written motive, in the method of this constructor
    /// once something is carried over from the leaf
    /// one more than the form in whose case it stands
    /// The body as it is read in the statement's context, with the functions as variables. None: it cannot be read so.
    /// The body of a clause as its leaf takes it; the clause is kept for its check.
    /// The body, and whether it has a `where` block.
    /// The cases of the local forms that have been read, and then each body once more.
    /// The clauses of the function that is the entry `head` of `cx`, with the `given` terms for the functions. They are asked together;
    /// The clauses of these functions, each of which stands as that term, of that type, in `outer`.
    /// The equations of recursive clauses are put as one definition (s6 §6.8). Returns which of them it holds.
    /// The form with no subject that is all of this body.
    /// The forms in a call's entries are held before the entries' blanks go; their equations are owed, as text that is dropped is.
    /// the forms with no subject that are a clause's whole body, or a case's of such a form
    /// The function is the entry `head` of `there`.
    /// The function that a form defines in `cx`, its type, and how many columns stand before the matched one.
    /// The index in the statement's context of the leaf's variable of level `l`.
    /// the kernel has refused the last definition
    /// The kernel's refusal of a definition, told of the first clause whose body it refuses in the same way.
    /// The leaf stands at the statement's arguments, and its names at the statement's values.
    /// the name that the case may not use
    /// the reading of the `where` function in which Γ stands
    /// The term with one side of each call: as it is served, or as it is written.
    /// The text beneath is a case of this form.
    /// The text has bound the same variables on the way to `cx` as the first reading on the way to `was`.
    /// The text stands in a case of a form that is written in `e`.
    /// values and types
    /// What a form's eliminator is applied to, at these columns but the matched one.
    /// What each clause or case writes at the columns.
    /// What stands in the statement for this variable of the leaf.
    /// where the body was read, and each name there with its value, and whether it names a hypothesis
    /// Whether such a blank or level is open in the form of which this is a case. None: it is no form that has been compiled.
    /// Whether the form is the kernel's own rule, and stands for no clauses.
    /// Γ, and the levels of the functions' variables
    against: Val,
    around: u32,
    around: u32,
    at: At,
    base: u32,
    Binder, BitSet, ConId, Entry, Kind, Lenv, Machine, Name, Node, Puts, Scope, Tag, Tm, Val, View,
    body: Tm,
    columns: Vec<(Val, Val)>,
    covers: Covers<K>,
    cx: Cx,
    cx: Cx,
    e: TmId,
    el: &mut El,
    fields_of: Vec<[Val; 4]>,
    flat: bool,
    fn as_it_was_filled(
    fn bare_elim(&self, mut body: TmId) -> Option<TmId> {
    fn but_the_tall(&mut self, all: &mut Vec<Rc<Noted>>) {
    fn by_refl(&mut self, from: u32, it: &Equation) -> Option<[Tm; 2]> {
    fn cases_of(&mut self, noted: &Noted, cx: Cx, head: u32, columns: &[(Val, Val)]) -> Val {
    fn each_case_is_there(&self, form: u32, all: &[Rc<Noted>]) -> Res {
    fn each_holds(&mut self, all: &[[Tm; 2]], low: Tm, both: Tm) -> Tm {
    fn each_is_there(&self, bodies: impl Iterator<Item = TmId>, all: &[Rc<Noted>]) -> Res {
    fn equation(
    fn form_names(&mut self, it: &Noted, such: &dyn Fn(&Self, On) -> bool) -> Option<bool> {
    fn function_of_a_form(
    fn hold(
    fn hold(&mut self, el: &mut El) -> Result<(), &'static str> {
    fn hold_forms(&mut self, mut all: Vec<Rc<Noted>>, owed: bool) -> Res {
    fn hold_the_leaf(&mut self, there: u32) -> Result<(), &'static str> {
    fn hypothesis(&mut self, cx: Cx, cases: Val, field: Val, ty: Val) -> Val {
    fn image(&mut self, el: &mut El, level: u32) -> Result<Tm, &'static str> {
    fn image(&mut self, there: u32, level: u32) -> Result<Tm, &'static str> {
    fn in_common<'e>(&self, all: impl Iterator<Item = &'e Equation>) -> u32 {
    fn is_a_whole_body(&mut self, e: TmId) -> bool {
    fn is_flat(
    fn keep(
    fn meet(&mut self, el: &mut El, base: u32, a: Val, b: Val, ty: Val) -> bool {
    fn over(&mut self, el: &mut El, v: Val) -> Val {
    fn read_off(&mut self, noted: &Noted, there: Cx, head: u32) -> Ask<Read> {
    fn read_the_leaf(&mut self, noted: &Noted, there: Cx, head: u32) -> Result<Read, &'static str> {
    fn read_there(&mut self, there: u32, mut cx: Cx, ty: Val, hypotheses: &[Var]) -> Option<Tm> {
    fn rows(&mut self, of: &Noted, opens: usize) -> Vec<Vec<Wanted>> {
    fn takes(&mut self, cx: Cx, mut ty: Val, mut args: &[Val], rest: Val) -> bool {
    fn text_of_a_form(&self, form: u32) -> TmId {
    for &l in noted.live.iter().filter(|l| !noted.hypotheses.contains(l)) {
    Form(u32, u32, Option<ConId>),
    forms: Vec<Form>,
    found: Vec<(u32, Val, Val)>,
    Function(DeclId, u32),
    functions: Rc<[(DeclId, u32)]>,
    goal: Val,
    head: u32,
    hypotheses: Vec<u32>,
    images: Map<u32, Tm>,
    inner: Cx,
    leaf: &Read,
    leaf: Option<(Read, Bridge)>,
    left: Tm,
    let (columns, names) = (
    let mut bridge = Bridge::default();
    let typed = leaf.names.iter().filter(|it| !it.2).filter_map(|it| {
    let typed = Vec::from_iter(typed).into_iter();
    levels
    live: Vec<u32>,
    made: usize,
    met: Set<Val>,
    mut cx: Cx,
    named_hypotheses: Vec<Var>,
    names: Vec<(Var, Val, bool)>,
    nodes: Nodes<K>,
    noted: &Noted,
    noted: Rc<Noted>,
    noted: Vec<Rc<Noted>>,
    number: usize,
    opens: usize,
    outer: Cx,
    own: Vec<Option<X>>,
    pub carried: (u32, u32),
    pub fn a_flat_case(&mut self, leaf: &Leaf<K>, cx: Cx, whole: T) -> Option<()> {
    pub fn all_clauses_are_checked(&self) -> Res {
    pub fn applied(&mut self, cx: Cx, mut f: Tm, mut ty: Val, mut args: &[Val]) -> (Tm, Val) {
    pub fn at_its_clause(&mut self, no: Finding) -> Finding {
    pub fn back_to(&mut self, mark: usize) {
    pub fn beneath_a_form(&mut self, cx: Cx, whose: Option<Whose>) -> Cx {
    pub fn bound_alike(&self, there: u32, cx: Cx, was: Cx) -> bool {
    pub fn carried_over(&mut self, there: u32, t: Tm, was: Cx) -> Result<Tm, &'static str> {
    pub fn check_clauses(&mut self, outer: Cx, stands_for: &[(DeclId, [Tm; 2])]) -> Res {
    pub fn check_forms(&mut self) -> Res {
    pub fn compiled_form(&mut self, form: u32, tm: Tm) {
    pub fn forget_the_clauses(&mut self) {
    pub fn form_to_check(
    pub fn forms_go_with(&mut self, gone: &[On], here: &dyn Fn(&Self, Cx) -> bool) {
    pub fn holds_as_it_stands(&mut self, form: T, since: usize) {
    pub fn image_of_a_variable(&mut self, there: u32, l: u32) -> Option<u32> {
    pub fn in_a_case_within(&self, cx: Cx, e: TmId) -> bool {
    pub fn is_compiled(&self, whose: Option<Whose>) -> bool {
    pub fn mark(&self) -> usize {
    pub fn no_clause_is_noted(&self) -> bool {
    pub fn noted(&mut self, leaf: &Leaf<K>, cx: Cx, body: Tm) -> Ask<Tm> {
    pub fn nothing_is_read_again(&self) -> bool {
    pub fn one_side(&mut self, t: Tm, depth: u32, functions: &[u32], written: bool) -> Tm {
    pub fn owe_forms(&mut self, here: &dyn Fn(&Self, Cx) -> bool) -> Res {
    pub fn stated_in(&self, there: u32) -> Cx {
    pub fn statement_around(&self, cx: Cx) -> Option<(u32, bool, [u32; 2])> {
    pub fn text_of(&self, whose: Whose) -> (TmId, bool) {
    pub refused: bool,
    puts: Puts,
    right: Tm,
    Some(Stated {
    stated: Stated,
    subject: Option<Var>,
    there: Vec<There>,
    tm: Tm,
    ty: Val,
    unnamed: bool,
    wanted
    wanted: &[Wanted],
    whole_bodies: Option<Set<TmId>>,
    whose: Whose,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq)]
#[derive(Default)]
#[derive(Default)]
) -> Option<Stated> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! that was read at the leaf, with each call as it is written; the kernel judges the equation of the function that it has admitted.
//! The check that each written clause holds by computation (s6 §6.8). The left side is stated from the text; the right side is the term
/// A clause at one of its leaves.
/// A clause that is being stated; it is the last of `State::there` while its body is read.
/// A local form, at this goal.
/// Behind so many `let`s a form is first asked without their values.
/// How many forms of a nest, from the innermost, are asked of the kernel.
/// The clause over its leaf's own variables, where the indices leave the text's stuck; the text is held to what stands there.
/// The indices of these levels, as a mask of a term at this depth: a filter, which may say too much.
/// What is read off the leaf.
/// What the leaf's variables are in the statement.
/// Whose clause it is.
const LETS: usize = 8;
const NEST: u32 = 8;
fn over_the_leaf(
impl Bridge {
impl El<'_, '_> {
impl Judge<'_, '_, '_> {
impl State {
impl There {
pub enum Whose {
pub fn bits(levels: &[u32], depth: u32) -> u64 {
pub struct State {
struct Bridge {
struct Equation {
struct Form {
struct Noted {
struct Read {
struct There {
use antt_matches::sem::{Ask, Covers, Hint, Leaf};
use antt_matches::state::{Label, Nodes, Part, Parts};
use antt_matches::text::{Body, Clause, ClauseId, Form as Of, Function, Pat};
use antt_matches::why::{ClauseAt, Failed, Why};
use antt_tree::ids::{Ref, Table};
use antt_tree::made::{About, Ask as Asked, NoteKind, Role};
use antt_tree::syntax::{self, DeclId, DeclKind, LamBinder, Origin, Tm as Written, TmId, Var};
use antt_tree::{Finding, Place as At};
use antt_values::cube::{FIELDS, INDICES};
use antt_values::hash::{Map, Set};
use antt_values::value::ATOMS;
use antt_values::{
use crate::text::UNFOLD;
use crate::unify::Compared;
use crate::wait::{Because, Ends, Late, On, Role::StandIn, Site};
use crate::{Called, Cx, El, Goal, Named, Res};
use std::rc::Rc;
use super::drive::Text;
use super::stated::{Left, Stated, Wanted, Writes, fits, flat_names};
use super::witness::{Barred, Walk};
use super::{Judge, K, T, X, pats};
}
}
}
}
}
}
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
