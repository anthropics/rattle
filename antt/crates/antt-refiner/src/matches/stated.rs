
















































                                .fields(el, c)
                                .into_iter()
                                .zip((0..).map(move |k| Step::Con(c, k)))
                                part,
                                Step::Field(label.unwrap_or_else(|| el.m.out().position(k))),
                            (
                            )
                            .collect(),
                            .enumerate()
                            .find(|it| it.1.0.map_or(it.0 == k, |g| f == g)),
                            .iter()
                            .iter()
                            .map(|it| (None, Wanted::Marked(it.1)))
                            cons.iter().filter(|_| cons.len() == 1).flat_map(fields),
                            el.m.entry_type(ty, el.m.con_ref(c).at, k, |_, j| fields[j]),
                            fields[k],
                            let ty = self.now(el, el.m.part(x, 0));
                            Some((k, self.away(el, &left, ty, None)?))
                            wanted
                        ),
                        );
                        _ => None,
                        _ => Some((k, Val::COF_SORT)),
                        all.push((at, cons));
                        false => (fields[k], Val::INTERVAL),
                        false => Val::INTERVAL,
                        fields.push(self.unknown(el, ty));
                        Form::Record(parts) => parts
                        if let Some(&ArgPat::Explicit(p)) = tree[args].get(k) =>
                        left.append(&mut self.waits);
                        left.push(Waits::Equation([ty, v, x]));
                        let each = |(k, (label, part)): (usize, (Option<Name>, _))| {
                        let fields = |&c| {
                        let parts = parts.iter().map(|it| (None, Wanted::Spelled(p, it.1)));
                        let parts = Vec::from_iter(
                        let ty = el.m.entry_type(of, FIELDS, k, |_, j| fields[j]);
                        let ty = el.m.part(x, 0);
                        let v = self.value(el, wanted, &at, ty)?;
                        moved = true;
                        part.map_or(Wanted::Nothing, |it| it.1.1),
                        parts
                        parts
                        parts.into_iter().enumerate().map(each).collect()
                        return None;
                        self.then(at, Step::Field(f)),
                        Some(Form::Record(parts.collect()))
                        true => (
                        true => el.m.entry_type(ty, own, k, |_, j| fields[j]),
                        View::Dim(_) => Some((k, Val::INTERVAL)),
                        View::Var(_) => {
                        Wanted::Pat(p).form(el)
                        }
                        };
                        };
                    (con.map(|c| el.wire_con(c)) == Some(of)).then_some(Wanted::Name(var))
                    (Node::Arg(k, false), _)
                    (Node::Con(c), _) => Form::Con(vec![c]),
                    (Node::Con(c), _) => Some(Form::Con(vec![c])),
                    (Node::Tuple, parts) => Form::Record(
                    (Node::Tuple, parts) => {
                    ),
                    );
                    ..
                    .collect(),
                    .collect(),
                    .collect(),
                    .enumerate()
                    .find_map(|(k, x)| match el.m.view(x) {
                    .into_iter()
                    .iter()
                    .iter()
                    .map(|&p| (None, Wanted::Pat(p)))
                    .map(|it| (Some(el.name(it.0.name)), Wanted::Pat(it.1)))
                    .map(|it| it.0)
                    .zip(todo.len() as u32..)
                    [x, y].map(|v| Vec::from_iter(labels.iter().map(|&l| el.m.proj(v, l))));
                    _ => Form::Whole(None, None),
                    _ => None,
                    _ => Some(Form::Whole(None, None)),
                    _ => Vec::new(),
                    _ => Wanted::Nothing,
                    con: of,
                    dom,
                    el.m.family(former, dims)
                    entries(self, el, at, &xs, &ys)
                    Err(Stuck)
                    field,
                    fields.push(self.value(el, part, &at, ty)?);
                    fits(el, p, (fields[k], of), names)
                    fits(el, part, field, names)
                    for k in 0..el.m.terms.labels(labels).len() {
                    it => left.push(it),
                    it.places.extend((there == new).then_some(Some((at, step))));
                    Kernel::Con(c) => Some(el.m.con_id(c.data, c.con)),
                    let (labels, mut fields) = (el.m.labels(of), Vec::new());
                    let (part, at) = (
                    let all = el.m.record_fields(ty)?.2;
                    let dims = el.m.run_of(&these);
                    let field = (el.m.proj(v, label), el.m.field_type(ty, v, k));
                    let fields = begins_with(el, v, ty)?.1;
                    let k = el.m.terms.labels(all).iter().position(|&it| it == label)?;
                    let Kernel::Con(of) = el.looks.row(of).kernel else {
                    let new = it.places.len();
                    let of = el.m.type_of(side);
                    let of = match k < count {
                    let of = self.head(el, of);
                    let part = match &form {
                    let there = *it.numbers.entry((at, step)).or_insert(new);
                    let ty = el.m.entry_type(former, FIELDS, k, |_, j| fields[j]);
                    let whole = el.m.record_value(labels, &fields);
                    Node::Con(*c),
                    rest = &rest[at + 1..];
                    return Ok(false);
                    return self.unify(el, it);
                    self.solve(el, side, whole, of);
                    self.value(el, wanted[from], &Place(from, Vec::new()), ty)?,
                    self.value(el, wanted[j], &Place(column, Vec::new()), dom)?,
                    Some(&ArgPat::Explicit(p)) => Wanted::Pat(p),
                    Some((el.m.proj(v, label), el.m.field_type(ty, v, k)))
                    Some(Form::Con(cons)) => {
                    Some(Form::Record(parts)) => {
                    Some(match k < el.m.con_of(c).2.fields.len() {
                    Some(Wanted::Pat(p))
                    todo.push((part, there));
                    ty,
                    var,
                    Vec::from_iter(parts.iter().map(|it| (it.0, &it.1))),
                    Waits::Equation(eq) if self.unify(el, eq)? => moved = true,
                    Waits::Pattern(wanted, at, x) if !self.head(el, el.m.part(x, 0)).stuck() => {
                    {
                    }
                    }
                    }
                    }
                    }
                    }
                    })
                    });
                    };
                    };
                    };
                && (wanted.fields(el, c).into_iter().enumerate()).all(|(k, p)| {
                && it.0.path.iter().zip(&at.1).all(same)
                && it.0.path.len() == at.1.len()
                && let Some(&ArgPat::Explicit(p)) = tree[args].get(k)
                (parts_of(whole, at).1.iter()).for_each(|&(k, at)| all[k] = Wanted::Marked(at));
                ));
                ));
                ),
                .any(|&x| x.tag() == Tag::Var && el.m.aux(x) == el.m.aux(v))
                .collect(),
                .collect(),
                .for_each(|&(k, at)| all[k] = Wanted::Spelled(p, at));
                .into_iter()
                .into_iter()
                .iter()
                .iter()
                .iter()
                .map(|(p, k, it)| (p, k, it.map(&mut over)))
                .map(|(v, ty)| (over(v), over(ty)))
                .open
                .position(|it| !matches!(it, ArgPat::PassedOver { .. }));
                _ => None,
                _ => None,
                _ => return Err(Stuck),
                _ => {
                all.iter().position(|&it| it == label).is_some_and(|k| {
                all.len(),
                all.push(match rest.split_off_first() {
                ArgPat::Named(by, p) if (tree.name(by.label.name), by.instance) == name => {
                ArgPat::PassedOver {
                break;
                columns.push((
                columns.push((
                continue;
                el.m.later_with(Scope::empty(lv), &all[..params + count], target);
                el.m.path_con(c, lv, all)
                el.m.record_value(labels, &fields)
                false => Val::INTERVAL,
                for (k, &f) in el.m.terms.labels(labels).iter().enumerate() {
                for (part, step) in parts.into_iter().rev() {
                Form::Con(tree[items].iter().filter_map(each).collect())
                found.is_some_and(|it| it.1.is_some_and(|c| cons.contains(&c)))
                if !left.unify(el, [of, xs[k], ys[k]])? {
                if self.is_open(el, side) {
                kids.iter()
                Kind::Pi => el.part_of_a_pi(former, these[0]),
                left.clone()
                let (labels, mut fields) = (el.m.labels(former), Vec::new());
                let (whole, args) = Wanted::spelled(el, p)?;
                let (xs, ys, at) = (xs.to_vec(), ys.to_vec(), el.m.con_ref(c).at);
                let [(c, xs), (d, ys)] = [x, y].map(|v| el.m.as_con(v).expect("a constructor"));
                let [xs, ys] =
                let all = el.m.run_of(&all);
                let all = el.m.terms.labels(labels);
                let column = if matched { (j + 1) % wanted.len() } else { j };
                let each = |&item| match el.looks.row(item).kernel {
                let found = self.at(el, *at, columns, &mut met);
                let label = label.unwrap_or_else(|| el.m.out().position(k));
                let labels = el.m.terms.labels(el.m.labels(ty));
                let of = el.m.entry_type(ty, which, k, |_, j| xs[j]);
                let own = cons.iter().find(own);
                let own = |c: &&ConId| matches!(el.m.con_of(**c), (of, _, con, _) if (of, con.sort) == (d, sort));
                let parts = match wanted.form(el) {
                let x = self.unknown(el, ty);
                match it {
                node,
                rest = &rest[run..];
                rest.iter().take_while(|it| !explicit(it)).count(),
                return all;
                return entries(self, el, FIELDS, &xs, &ys);
                return Err(Stuck);
                return false;
                return false;
                return if c == d {
                return match parts_of(&whole, at) {
                return Ok(true);
                return Ok(x);
                return Some(match parts_of(el.matches.marked.as_ref()?, at) {
                return Wanted::Pat(p).fields(el, c);
                self.constructor(el, *own.ok_or(Stuck)?, wanted, at, former)?
                self.constructor(el, c, Wanted::Nothing, at, former)?
                self.waits.push(Waits::Pattern(wanted, at.clone(), x));
                Shape::Arg(k, again) => (Node::Arg(*k, *again), Vec::new()),
                Shape::Con(c, parts) => (
                Shape::Tuple(parts) => (Node::Tuple, parts.iter().enumerate().collect()),
                side = el.m.part(side, 0);
                Step::Con(c, k) => {
                Step::Field(label) => {
                tree[parts]
                tree[parts]
                true => el.m.entry_type(ty, own, k, |_, j| all[params + j]),
                View::Ext(..) => Val::INTERVAL,
                View::Pi(..) => el.part_of_a_pi(former, Val::NONE),
                }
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
                } if field as usize == k => {
                })
                })
                });
                });
                };
                };
                };
                };
            && let (Node::Arg(k, false), _) = parts_of(&whole, at)
            && let ArgPat::Explicit(arg) = el.tree[args][k]
            && let Pat::Con(PatHead::Def(_), _) = el.tree[p]
            && let Some((whole, args)) = Wanted::spelled(el, p)
            && self
            ([v, ty], begins_with(el, v, ty).map(|it| it.0))
            (cx, new) = el.bind(cx, Called::Hint(Name(0)), ty);
            (Form::Whole(..), None) => Val::NONE,
            (PatStep::Con(c, k), Step::Con(d, j)) => (c, k) == (d, j),
            (PatStep::Tuple(_, label), Step::Field(f)) => label == super::pats::label(el, f),
            (row.iter()).all(|(at, cons)| {
            (View::Data(..), _, Some(Some(c))) => {
            (View::Data(d, sort, ..), Form::Con(cons), _) => {
            (View::Nothing, ..) => self.unknown(el, ty),
            (View::Record(..) | View::RecTy(..), Form::Whole(..) | Form::Record(_), _) => {
            ));
            ),
            ),
            );
            *value = el.m.put(*value, &mut one, &mut el.matches.reach);
            *y = el.m.var_of(el.m.aux(*y) as usize, ty, el.m.binder_of(*y));
            .all(|it| Some(it.0) != x || el.m.force(it.1) == el.m.force(v)),
            .iter()
            .retain(|&y| y.tag() != Tag::Var || el.m.aux(y) != el.m.aux(x));
            0 => el.m.con_value(c, &all[params..]),
            [(x, b), (y, a)]
            [(y, a), (x, b)]
            _ => false,
            _ => None,
            _ => return all,
            _ => return Err(Stuck),
            _ => self.head(el, ty),
            _ => {
            _ => {}
            _ if former.stuck() => {
            all.push((
            all.push(named.or(passed).unwrap_or(Wanted::Nothing));
            all.push(self.value(el, wanted, &at, of)?);
            columns: columns
            cons.contains(&c)
            covers,
            cx,
            cx,
            el.m.as_con(v).expect("a constructor")
            el.m.put(v, &mut there, &mut el.matches.reach)
            false => Place(at.0, [&at.1[..], &[step]].concat()),
            for it in std::mem::take(&mut self.waits) {
            for j in from..from + el.m.binds(former) {
            for k in 0..xs.len() {
            Form::Whole(..) => self.covered(el, at),
            heads: Vec::new(),
            hypotheses: hypotheses.into_iter().map(|(v, h)| (over(v), h)).collect(),
            hypotheses: Vec::new(),
            if !moved && self.solved.len() == solved {
            if let Node::Arg(k, _) = node
            if let Wanted::Marked(_) = wanted[from] {
            if self.is_open(el, x) && self.solve(el, x, to, ty) {
            it.0.column == at.0
            it.rows.push(all);
            let (former, from) = (self.head(el, ty), columns.len());
            let (k, run) = (
            let (k, ty) = first.ok_or(Stuck)?;
            let (mut moved, solved, mut left) = (false, self.solved.len(), Vec::new());
            let (mut todo, mut all) = (Vec::from_iter(row.iter().copied().zip(0..)), Vec::new());
            let (node, kids) = match it {
            let (node, parts) = parts_of(&whole, at);
            let (v, ty) = (el.m.force(v), el.m.force(ty));
            let (v, ty) = (el.m.force(v), el.m.force(ty));
            let [v, ty] = self.at(el, around, columns, met)?.0;
            let at = self.then(at, Step::Con(c, k));
            let count = el.m.con_of(c).2.fields.len();
            let dom = match el.m.view(former) {
            let first =
            let named = next.and_then(|at| match rest[at] {
            let new;
            let next = rest
            let of = el.m.entry_type(ty, INDICES, k, |_, j| indices.get(j));
            let of = match k < count {
            let own = el.m.con_ref(c).at;
            let passed = tree[args].iter().find_map(|&it| match it {
            let Some((.., labels)) = el.m.record_fields(ty) else {
            let Some((c, fields)) = begins_with(el, v, ty) else {
            let Some(name) = names.get(k).copied().flatten() else {
            let target =
            let these = Vec::from_iter(columns[from..].iter().map(|it| it.0));
            let ty = el.m.force(ty);
            let ty = el.m.put(el.m.part(*y, 0), &mut one, &mut el.matches.reach);
            let ty = el.m.put(ty, &mut there, &mut el.matches.reach);
            let v = self.now(el, v);
            let x = x.filter(|_| kind != BinderKind::Explicit)?;
            m.conv_ty(depth, m.part(x, 0), ty) && m.conv(depth, ty, v, x)
            match step {
            met.push((p, None));
            met.push((p, Some(k)));
            names: (names.into_iter().map(|(x, v, ty)| (x, over(v), over(ty)))).collect(),
            names: Vec::new(),
            None => columns.get(at).copied(),
            None => el.bind(self.cx, Called::Hint(Name(0)), ty),
            now: Puts::default(),
            Ok(true)
            open: Vec::new(),
            own = Wanted::Pat(arg);
            parts
            parts.into_iter().enumerate().all(|(k, (label, part))| {
            Pat::Blank => Form::Whole(None, None),
            Pat::Con(PatHead::Con(items), _) => {
            Pat::Con(PatHead::Def(_), _) => return Wanted::Spelled(p, 0).form(el),
            Pat::Con(PatHead::Own(..), _) => return None,
            Pat::Hyp(x, h) => Form::Whole(Some(x), Some(h)),
            Pat::Record { parts, .. } => Form::Record(
            Pat::Tuple(parts) => Form::Record(
            Pat::Var(x) => Form::Whole(Some(x), None),
            return all;
            return all;
            return false;
            return known;
            return known;
            return None;
            return Ok((self.cx, Puts::default()));
            return Ok(true);
            return v;
            self.equation(el, [of, target, indices.get(k)])?;
            self.heads.push((p, ty));
            self.hypotheses.extend(h.map(|h| (v, h)));
            self.m.pi_cod(pi, x)
            self.m.pi_dom(pi)
            self.names.extend(x.map(|x| (x, v, ty)));
            self.now.add(el.m, *y, *value);
            self.waits = left;
            self.waits.push(Waits::Equation(it));
            Shape::Arg(..) => {}
            Shape::Con(_, parts) => todo.extend(parts.iter().map(|it| &it.1)),
            Shape::Tuple(parts) => todo.extend(parts),
            solved: Vec::new(),
            Some(&known) => known,
            Some((el.tree.name(el.tree[x].name), kind == BinderKind::Instance))
            Some(step) => part(step),
            spelled: spelled
            spelled: Vec::new(),
            std::mem::take(&mut self.hypotheses),
            std::mem::take(&mut self.names),
            there.add(el.m, left.remove(k), new);
            todo.extend(kids.iter().map(|it| it.1));
            todo.reverse();
            true => Place(0, Vec::new()),
            ty = match el.m.kind(former) {
            unreachable!("a function")
            Vec::from_iter(names.map(|it| it.as_ref().map(|it| (&*it.name, it.instance))));
            View::Data(..) if [x, y].iter().all(|v| !v.neutral() && v.tag() != Tag::Obj) => {
            View::Record(..) | View::RecTy(..) => {
            waits: Vec::new(),
            Wanted::Marked(at) => {
            Wanted::Marked(at) if let Some(whole) = &el.matches.marked => {
            Wanted::Name(x) => return Some(Form::Whole(Some(x), None)),
            Wanted::Nothing => return Some(Form::Whole(None, None)),
            Wanted::Pat(p) => (p, 0),
            Wanted::Pat(p) => p,
            Wanted::Spelled(p, at) => (p, at),
            Wanted::Spelled(p, at) => {
            while el.m.kind_of(side) == Some(Kind::Proj) {
            while let Some((wanted, at)) = todo.pop() {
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
        &mut self,
        &mut self,
        &self,
        (_, View::Data(..)) if !v.neutral() && v.tag() != Tag::Obj => {
        (el.matches.shared_by_clauses.bound).insert(key, (self.cx, x));
        (self.cx, x) = match el.matches.shared_by_clauses.bound.get(&key) {
        (self.spelled).extend(met.into_iter().map(|(p, k)| (p, k, [v, ty])));
        (View::PathCon(c, _, all), _) => (c, all.from(el.m.con_of(c).1.params.len())),
        );
        _ => None,
        _ => return None,
        all
        all
        all.find(|&x| el.m.by_spelling(|m| is(m, x))).unwrap_or(v)
        all.map(|(p, ty)| (p, self.cx, self.now(el, ty))).collect()
        args: List<ArgPat>,
        at: &Place,
        at: usize,
        c: ConId,
        columns: &[(Val, Val)],
        con: Option<ConId>,
        el.m.deeper();
        el.m.deeper();
        el.m.deeper();
        el.m.force(v)
        el.m.meter.charge(k as u64 / 16);
        el.m.meter.probe();
        el.m.meter.probe();
        el.m.put(v, &mut self.now, &mut el.matches.reach)
        el: &El,
        el: &mut El,
        el: &mut El,
        el: &mut El,
        for (k, &target) in info.target.iter().enumerate() {
        for (k, &wanted) in wanted.iter().enumerate() {
        for (x, to) in sides {
        for (y, value) in &mut self.solved {
        for mut side in [y, x] {
        for row in rows {
        for y in self.open.iter_mut().filter(|y| y.tag() == Tag::Var) {
        Form::Whole(x, h) => Some((x, h)),
        found
        if !self.waits.is_empty() || !self.unify(el, it)? {
        if el.m.by_spelling(|m| m.conv(depth, ty, a, b)) {
        if let Form::Whole(x, h) = form {
        if let Some(&known) = met.get(&at) {
        if let Some(&known) = self.matches.shared_by_clauses.parts.get(&[pi, x]) {
        if let Some((whole, args)) = Wanted::spelled(el, p) {
        if let Wanted::Pat(p) = own
        if let Wanted::Spelled(p, at) = wanted
        if matches!(el.m.view(ty), View::Data(..) | View::Type(_)) || v.tag() == Tag::Var {
        if self.solved.is_empty() {
        it
        it.places = vec![None; columns.unwrap_or(0)];
        Left {
        Left::laid_out(el, &names, args, Some(c))
        Left::laid_out(el, &Vec::from_iter(names), pats, None)
        let (_, _, con, info) = el.m.con_of(c);
        let (con, looks, tree) = (el.m.con_of(c).2, el.looks, el.tree);
        let (count, own) = (con.fields.len(), el.m.con_ref(c).at);
        let (cx, mut columns) = (self.cx, Vec::new());
        let (cx, mut there) = self.bound(el, cx)?;
        let (lv, indices) = (Lenv::of(el.m.part(ty, 0)), el.m.indices(ty));
        let (mut it, columns) = (Writes::default(), rows.iter().map(Vec::len).max());
        let (mut left, mut there) = (self.open.clone(), Puts::default());
        let (mut own, mut met) = (wanted, Vec::new());
        let (mut todo, mut all) = (vec![&whole.shape], Vec::new());
        let (names, hypotheses) = (
        let (p, at) = match self {
        let (tree, mut rest, mut all) = (el.tree, &el.tree[args], Vec::new());
        let (ty, x);
        let (v, depth) = (el.m.force(v), self.cx.depth() as usize);
        let [ty, a, b] = it.map(|v| self.now(el, v));
        let [x, y] = [a, b].map(|v| self.up_to_eta(el, v, ty));
        let all = std::mem::take(&mut self.heads).into_iter();
        let barred = Barred::of(el.m, from.iter().copied());
        let covered = match form {
        let DeclKind::Function { ty, .. } = el.tree[d].kind else {
        let depth = self.cx.depth() as usize;
        let entries = |left: &mut Self, el: &mut El, which, xs: &[Val], ys: &[Val]| {
        let explicit = |it: &ArgPat| matches!(it, ArgPat::Explicit(_));
        let form = wanted.form(el).ok_or(Stuck)?;
        let former = match (&form, covered) {
        let found = it.map(|(v, ty)| {
        let has = |(_, row): &(_, &Vec<(_, Vec<_>)>)| {
        let here = |it: &&(antt_matches::text::PatPlace<K>, _)| {
        let is = |m: &mut antt_values::Machine, x| {
        let it = match self.places[at] {
        let key = (self.cx.key(), ty);
        let later = |el: &El, v: Val| self.is_open(el, v).then(|| el.m.aux(v));
        let mut all = el.m.params(ty).to_vec();
        let mut all = self.open.iter().copied().filter(|x| x.tag() == Tag::Var);
        let mut all = vec![Wanted::Nothing; con.fields.len() + con.dims as usize];
        let mut met = Map::default();
        let mut names =
        let mut one = Puts::default();
        let mut over = |v| {
        let mut part = |(around, step)| {
        let name = |(kind, x): (_, Option<Var>)| {
        let names = el.written_binders(ty).into_iter().take(columns).map(name);
        let names = row.telescope.iter().take(con.fields.len());
        let p = match self {
        let params = all.len();
        let part = if x == Val::NONE {
        let Pat::Con(_, args) = tree[p] else {
        let Pat::Con(PatHead::Def(g), args) = el.tree[p] else {
        let row = looks.row(looks.row_of(Kernel::Con(el.wire_con(c))).expect("a row"));
        let same = |(a, b): (&PatStep<K>, &Step)| match (*a, *b) {
        let sides = if later(el, x) > later(el, y) {
        let Some(to) = self.away(el, &[x], to, Some(ty)) else {
        let spelled = std::mem::take(&mut self.spelled);
        let tree = el.tree;
        let ty = el.m.force(ty);
        let v = match (el.m.view(former), &form, covered) {
        let v = self.now(el, v);
        let v = self.value_of(el, wanted, at, ty)?;
        let wanted = wanted.fields(el, c);
        match el.m.view(ty) {
        match it {
        match self.covers.is_empty() {
        matched: bool,
        met.insert(at, found);
        met: &mut Map<usize, Found>,
        mut ty: Val,
        n += 1;
        names.resize(all.len(), None);
        names: &[Option<(&str, bool)>],
        None => false,
        Ok(())
        Ok(())
        Ok((cx, there))
        Ok(false)
        Ok(match con.dims {
        Ok(Stated {
        Ok(v)
        Ok(v)
        one.add(el.m, x, to);
        part
        self.covers.iter().find(here).map(|it| it.1)
        self.matches.shared_by_clauses.parts.insert([pi, x], part);
        self.now = Puts::default();
        self.open
        self.open.iter().for_each(|&y| self.now.add(el.m, y, y));
        self.open.push(x);
        self.settle(el)?;
        self.solved.push((x, x));
        Some((el.spelled_out(g, el.tree.pat_at(p)).ok()?, args))
        Some(Form::Con(cons)) => {
        Some(Form::Record(parts)) => {
        Some(Form::Whole(x, _)) => names
        Some(match tree[p] {
        true
        ty = self.now(el, of);
        ty: Val,
        v.tag() == Tag::Var
        Vec::from_iter(self.rows[..k].iter().enumerate().filter(has).map(|it| it.0))
        Walk::new(el.m, &mut el.matches.reach, &barred).if_any(self.cx.k, v, ty)
        wanted: &[Wanted],
        wanted: Wanted,
        while !left.is_empty() {
        while !self.waits.is_empty() {
        while all.len() < names.len() || rest.iter().any(explicit) {
        while columns.len() < wanted.len() {
        while let Some(&it) = todo.get(all.len()) {
        x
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
        })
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
        };
        };
        };
        };
        };
        };
        };
        };
    (all[at as usize].0, &all[at as usize].1)
    ) -> Found {
    ) -> Result<Stated, Stuck> {
    ) -> Result<Val, Stuck> {
    ) -> Vec<Wanted> {
    /// `false`: no step applies yet.
    /// a field and the name of its hypothesis
    /// a name or a blank, and the name of its hypothesis
    /// a part of what a `pattern abbrev` stands for, by its number in `Numbered`
    /// a variable stands for the pattern, whose type has no head form yet
    /// each constructor that it may be
    /// each with its value and type
    /// from the last column.
    /// not solved, each at its type as it now stands
    /// such a part of the definition whose mark is held, at blanks for its arguments
    /// The codomain at `x`; with none, the domain.
    /// The constructor of the case that a name or a blank covers here; `Some(None)`: a record that is opened.
    /// The head form; at a type with η, the variable that it is.
    /// the labels, or none of a tuple, and the parts
    /// The left side of a function of type `ty`, and what `Marked` matches of its result. `matched`: the places of the covered cases count
    /// The patterns that a definition heads and that were met so far, also where the side cannot be stated.
    /// the patterns that a definition heads, each with the type at which it was met
    /// the place around, and the step from it; none for a column
    /// The rows before the k-th whose constructors these columns have.
    /// The value at a place, with its type and its constructor. What stands around it has the constructor of the step.
    /// The value for which it stands at this type.
    /// The value, or the type, without these variables.
    /// values and types
    /// What a clause of `d` writes at these many columns.
    /// What has waited is taken up until nothing does.
    /// What is written for each place of a telescope whose implicit places have names, and for as many explicit places beyond it as are
    /// What it writes for the fields and dimensions of this constructor.
    /// written.
    /// Δ over `cx`, in the order of dependence, and what moves a value there.
    Arg(usize, bool),
    bound: Map<(([u32; 2], Val), Val), (Cx, Val)>,
    Con(ConId),
    Con(ConId, usize),
    Con(Vec<ConId>),
    covers: &'c Covers<K>,
    cx: Cx,
    el.m.deeper();
    Equation([Val; 3]),
    Field(Name),
    fields.into_iter().map(each).collect()
    fn at(
    fn away(&mut self, el: &mut El, from: &[Val], v: Val, ty: Option<Val>) -> Option<Val> {
    fn bound(&mut self, el: &mut El, mut cx: Cx) -> Result<(Cx, Puts), Stuck> {
    fn constructor(
    fn covered(&self, el: &El, at: &Place) -> Option<Option<ConId>> {
    fn equation(&mut self, el: &mut El, it: [Val; 3]) -> Result<(), Stuck> {
    fn fields(self, el: &mut El, c: ConId) -> Vec<Wanted> {
    fn form(self, el: &mut El) -> Option<Form> {
    fn head(&mut self, el: &mut El, v: Val) -> Val {
    fn is_open(&self, el: &El, v: Val) -> bool {
    fn laid_out(
    fn now(&mut self, el: &mut El, v: Val) -> Val {
    fn settle(&mut self, el: &mut El) -> Result<(), Stuck> {
    fn solve(&mut self, el: &mut El, x: Val, to: Val, ty: Val) -> bool {
    fn spelled(el: &mut El, p: PatId) -> Option<(Rc<Spelled>, List<ArgPat>)> {
    fn then(&self, at: &Place, step: Step) -> Place {
    fn unify(&mut self, el: &mut El, it: [Val; 3]) -> Result<bool, Stuck> {
    fn unknown(&mut self, el: &mut El, of: Val) -> Val {
    fn up_to_eta(&mut self, el: &mut El, v: Val, ty: Val) -> Val {
    fn value(&mut self, el: &mut El, wanted: Wanted, at: &Place, ty: Val) -> Result<Val, Stuck> {
    fn value_of(&mut self, el: &mut El, wanted: Wanted, at: &Place, ty: Val) -> Result<Val, Stuck> {
    heads: Vec<(PatId, Val)>,
    hypotheses: Vec<(Val, Var)>,
    let (c, fields) = match (el.m.view(v), el.m.view(ty)) {
    let (mut todo, mut n) = (vec![shape], 0);
    let all = whole.numbered.0.get_or_init(|| {
    let each = |it: Wanted| match it.form(el)? {
    let fields = Wanted::Pat(p).fields(el, c);
    Marked(u32),
    match wanted.form(el) {
    matches!(Wanted::Pat(p).form(el)?, Form::Con(cons) if cons.contains(&c)).then_some(())?;
    n
    Name(Var),
    names: Vec<(Var, Val, Val)>,
    Nothing,
    now: Puts,
    numbers: Map<(usize, Step), usize>,
    open: Vec<Val>,
    parts: Map<[Val; 2], Val>,
    Pat(PatId),
    Pattern(Wanted, Place, Val),
    places: Vec<Option<(usize, Step)>>,
    pub columns: Vec<(Val, Val)>,
    pub cx: Cx,
    pub fn before(&self, el: &mut El, k: usize, columns: &[(Val, Val)]) -> Vec<usize> {
    pub fn heads(&mut self, el: &mut El) -> Vec<(PatId, Cx, Val)> {
    pub fn new(cx: Cx, covers: &'c Covers<K>) -> Self {
    pub fn of(el: &mut El, rows: &[Vec<Wanted>]) -> Writes {
    pub fn of_a_clause(el: &El, d: DeclId, pats: List<ArgPat>, columns: usize) -> Vec<Wanted> {
    pub fn part_of_a_pi(&mut self, pi: Val, x: Val) -> Val {
    pub fn state(
    pub hypotheses: Vec<(Val, Var)>,
    pub names: Vec<(Var, Val, Val)>,
    pub spelled: Vec<Met>,
    Record(Vec<(Option<Name>, Wanted)>),
    rows: Vec<Vec<(usize, Vec<ConId>)>>,
    solved: Vec<(Val, Val)>,
    Some((c, fields.to_vec()))
    Spelled(PatId, u32),
    spelled: Vec<Met>,
    Tuple,
    waits: Vec<Waits>,
    while let Some(it) = todo.pop() {
    Whole(Option<Var>, Option<Var>),
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    };
#[derive(Clone)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
#[derive(Default)]
#[derive(Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A clause's left side, from its text and the declared type alone (s6 §6.8, 1).
/// A left side over Γ and Δ.
/// A node of a shape: a constructor, a tuple, or an argument and whether it has stood before.
/// Of a pattern that may be this constructor's and writes names and blanks alone: for each field its name, and its hypothesis's.
/// The clause cannot be stated.
/// The constructor and the fields of a head form at a type's.
/// The constructors that each row writes, from the outside in, at places that the rows share.
/// The nodes of a shape, each with its parts: their places among the fields, and their numbers here.
/// The outermost form of what is wanted.
/// The variables for the arguments that clauses do not match are the same, so that a clause does not pay for the signature.
/// Variables for names, blanks and what is left out, and what the indices make of them.
/// What a part of a `pattern abbrev` matches, and its type: the whole (None), or an argument.
/// What stands at a place of the left side.
/// Whether the value, of this type, has the pattern's constructors, and these names their values.
enum Form {
enum Node {
enum Step {
enum Waits {
fn begins_with(el: &mut El, v: Val, ty: Val) -> Option<(ConId, Vec<Val>)> {
fn parts_of(whole: &Spelled, at: u32) -> (Node, &[(usize, u32)]) {
impl El<'_, '_> {
impl Wanted {
impl Writes {
impl<'c> Left<'c> {
pub enum Wanted {
pub fn fits(el: &mut El, wanted: Wanted, (v, ty): (Val, Val), names: &[(Var, Val)]) -> bool {
pub fn flat_names(el: &mut El, p: PatId, c: ConId) -> Option<Vec<(Option<Var>, Option<Var>)>> {
pub fn size(shape: &Shape) -> u32 {
pub struct Left<'c> {
pub struct Numbered(OnceCell<Vec<(Node, Vec<(usize, u32)>)>>);
pub struct Shared {
pub struct Stated {
pub struct Stuck;
pub struct Writes {
pub type Met = (PatId, Option<usize>, [Val; 2]);
struct Place(usize, Vec<Step>);
type Found = Option<([Val; 2], Option<ConId>)>;
use antt_matches::sem::Covers;
use antt_matches::text::PatStep;
use antt_tree::rows::Kernel;
use antt_tree::syntax::{ArgPat, BinderKind, DeclId, DeclKind, List, Pat, PatHead, PatId, Var};
use antt_values::cube::{FIELDS, INDICES};
use antt_values::hash::Map;
use antt_values::{ConId, Kind, Lenv, Name, Puts, Scope, Tag, Val, View};
use crate::{Called, Cx, El};
use std::cell::OnceCell;
use std::rc::Rc;
use super::abbrev::{Shape, Spelled};
use super::K;
use super::witness::{Barred, Walk};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
