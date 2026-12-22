





























































































































































































                            .any(|x| m.offends(r, x.1, d))
                            break;
                            let (t, list) = (m.bare(id).text(), m.cut(at.list, m.row(id).cx.depth));
                            m.text_offends(r, Scope { list, ..at }, 0, t, d)
                        && (!self.infers(c) || terms.tag(t) != tag::APP && self.is_solved(c)) =>
                        && let Some(atom) = atom_at(terms.tag(t), place) =>
                        && self.reading.stack.len() == from
                        // (its value tells what is needed of it)
                        [[_, one]] => one,
                        _ => m.offends(r, x, d),
                        _ => self.by_value(r, at, base, t, d),
                        _ => self.out().mk(Node::Sys(&rows)),
                        _ => self.read_applied(r, head, p.from(front), d),
                        APP => self.by_its_parts(r, (at, base), t, (place, stop), d),
                        APP if terms.cases(t).is_some() => Err(stop),
                        BlankId(m.aux(v)),
                        EXT | SUBTY | LAMP if later => Err(self.through(Val::STAR, stop, None)),
                        EXTLAM | SYS => Err(self.through(Val::STAR, stop, None)),
                        if on.tag() == Tag::Call || r.at_data && stays(m) {
                        Kind::ElimPart => self.read_call(r, v, head, p.from(front), d),
                        let (at, cod) = (self.app(v, Val::STAR), self.pi_cod(ty, Val::STAR));
                        let (at, cod) = (self.app(v, x), self.pi_cod(ty, x));
                        let (at, family) = (self.ext_app(v, dims, ty), self.family(ty, dims));
                        let [a, b] = [of, ty].map(|it| self.quote(cx, it));
                        let [v, ty] = [v, ty].map(|it| self.subst(it, s));
                        let clause = self.clause(s);
                        let clause = self.read_back(r, clause, d + 1)?;
                        let closed = !r.closed_too && v.flags() & (OPEN | ATOMS | META) == 0;
                        let on = m.principal_of(v);
                        let stays = |m: &mut Self| closed || m.stays_put_off(on, true, d);
                        let t = m.bare(id).text();
                        let v = m.subst(v, s);
                        m.common(m.cut(r.env, r.prefix), parts.get(0)),
                        m.on_its_head_form(v)
                        m.through_solution((2, id), false, |m| m.is_barred(r, t))
                        PI if later && proof(t) => Err(self.through(Val::STAR, stop, None)),
                        PI | LAM | ILAM | CLAM | LAMP | RECTY | EXT => Err(stop),
                        REC | CON | INS | SUBTY => Err(stop),
                        rows.push([clause, self.read_at(r, at, cod, d + 1)?]);
                        self.element(r, at, cod, d + 1)?
                        self.element(r, at, cod, d + 1)?,
                        self.element(r, at, family, d + n)?
                        self.one_tree(a, b, &mut Set::default())
                        self.read_back(r, clause, d + 1)?,
                        self.reading.parts.entry(x).or_insert((of, Some(label)));
                        todo.push((x, deep + 1));
                        v = m.one_rule(v);
                        View::Blank(id, at) if m.solution(id).is_some() => {
                        |t| matches!(terms.node(t), Node::Pi(a, _) if terms.tag(a) == PRFTYPE);
                        || (m.placed(id, parts.get(0), m.count(from)).iter())
                        || m.lacks_all_from(r, v).is_some()
                        || parts.iter().any(|x| m.offends(r, x, d))
                        }
                        }
                    && (self.reading.folds || r.occurs.is_some())
                    && let Ok(t) = self.read_applied(r, head, args, d) =>
                    && let Some(head) = self.as_solution(r, f, Val::NONE, d)
                    && self.infers(head)
                    && self.is_solved(on) =>
                    (1, None)
                    (class == Entry::Proof).then(|| self.clauses(self.part(dom, 0))),
                    (self.read_v(r, of, d)?, self.cof_eq(p.get(0), Val::ZERO));
                    );
                    .checked_sub(k)
                    .map_or_else(|| more[(k - 1 - x) as usize], |x| self.at_index(at, x));
                    .named(Node::Cap([from, to, a, head], &tubes), &names));
                    .out()
                    .then_some(())?,
                    // (a reading of each step would run the eliminator again, to the end that was reached above)
                    // (the value of a solution may hold the list in which the blank is the value of a let)
                    0 => self.under_faces(r, (d, v.flags()), &|m, s| {
                    ]);
                    _ => Binder::Term,
                    _ => Binder::Term,
                    _ => Err(self.through(v, stop, None)),
                    _ => false,
                    _ => m.terms.loose(face) == 0 && m.closed(Lenv::NONE, face) == Val::TOP,
                    _ => Node::Or(a, b),
                    _ => self.read_typed(r, fields, d, &own)?,
                    _ => Val::NONE,
                    _ => {
                    a,
                    all.into_iter().any(|x| match m.view(x) {
                    all.retain(|it| named(it.0));
                    b,
                    body
                    e,
                    Entry::Cof => Binder::Cof,
                    Entry::Cof => Binder::Cof,
                    Entry::Dim => Binder::Dim,
                    Entry::Dim => Binder::Dim,
                    Entry::Proof => Binder::Proof(self.read_back(r, self.part(dom, 0), d)?),
                    Entry::Proof => self.out().mk(Node::Sys(&rows)),
                    Err(stop) if stop.why == Why::Untyped => self.read_side(r, face, [v, ty], d),
                    false => self.elim_part(cases, Some(self.aux(v))),
                    fields.push(self.element(r, at, field, d)?);
                    flags |= x.flags();
                    for s in self.clauses(face) {
                    found = Some(of)
                    i,
                    if matches!(terms.node(c), Node::Sys([]))
                    if principal.is_some()
                    if x.tag() > Tag::Lit && x.tag() != Tag::Var && !self.is_an_atom(x) {
                    if zero { self.cof_eq(it, Val::ZERO) } else { it }
                    inside = self.push_on(inside, x);
                    Kind::CofAnd => Node::And(a, b),
                    Kind::CofEq => Node::Eq(a, b),
                    Kind::CofEq if end => Node::Eq(b, a),
                    let (at, cod) = (self.app(v, x), self.pi_cod(ty, x));
                    let (at, field) = (self.proj(v, label), self.field_type(ty, v, k));
                    let (id, from) = (
                    let (written, mut rows) = (self.read_back(r, face, d)?, Vec::new());
                    let [it, ty] = [0, 1].map(|k| parts.get(k));
                    let [v, ty, clause] = [self.subst(v, s), self.subst(ty, s), self.clause(s)];
                    let all = m.entries_from(v, from);
                    let atom = self.out().mk(atom);
                    let bare = written && m.part(it, 3) == Val::NONE;
                    let body = m.inst_dim_clo(v, Val::dim(d));
                    let body = match rows[..] {
                    let f = m.subst(f, s);
                    let from = m.count(m.common(m.cut(r.env, r.prefix), v));
                    let front = 1 + usize::from(matches!(kind, Kind::DataPart | Kind::ElimPart));
                    let head = self.constant_node(v);
                    let it = self.eval_with(at, &more, t);
                    let kid = self.as_computed(kid);
                    let later = self.reading.stack.len() > from;
                    let more = self.reading.binders[from..to].to_vec();
                    let mut v = m.one_rule(v);
                    let named = self.may_name(id);
                    let new = self.of_stack(from, |out, kids| out.remake(t, kids));
                    let new = self.of_stack(from, |out, kids| out.remake(t, kids));
                    let now = m.open(v);
                    let outer = self.reading.named.replace(call);
                    let proof =
                    let read = self.read_back(r, call, d);
                    let side = self.read_partial(r, p.get(4 + 2 * k), p.get(5 + 2 * k), d)?;
                    let side = self.read_side(r, q.get(4 + 2 * k), [v, ty], d)?;
                    let v = m.subst(v, s);
                    let written = matches!(m.kind_of(it), Some(Kind::VIn | Kind::Box));
                    let x = self.under_binders(at, base, x, true);
                    m.app(f, x)
                    m.bars(r, id)
                    m.is_closure(v) && m.is_barred(r, m.text_in(v))
                    m.offends(r, body, d + 1)
                    m.offends(r, it, d) || bare && m.offends(r, ty, d)
                    m.offends(r, now, d)
                    m.through_solution((2, BlankId(m.aux(v))), false, |m| m.offends(r, now, d))
                    Node::Blank(id) => {
                    Node::Blank(id) if m.solution(id).is_none() => m.bars(r, id),
                    Node::Eq(r, s) if r == s => true,
                    Node::Lam(Binder::Dim, self.read_back(r, p.get(0), d + 1)?)
                    Node::Lam(Binder::Dim, self.read_line(r, v, d)?)
                    Node::Moved(inner, _) => m.is_barred(r, inner),
                    None => {
                    on(self, body, &rest[1..])
                    read => read,
                    return (l, self.binder_of(a)) == (k, self.binder_of(b));
                    return Err(self.stop(Why::Untyped, v, None));
                    return Err(stop);
                    return match kind {
                    return match terms.tag(t) {
                    return Ok(self.out().mk(Node::Lam(Binder::Proof(written), body)));
                    return on(self, row[1], rest);
                    return read;
                    return read;
                    return self.by_value(r, at, base, t, d);
                    return self.read_back(r, next, d);
                    row if row.plain.is_some() && m.recurs_at(row, k) => of,
                    rows.push([
                    self.blanks.short.insert((id, l));
                    self.read_at(r, p.get(2), self.part(ty, 2), d)?,
                    self.reading.named = outer;
                    self.reading.offending.put(key, now | u64::from(it));
                    self.reading.parts.entry(v).or_insert((of, None));
                    self.reading.stack.push(atom);
                    self.reading.stack.push(kid);
                    self.reading.stack.truncate(base);
                    self.reading.stack.truncate(from);
                    self.reading.stack.truncate(from);
                    self.reduced(new)
                    self.reduced(new)
                    sides.push([face, line, side]);
                    sides.push([face, line, side]);
                    Some(side) => self.read_back(r, side, d + n)?,
                    t
                    true => cases,
                    u,
                    use tag::*;
                    v
                    Val::NONE => self.read_run(r, fields, d)?,
                    Vec::new(),
                    while subject.is_some() && m.peek(v) == v && m.subject_of(v).is_some() {
                    || of != Val::NONE && {
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    })
                    }),
                    };
                    };
                    };
                !m.reading.moving[at].meets(&BitSet::word(mask >> k))
                && !self.reading.shows =>
                && (again && !inside && !self.terms.hole(t))
                && (self.reading.folds || r.occurs.is_some())
                && home.depth <= r.prefix
                && let Ok(node) = self.read_place(r, id, at.list, d)
                && m.cut(r.env, home.depth) == home.env.list
                && m.is_clear(r, it)
                && r.bars.as_ref().is_none_or(|bars| bars.contains(&id))
                && r.occurs.is_some()
                && r.occurs.is_some()
                && r.way != Way::Normal
                && self.is_run_alone(t) =>
                && self.node_is_clear(r, id)
                && self.parts(it).iter().eq(self.parts(call).iter())
                (_, Some(its)) => self.conv_ty(depth as usize, its, dom),
                (d, s, terms.levels(l)) == (e, r, terms.levels(m))
                (d, terms.levels(l)) == (e, terms.levels(m))
                (l < self.count(r.env)).then(|| self.last(self.cut(r.env, l + 1), l + 1))?;
                (last, next) = (next, self.step(next));
                (m.terms.kids(t)).any(|(part, more)| m.text_offends(r, at, k + more, part, d))
                (self.reading.anywhere).put([key[0], key[1], key[2] - 1], front);
                (self.reading.anywhere).put(key, u64::from(d) << 32 | u64::from(t.0));
                (true, self.at_level(cx.env, level));
                (View::Proj(x, l), View::Proj(y, k)) if l == k => (a, b) = (x, y),
                (View::ProofSort(face), _) => face == Val::TOP,
                (View::Var(l), View::Var(k)) => {
                );
                .binders
                .eq((0..k).rev().map(Some));
                .iter()
                .map(|&a| terms.var(a))
                .map(|base| self.of_stack(base, |out, args| out.app(head, args))),
                .truncate(if goes_on { mark + more as usize } else { mark });
                .unwrap_or_else(|stop| self.has_no_term(stop));
                // (a face may hold in the value)
                // (a reading may put a λ or a record at a head)
                // (opened, that call has come to these cases again)
                // (where no face holds, no system stands for a dimension or a cofibration)
                0,
                [] => t,
                [held, 0]
                ])
                _ => !all || x == Val::STAR,
                _ => m.solved_by(v),
                _ => Node::Coe(first),
                _ => place == 0 && terms.cases(f).is_some_and(|it| it.1 + 1 == args.len()),
                _ => return Err(self.stop(Why::Guard, v, Some(id))),
                _ => return false,
                _ => return None,
                _ => return true,
                _ => stop,
                _ => {
                _ => {
                _ => {
                _ if now != v => m.offends(r, now, d),
                a,
                alike.push((d, body));
                alike.sort_by_key(|it| self.rank(it.0));
                at.map_or(t, |k| fields[k])
                b & LETTER | folds,
                b | folds,
                break;
                drop(out);
                env,
                Err(stop) => {
                Err(stop) => {
                f
                Face::Known(face) => face,
                Face::Text(at, from, to, t, zero) => {
                false => m.moved_off(t, from, &put),
                false => self.put_in(r, at, (same, own), base, c, d),
                first = first.min(k);
                for &kid in terms.children(t) {
                for &x in with {
                for (&label, x) in self.terms.labels(labels).iter().zip(all.iter()) {
                for (k, &label) in self.terms.labels(labels).iter().enumerate() {
                for (k, [face, line]) in self.read_tubes(r, lines, d)?.into_iter().enumerate() {
                for (k, [face, line]) in self.read_tubes(r, q.from(4), d)?.into_iter().enumerate() {
                for s in clauses.into_iter().flatten() {
                front = from(self, list);
                front = from(self, v);
                held | self.list_number(at.list),
                held | u64::from(r.home.held().0),
                if !all.is_empty() && self.solution(id).is_some() {
                if args.is_empty() && !(v.waits() && r.through.contains(&f)) =>
                if it || whole {
                if let Some(&on) = terms.cases(f).and_then(|it| args.get(it.1))
                if let Some((f, args)) = self.as_applied(v)
                if let Some(row) = rows.iter().find(|row| holds(self, row[0])) {
                if let View::ProofSort(face) = self.view(dom) {
                if read.is_ok() || self.terms.flags(self.text_in(v)) & DIM == 0 {
                if rest.len() == 1 {
                if self.reading.stack[from..] == *terms.children(t) {
                if v.tag() > Tag::Rec && v.tag() != Tag::Var && !self.is_an_atom(v) {
                if x.tag() != Tag::Dim || clauses.iter().any(|&s| self.subst(x, s) != x) {
                it
                k.into(),
                kept.push((self.terms.binder(t), moved(self, &all, under, ty), value));
                Kind::Blank => {
                Kind::Blank if now != v => {
                Kind::Cases => return self.read_text(r, self.scope_of(v), self.text_in(v), d),
                Kind::Delay => return Err(self.stop(Why::Untyped, v, None)),
                Kind::Delay if self.aux(v) == CONSTANT => {
                Kind::DimClo => {
                Kind::FCoe => Node::FCoe(first),
                Kind::Line | Kind::DimClo | Kind::Native => {
                Kind::Link => {
                Kind::Moved => {
                Kind::Put if m.aux(v) == crate::scope::TYPED => {
                Kind::TCoe | Kind::StuckTCoe => Node::TCoe(first, more),
                let ([i, a, b, e], face) =
                let (at, cod) = (self.app(v, x), self.pi_cod(ty, x));
                let (at, family) = (self.ext_app(v, dims, ty), self.family(ty, dims));
                let (body, name) = (on(self, body, &rest), self.terms.binder(head));
                let (body, name) = (self.read_line(r, line, d)?, Name(self.aux(v)));
                let (cap, mut sides) = (self.read_at(r, p.get(2), q.get(3), d)?, Vec::new());
                let (class, x) = self.read_variable(d, dom);
                let (class, x) = self.read_variable(d, dom);
                let (id, list) = (BlankId(self.aux(v)), self.part(v, 0));
                let (it, whole) = self.all_the_way(f);
                let (labels, mut fields) = (self.labels(ty), Vec::new());
                let (mut rows, clauses) = (
                let (of, mut sides) = (self.parts(of), Vec::new());
                let (p, face) = (self.parts(v), self.cof_eq(self.part(v, 0), Val::ZERO));
                let (p, q) = (self.parts(v), self.parts(ty));
                let [a, b] = self.read_all(r, [a, b], d)?;
                let [a, face] = self.read_all(r, [a, c], d)?;
                let [from, to, a] = self.read_all(r, [p.get(0), p.get(1), of.get(0)], d)?;
                let [from, to, a] = self.read_all(r, [p.get(1), p.get(2), p.get(3)], d)?;
                let [from, to, a] = self.read_all(r, [q.get(0), q.get(1), q.get(3)], d)?;
                let [i, a, b, e] = self.read_v(r, p.from(1), d)?;
                let [i, a, b, e] = self.read_v(r, self.parts(ty), d)?;
                let [of, ty] = [self.type_of(v), ty].map(|it| self.force(it));
                let [zero, one] = ends.map(|end| out.mk(Node::Eq(r, end)));
                let ahead = if was.waits() { self.step(was) } else { was };
                let all = self.read_each(r, all, d, &entry(FIELDS, all))?;
                let all = self.read_each(r, all, d, &entry(self.con_ref(c).at, all))?;
                let args = self.read_each(r, args, d, &at)?;
                let at = self.app(v, x);
                let at = self.terms.labels(labels).iter().position(|&l| l == label);
                let base = match of {
                let base = self.read_run(r, fields, d)?;
                let base = self.read_run(r, p.from(1), d)?;
                let binder = match class {
                let binder = match class {
                let body = match class {
                let body = match self.on_a_face(ty, dims) {
                let body = self.read_at(r, at, family, d + n)?;
                let body = self.substitute(body, &put);
                let c = self.rewritten(c, under + more, stays, f, done);
                let cap = self.read_at(r, p.get(2), of.get(0), d)?;
                let cases = p.get(1);
                let digits = self.as_wide(v).to_u32_digits();
                let dims = self.run_of(&Vec::from_iter((d..d + n).map(Val::dim)));
                let dims = self.run_of(&Vec::from_iter((d..d + n).map(Val::dim)));
                let dom = self.pi_dom(ty);
                let dom = self.pi_dom(ty);
                let elim = match own.is_some_and(|c| c.0 == self.aux(v)) {
                let elim = self.read_back(r, elim, d)?;
                let end = matches!(a, Val::ZERO | Val::ONE);
                let ends = [Node::Zero, Node::One].map(|end| out.mk(end));
                let from = self.reading.stack.len();
                let front = self.front_named(r, d - self.terms.least(t).min(d));
                let head = out.mk(Node::Sys(&[[zero, u], [one, v]]));
                let head = self.constant_node(v);
                let head = self.constant_node(v);
                let head = self.instantiate(inner, at);
                let head = self.out().mk(Node::Sys(&rows));
                let head = self.read_applied(r, elim, p.from(2), d)?;
                let holds = |m: &mut Self, face| match m.node(face) {
                let inside = self.out_s(v);
                let kids = [&[head], &terms.children(frame)[1..]].concat();
                let known = [was, self.open(ahead)];
                let l = self.level_in(at.lv, l);
                let lines = self.run_of(&lines);
                let lines = Vec::from_iter(Self::possible(of.from(1)));
                let list = self.cut(list, self.row(id).cx.depth);
                let ls = self.lenv_of(at.lv, t, ls).levels();
                let ls = self.solved_levels(ls);
                let may = !r.bare && r.occurs.is_none() && v.tag() == Tag::Var && l < r.home.depth;
                let mut all = self.placed(id, list, front);
                let mut inside = Scope::empty(at.lv);
                let mut out = self.out();
                let mut rows = Vec::from_iter(sides.iter().map(|&[phi, _, u]| [phi, u]));
                let names = self.tube_names(lines);
                let names = self.tube_names(p.from(4));
                let names = self.tube_names(q.from(4));
                let new = self.out().remake(frame, &kids);
                let next = self.step(v);
                let of = if solved { self.open(of) } else { of };
                let of = self.force(p.get(3));
                let of = self.run_of(&[0, 3, 4, 5].map(|k| p.get(k)));
                let of = self.shown_head(r, at, k, of)?;
                let of = std::mem::replace(&mut self.reading.of, Val::NONE);
                let on = self.one_rule(self.part(v, 0));
                let own = match m.node(t) {
                let own = text.and_then(|t| self.terms.cases(t));
                let own = |m: &mut Self, k| match m.con_row(c) {
                let put = |m: &mut Self, x: u32| if x == 0 { rest[0] } else { m.out().var(x - 1) };
                let read = self.by_value(r, at, base, t, d);
                let read = self.by_value(r, at, base, t, d);
                let read = self.read_text(r, self.scope_of(v), self.text_in(v), d);
                let rest = Vec::from_iter(rest.iter().map(|&c| self.shift(c, 1)));
                let rows = Vec::from_iter(rows.iter().map(|row| [row[0], on(self, row[1], rest)]));
                let shows = of.tag() == Tag::Rec && self.as_variable(r, of).is_none();
                let solved = self.kind_of(of) == Some(Kind::Blank) || self.keeps_its_type(of);
                let Some(dom) = self.domain_by_rule(v) else {
                let subject = self.subject_of(next);
                let t = m.bare(id).text();
                let text = (self.kind(cases) == Kind::Cases).then(|| self.text_in(cases));
                let text = self.as_text(v);
                let tubes = self.read_tubes(r, p.from(4), d)?;
                let ty = ty(self, k);
                let ty = ty(self, k);
                let u = m.subst(u, s);
                let u = match self.read_partial(r, face, p.get(1), d) {
                let u = self.read_partial(r, face, p.get(1), d)?;
                let v = make(self, Subst::ID);
                let v = self.eval_in(cx.env, whole);
                let whole = m.mk(Kind::Delay, 0, [it]);
                let whole = m.subst(whole, s);
                let x = self.at_index(at, ix - k);
                let x = self.bound_by(t, d + k + j);
                let x = self.read_var(d, dom);
                let x = x
                m.app(u, Val::STAR)
                m.app(whole, Val::STAR)
                match kind {
                may && self.last(self.cut(r.home.born, l + 1), l + 1) == self.part(v, 1)
                moved(self, &all, under, x)
                next = self.open(next);
                Node::Def(..) => true,
                Node::InS(_) | Node::Sys(_) | Node::VIn(_) | Node::Box(..) => return false,
                Node::InS(self.element(r, inside, base, d)?)
                Node::Lam(..) | Node::Con(..) | Node::Rec(..) | Node::ExtLam(_) => return false,
                Node::Lam(binder, body)
                Node::Lam(binder, self.read_at(r, at, cod, d + 1)?)
                Node::Lam(Binder::Term, self.read_back(r, at, d + 1)?)
                Node::Let(_, _, body) | Node::Both(body, _) | Node::Moved(body, _) => body,
                Node::Str(self.out().name(text.as_bytes()))
                Node::Sub(a, face, self.read_partial(r, c, u, d)?)
                Node::Var(ix) => ix < k || self.at_index(at, ix - k).tag() == Tag::Var,
                Node::VIn([
                Node::VIn([i, a, b, e, u, self.read_at(r, p.get(2), p.get(4), d)?])
                Node::VProj([i, a, b, e, head])
                None => (x as usize == places.len() - 1 - k && all.pop() == Some(Val::NONE))
                None => return self.out_of_scope(r, v, d),
                None => Some(m.out().var(depth + under - 1 - l)),
                None => {}
                None => {}
                None if r.opens && self.offends(r, v, d) => return self.read_back(r, next, d),
                of == ty
                Ok(c)
                Ok(c)
                Ok(c) => self.reading.stack.push(c),
                Ok(self.out().app(head, &args))
                Ok(t) => self.reading.stack.push(t),
                on = subject.filter(|on| known.contains(on) || !self.to_call(*on).neutral());
                on(self, head, rest)
                on(self, head, rest)
                on(self, head, rest)
                own || (m.terms.children(t).iter()).any(|&c| m.is_barred(r, c))
                PI | LAM | ILAM | CLAM | LAMP | RECTY | EXT | REC | CON
                r.stamp.into(),
                read => (1, read.transpose()?),
                read.is_ok() && terms.tag(t) == tag::RECTY && place + 1 < terms.children(t).len();
                return Err(self.stop(Why::Bound, v, None));
                return false;
                return m.through_solution((2, id), false, |m| m.text_offends(r, at, 0, t, d));
                return match self.reading.calls {
                return None;
                return Ok((0..n).fold(body, |t, _| self.out().mk(Node::ExtLam(t))));
                return Ok((0..n).fold(body, |t, _| self.out().mk(Node::ExtLam(t))));
                return Ok((self.out()).named(Node::Box([from, to, a, cap], &sides), &names));
                return Ok((self.out()).named(Node::Box([from, to, a, cap], &sides), &names));
                return Ok(node);
                return Ok(self
                return Ok(self.at_levels(t, ls));
                return Ok(self.constant_node(v));
                return Ok(self.of_stack(base, |out, all| out.mk(Node::Con(c, all))));
                return Ok(self.of_stack(base, |out, all| out.mk(Node::ExtApp(head, all))));
                return Ok(self.of_stack(base, |out, all| out.mk(Node::Rec(labels, all))));
                return Ok(self.out().mk(Node::Big(&digits)));
                return Ok(self.out().mk(Node::Con(c, &all)));
                return Ok(self.out().mk(Node::Rec(labels, &all)));
                return Ok(self.out().mk(Node::Rec(labels, &fields)));
                return Ok(self.out().mk(Node::Star));
                return Ok(self.out().named(Node::ExtLam(body), &[name]));
                return Ok(self.universe_node(l));
                return Ok(t);
                return read.map(|t| self.as_computed(t));
                return read;
                return self.by_value(r, at, base, t, d);
                return self.by_value(r, at, base, t, d);
                return self.by_value(r, at, base, t, d);
                return self.by_value(r, at, base, t, d);
                return self.read_applied(r, head, p.to(1), d);
                return self.read_at(r, next, ty, d);
                return self.read_at(r, p.get(0), p.get(1), d);
                return self.read_back(r, next, d);
                return self.read_back(r, v, d);
                return self.read_back(r, v, d);
                return self.read_back(r, x, d + k);
                return self.read_call(r, v, head, args, d);
                return self.read_call(r, v, head, p.from(1), d);
                return self.read_coercion(r, v, d);
                return self.read_frame(r, v, d);
                return self.read_next(r, v, d);
                return self.read_next(r, v, d);
                return self.read_next(r, v, d);
                return self.read_text(r, inside, inner, d + k);
                return self.read_text(r, self.scope_of(v), self.text_in(v), d);
                return self.under_faces(r, (d + 1, f.flags()), &|m, s| {
                return self.under_faces(r, (d, v.flags()), &|m, s| {
                return t;
                return t;
                return t;
                return true;
                root = of;
                rows.push([self.out().mk(Node::Eq(r, s)), cap]);
                self.0.reading.binders = std::mem::take(&mut self.1);
                self.as_variable(r, x).is_none()
                self.deeper();
                self.element_for(r, x, ty, d).ok_or(stop)
                self.entries_from(v, front)
                self.out().let_in(name, a, x, body)
                self.out().mk(Node::Sys(&rows))
                self.outer(outer, outer.bound),
                self.read_at(r, x, ty, d)
                self.reading.binders.push(x);
                self.reading.ends += u32::from(read.is_ok_and(|t| terms.hole(t)));
                self.reading.faces.pop();
                self.reading.leaned = self.reading.leaned.min(outer);
                self.reading.stack.push(c);
                self.reading.stack.truncate(from);
                self.reduced(new)
                self.replay(v, on)
                self.substitute(f, &lower)
                self.type_at(cx, level),
                self.view(v),
                shows.then(|| self.proj(of, label))?
                Some((None, then)) => Some(m.out().var(under - 1 - then)),
                Some((Some(value), then)) => Some(m.shift(value, under - then)),
                Some(bars) if !bars.contains(&id) => self.reading.guards.push(id),
                Some(call) => {
                Some(call) if r.opens && self.is_named_now(call) => {
                Some(Err(_)) if self.solution(id).is_some() && !self.may_name(id)(l) => {
                Some(m.sharing(t, depth + under, |m, x| m.shared_again(x, depth + under)))
                Some(Node::Proj(of, l)) if l == label && found.is_none_or(|it| it == of) => {
                Some(to) => return Ok(self.out().var(r.depth(d) - 1 - to)),
                Some(v) => all[(params + columns - 1 - x) as usize] = v,
                terms.tag(t),
                text,
                text,
                true => m.moved_by(t, [from, depth + under, depth], &put),
                true => Ok(self.out().mk(Node::Sys(&[]))),
                ty = self.pi_cod(pi, x);
                u32::MAX,
                u64::from(d) | 3 << 32 | u64::from(1 + self.count(r.lets)) << 40,
                under += 1;
                v = self.cell(v);
                vec![self.inst_dim_clo(v, Val::dim(d))]
                Vec::from_iter(all.into_iter().map(|it| it.1))
                View::Blank(id, at) if m.row(id).cx.env == at => Some(id),
                View::Eq(..) | View::And(..) | View::Or(..) => self.through(v, stop, None),
                View::ExtLam(_) | View::PathCon(..) | View::Cube(_) => self.through(v, stop, None),
                View::Interval | View::CofSort | View::ProofSort(_)
                way: kept as u32,
                why: self.reading.ways[kept as u32 as usize].2,
                x
                {
                {
                | u64::from(self.reading.afresh) << 39
                | u64::from(self.reading.lasts) << 62,
                || terms.cases(t).is_some();
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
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
                }?;
            "a reading turns on its place"
            "a renaming keeps more variables than it has"
            "a term names a variable that its context lacks"
            "a term without its lets",
            "a value has no term in its own context: {:?}, by {way:?}",
            && !lazy
            && !r.bare
            && !self.leaves_matches
            && (self.row(id).head == v || self.row(id).cx.env == at)
            && (xs.iter().zip(ys)).all(|(&x, &y)| self.one_tree(x, y, seen))
            && home.held() == r.home.held()
            && let Node::Let(_, cases, _) = self.node(self.terms.lams(body).1)
            && let Ok(t) = self.read_back(r, whole, d)
            && let Ok(t) = self.read_frame(r, call, d)
            && let Some(&known) = lined.get(&(v, d))
            && let Some(&whole) = self.reading.wholes.get(&v)
            && let Some((holder, ls)) = self.terms.def(holder)
            && let Some((holder, star)) = crate::shape::referent(self.terms, body)
            && let Some(call) = self.as_its_call(r, v, d)
            && let Some(one) = self.its_element(r, v, d)
            && let Some(t) = self.as_a_part(r, v, d)
            && let Some(t) = self.as_solution(r, v, of, d)
            && let Some(t) = self.by_its_term(r, id, d)
            && match terms.node(f) {
            && r.way == Way::Inner
            && self.are_themselves(ls)
            && self.cut(r.env, home.depth) == home.env.list
            && self.is_sealed(d)
            && self.offends(r, v, d)
            && self.offends_once([u64::from(t.0) << 1 | 1, r.stamp.into()], true, |m| {
            && self.solution(id).is_some()
            && self.tells_its_type(v)
            && self.terms.cases(cases).is_some()
            && stop.why != Why::Untyped
            && xs.len() == ys.len()
            &[new, t],
            &mut self.terms.build(&mut self.pen),
            &self.reading.stack[base..],
            (_, Node::Both(head, _)) => on(self, head, rest),
            (_, Node::Box([r, s, _, cap], sides)) => {
            (_, Node::Let(a, x, body)) => {
            (_, Node::Moved(inner, at)) => {
            (_, Node::Sys(rows)) => {
            (_, Node::VIn([r, .., u, v])) => {
            (_, View::Pi(..)) if !v.neutral() => {
            (a, b, self.reading.of) = (self.mk_tuple(parts).0, b | 1 << 63, of);
            (applied && terms.var(root)? >= k).then_some(())?;
            (cx, x) = self.assume(cx, dom);
            (kids[k - 1], false, terms.kids(t).next()?.1 as usize)
            (m.part(v, 1).0 >> 1) as u32
            (Node::App(..), Node::Lam(_, body)) | (Node::ExtApp(..), Node::ExtLam(body)) => {
            (Node::Con(c, _), Node::Con(d, _)) => c == d,
            (Node::Data(d, s, l), Node::Data(e, r, m)) => {
            (Node::Def(d, l), Node::Def(e, m)) => (d, terms.levels(l)) == (e, terms.levels(m)),
            (Node::OutS(_), Node::InS(x)) => x,
            (Node::Pi(..), Node::Pi(..)) | (Node::App(..), Node::App(..)) => true,
            (Node::Proj(_, label), Node::Rec(labels, fields)) => {
            (Node::Record(d, l), Node::Record(e, m)) => {
            (Node::RecTy(l, _), Node::RecTy(m, _)) => terms.labels(l) == terms.labels(m),
            (Node::Type(l), Node::Type(m)) => l == m,
            (Same::But(moved), Some(mask)) => moved & mask >> k == 0,
            (Same::ButMany(at), Some(mask)) => {
            (Same::None, _) => false,
            (self.goes_to(r, x, l, d)).is_none_or(|l| l + 1 + ix != to)
            (self.levels_of(it.0) == given).then_some(())?;
            (self.reading.by(b)).put([v.0, a, b], kept | (LOCAL * u64::from(here)));
            (self.row_mut(id).of_a_let, self.row_mut(id).entry) =
            (terms.flags(text) & LEVEL != 0).then_some(())?;
            (View::Con(c, all), View::Data(..)) => {
            (View::Cube(Kind::Box), View::Cube(Kind::HComType)) => {
            (View::Cube(Kind::VIn), View::Cube(Kind::V)) => {
            (View::ExtLam(_), View::Ext(n, ..)) => {
            (View::InS(x), View::Sub(a, ..)) => Node::InS(self.read_at(r, x, a, d)?),
            (View::Rec(labels, all), View::RecTy(..) | View::Record(..)) => {
            ) || matches!(terms.tag(t), INS | SUBTY | EXTLAM | SYS)
            );
            );
            ..Ren::own(cx)
            .bound
            .checked_sub(1)
            .collect()
            .expect("a list lies past 32 bits of the heap")
            .expect("a renaming has no place for a variable of the term")
            .filter(|&l| l >= from.max(r.prefix))?;
            .filter(|_| l < d || self.extra.get(l).is_some())
            .into()
            .is_none_or(|it| it == self.binder_of(v))
            .is_none_or(|it| self.in_no_solution(it) || !self.names_open(Some((it, r.stamp)), v))
            .map(|line| self.line_name(line))
            .map(|l| self.at_level(cx.env, l));
            .rev()
            .then(|| self.by_its_term(r, id, d))?
            .then_some(())?;
            .then_some(to)
            // (a blank may share a let for a variable of its own)
            // (a match may have said what it is)
            // (a solution names what its blank's context holds: a chain of them is not walked at each link)
            // (a variable of a number that no context has is taken for no other)
            // (at an end a path is what its type says)
            // (it has been moved to the clause, so that its parts do not split again by the faces around)
            // (the line of a value may have the indices too)
            // (the next field of a record type stands under the same variables and one more)
            // (these are taken apart only where one of their faces holds)
            // (these need no face, and no system stands for them)
            // (what a guard stands for is written text)
            // (what it does not name does not count, nor a dimension of which the faces say nothing)
            // (what the solution does not name, its type may, or a later spelling)
            // It is about to take a constructor apart. It runs, as long as that shows more than cases; then it is written as its call.
            0
            0
            0 => [
            0 => [
            0 => Ok(Tm(kept as u32)),
            0 if r.bare => [env, u64::from(d) | 1 << 36],
            0 if r.takes_texts() => [env, u64::from(d) | 1 << 32],
            1 + list.payload()
            2 => &mut self.renamed,
            [new, t].map(|t| m.later_in(cx.env, t))
            ],
            ],
            ],
            _ => &mut self.values,
            _ => (v, Run::EMPTY),
            _ => [
            _ => Err(Stop {
            _ => false,
            _ => false,
            _ => m.names_none_that_moves(same, t, k),
            _ => m.under_faces(r, (d, u.flags()), &|m, s| {
            _ => None,
            _ => None,
            _ => return Err(self.stop(Why::Untyped, v, None)),
            _ => return Err(stop),
            _ => return false,
            _ => return false,
            _ => return None,
            _ => self.read_var(level, Val::NONE),
            _ => t,
            _ => tag::ITYPE,
            _ => true,
            _ => true,
            _ => unreachable!("a value of another kind"),
            _ => Vec::from_iter(self.parts(v).iter()),
            _ => {
            _ => {
            _ => {
            _ => {
            _ => {
            _ => {
            _ => {}
            _ if !v.waits() || v.tag() == Tag::Call => v,
            _ if all || terms.loose(t) <= k => true,
            _ if flags & (OPEN | ATOMS | META) == 0
            _ if is_zero => self.nat_node(0),
            _ if let Some(ls) = terms.levels_at(t) => {
            _ if v.flags() & (OPEN | META) == 0 => crate::held::Held::NONE,
            _ if v.waits() => {
            all = self.cof_and(all, face);
            all.extend((next < l).then_some((l - next, None)));
            all.push(((!stays).then_some(value), under));
            all.push(match read {
            all[0] = Val::STAR;
            all[k] = self.read_back(r, vs[k], d)?;
            anywhere: 0,
            assert!(from < self.row(id).cx.bound);
            at_data: false,
            bare,
            bare: false,
            bars: None,
            binders.push(crate::check::binder_for(self.terms, dom));
            both,
            calls: true,
            cases.0,
            closed_too: false,
            cx.depth,
            dst: cx.depth,
            elements: false,
            env: cx.env.list,
            Err(stop) => now | FAILED | LOCAL | u64::from(stop.way),
            Err(stop) if !lazy => self.or_opened(r, v, stop, d),
            Err(stop) if r.elements => {
            Err(stop) if stop.why == Why::Untyped => now | FAILED | u64::from(stop.way),
            Err(stop) if stop.why == Why::Untyped => {
            Err(stop) if stop.why == Why::Untyped || carries && ty != Val::NONE => stop,
            Err(stop) if stop.why == Why::Untyped || r.elements => {
            extra: Sent::default(),
            false => (self.read_object(r, v, view, d)).map_err(|stop| match view {
            false => m.eval_with(at, &binders[base..], t),
            false => read(self),
            false => self.free(t, false),
            false => self.read_applied(r, head, args, d),
            fields: Vec::new(),
            flags = 0;
            fn drop(&mut self) {
            for (c, more) in self.terms.kids(t) {
            for j in (self.reading.binders.len() - mark) as u32..more {
            for x in self.free(t, false) {
            front = front.max(self.front_for(r, x, under, lined)?);
            home: cx,
            if !named.into_iter().flatten().any(|l| is_let(self, l)) {
            if !offends && r.way == Way::Scan {
            if !one && (sort || v.tag() == Tag::Dim || self.is_cof(v)) {
            if alike.iter().all(|it| it.0 != d) {
            if face != Val::TOP {
            if face.is_some() {
            if l == count {
            if let (Some(key), Ok(t), false) = (anywhere, read, here)
            if let (View::Rec(labels, all), ..3) = (self.view(v), deep) {
            if let Some((home, it)) = solved.and_then(|id| Some((m.row(id).cx, m.solution(id)?)))
            if let Some((id, at)) = m.away(v) {
            if next.tag() != Tag::Lam && !(next.stuck() && self.is_eliminated(next)) {
            if offends && !shows {
            if on.tag() != Tag::Call {
            if one {
            if r.at_data && self.stays_put_off(on, on != v, d) {
            if r.opens && folded && on != v && !self.offends(r, on, d) {
            if r.through.contains(&DefId(self.aux(on))) {
            if read.is_err() || principal.is_some() && place == 0 {
            if self.drops_what_offends(r, v, d) {
            if self.infers(spine.clone().last().expect("a root")) {
            if self.is_large(t)
            if stays {
            if std::mem::replace(&mut t, new) == new {
            if takes {
            is && holds(self.last(self.cut(r.env, n), n)) && (!v.meta() || self.is_clear(r, v));
            it == v || blank() && self.row(id()).head == it && self.solution(id()) == Some(v)
            kept % LOCAL
            Kind::App => return self.read_call(r, v, head, p.from(1), d),
            Kind::Blank => return self.read_blank(r, v, d),
            Kind::Blank => {
            Kind::Call | Kind::Op | Kind::Rigid => {
            Kind::Coe | Kind::StuckCoe | Kind::TCoe | Kind::StuckTCoe => {
            Kind::Data | Kind::DataPart => self.reference(Node::Data(DataId(id), sort(self), ls)),
            Kind::Delay => m.read_back(r, m.part(u, 0), d),
            Kind::DimClo => {
            Kind::Elim => {
            Kind::ElimPart => self.elim_node(DataId(id), sort(self), ls),
            Kind::ExtApp => {
            Kind::HCom | Kind::StuckHCom => return self.read_composition(r, p, d),
            Kind::Link => {
            Kind::Moved => vec![self.open(v)],
            Kind::Moved | Kind::Put => return self.read_next(r, v, d),
            Kind::OutS => Node::OutS(head),
            Kind::PathCon | Kind::PathConPart => self.reference(Node::PathCon(ConId(id), ls)),
            Kind::Proj => Node::Proj(head, crate::term::Name(self.aux(v))),
            Kind::Put
            Kind::Put if self.aux(v) == crate::scope::TYPED => {
            Kind::Record | Kind::RecordPart => self.reference(Node::Record(RecId(id), ls)),
            Kind::Rigid | Kind::Call | Kind::Op => self.reference(Node::Def(DefId(id), ls)),
            Kind::Thunk => {
            Kind::Unmet => return self.read_text(r, self.scope_of(v), self.text_in(v), d),
            Kind::VProj => {
            known if known & !1 == now => known & 1 == 1,
            l.checked_sub(self.src).map(|l| l + self.dst)
            Lenv::of(self.part(call, 0)).held(),
            let (f, args) = terms.app(body).unwrap_or((body, &[]));
            let (face, line) = (tubes.get(2 * k), tubes.get(2 * k + 1));
            let (id, _) = self.new_blank(
            let (k, body) = terms.lams(t);
            let (mut last, mut next) = (v, v);
            let (now, kind, parts) = (m.peek(v), m.kind(v), m.parts(v));
            let (pi, v) = (self.force(ty), self.open(x));
            let (root, frames) = frames.split_last().expect("a root");
            let (t, face) = (t?, self.clause(s));
            let (terms, all) = (self.terms, self.terms.levels(ls));
            let (View::Var(l) | View::Dim(l) | View::CofVar(l)) = self.view(x) else {
            let [v, ty] = both.map(|it| {
            let again = |head, &frame| {
            let apart = v.tag() == Tag::Var && l >= 1 << 20;
            let applied = args
            let at = m.subst_scope(at, s);
            let blank = || it.stale() && self.kind(it) == Kind::Blank;
            let c = f(self, c);
            let c = self.moved_out(c, by, under + more);
            let c = self.turned(c, d + more, under + more);
            let clauses = self.faces_around().0;
            let clauses = Vec::from_iter(self.clauses(clauses));
            let cx = m.revived(cx);
            let dom = self.pi_dom(pi);
            let dom = self.pi_dom(pi);
            let face = cube.then(|| face_over(terms, t, place)).flatten();
            let face = face.map(|(t, zero, own)| Face::Text(at, base, mark + own, t, zero));
            let face = match self.reading.faces[k] {
            let floor = std::mem::replace(&mut self.reading.floor, self.reading.faces.len());
            let found = self.within(TYPES, takes) == Some(true);
            let frames = Vec::from_iter(spine);
            let from = depth + all.len() as u32;
            let from = self.reading.stack.len();
            let goes_on =
            let head = self.constant_node(sort);
            let here = renamed && (r.anywhere == 0 || self.was_local(local, v.flags()));
            let here = self.was_local(local, 0) || terms.loose(t) > 0 && r.anywhere == 0;
            let id = || BlankId(self.aux(it));
            let it = self.mk_tuple([at.list, Val::nat(t.0.into()), Val::nat(k.into())]);
            let it = self.own_term(id);
            let its = v.neutral().then(|| self.type_of(v).some()).flatten();
            let kept = self.kept(Ok(new)) | (LOCAL * u64::from(here));
            let kept = self.kept(read);
            let kept = self.kept(read);
            let kids = self.reading.stack.split_off(from);
            let last = self.value_at(self.row(id).cx, self.row(id).cx.bound - 1);
            let list = self.cut(r.env, front);
            let lower = |m: &mut Self, ix| m.out().var(ix - k);
            let mark = self.reading.over.len();
            let more = Vec::from_iter(more.iter().map(|&x| m.subst(x, s)));
            let moved = match told {
            let mut alike = self.reading.functions.remove(&cases).unwrap_or_default();
            let mut root = f;
            let mut v = of;
            let named = self.names_inner(rest, 1);
            let named = shares.then(|| self.levels_named(t, cx.depth, true));
            let new = frames.iter().rev().fold(*root, again);
            let new = m.out().remake(t, &[&[head], rest].concat());
            let new = self.fill_in(r, t, k, false);
            let node = match kind {
            let of = if untold { ty(self, k) } else { Val::NONE };
            let offends = r.way == Way::Normal || self.text_offends(r, at, k, t, d + k);
            let on = self.principal_of(v);
            let on = self.principal_of(v);
            let opened = self.open(x);
            let outer = self.outer(cx, level);
            let own = all.iter().zip(0..).take_while(own).count();
            let own = apart || self.goes_to(r, v, l, d).is_some();
            let own = |&(&l, p): &(&Level, u32)| terms.atom(l) == Some((p, 0));
            let parts = [Val::nat(a >> 32), Val::nat(a as u32 as u64), of];
            let put = |m: &mut Self, l: u32| match l.checked_sub(depth).map(|k| all[k as usize]) {
            let read = (x != Val::DEAD).then(|| self.read_back(r, x, d));
            let read = match face.is_some() && self.is_dead() {
            let read = self.read_back(r, if of == Val::NONE { x } else { opened }, d);
            let read = self.read_frame(r, v, d);
            let said = || {
            let same = |&whole: &Tm| {
            let same = || v.tag() == Tag::Var && self.binder_of(there) == self.binder_of(v);
            let shares = cx.lets != Val::NONE && self.terms.rooted(t);
            let shows = matches!(
            let solved = match m.view(v) {
            let Some(c) = f(self, c, more) else {
            let Some(left) = self.reading.openings.checked_sub(r.opens.into()) else {
            let sort = matches!(
            let sort = self.app(p.get(2), Val::dim(d));
            let sort = self.force(sort);
            let spine = std::iter::successors(Some(t), |&t| terms.eliminated(t));
            let stamp = self.stamp();
            let stays = named && self.terms.weight(value) == u8::MAX;
            let t = (self.read_at(&Ren::own(cx), v, ty, cx.depth))
            let t = m.as_computed(t);
            let t = read.inspect_err(|_| self.reading.stack.truncate(base))?;
            let t = self.bare(id).text();
            let t = self.read_back(r, v, d);
            let takes = match (self.view(dom), its) {
            let there =
            let there = self.last(self.cut(r.env, l + 1), l + 1);
            let tm = self.applied_all_the_way(it.tm, ty);
            let ty = m.function(v).0;
            let under = kept.len() as u32;
            let untold = opened.tag() == Tag::Con && !self.shows_its_type(opened);
            let v = if blank { v } else { self.open_to_read(v) };
            let v = m.eval_with(at, &more, t);
            let v = m.open(v);
            let v = make(self, s);
            let v = make(self, Subst::ID);
            let v = self.eval_with(at, &more, t);
            let v = self.under_binders(at, base, t, false);
            let value = if named {
            let whole = ty.some().and_then(|_| self.whole_of(t)?);
            let written = self.read_back(r, face, d)?;
            let x = self.at_index(at, ix);
            let x = terms.var(place).filter(|&x| x < columns)?;
            let x;
            lets: cx.lets,
            limit(Limit::Rows)
            lined.insert((v, d), front);
            lv = Lenv::new(self.out().identity(levels), lv.held());
            m.along(ty, args.to(k), true)
            m.open_to_read(v)
            m.reduced(new)
            m.with_its_type(v, ty)
            match &r.bars {
            match (self.view(a), self.view(b)) {
            match given.next() {
            match kind {
            match read {
            match self.as_its_call(r, last, d) {
            match self.read_back(r, x, d) {
            match self.terms.children(t) {
            match self.whole_of(field)?.map(|it| terms.node(it)) {
            matches!(same, Same::All),
            matches!(self.view(there), View::Var(k) if k == l).then(|| self.binder_of(there))
            move |m: &mut Self, k| m.entry_type(ty, which, k, |_, j| all.get(j))
            moved.expect("each let has a term")
            moved.is_none_or(|t| read == Ok(t)),
            next = l + 1;
            node if !matches!(node, Node::Pi(..) | Node::RecTy(..) | Node::Ext(..))
            Node::App(f, _) | Node::Proj(f, _) | Node::ExtApp(f, _) | Node::OutS(f) => Some(f),
            Node::App(f, args)
            Node::Blank(_) => {
            Node::Blank(_) | Node::Later(_) | Node::Delay(_) | Node::Prim(..) => {
            Node::Blank(id) if !self.row(id).guard => {
            Node::ExtApp(_, dims) if !all && dims.iter().any(|&i| self.is_an_end(at, k, i)) => {
            Node::Lam(Binder::Cof, _) => tag::COFTYPE,
            Node::Lam(Binder::Proof(_), _) => tag::PRFTYPE,
            Node::Lam(Binder::Term, _) | Node::Let(..) | Node::RecTy(..) => tag::TYPE,
            Node::Let(..) if self.runs_of_lets(t) <= NESTED_LETS => self.lets_put_in(t),
            Node::Moved(inner, with) => {
            Node::Pi(a, _) => self.terms.tag(a),
            Node::Proj(of, label) => {
            Node::Type(l) => {
            Node::Var(ix) => {
            Node::Var(x) => self.at_index(at, x.checked_sub(k)?),
            Node::Var(x) => x >= k && matches!(self.at_index(at, x - k), Val::ZERO | Val::ONE),
            None => r.home.held(),
            None => self.as_a_part(r, whole, d)?,
            None => Some(READ),
            None => {}
            notes: false,
            occurs: None,
            of = self.part(of, 0);
            Ok([written, self.on_face(face, |m| m.read_line(r, line, d))?])
            Ok(t) => t.0.into(),
            Ok(t) if self.terms.hole(t) => now | u64::from(t.0),
            opens: false,
            opens_all: false,
            out.named(node, &[name])
            own == all.len()
            own if self.are_themselves(own) => alike.iter().map(|it| self.levels_of(it.0)).min()?,
            prefix: cx.depth,
            r.prefix <= r.src,
            read => read,
            read => read,
            read => read,
            read => return read,
            return (self.may_be_named(d)).then(|| self.call_value(d, lv, &all));
            return 0;
            return Err(self.stop(Why::Occurs, v, None));
            return Err(self.stop(Why::Scope, last, None));
            return f;
            return false;
            return false;
            return false;
            return known - 1;
            return known;
            return None;
            return None;
            return None;
            return None;
            return Ok(known);
            return Ok(new);
            return Ok(one);
            return Ok(self.out().mk(Node::Star));
            return Ok(self.out().mk(Node::Zero));
            return Ok(t);
            return Ok(t);
            return Ok(t);
            return Ok(t);
            return Ok(t);
            return Ok(t);
            return Ok(t);
            return own.then_some(if l < r.src { l + 1 } else { 0 });
            return read.or_else(|stop| self.or_opened(r, v, stop, d));
            return Same::All;
            return Same::None;
            return self.as_computed(t);
            return self.by_value(r, at, base, t, d);
            return self.by_value(r, at, base, t, d);
            return self.force(v);
            return self.goes_to(r, v, l, d).is_none();
            return self.offends(r, at.list, d);
            return self.offends_once([it.0, r.stamp.into()], it.meta(), |m| {
            return self.out().var(2 * BOUND + d - 1 - x);
            return self.out().var(x.wrapping_add(by));
            return self.read_back(&Ren::own(r.home), v, d);
            return self.read_back(r, new, d);
            return self.read_back(r, now, d + k);
            return self.read_back(r, v, d + k);
            return self.read_back(r, v, d + k);
            return self.read_back(r, v, d);
            return self.read_next(r, v, d);
            return self.read_next(r, v, d);
            return self.read_text(r, at, t, d);
            return Some(0);
            return Some(0);
            return Some(field.1);
            return Some(known);
            return Some(self.count(first));
            return Some(self.shift(t, skip));
            return Some(Some(if k == 0 {
            return Some(t);
            return Some(to);
            return t;
            return t;
            return t;
            return t;
            return t;
            return t;
            return t;
            return Tm(known as u32);
            return Tm(known as u32);
            return Tm(known as u32);
            return Tm(known as u32);
            return true;
            return true;
            return whole.filter(same).unwrap_or(t);
            rows.push([self.read_back(r, face, d)?, t]);
            Same::But(moved) => BitSet::word(moved),
            Same::ButMany(at) => self.reading.moving[at].clone(),
            Same::ButMany(self.reading.moving.len() - 1)
            self.as_a_call_of(r, v, it, (all, depth))
            self.audit_reading("a quotation", &Ren::own(cx), t, [v, ty]);
            self.below(v)
            self.binders.len(),
            self.cut_moving_to(moving);
            self.faces.len(),
            self.header(it) == self.header(call)
            self.hold(Holds::Finished(cx, new, t));
            self.hold(Holds::Read(r.home, t, [v, ty]));
            self.in_no_solution(it) || !self.solution_names_open(Some((it, r.stamp)), id)
            self.is_let(v, n as u32 - 1);
            self.later_in(cx.env, t),
            self.meter.walk(own as u64 / 8);
            self.moving.len(),
            self.names(id, v);
            self.node(t)
            self.node_weakened(t, by, under, &kids)
            self.of_stack(from, |out, kids| out.remake(t, kids))
            self.open(self.part(v, 0))
            self.open(v)
            self.open(x)
            self.open_cell(v)
            self.over.len(),
            self.parts(call).from(1),
            self.read_applied(r, head, self.params(sort), d + 1)?
            self.read_line(r, p.get(2), d)?
            self.reading
            self.reading.by(b).put([v.0, a, b], kept);
            self.reading.by(b).put([v.0, a, b], t.0.into());
            self.reading.calls += 1;
            self.reading.calls -= 1;
            self.reading.dimensions.push(i);
            self.reading.faces.extend(face);
            self.reading.faces[k] = Face::Known(face);
            self.reading.floor = floor;
            self.reading.functions.insert(cases, alike);
            self.reading.leaned = self.reading.leaned.min(first);
            self.reading.lets.put([v.0], u64::from(level) + 1);
            self.reading.local = local;
            self.reading.moved.clear();
            self.reading.moving.push(moved);
            self.reading.moving.truncate(at);
            self.reading.of = of;
            self.reading.of = Val::NONE;
            self.reading.of = Val::NONE;
            self.reading.offending.clear();
            self.reading.once.add(v.payload());
            self.reading.openings = left;
            self.reading.over.resize(mark + k as usize, (false, 0));
            self.reading.over.truncate(mark);
            self.reading.renamed.clear();
            self.reading.sealed.insert(holder, (d, star));
            self.reading.stack.push(c);
            self.reading.stack.push(c);
            self.reading.stack.push(c);
            self.reading.stack.push(c);
            self.reading.stack.push(t);
            self.reading.strictly.put(key, stamp.into());
            self.reading.taken.put(key, now | u64::from(found));
            self.reading.texts.put(key, kept);
            self.reading.within.put([v.0], list.0 | 1);
            self.respell(id, crate::At { tm, ..it });
            self.set_cell(record, whole);
            self.stack.len(),
            self.terms.fits(t, cx.depth),
            self.zonk(cx, t)
            some => self.terms.levels(some).len() as u32,
            Some(id) => self.row(id).cx.held(),
            Some(it) => it.1.or_else(own),
            Some(Kind::Clo | Kind::Line | Kind::Rec | Kind::ExtLam | Kind::InS) => {
            Some(Kind::Coe | Kind::HCom | Kind::TCoe) => self.force_cube(v),
            Some(Kind::Coe) => self.app(self.part(v, 2), Val::dim(d)),
            Some(Kind::Elim) => x.waits() && !self.part(x, 0).neutral(),
            Some(Kind::HCom) => self.part(v, 2),
            Some(l)
            Some(level) => return Ok(self.out().var(r.depth(d) - 1 - level)),
            Some(level) => self.out().var(r.depth(d) - 1 - level),
            Some(level) if r.bare && level < r.prefix => self.name_the_let(r.home, level, v),
            Some(to)
            src: cx.depth,
            stamp => [stamp.into(), u64::from(d) | 2 << 32],
            stamp: 0,
            std::mem::replace(&mut self.reading.afresh, true),
            stop.why
            t
            t = match self.node(t) {
            t = rest;
            t = self.written_out(t);
            tag::COFTYPE => Val::cof_var(level),
            tag::ITYPE => Val::dim(level),
            tag::PRFTYPE => Val::STAR,
            takes
            terms.flags(t) & LEVEL == 0 || own,
            there != v && !matches!(self.view(there), View::Var(k) if k == l && same()) && !said()
            there.word().0,
            through: Vec::new(),
            true => (self.read_typed(r, args, d, &at))
            true => m.later_with(at, &binders[base..], t),
            true => Ok(self.out().mk(Node::Sys(&[]))),
            true => self.read_neutral(r, v, d),
            true => self.written(t, false),
            ty = cod;
            ty = self.pi_cod(pi, x);
            ty = Val::NONE;
            u64::from(d.0) << 1 | u64::from(told),
            u64::from(self.reading.folds) << 34
            u64::from(t.0) << 32 | u64::from(at.lv.levels().0),
            unreachable!()
            use tag::*;
            usize::from(self.folds) | usize::from(self.afresh) << 1 | usize::from(self.lasts) << 2;
            v
            v
            v
            v
            v = self.part(v, 0);
            v => v,
            v if matches!(m.view(v), View::Lazy) => m.open_to_read(v),
            v if v.waits() => m.step(v),
            Val::NONE,
            view => return self.read_once(r, v, view, d),
            View::App(f, args) => (self.open(f), args),
            View::Big => {
            View::Bot => Node::Bot,
            View::Char(c) => Node::Char(char::from_u32(c).expect("a character")),
            View::CofSort => Node::CofSort,
            View::Con(c, fields) => {
            View::Con(c, fields) if fields.is_empty() => Node::Con(c, &[]),
            View::Cube(Kind::Box) if p.get(3) != Val::NONE => {
            View::Cube(Kind::FCoe) => return self.read_coercion(r, v, d),
            View::Cube(Kind::HComType | Kind::FHCom) => return self.read_composition(r, p, d),
            View::Cube(Kind::V) => Node::V(self.read_v(r, p, d)?),
            View::Cube(Kind::VIn) if p.get(3) != Val::NONE => {
            View::Data(..) => false,
            View::Data(.., args) | View::Record(.., args) | View::PathCon(.., args) => {
            View::Eq(a, b) | View::And(a, b) | View::Or(a, b) => {
            View::Ext(n, ..) => {
            View::ExtLam(line) => {
            View::Function => match kind {
            View::Function if self.kind(f) == Kind::Line => self.text_in(f),
            View::InS(x) => Node::InS(self.read_back(r, x, d)?),
            View::Interval => Node::Interval,
            View::Lam(..) if self.is_run_alone(self.text_in(v)) => {
            View::Lam(..) | View::Pi(..) | View::RecTy(..) | View::Ext(..) => {
            View::Lam(_, body) => body,
            View::Nat(n) => return Ok(self.nat_node(n)),
            View::Nothing => return Err(self.stop(Why::Untyped, v, None)),
            View::One => Node::One,
            View::Pi(..) => {
            View::Pi(..) | View::RecTy(..) | View::Record(..) => !eliminated,
            View::ProofSort(c) => Node::PrfSort(self.read_back(r, c, d)?),
            View::Rec(labels, fields) => {
            View::Rigid(f, _, args) | View::Call(f, _, args)
            View::Star => Node::Star,
            View::Str => {
            View::Sub(_, face @ Val::TOP, u) => Node::InS(self.read_partial(r, face, u, d)?),
            View::Sub(a, c, u) => {
            View::Sub(base, ..) => {
            View::Symbol(p) => Node::Sym(p),
            View::Top => Node::Top,
            View::Type(l) => return Ok(self.universe_node(l)),
            View::Var(l) | View::Dim(l) | View::CofVar(l) => match self.goes_to(r, v, l, d) {
            View::Zero => Node::Zero,
            way: Way::Inner,
            while let Node::Proj(of, _) = terms.node(root) {
            while let Some(was) = on {
            while v.tag() == Tag::Cell && self.cell(v) != Val::NONE {
            x
            {
            {
            {
            {
            {
            {
            {
            {
            || of != Val::NONE && self.force(of) == self.force(self.row(id).ty);
            || self.row(id).guard
            || self.shows_its_type(v)
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            }));
            }),
            }),
            }),
            });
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
            };
            };
        !moved.has(outermost) && self.variables_among(t, k, &moved).is_empty()
        !named.is_empty() && (named.less(&self.dropped_by(DefId(self.aux(call)), held))).is_empty()
        !self.bare && self.lets == self.home.all_lets()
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
        &mut self.reading.openings
        (!all.contains(&Val::NONE)).then_some(())?;
        (!self.reading.lasts || self.is_frozen(id) || self.row(id).of_a_let).then_some(())?;
        (!self.reading.opened.contains(&d)).then_some(())?;
        (0..tubes.len() / 2).map(tube).collect()
        (alike.into_iter()).find_map(|it| {
        (all, first)
        (at, base): (Scope, usize),
        (binders.into_iter().rev()).fold(body, |t, it| self.out().lam(x, it, t))
        (d, body): (DefId, Tm),
        (d, flags): (u32, u64),
        (env << 32 | born) + 1
        (folds && self.is_read_at_home(r, home)).then_some(())?;
        (from == r.prefix && !taken && !cube && bound).then_some(from)
        (is && !lost.is_some_and(|l| self.names_what_is_dead(r.home, l, v))).then(|| n - 1)
        (kept != 0 && !cfg!(antt_plain_way)).then_some(())?;
        (kept.into_iter().rev()).fold(body, |t, (x, ty, value)| self.out().let_in(x, ty, value, t))
        (listed && self.free(t, false).nth(8).is_none()).then_some(())?;
        (lists, [self.floor, ways], rest, self.named)
        (named <= d && front == self.front_named(r, named)).then_some(())?;
        (place, stop): (usize, Stop),
        (r.bare, r.stamp) = (true, self.reading.strictly.get(key) as u32);
        (r.elements && v.neutral()).then_some(())?;
        (r.occurs.is_some() && at == cx.env && cx.depth <= r.src && r.fields.is_empty())
        (same, own): (Same, bool),
        (seen && self.may_be_named(name)).then_some(())?;
        (self.but, self.of, self.lasts) = (Val::NONE, Val::NONE, false);
        (self.folds, self.afresh, self.lasts) = (ways & 1 == 1, ways & 2 == 2, ways & 4 == 4);
        (self.front_for(&Ren::own(cx), v, cx.depth, &mut Map::default())).is_none()
        (self.is_read(d, ty) == crate::conv::Reads::One).then(|| self.element(r, v, ty, d).ok())?
        (self.its_element(r, v, d)).ok_or_else(|| self.stop(Why::Scope, v, None))
        (self.leaned, self.but) = at.2;
        (self.names_stay, self.again) = (ways & 8 == 8, ways & 16 == 16);
        (self.of, self.named, self.calls) = (Val::NONE, named, (ways >> 5) as u32);
        (self.openings, self.leaned) = (0, usize::MAX);
        (self.reading.folds, self.audit.finishing) = (folds, !first);
        (self.reading.folds, self.reading.floor, self.reading.calls) = (true, before.0[2], 0);
        (self.reading.folds, self.reading.floor, self.reading.calls) = (true, before.0[2], 0);
        (self.reading.named).is_some_and(|it| {
        (self.reading.taken.get(key) & 1 == 1).then_some(())?;
        (self.renamed(t, [from, to], f))
        (self.solution(id).is_some() && self.node_is_clear(r, id)).then_some(())?;
        (self.terms.cases(text)?.0 == sort).then_some(())?;
        (terms.var(f) == Some(columns)).then_some(())?;
        (told, depth): (bool, u32),
        (tubes.iter().skip(1).step_by(2))
        (typed && v != self.reading.but && !self.row(id).busy && !self.reading.afresh)
        (v.tag() == Tag::Cell && self.kind(v) == Kind::Put && self.aux(v) == 0).then_some(())?;
        (v.waits() && self.kind_of(elim) == Some(Kind::Elim)).then_some(())?;
        )
        );
        );
        );
        );
        );
        );
        );
        );
        );
        // (a blank that was pruned does not see through a let what it has lost)
        // (a face may be put into what holds a dimension, and under one an eliminator is run otherwise)
        // (a person is shown the name that the level has)
        // (a sealed name says the same only where the blank sees through it)
        // (a solution that names others is not written out while one more is found)
        // (a solution's term may name any let of its context)
        // (a text that is read again names no blank that it did not: that one may name it)
        // (a value is kept from its second reading on, but not inside another that is read again)
        // (as far as the values are the same, and of the same binders)
        // (by its parts, since they are asked next)
        // (by way of levels, so that a part which many readings hold is written once for each depth; then each part lists its variables, so they are to be few)
        // (how a value is written turns on what is assumed where it is read)
        // (levels that stand for themselves do not tell how many they are)
        // (only a text that shares variables with a blank tells its depth)
        // (the hypothesis for a field of another sort has the same cases)
        // (the reading of a closed value is one node wherever it stands)
        // (the symbols that hold where the text will stand; what is closed is read once for all places)
        // (under a line it may hold the line's dimension)
        // (what a vin or a box carries may name more than its type does)
        // (what is kept of it may be recalled under a face, where it reads otherwise)
        // (what is put off may rest on a face)
        // (what waits and stands on no call is not folded, only put off)
        // (with no context and all in hand, or for a person, by its level)
        // for each let its value under so many that are kept, or none if it is the next of those
        [a, b | left << 37]
        ];
        ];
        _ => return None,
        _ => return None,
        alike
        all
        all.extend(given);
        all.filter(unread).map(|it| it.0).collect()
        all.into_iter().find(came).unwrap_or(v)
        all.into_iter().for_each(|(l, to)| _ = self.level(l, to));
        all.iter().enumerate().map(one).collect()
        all.resize((params + columns) as usize, Val::NONE);
        all: Run<'h>,
        args.iter().all(|&x| {
        asked && l < r.prefix.min(self.count(r.env)) && {
        assert!(
        assert!(
        assert!(
        assert!(r.stamp != 0 || r.src == r.dst && r.src == r.prefix && r.occurs.is_none());
        assert!(r.stamp != 0);
        at: Scope,
        b |= u64::from(r.opens && self.reading.calls > 0 && renamed) << 35;
        b |= u64::from(self.reading.afresh && renamed) << 39;
        b |= u64::from(self.reading.folds && renamed) << 34;
        b |= u64::from(self.reading.lasts && renamed) << 62;
        base: usize,
        binder
        BOX if k >= 4 && k % 3 != 1 => (kids[k - (k - 1) % 3], false, 0),
        BOX if k >= 4 && k % 3 == 1 => false,
        COE | FCOE | TCOE | HCOM | CAP | BOX if k < 2 => true,
        COFAND | COFOR => false,
        COFEQ => true,
        cx.lets = Val::NONE;
        d - self.src + self.dst
        d: u32,
        d: u32,
        d: u32,
        d: u32,
        d: u32,
        dead
        done.clear();
        done.put(key, new.0.into());
        done: &mut Exact<1>,
        else {
        else {
        Err(self.through(v, stop, blank))
        EXT if k >= 2 && k.is_multiple_of(2) => {
        EXT | SUBTY if k % 2 == 1 => false,
        EXTAPP if k > 0 => true,
        f: &mut Rewrites<'_, 'h>,
        f: impl FnOnce(&mut Self) -> bool,
        for &c in self.terms.children(t) {
        for (&label, &field) in terms.labels(labels).iter().zip(fields) {
        for (c, more) in self.terms.kids(t) {
        for (c, more) in self.terms.kids(t) {
        for (c, more) in self.terms.kids(t) {
        for (k, &place) in places.iter().enumerate() {
        for (k, x) in run.iter().enumerate() {
        for (l, x) in bound.into_iter().chain([(count, Val::NONE)]) {
        for (place, (c, more)) in terms.kids(t).enumerate() {
        for k in 0..N {
        for k in self.reading.floor..self.reading.faces.len() {
        for s in clauses {
        for x in all {
        for x in run.iter() {
        good.then(|| match kept & FAILED {
        HCOM | CAP if k >= 4 && k % 2 == 1 => (kids[k - 1], false, 0),
        HCOM | CAP if k >= 4 && k.is_multiple_of(2) => false,
        home.depth <= r.prefix
        if !all && principal.is_some_and(|f| self.computes(r, at, k, f)) {
        if !kept {
        if !matches!(self.node(self.terms.lams(t).1), Node::Rec(..)) {
        if !renamed {
        if !self.is_large(t) {
        if !self.terms.hole(t) {
        if !self.terms.hole(t) {
        if !v.waits() || !self.is_frame(v) {
        if !written.any(|x| is_let(self, cx.depth - 1 - x)) {
        if (self.reading.folds || r.occurs.is_some())
        if a == b || !seen.insert((a, b)) {
        if all != Val::BOT && all.flags() & flags & ATOMS == 0 {
        if all && r.stamp == 0 && own {
        if anywhere.is_some() {
        if binders.iter().any(|it| matches!(it, Binder::Proof(_))) {
        if blank {
        if body != Tm(0)
        if body != Tm(0)
        if by == 0 { t } else { self.shifted(t, by, 0) }
        if cx.lets != cx.all_lets() {
        if d == r.src || v.flags() & ATOMS == 0 {
        if d == then {
        if d > r.src
        if d >= BOUND {
        if dead && !own {
        if first {
        if known != 0 && self.cut(r.env, self.count(first)) == first {
        if l < r.prefix || self.reading.shows || v.tag() != Tag::Var {
        if l < self.prefix {
        if let (known @ 1.., false) = (self.reading.moved.get(key), cfg!(antt_plain_way)) {
        if let (known @ 1.., false) = (self.reading.moved.get(key), cfg!(antt_plain_way)) {
        if let (true, View::Dim(i)) = (r.notes, self.view(v)) {
        if let known @ 1.. = done.get(key) {
        if let known @ 1.. = self.reading.moved.get(key) {
        if let known @ 1.. = self.reading.turned.get(key) {
        if let n @ 1.. = self.reading.lets.get([head.0])
        if let Node::Blank(_) = self.node(t) {
        if let Node::Lam(Binder::Proof(_), _) = terms.node(body) {
        if let Same::ButMany(at) = same {
        if let Some((id, at)) = self.away(v) {
        if let Some(field) = r.fields.iter().find(|f| self.is_that_field(f.0, v)) {
        if let Some(from) = self.lacks_all_from(r, v) {
        if let Some(known) = self.recalled(known) {
        if let Some(t) = moved.filter(|_| !cfg!(antt_audit_read_back)) {
        if let Some(x) = self.terms.var(t) {
        if let Some(x) = self.terms.var(t) {
        if let View::Blank(id, at) = self.view(v)
        if let View::Var(l) | View::Dim(l) | View::CofVar(l) = self.view(v) {
        if let View::Var(l) | View::Dim(l) | View::CofVar(l) = self.view(v) {
        if levels > 0 && self.are_themselves(lv.levels()) {
        if matches!(kind, Kind::Elim | Kind::App)
        if may_stay && stays(self) && !self.is_run_alone(t) {
        if new != v {
        if now != v || place == 0 && !(self.kind_of(v) == Some(Kind::Elim) && cases(self)) {
        if of != Val::NONE && own && v.tag() == Tag::Con {
        if on.is_some() {
        if own {
        if pi.tag() == Tag::Pi {
        if r.at_data && !r.closed_too && v.flags() & (OPEN | ATOMS | META) == 0 {
        if r.elements
        if r.lets == Val::NONE || closed && (!self.reading.shows || self.is_an_atom(v)) {
        if r.opens && self.kind(v) == Kind::Call {
        if r.opens || r.way != Way::Inner {
        if r.way == Way::Normal && v.waits() && !lazy {
        if r.way == Way::Normal || !own && self.terms.rooted(t) {
        if r.way == Way::Scan && !self.offends(r, v, d) {
        if read.is_err_and(|stop| stop.why != Why::Bound) {
        if self.away(v).is_some() {
        if self.holds_anywhere(outer) && !read.is_err_and(|stop| stop.why == Why::Bound) {
        if self.holds_anywhere(outer) && shared && (terms.loose(t) > 0 || terms.loose(new) == 0) {
        if self.infers(head) {
        if self.is_barred(r, t) {
        if self.keeps_its_type(record) {
        if self.kind(v) != Kind::Blank && self.solved_by(v).is_none() {
        if self.moving.len() > moving {
        if self.reading.faces.is_empty() {
        if self.reading.folds {
        if self.reading.moved.len() > 1 << 18 && self.reading.moved.get(key) == 0 {
        if self.reading.renamed.len() + self.reading.offending.len() > 1 << 15 {
        if self.reading.shows
        if self.reading.strictly.get(key) == 0 {
        if self.reading.taken.get(key) & !1 != now {
        if self.row(id).guard && r.occurs.is_some() {
        if self.terms.children(t).is_empty() {
        if self.terms.flags(t) & crate::term::FUZZY != 0 {
        if self.terms.hole(t) && r.stamp == 0 && !r.bare {
        if self.terms.loose(t) <= under && !self.terms.rooted(t) {
        if self.terms.loose(t) <= under {
        if self.terms.rooted(t) {
        if shared && let Some(Ok(known)) = self.recalled(self.reading.texts.get(key)) {
        if solved.is_some_and(|v| v.neutral() && !v.stale()) {
        if Some(id) == r.occurs {
        if stays(self.terms, t, under) {
        if terms.children(t).is_empty() && !is_zero {
        if v.flags() & (OPEN | ATOMS | META) == 0 || self.as_variable(r, v).is_some() {
        if v.flags() & (OPEN | ATOMS) == 0 {
        if v.tag() <= Tag::Lit {
        if v.tag() <= Tag::Lit {
        if v.tag() == Tag::Rec
        if v.tag() >= Tag::Lit && of.tag() != Tag::Var {
        if v.waits() && !self.infers(head) {
        if v.waits() && (r.opens || !folded) && rigid && stop.why != Why::Bound {
        impl Drop for Lent<'_, '_> {
        it
        it.extend(all);
        key: [u64; 2],
        LAMP if k == 1 => (kids[0], false, 0),
        let (all, first) = self.faces_around();
        let (all, first) = self.faces_around();
        let (all, levels) = (
        let (args, held) = (
        let (at, base) = (self.scope_of(f), self.reading.binders.len());
        let (base, name) = (self.read_run(r, p.from(4), d)?, self.line_name(p.get(2)));
        let (before, of) = (self.reading.mark(), self.reading.of);
        let (body, x) = (self.by_eta(cx, body, ty), self.name("x"));
        let (clauses, mut rows) = (self.clauses(all), Vec::new());
        let (columns, inner) = terms.lams(inner);
        let (cube, local) = (terms.flags(t) & DIM != 0, self.reading.local);
        let (cx, at) = (self.row(BlankId(self.aux(v))).cx, self.place_of(v));
        let (depth, count, mut all) = (r.depth(d), self.count(at), Vec::new());
        let (depth, told) = (self.terms.loose(t), self.terms.rooted(t));
        let (elim, rest) = match self.view(v) {
        let (f, args) = terms.app(t).expect("an application");
        let (f, places) = terms.app(inner)?;
        let (from, mark) = (self.reading.stack.len(), self.reading.binders.len());
        let (id, at) = (BlankId(self.aux(v)), self.place_of(v).list);
        let (id, ls, sort) = (self.aux(v), self.levels_at(v), |m: &Self| {
        let (kind, p) = (self.kind(v), self.parts(v));
        let (local, inside) = (self.reading.local, self.reading.again);
        let (mut all, mut first) = (Val::TOP, usize::MAX);
        let (mut all, mut kept) = (Vec::<(Option<Tm>, u32)>::new(), Vec::new());
        let (mut binders, x) = (Vec::new(), self.name("x"));
        let (mut front, mut under) = (0, d);
        let (mut lv, levels) = (Lenv::of(self.part(cases, 0)), self.levels_of(d));
        let (mut next, bound) = (shared, self.placed(id, at, shared));
        let (Node::App(head, _) | Node::Proj(head, _) | Node::ExtApp(head, _) | Node::OutS(head)) =
        let (p, kind) = (self.parts(v), self.kind(v));
        let (p, kind) = (self.words_of(v), self.kind(v));
        let (params, inner) = terms.lams(body);
        let (t, skip) = (self.bare(id).text(), r.depth(d) - home.depth);
        let (t, then) = (Tm(kept as u32), (kept >> 32) as u32);
        let (terms, k) = (self.terms, (self.reading.binders.len() - base) as u32);
        let (terms, k) = (self.terms, (self.reading.binders.len() - base) as u32);
        let (terms, zero) = (self.terms, self.zero);
        let (text, folds) = (
        let (text, terms) = (self.text_in(cases), self.terms);
        let (v, afresh) = (
        let (v, mark) = (self.open(v), self.sp);
        let (v, ty) = (self.to_call(v), self.force(ty));
        let (View::Var(l) | View::Dim(l) | View::CofVar(l)) = self.view(x) else {
        let (whole, label) = *self.reading.parts.get(&v)?;
        let [a, b] = match r.stamp {
        let [a, b] = self.key(r, OPEN, d);
        let [a, b] = self.key(r, v.flags(), d + k);
        let [env, born] = [r.env, r.home.born].map(|it| self.list_number(self.cut(it, level)));
        let [from, to, ty] = self.read_all(r, [0, 1, 2].map(|k| p.get(k)), d)?;
        let [from, to] = self.read_all(r, [p.get(0), p.get(1)], d)?;
        let [i, b] = self.read_all(r, [p.get(0), p.get(2)], d)?;
        let [mut a, mut b] = self.key(r, v.flags(), d);
        let [stack, binders, faces, over, moving] = lists;
        let [xs, ys] = [a, b].map(|t| terms.children(t));
        let a = self.read_partial(r, face, p.get(1), d)?;
        let again = anywhere.is_some() && self.reading.once.has(v.payload());
        let alike = match (terms.node(a), terms.node(b)) {
        let alike = self.reading.functions.get(&text)?.clone();
        let all = (0..lets.unwrap_or(0))
        let all = alike.iter().any(|it| self.type_text(it.0) != first);
        let all = inside + u64::from(is_let(t));
        let all = match self.kind(v) {
        let all = self.free(t, under == 1);
        let all = self.placed(BlankId(self.aux(v)), at, from).into_iter();
        let all = self.reading.shows || r.env == Val::NONE && r.prefix == r.src && r.src > 0;
        let anywhere = anywhere && self.reading.faces.is_empty() && !self.reading.shows;
        let anywhere = anywhere.then_some([v.0, r.anywhere.into(), b | u64::from(u32::MAX)]);
        let anywhere = r.anywhere != 0 && renamed && v.flags() & ATOMS == 0;
        let asked = r.occurs.is_some() || !self.reading.shows;
        let at = if list == Val::NONE {
        let at = self.place_of(v).list;
        let at = |m: &mut Self, k| {
        let back = [here.0.into(), u64::from(d) << 32];
        let bare = cx.lets != Val::NONE;
        let base = self.read_run(r, args, d)?;
        let base = self.reading.stack.len();
        let base = self.reading.stack.len();
        let before = self.reading.mark();
        let below = self.open(p.get(0));
        let binder = (x.tag() == Tag::Var).then(|| self.binder_of(x));
        let binder = match r.extra.0.get(&l) {
        let binders = std::mem::take(&mut self.reading.binders);
        let blank = matches!(self.node(t), Node::Blank(_));
        let blank = self.blocker(v).filter(|&b| Some(b) != r.occurs);
        let blank = self.flexible(stop).or(blank);
        let body = match self.view(f) {
        let body = moved(self, &all, kept.len() as u32, t);
        let body = self.out().app(f, &xs);
        let body = self.reduced(body);
        let both = |m: &mut Self| [new, t].map(|t| m.later_in(cx.env, t));
        let both = |m: &mut Self| {
        let bound = matches!(self.view(self.at_level(at, last)), View::Var(l) if l == last);
        let by_levels = self.turned(t, then, 0);
        let came = |&it: &Val| it.tag() == Tag::Cell && self.cell(it) == v && self.is_a_let(it);
        let carries = matches!(self.kind_of(v), Some(Kind::VIn | Kind::Box));
        let cases = |m: &Self| m.kind(m.part(v, 1)) == Kind::Cases && m.aux(m.part(v, 1)) == f.0;
        let closed = v.flags() & (OPEN | ATOMS | META) == 0;
        let cube = self.cube_levels(cx).next().is_some_and(|l| l >= from);
        let d = r.src + (1 << 20);
        let dead = own || all != Val::TOP && self.entails(all, Val::BOT);
        let each = |&kid| self.runs_of_lets(kid) - u64::from(is_let(t) && is_let(kid));
        let elim = if self.kind_of(v) == Some(Kind::App) {
        let entry = |which, all: Run<'h>| {
        let env = self.list_number(r.env) | held;
        let f = self.shift(f, n);
        let f = self.to_call(f);
        let face = self.cof_eq(p.get(0), Val::ZERO);
        let face = self.face_of(name);
        let fields = self.force(record);
        let first = !std::mem::replace(&mut self.audit.finishing, true);
        let first = [from, to, line, t];
        let first = [from, to, ty, self.read_at(r, p.get(3), p.get(2), d)?];
        let first = self.type_text(alike[0].0);
        let first = Val(known & !1);
        let folded = v.waits() && self.principal_of(v).tag() == Tag::Call;
        let folds = r.occurs.is_some() || self.reading.folds && r.stamp == 0;
        let folds = std::mem::replace(&mut self.reading.folds, false);
        let free = self.reading.faces.is_empty() || x.flags() & ATOMS == 0;
        let from = self.count(self.common(self.cut(r.env, r.prefix), at));
        let from = self.count(self.common(self.cut(r.env, r.prefix), at.list));
        let from = self.reading.stack.len();
        let from = self.reading.stack.len();
        let from = self.reading.stack.len();
        let from = self.reading.stack.len();
        let from = |m: &Self, list| m.count(m.common(r.env, list));
        let front = self.reading.anywhere.get([key[0], key[1], key[2] - 1]);
        let given = match Lenv::of(self.part(cases, 0)).levels() {
        let good = kept != 0 && (kept >> 33 == 0 || kept >> 33 == u64::from(self.blanks.moves + 1));
        let head = self.read_back(r, below, d)?;
        let held = match r.occurs {
        let held = u64::from(at.lv.held().0) << 32;
        let held = u64::from(r.home.held().0) << 32;
        let here = self.turned(by_levels, d, BOUND);
        let holds = |it: Val| {
        let home = self.row(id).cx;
        let id = self.solved_by(v)?;
        let inside = terms.children(t).iter().map(each).max().unwrap_or(0);
        let is =
        let is = n > 0 && n <= r.prefix.min(self.count(r.lets));
        let is_let = |m: &Self, l| m.entry_at(cx, l) == Entry::Let;
        let is_let = |t| matches!(terms.node(t), Node::Let(..));
        let is_zero = matches!(terms.node(t), Node::Con(c, []) if c == zero);
        let k = (self.reading.binders.len() - base) as u32;
        let kept = if cfg!(antt_plain_way) {
        let kept = self.kept(Ok(t)) | now;
        let kept = self.reading.anywhere.get(key);
        let kept = self.reading.faces.is_empty()
        let kept = self.reading.finished.get(key);
        let key = [
        let key = [self.cut(cx.env.list, last + 1).0];
        let key = [t.0.into(), u64::from(by) << 32 | u64::from(under)];
        let key = [t.0.into(), u64::from(by) << 32 | u64::from(under)];
        let key = [t.0.into(), u64::from(d) << 32 | u64::from(under)];
        let key = [t.0.into(), u64::MAX - 1];
        let key = [t.0.into(), u64::MAX];
        let key = [u64::from(t.0) << 32 | u64::from(under)];
        let key = match terms.loose(t) {
        let known = self.reading.by(b).get([v.0, a, b]);
        let known = self.reading.within.get([v.0]);
        let l = if shown { self.level_of_atom(l) } else { l };
        let l = self.solved_level(l);
        let last = cx
        let later = self.blanks.hidden && flags & META != 0;
        let lazy = v.tag() == Tag::Cell && matches!(self.view(v), View::Lazy);
        let left = u64::from(!r.calls) | u64::from(self.leaves_matches) << 1;
        let Lent(m, binders) = &mut Lent(self, binders);
        let lets = (v.tag() == Tag::Ne && cx.lets != Val::NONE).then(|| self.count(cx.lets));
        let line = if let Kind::TCoe | Kind::StuckTCoe = kind {
        let listed = self.terms.flags(t) & crate::term::FUZZY == 0;
        let lists = [
        let lost = pruned.and_then(|it| it.dead().iter().rfind(|&&l| l < n).copied());
        let make = |m: &mut Self, s| {
        let may_stay = !terms.hole(t) && levels && (!r.closed_too || terms.children(t).is_empty());
        let more = self.reading.binders[base..].to_vec();
        let moved = anywhere.and_then(|key| self.read_elsewhere(r, key, d));
        let moved = BitSet::from_iter(all.filter(moves).map(|ix| ix as usize));
        let moved = match same {
        let moved = |m: &mut Self, all: &[(Option<Tm>, u32)], under: u32, t| {
        let moves = |&ix: &u32| {
        let much = self.reading.folds && self.reading.readings() >= crate::share::MUCH;
        let mut all = [Tm(0); N];
        let mut all = Vec::from_iter((0..params).rev().map(|x| self.held_at(cases, x)));
        let mut done = self.reading.spare.pop().unwrap_or_default();
        let mut flags = (more.iter()).fold(at.list.flags(), |all, x| all | x.flags());
        let mut found = None;
        let mut given = indices.iter().chain([on]).chain(rest.iter());
        let mut it = Sent::default();
        let mut of = v;
        let mut on = subject.filter(|&on| !self.to_call(on).neutral());
        let mut outer = self.free(t, false).filter_map(|x| x.checked_sub(k));
        let mut r = Ren::own(cx);
        let mut todo = vec![(whole, 0)];
        let mut ty = self.def_type(d, lv);
        let mut written = match self.terms.rooted(t) {
        let n = binders.len() as u32;
        let n = self.reading.lets.get([v.0]) as u32;
        let named = BitSet::from_iter((0..args.len()).filter(|&k| self.offends(r, args.get(k), d)));
        let named = then - self.terms.least(t).min(then);
        let names = self.tube_names(p.from(4));
        let new = (self.terms.build(&mut self.lasting)).remake(t, &self.reading.stack[from..]);
        let new = f(self, t, under).unwrap_or_else(|| {
        let new = if let Node::Blank(_) = self.node(t) {
        let new = match terms.node(t) {
        let new = read.unwrap_or_else(|stop| self.has_no_term(stop));
        let new = self.fill_in(&Ren::own(cx), t, 0, false);
        let new = self.folded_reading(&Ren::bare(cx), v, ty);
        let new = self.of_stack(from, |out, kids| out.remake(t, kids));
        let new = self.of_stack(from, |out, kids| out.remake(t, kids));
        let new = self.peek(v);
        let new = self.rewritten(t, 0, stays, f, &mut done);
        let new = self.zonk(cx, t);
        let next = match self.kind_of(v) {
        let next = |&at: &u32| Some(self.reading.ways[at as usize].1).filter(|&at| at != u32::MAX);
        let node = match (self.view(v), self.view(ty)) {
        let node = match kind {
        let node = match self.view(ty) {
        let node = match self.view(v) {
        let node = match view {
        let Node::Lam(binder @ (Binder::Term | Binder::Dim | Binder::Cof), body) = self.node(t)
        let Node::Let(_, _, inner) = terms.node(inner) else {
        let Node::Rec(labels, fields) = terms.node(t) else {
        let now = (1 + u64::from(cases.meta()) * u64::from(self.blanks.moves)) << 1;
        let now = (u64::from(self.blanks.moves + 1) << 33) * u64::from(tried);
        let now = if open { self.blanks.moves + 1 } else { 0 };
        let now = self.open_to_read(v);
        let now = u64::from(now) << 2 | 2;
        let now = u64::from(self.blanks.moves + 1) << 33;
        let of = match self.as_variable(r, whole) {
        let of = match self.node(t) {
        let of = std::mem::replace(&mut self.reading.of, Val::NONE);
        let on = if self.kind(v) == Kind::App {
        let on = self.on_its_head_form(self.part(v, 0));
        let on = |m: &mut Self, head: Tm, rest: &[Tm]| {
        let one = clauses.len() == 1;
        let one = |(k, x)| match self.read_back(r, x, d) {
        let opens = free && !self.keeps_its_type(x) && self.as_applied(x).is_none();
        let outer = std::mem::replace(&mut self.reading.leaned, usize::MAX);
        let outer = std::mem::replace(&mut self.reading.leaned, usize::MAX);
        let outer = std::mem::replace(&mut self.reading.names_stay, true);
        let outermost = (self.terms.loose(t) - 1 - k) as usize;
        let own = at.list == r.env && to == r.prefix && r.src == r.dst && r.takes_texts();
        let own = matches!(self.reading.faces.last(), Some(Face::Known(Val::BOT)));
        let own = own && self.count(at.list) == to && !(self.reading.afresh && self.terms.hole(t));
        let own = r.stamp == 0 && renamed;
        let own = self.are_themselves(at.lv.levels());
        let own = self.are_themselves(at.lv.levels());
        let own = self.reading.leaned;
        let own = || {
        let pi = self.force(ty);
        let principal = match terms.node(t) {
        let pruned = (r.occurs.map(|id| self.row(id))).filter(|it| is && it.pruned != 0);
        let r = Ren::bare(cx);
        let read = match much {
        let read = match self.is_dead() {
        let read = match v.neutral() {
        let read = self.on_face(face, |m| match m.kind(u) {
        let read = self.or_opened(r, v, stop, d + k);
        let read = self.put_in(r, at, (same, own), self.reading.binders.len(), t, d);
        let read = self.read_at(r, v, ty, r.src);
        let read = self.read_text(&r, cx.env, t, cx.depth);
        let renamed = b & !LETTER != 0;
        let rest = &self.terms.children(t)[1..];
        let rest = (self.leaned, self.but);
        let rigid = r.opens_all || self.flexible(stop).is_none();
        let same = self.unmoved(r, at, body, 1, d);
        let same = self.unmoved(r, at, t, 0, d);
        let seen = r.occurs.is_some() && self.includes(held, face);
        let shared = self.count(self.common(self.cut(r.env, r.prefix), at));
        let shared = shared.min(self.count(self.common(r.home.born, self.row(id).cx.born)));
        let shared = terms.weight(t) > SHARED;
        let shown = all && l >= OPENED && r.extra.get(l).is_none();
        let solved = self.solution(id).map(|v| self.open(v));
        let Some(&(name, star)) = self.reading.sealed.get(&d) else {
        let Some(x) = self.shown_head(r, at, k, f) else {
        let start = |m: &mut Self, _| m.app(p.get(2), p.get(0));
        let stays = |m: &mut Self| match (same, terms.exact_mask(t)) {
        let stop = match self.read_back(r, v, d) {
        let subject = (self.reading.faces.is_empty().then(|| self.subject_of(v))).flatten();
        let t = make(
        let t = read.unwrap_or_else(|stop| self.has_no_term(stop));
        let t = self.as_computed(t);
        let t = self.as_computed(t);
        let t = self.folded_reading(&Ren::own(cx), v, ty);
        let t = self.put_in(r, at, (same, own), base, body, d);
        let t = self.read_back(r, v, r.src)?;
        let t = self.read_each(r, p.from(3).to(1), d, &start)?[0];
        let t = self.recalled(kept)?.ok()?;
        let tables = self.values.words() + self.texts.words() + self.moved.words();
        let tables = tables + self.finished.words() + self.within.words() + self.anywhere.words();
        let tables = tables + self.turned.words() + self.once.words() + self.offending.words();
        let taken = r.extra.0.any(|&l, _| l < cx.depth);
        let takes = |m: &mut Self| m.takes_these(d, there, &all[..params as usize], told, depth);
        let terms = self.terms;
        let terms = self.terms;
        let terms = self.terms;
        let terms = self.terms;
        let text = (self.kind(cases) == Kind::Cases).then(|| self.text_in(cases))?;
        let there = Lenv::new(lv.levels(), held);
        let to = (r.below(l, d)).filter(|_| !self.is_hidden(r, v, l))?;
        let to = r.depth(d);
        let tube = |k| {
        let tubes = self.read_tubes(r, p.from(4), d)?;
        let ty = match self.kind_of(v) {
        let ty = self.force(ty);
        let ty = self.force(ty);
        let ty = self.type_of(v);
        let typed = self.tells_its_type(v)
        let u = self.to_call(u);
        let under = self.terms.innermost_named(t, under).min(BOUND);
        let under = self.terms.innermost_named(t, under);
        let unread = |&(_, x): &(u32, Val)| x != Val::DEAD && self.read_back(r, x, d).is_err();
        let v = if v.tag() == Tag::Cell {
        let v = self.open(v);
        let v = self.under_binders(at, base, t, false);
        let View::Elim(_, on, cases, indices) = self.view(elim) else {
        let View::Elim(sort, _, cases, _) = self.view(on) else {
        let way = self.reading.ways.len() as u32 - 1;
        let way = self.reading.ways.len() as u32 - 1;
        let way = Vec::from_iter(self.path(stop).map(|v| self.kind_of(v).ok_or(v.as_imm())));
        let ways =
        let ways = ways | (self.calls as usize) << 5;
        let ways = ways | usize::from(self.names_stay) << 3 | usize::from(self.again) << 4;
        let whole = (self.terms.lams(t).0 > 0).then(|| self.whole_of(t)?);
        let whole = |terms: &Terms, t, _| !terms.hole(t);
        let x = match self.node(f) {
        let xs = Vec::from_iter((0..n).rev().map(|k| self.out().var(k)));
        lined: &mut Map<(Val, u32), u32>,
        loop {
        loop {
        loop {
        ls.stand_for_themselves() || {
        make: &dyn Fn(&mut Self, Subst) -> Val,
        match (self.node(t), self.node(head)) {
        match depth >> 32 & 3 {
        match kind {
        match lazy {
        match of {
        match read {
        match read {
        match self.as_variable(r, v) {
        match self.kind(v) {
        match self.kind_of(x) {
        match self.node(i) {
        match self.read_frame(r, v, d) {
        match self.reading.offending.get(key) {
        match self.view(ty) {
        moved.as_word().map(Same::But).unwrap_or_else(|| {
        mut f: impl FnMut(&mut Self, Tm, u32) -> Option<Tm>,
        mut t: Tm,
        new
        new
        new
        new
        new
        new
        new
        new
        new
        new
        next
        Ok([i, a, b, self.read_partial(r, face, p.get(3), d)?])
        Ok(all)
        Ok(base)
        Ok(base)
        Ok(new)
        Ok(self.node_at(id, shared, depth, &all))
        Ok(self.of_stack(base, |out, args| out.app(head, args)))
        Ok(self.of_stack(base, |out, more| {
        Ok(self.out().mk(node))
        Ok(self.out().mk(node))
        Ok(self.out().mk(node))
        Ok(self.out().mk(node))
        Ok(self.out().mk(node))
        Ok(self.out().mk(Node::Sys(&rows)))
        Ok(self.out().named(Node::HCom(first, &tubes), &names))
        Ok(t)
        open: bool,
        outer.any(|x| self.offends(r, self.at_index(at, x), d))
        own >= self.reading.faces.len()
        panic!(
        PI if k == 1 && terms.tag(kids[0]) == PRFTYPE => (terms.children(kids[0])[0], false, 0),
        PRFTYPE | LAMP if k == 0 => false,
        r.calls.then_some(())?;
        r.extra.0.insert(l, (to, binder)).map(|it| it.0)
        r.occurs
        r.occurs.is_none_or(|it| {
        r: &Ren,
        r: &Ren,
        r: &Ren,
        r: &Ren,
        r: &Ren,
        r: &Ren,
        r: &Ren,
        read
        read
        read
        read
        read.map_err(|stop| self.through(Val::STAR, stop, None))
        Ren {
        Ren {
        run: Run<'h>,
        self.0.get(&l).map(|it| it.0)
        self.0.insert(l, (to, None)).map(|it| it.0)
        self.0.remove(&l).map(|it| it.0)
        self.0.retain(|_, it| f(it.0));
        self.anywhere.clear();
        self.as_variable(r, x).is_none().then_some(())?;
        self.audit(
        self.audit("a finished term", cx.depth, Val::NONE, both, &[new, t]);
        self.audit_reading("a folded reading", r, t, [v, ty]);
        self.audit_reading("a reading", r, t, [v, Val::NONE]);
        self.binders.shrink_to(FEW);
        self.binders.truncate(binders);
        self.by_eta(cx, t, ty)
        self.cut_to(at);
        self.cut_to(Mark::default());
        self.deeper();
        self.deeper();
        self.deeper();
        self.deeper();
        self.deeper();
        self.deeper();
        self.deeper();
        self.deeper();
        self.deeper();
        self.deeper();
        self.deeper();
        self.deeper();
        self.deeper();
        self.deeper();
        self.deeper();
        self.deeper();
        self.element_for(r, v, ty, d)
        self.faces.shrink_to(FEW);
        self.faces.truncate(faces);
        self.finished.clear();
        self.floor = floor;
        self.forget_texts();
        self.fronts.clear();
        self.functions.clear();
        self.guards.clear();
        self.has_read(same);
        self.has_read(same);
        self.home
        self.is_clear(r, v)
        self.is_frame(v)
        self.lets.clear();
        self.level(l)
        self.listed = 0;
        self.local = self.local.wrapping_add(is.into());
        self.meter.enters();
        self.meter.leaves();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.walk(1);
        self.meter.walk(lets.unwrap_or(0).into());
        self.moved.clear();
        self.moved_out(t, by, under)
        self.moving.truncate(len);
        self.names_open(None, v);
        self.offending.clear();
        self.offends(&r, v, cx.depth)
        self.offends_once([v.0, r.stamp.into()], v.meta(), |m| {
        self.on_face(face, |m| m.under_faces(r, (d, !0), &make))
        self.once = BitSet::NONE;
        self.opened.clear();
        self.out().lam(x, binder, body)
        self.out().mk(Node::Type(l))
        self.over.clear();
        self.over.truncate(over);
        self.parts.clear();
        self.quote_at(cx, v, Val::NONE)
        self.read_place(r, id, at, d)
        self.read_under(r, line, Val::dim(d), d)
        self.reading.afresh = afresh;
        self.reading.again = inside;
        self.reading.again |= again;
        self.reading.anywhere.clear();
        self.reading.binders.push(x);
        self.reading.binders.truncate(base);
        self.reading.cut_to(before);
        self.reading.cut_to(before);
        self.reading.ends
        self.reading.faces.pop();
        self.reading.faces.push(Face::Known(face));
        self.reading.finished.put(key, kept);
        self.reading.is_local(kept >= LOCAL);
        self.reading.is_local(subject.is_some());
        self.reading.is_local(true);
        self.reading.is_local(true);
        self.reading.is_local(v.flags() & ATOMS != 0);
        self.reading.is_local(why != Why::Untyped);
        self.reading.leaned = own.min(outer);
        self.reading.leaned = self.reading.leaned.min(first);
        self.reading.lets.get([v.0]) != 0
        self.reading.lets.get([v.0]) == n.into()
        self.reading.local != since || !self.reading.faces.is_empty() || later
        self.reading.moved.put(key, all + 1);
        self.reading.moved.put(key, new.0.into());
        self.reading.moved.put(key, new.0.into());
        self.reading.names_stay = outer;
        self.reading.of = if v.tag() == Tag::Con { ty } else { Val::NONE };
        self.reading.of = of;
        self.reading.opened.insert(d);
        self.reading.shows = true;
        self.reading.spare.push(done);
        self.reading.stack.truncate(base);
        self.reading.stack.truncate(from);
        self.reading.stamps
        self.reading.stamps += 1;
        self.reading.texts.clear();
        self.reading.tried += u32::from(kept >> 33 != 0);
        self.reading.turned.put(back, by_levels.0.into());
        self.reading.turned.put(key, new.0.into());
        self.reading.values.clear();
        self.reading.ways.push((v, stop.way, stop.why, blank));
        self.reading.ways.push((what, u32::MAX, why, blank));
        self.reading.ways[stop.way as usize].3
        self.reading.wholes.get(&record).copied()
        self.reading.wholes.insert(fields, whole);
        self.renamed.clear();
        self.replay(v, on)
        self.rewrite_but(t, whole, &mut |m, t, under| match m.node(t) {
        self.rewrite_but(t, |_, _, _| false, f)
        self.sealed.clear();
        self.seen.shrink_to(FEW);
        self.shows = false;
        self.solutions.clear();
        self.sp = mark;
        self.stack.shrink_to(FEW);
        self.stack.truncate(stack);
        self.stamps = 0;
        self.strictly.clear();
        self.substitute(body, &|_, x| with[with.len() - 1 - x as usize])
        self.taken.clear();
        self.terms.hole(t)
        self.terms.hole(t) || self.is_heavy(t)
        self.terms.weight(t) > SHARED
        self.texts.clear();
        self.turned.clear();
        self.under_faces(r, (d + k, flags), &|m, s| {
        self.under_faces(r, (d, v.flags()), &|m, s| match m.subst(v, s) {
        self.values.clear();
        self.values.len()
        self.ways.clear();
        self.ways.shrink_to(FEW);
        self.wholes.clear();
        self.within.clear();
        Some((self.part(v, 0), self.parts(v).from(1))).filter(|it| self.keeps_its_type(it.0))
        Some(found)
        Some(front)
        Some(here)
        Some(id) == r.occurs
        Some(if x.tag() == Tag::Cell && opens {
        Some(label.map_or(of, |it| self.out().mk(Node::Proj(of, it))))
        Some(self.below(elim))
        Some(self.call_value(name, there, &all[star.into()..]))
        Some(self.node_at(id, home.depth, r.depth(d), &[]))
        Some(self.of_stack(from, |out, kids| out.remake(t, kids)))
        Some(t)
        stays: Stays,
        std::iter::successors(Some(stop.way), next).map(|at| self.reading.ways[at as usize].0)
        std::mem::take(&mut self.reading.dimensions)
        std::mem::take(&mut self.reading.guards)
        Stop { way, ..stop }
        Stop { why, way }
        struct Lent<'a, 'h>(&'a mut Machine<'h>, Vec<Val>);
        SUBTY if k == 2 => (kids[1], false, 0),
        SYS if k % 2 == 1 => (kids[k - 1], false, 0),
        SYS if k.is_multiple_of(2) => false,
        t
        t
        t
        t: Tm,
        t: Tm,
        t: Tm,
        tables + self.lets.words() + 3 * self.ways.len()
        ty = Val::NONE;
        ty: &dyn Fn(&mut Self, usize) -> Val,
        ty: &dyn Fn(&mut Self, usize) -> Val,
        u32::try_from(at)
        under: u32,
        v: Val,
        v: Val,
        Vec::from_iter(self.0.sorted().into_iter().map(|it| (*it.0, it.1.0)))
        VIN if k == 4 => (kids[0], true, 0),
        VTY | VPROJ | VIN if k == 0 => true,
        VTY | VPROJ | VIN if matches!(k, 1 | 3) => (kids[0], true, 0),
        while let Node::Let(ty, x, rest) = self.node(t) {
        while let Node::Pi(dom, cod) = self.node(ty) {
        while let Some((of, deep)) = todo.pop() {
        while of.tag() == Tag::Ne && self.kind(of) == Kind::Proj {
        while self.is_frame(v) && self.kind(v) != Kind::Elim {
        whole.flatten().unwrap_or(t)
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
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if let Some(to) = self.extra.get(l) {
        } else {
        } else {
        } else {
        } else {
        } else {
        } else {
        } else {
        } else {
        } else {
        } else {
        } else {
        } else {
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        }))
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
    #[inline(never)]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    ) -> bool {
    ) -> Option<Tm> {
    ) -> Option<u32> {
    ) -> Option<Val> {
    ) -> Read {
    ) -> Read {
    ) -> Read {
    ) -> Result<usize, Stop> {
    ) -> Result<Vec<Tm>, Stop> {
    ) -> Tm {
    /// [i, A, B, e]
    /// `flags`: of what it is made from.
    /// `last`: the last level that is dead below the let whose value this is.
    /// `t` is under the variables that `binders` holds from `base` on, then under `at`. `own`: its levels are themselves.
    /// `tried`: it rests on what a trial has made, and may be given up with that.
    /// `Way::Normal` computes nothing that is closed, and coercions and compositions in data types, or where a function or record is taken apart
    /// `λ x̄. f x̄`, over the binders that the type writes.
    /// A blank for the value of a let, if it has none and is none.
    /// a blank that guards a value
    /// A blank's node at this environment.
    /// A body whose free variables are all given, the outermost first.
    /// A call whose arguments have no reading is opened, as long as `Machine::openings` lasts. What it drops is not read, and
    /// A coercion or composition in what is no data type, nor a function or record that is taken apart.
    /// a context's own text is read there
    /// a dimension that has no place is noted, and the reading goes on: `Machine::dimensions_met`
    /// A function, under one more variable `x`.
    /// A let whose value was the blank `head` has the value `v` now.
    /// A level is written as a variable from twice `BOUND` on.
    /// A neutral whose parts have no reading.
    /// A number for a new renaming; also after a change to one.
    /// A reading that names a blank, and a failure, hold until something is solved.
    /// A solution as a comparison by η writes it: its leading binders are called x, a type that was written on one is not
    /// A solution by its term, or by its blank if it is large, where the blank's context is a part of the one that is read from.
    /// A solution with this text is written by its blank as long as that may be.
    /// A term of depth `d` with its variables past the innermost `under` turned from indices into levels, or back.
    /// A term of depth `from` at depth `to`, each level going to what `f` gives. Where it gives none, only a blank may stand
    /// A term of this context with all that has been solved put in.
    /// A term of this context with no let named, and what takes a solved blank apart computed.
    /// A term of this context with the values of the lets that it names.
    /// A text in an environment, with nothing computed that need not be.
    /// a value that has no term without its type
    /// a value, the link further in, why, and an open blank whose solution may take the offense away
    /// a variable of any class that the renaming does not take
    /// After an unwinding.
    /// also where the offense lies under an open blank
    /// An eliminator at the cases of a function, as the call of that function: of those that are written alike, the earliest
    /// an eliminator that a function's call has left is written as the call
    /// An open blank. What its environment has in common with the context is not written.
    /// As `open`, but a solution away from its context stays.
    /// As it stands, it names a variable that the renaming does not take, the blank that is solved, or a guard that bars the way.
    /// at the variable, and does not read it.
    /// At this level the context that is read from has something else than `v`: a let's value, what a face has fixed, another binder's
    /// Between readings: what was found under earlier renamings need not be kept.
    /// but for what is closed
    /// but those at this place of `Reading::moving`
    /// by the definitions that hold their bodies, the sealed names that were opened, and whether those take a proof
    /// by their places in the heap, the values that were read so
    /// by value, renaming and depth
    /// copied, and the record of a variable's fields is the variable, if that has the type `ty` as it is written.
    /// cube, and `STAR` for a face; the last is what offends.
    /// definitions stay folded, and all else is computed
    /// elsewhere the children are gone into. A part is asked for once. Blanks are met written out at all their entries.
    /// fields of variables that count as variables, with the level that they become
    /// for each binder over the part that is being filled in: whether it is a let, and a name for those so far
    /// from it.
    /// From now on terms are read for a person (`Reading::shows`).
    /// From now on this variable, and no other of its level, goes to that level. Gives where it went before.
    /// how many folded calls the value in hand is an argument of
    /// How many more calls readings may open.
    /// How many of the context's first entries give all that it holds. A solution holds only what its place gives, so none is gone
    /// How many readings of values are remembered.
    /// How many runs of lets stand in one another.
    /// how often a blank was found at the end of a path
    /// how often a finished term has met a blank that may yet be given up
    /// how often a reading met what is written otherwise in another place
    /// In 32 bits; 0 of the empty one.
    /// into, and the answer holds wherever these entries are the first.
    /// It holds a variable that is not the context's. A yes may say too much.
    /// It is the value of the `n`th entry of a context.
    /// Its cases are not written as its call.
    /// its lets, as `Cx::lets`: below `prefix` their values are written as their variables
    /// levels from `src` on are bound in the reading, and become those from `dst` on
    /// lists of types that were found to be of the same variables
    /// No call is computed and nothing is written. A yes may say too much.
    /// No face around what was just read was put into it. `outer`: what was noted before.
    /// no let is named: a blank stands for the value of a large one until the term is finished
    /// no opening was left
    /// no text with a blank is taken as it stands
    /// Notes the cases that the body of a function binds under its parameters.
    /// Of `λ x̄. f x̄`, with f a variable or a field of one: f.
    /// Of a blank in its own context: the level from which on the renaming takes none of its variables, which are terms.
    /// Of a function that keeps its type, at arguments: the two.
    /// Of a run of lets.
    /// Of a solution: it names neither the blank that is solved nor a guard.
    /// of a value, first entries of a context that give all that it holds
    /// Of an eliminator that waits, at arguments or none: what it stands on.
    /// of wide texts that are being read, the variables around them that do not read as themselves
    /// One field of one variable, wherever the two values lie.
    /// one of them is being read again
    /// other levels, with what they become
    /// records, each with the variable or field of one that it is by η
    /// Sends the variable that the renaming's environment has at level `l`, or any variable of that level if it has none. Gives where it
    /// so are those of `term_for`
    /// solved blanks are written as blanks (share.rs); the blanks by their solutions, but for the one in hand
    /// Some arguments of the call offend, and its body looks at none of them. (Out of line: a limit that unwinds through readings
    /// stops at each frame that has something to drop.)
    /// Such a blank stands in the text.
    /// Terms are read for a reader: closed lets keep their names, and what a let has come to, and the fields of its record, are written
    /// Texts of different items are different nodes. A no may be wrong.
    /// that takes what the cases hold.
    /// The arguments of `v`, an application or a constant at arguments, after its head.
    /// the blank that is being solved
    /// the blank that is being solved
    /// The blank whose solution the value is, if it was made in this context.
    /// The blank's solution is written so, if it is neutral.
    /// The conjunction of the faces under which the reading stands, and the first that does not hold.
    /// The context for which it was made.
    /// the context whose lets these are; `lets` may be a part of them
    /// The context's own texts read as themselves.
    /// the definitions whose calls `Way::Normal` computes too
    /// The depth of the term where that of the values is `d`.
    /// The entries of the context that is read from, as far as they are below this level.
    /// The faces around cannot hold: what stands there is the empty system.
    /// the faces under which the text in hand stands, and the first of them that was put into a value
    /// The frames, on the head form of what they stand on.
    /// The function takes these arguments, as far as they tell their types, and its faces hold; with `all`, each has to tell.
    /// the functions that this task has opened, with their bodies, by the cases that these bind
    /// the guards at which the reading stops; none: at all. The others are noted: `Machine::guards_met`.
    /// The guards that readings have gone past since the last call.
    /// The head of a reference or a declared constant at arguments.
    /// the innermost call that has been put for cases, and is being read
    /// The innermost open blank on the way in whose environment the offense lies, or on which a value there is stuck.
    /// The kernel infers its type.
    /// The level at which a variable is written, if it is.
    /// The level of the let whose value it is, or of the field that it is.
    /// The levels of an open blank's context whose entries in its value `v` have no reading.
    /// The list is the first parameters in order.
    /// the number of this way of reading, if what it finds holds in each context that begins with the variables that are named; else 0
    /// The parts of a let's value, as far as it is computed.
    /// The reading of a value of this context.
    /// The record, which may keep its type, is `whole` by η, and is read so from now on.
    /// The renaming that writes a context's values in that context.
    /// the renaming's number in the tables (no binder's): `Machine::stamp`, or 0 of a context's own
    /// The same as `offends` of a text under `k` variables beyond those of `at`.
    /// The same but for the parts of which `stays` holds.
    /// The same for a term that is to hold wherever the bound variables are given.
    /// The same former over what `f` makes of each child and the number of variables that it stands under.
    /// The same of a value that is no solution yet: it may hold the blank where its texts do not look.
    /// The same of an application whose child at `place` has no reading. If its value has those parts, they are not read again.
    /// The same where large solutions are left as their blanks.
    /// The same where the reading has bound the levels from `src` to `d`.
    /// The same where the type is in hand, which a few values need.
    /// The same, but for what `term_for` has named.
    /// The same, where the innermost `under` variables stay innermost.
    /// The spine, with what its root makes reducible reduced.
    /// the stamps for `names_what_is_dead`, by the entries up to the last that is dead
    /// The term of this depth with each blank sharing the variables at which it is written out.
    /// The term under `by` more variables.
    /// The term with what `f` gives, where it gives something, for each part and the number of variables bound over it;
    /// The term, or what it comes to if it eliminates a bare introduction, as putting a term for its head may make it.
    /// the text outlives the trial in hand, so that it takes none of the trial's blanks for a value
    /// The text, under `k` more binders, names none of those that move.
    /// the type of the value that is read next, if that is in hand
    /// The value as a term, by its type where it has no reading without.
    /// The value of a variable, or of a field of a record that one holds, unless it has a name.
    /// The value of the let that has come to what is stuck, which is read as its name.
    /// The value of the variable that the text applies or projects shows what it is: the text computes.
    /// The value that `make` gives under the solution of the faces around; a system, if they have not one solution.
    /// The value, whose variables are below `d`, as a term.
    /// the values of lets, with their levels
    /// the values of the context that is read from; its variables below `prefix`, which is no more than `src`, stand for themselves
    /// The values that the reading went through, the outermost first: neutrals, calls, blanks, cofibrations, forms of the
    /// the values under renamings that have a stamp
    /// The values, read onto the stack.
    /// The variable that a node binds over a child, with no type.
    /// The variable, or field of one, that the term is up to η; none for a record with no field.
    /// the way to it: `Machine::path`
    /// those below are of a reading that waits for this one, or have been put into the value in hand
    /// those under `Ren::anywhere`, each with its depth, and then with the entries that it may name
    /// variable or a dead entry.
    /// went before.
    /// what `offends` found
    /// what `turned` has made of their parts
    /// What a value and its type come to on a face.
    /// What a value that waits comes to in one step.
    /// what does not offend is computed only where no call around may drop it.
    /// What is being read may be written otherwise in another place, or later.
    /// what names nothing that offends is not written: the term tells only that there is one
    /// What names the renaming, for a value or text with these flags.
    /// what offends at a type with one element is written as that element
    /// What the innermost rule that can fire makes of it, whatever has been computed of it before.
    /// What was read at another depth, or in another context with the variables that it names, as it is written here.
    /// What was read since the count was `since` may turn on its place, or on a type that is found later.
    /// What η makes of `v` at such a type.
    /// Where blanks are written for their solutions: the values, with the types of those that do not tell them.
    /// whether such a function takes what some cases hold
    /// Which of the variables around a text read as themselves.
    /// Without lets, but for those of large values or around many others, and with the literal for the zero of the bound sort.
    afresh: bool,
    again: bool,
    All,
    Binder, BlankId, Builder, DIM, LEVEL, Level, Levels, Name, Node, Terms, Tm, tag,
    binders: Vec<Val>,
    Bound,
    But(u64),
    ButMany(usize),
    calls: u32,
    dimensions: Vec<u32>,
    ends: u32,
    faces: Vec<Face>,
    finished: Exact<4>,
    floor: usize,
    fn are_themselves(&mut self, ls: Levels) -> bool {
    fn as_a_call_of(
    fn as_a_part(&mut self, r: &Ren, v: Val, d: u32) -> Option<Tm> {
    fn as_its_call(&mut self, r: &Ren, v: Val, depth: u32) -> Option<Val> {
    fn as_solution(&mut self, r: &Ren, v: Val, of: Val, d: u32) -> Option<Tm> {
    fn bars(&self, r: &Ren, id: BlankId) -> bool {
    fn below(&self, l: u32, d: u32) -> Option<u32> {
    fn by(&mut self, depth: u64) -> &mut Exact<3> {
    fn by_eta(&mut self, mut cx: Cx, t: Tm, mut ty: Val) -> Tm {
    fn by_its_parts(
    fn by_its_term(&mut self, r: &Ren, id: BlankId, d: u32) -> Option<Tm> {
    fn by_value(&mut self, r: &Ren, at: Scope, base: usize, t: Tm, d: u32) -> Read {
    fn computes(&mut self, r: &Ren, at: Scope, k: u32, f: Tm) -> bool {
    fn cut_moving_to(&mut self, len: usize) {
    fn depth(&self, d: u32) -> u32 {
    fn drops_what_offends(&mut self, r: &Ren, call: Val, d: u32) -> bool {
    fn element(&mut self, r: &Ren, v: Val, ty: Val, d: u32) -> Read {
    fn element_for(&mut self, r: &Ren, v: Val, ty: Val, d: u32) -> Option<Tm> {
    fn extend<T: IntoIterator<Item = (u32, u32)>>(&mut self, all: T) {
    fn faces_around(&mut self) -> (Val, usize) {
    fn from_iter<T: IntoIterator<Item = (u32, u32)>>(all: T) -> Sent {
    fn front_for(
    fn front_named(&self, r: &Ren, level: u32) -> u64 {
    fn goes_to(&self, r: &Ren, v: Val, l: u32, d: u32) -> Option<u32> {
    fn has_no_term(&self, stop: Stop) -> ! {
    fn has_read(&mut self, same: Same) {
    fn holds_anywhere(&mut self, outer: usize) -> bool {
    fn is_an_end(&self, at: Scope, k: u32, i: Tm) -> bool {
    fn is_barred(&mut self, r: &Ren, t: Tm) -> bool {
    fn is_dead(&mut self) -> bool {
    fn is_hidden(&self, r: &Ren, v: Val, l: u32) -> bool {
    fn is_local(&mut self, is: bool) {
    fn is_named_now(&self, call: Val) -> bool {
    fn is_read_at_home(&self, r: &Ren, home: Cx) -> bool {
    fn is_that_field(&self, mut a: Val, mut b: Val) -> bool {
    fn its_element(&mut self, r: &Ren, v: Val, d: u32) -> Option<Tm> {
    fn kept(&self, read: Read) -> u64 {
    fn key(&self, r: &Ren, flags: u64, d: u32) -> [u64; 2] {
    fn lets_put_in(&mut self, mut t: Tm) -> Tm {
    fn list_number(&self, list: Val) -> u64 {
    fn moved_out(&mut self, t: Tm, by: u32, under: u32) -> Tm {
    fn name_the_let(&mut self, cx: Cx, level: u32, v: Val) {
    fn names_none_that_moves(&mut self, same: Same, t: Tm, k: u32) -> bool {
    fn names_what_is_dead(&mut self, mut cx: Cx, last: u32, v: Val) -> bool {
    fn node_is_clear(&mut self, r: &Ren, id: BlankId) -> bool {
    fn of_stack(&mut self, base: usize, make: impl FnOnce(&mut Builder, &[Tm]) -> Tm) -> Tm {
    fn offends_once(
    fn on_face(&mut self, face: Val, read: impl FnOnce(&mut Self) -> Read) -> Read {
    fn one_rule(&mut self, v: Val) -> Val {
    fn one_tree(&mut self, a: Tm, b: Tm, seen: &mut Set<(Tm, Tm)>) -> bool {
    fn open_to_read(&mut self, v: Val) -> Val {
    fn or_opened(&mut self, r: &Ren, v: Val, stop: Stop, d: u32) -> Read {
    fn out_of_scope(&mut self, r: &Ren, v: Val, d: u32) -> Read {
    fn put_in(
    fn read_all<const N: usize>(&mut self, r: &Ren, vs: [Val; N], d: u32) -> Result<[Tm; N], Stop> {
    fn read_applied(&mut self, r: &Ren, head: Tm, args: Run<'h>, d: u32) -> Read {
    fn read_blank(&mut self, r: &Ren, v: Val, d: u32) -> Read {
    fn read_call(&mut self, r: &Ren, v: Val, head: Tm, args: Run<'h>, d: u32) -> Read {
    fn read_coercion(&mut self, r: &Ren, v: Val, d: u32) -> Read {
    fn read_composition(&mut self, r: &Ren, p: Run<'h>, d: u32) -> Read {
    fn read_each(
    fn read_elsewhere(&mut self, r: &Ren, key: [u64; 3], d: u32) -> Option<Tm> {
    fn read_frame(&mut self, r: &Ren, v: Val, d: u32) -> Read {
    fn read_line(&mut self, r: &Ren, line: Val, d: u32) -> Read {
    fn read_neutral(&mut self, r: &Ren, v: Val, d: u32) -> Read {
    fn read_next(&mut self, r: &Ren, v: Val, d: u32) -> Read {
    fn read_object(&mut self, r: &Ren, v: Val, view: View<'h>, d: u32) -> Read {
    fn read_once(&mut self, r: &Ren, v: Val, view: View<'h>, d: u32) -> Read {
    fn read_partial(&mut self, r: &Ren, face: Val, u: Val, d: u32) -> Read {
    fn read_place(&mut self, r: &Ren, id: BlankId, at: Val, d: u32) -> Read {
    fn read_run(&mut self, r: &Ren, run: Run<'h>, d: u32) -> Result<usize, Stop> {
    fn read_side(&mut self, r: &Ren, face: Val, both: [Val; 2], d: u32) -> Read {
    fn read_tubes(&mut self, r: &Ren, tubes: Run<'h>, d: u32) -> Result<Vec<[Tm; 2]>, Stop> {
    fn read_typed(
    fn read_under(&mut self, r: &Ren, f: Val, x: Val, d: u32) -> Read {
    fn read_v(&mut self, r: &Ren, p: Run<'h>, d: u32) -> Result<[Tm; 4], Stop> {
    fn recalled(&mut self, kept: u64) -> Option<Read> {
    fn rewrite_but(&mut self, t: Tm, stays: Stays, f: &mut Rewrites<'_, 'h>) -> Tm {
    fn rewritten(
    fn runs_of_lets(&mut self, t: Tm) -> u64 {
    fn shown_head(&mut self, r: &Ren, at: Scope, k: u32, f: Tm) -> Option<Val> {
    fn stays_put_off(&mut self, v: Val, eliminated: bool, d: u32) -> bool {
    fn stop(&mut self, why: Why, what: Val, blank: Option<BlankId>) -> Stop {
    fn subject_of(&mut self, v: Val) -> Option<Val> {
    fn takes_texts(&self) -> bool {
    fn takes_these(&mut self, d: DefId, lv: Lenv, args: &[Val], all: bool, depth: u32) -> bool {
    fn text_offends(&mut self, r: &Ren, at: Scope, k: u32, t: Tm, d: u32) -> bool {
    fn through(&mut self, v: Val, stop: Stop, blank: Option<BlankId>) -> Stop {
    fn turned(&mut self, t: Tm, d: u32, under: u32) -> Tm {
    fn under_binders(&mut self, at: Scope, base: usize, t: Tm, lazy: bool) -> Val {
    fn under_faces(
    fn universe_node(&mut self, l: Level) -> Tm {
    fn unmoved(&mut self, r: &Ren, at: Scope, t: Tm, under: u32, d: u32) -> Same {
    fn was_local(&self, since: u32, flags: u64) -> bool {
    fn whole_of(&mut self, t: Tm) -> Option<Option<Tm>> {
    functions: Map<Tm, Vec<(DefId, Tm)>>,
    Guard,
    guards: Vec<BlankId>,
    Inner,
    Known(Val),
    leaned: usize,
    let dimension = match of {
    let kids = terms.children(t);
    lets: Exact<1>,
    local: u32,
    moved: Exact<2>,
    moving: Vec<BitSet>,
    named: Option<Val>,
    None,
    Normal,
    Occurs,
    offending: Exact<2>,
    once: BitSet,
    opened: Set<DefId>,
    openings: u32,
    parts: Map<Val, (Val, Option<Name>)>,
    pub anywhere: u32,
    pub at_data: bool,
    pub bare: bool,
    pub bars: Option<Vec<BlankId>>,
    pub calls: bool,
    pub closed_too: bool,
    pub dst: u32,
    pub elements: bool,
    pub env: Val,
    pub extra: Sent,
    pub fields: Vec<(Val, u32)>,
    pub fn applied_all_the_way(&mut self, f: Tm, mut ty: Tm) -> Tm {
    pub fn as_computed(&mut self, t: Tm) -> Tm {
    pub fn as_found(&mut self, cx: Cx, t: Tm, ty: Val) -> Tm {
    pub fn as_its_let(&mut self, cx: Cx, v: Val) -> Val {
    pub fn bare(cx: Cx) -> Ren {
    pub fn constant_node(&mut self, v: Val) -> Tm {
    pub fn dimensions_met(&mut self) -> Vec<u32> {
    pub fn ends_read(&self) -> u32 {
    pub fn flexible(&self, stop: Stop) -> Option<BlankId> {
    pub fn forget_renamings(&mut self) {
    pub fn get(&self, l: u32) -> Option<u32> {
    pub fn guards_met(&mut self) -> Vec<BlankId> {
    pub fn home(&self) -> Cx {
    pub fn infers(&self, mut t: Tm) -> bool {
    pub fn instantiate(&mut self, body: Tm, with: &[Tm]) -> Tm {
    pub fn is_clear(&mut self, r: &Ren, v: Val) -> bool {
    pub fn is_eliminated(&self, mut v: Val) -> bool {
    pub fn is_heavy(&self, t: Tm) -> bool {
    pub fn is_shown_as(&mut self, record: Val, whole: Val) {
    pub fn lacks_all_from(&self, r: &Ren, v: Val) -> Option<u32> {
    pub fn level(&mut self, l: u32, to: u32) -> Option<u32> {
    pub fn level(&self, l: u32) -> Option<u32> {
    pub fn list_parts(&mut self, whole: Val) {
    pub fn may_be_kept(&mut self, r: &Ren, v: Val) -> bool {
    pub fn offends(&mut self, r: &Ren, v: Val, d: u32) -> bool {
    pub fn on_its_head_form(&mut self, v: Val) -> Val {
    pub fn openings(&mut self) -> &mut u32 {
    pub fn own(cx: Cx) -> Ren {
    pub fn path(&self, stop: Stop) -> impl Iterator<Item = Val> {
    pub fn quote(&mut self, cx: Cx, v: Val) -> Tm {
    pub fn quote_at(&mut self, cx: Cx, v: Val, ty: Val) -> Tm {
    pub fn read(&mut self, r: &Ren, v: Val) -> Read {
    pub fn read_at(&mut self, r: &Ren, v: Val, ty: Val, d: u32) -> Read {
    pub fn read_back(&mut self, r: &Ren, v: Val, d: u32) -> Read {
    pub fn read_text(&mut self, r: &Ren, at: Scope, t: Tm, d: u32) -> Read {
    pub fn read_to_show(&mut self) {
    pub fn reduced(&mut self, t: Tm) -> Tm {
    pub fn remove(&mut self, l: u32) -> Option<u32> {
    pub fn rename(&mut self, t: Tm, from: u32, to: u32, f: &dyn Fn(u32) -> Option<u32>) -> Tm {
    pub fn retain(&mut self, f: impl Fn(u32) -> bool) {
    pub fn rewrite(&mut self, t: Tm, f: &mut dyn FnMut(&mut Self, Tm, u32) -> Option<Tm>) -> Tm {
    pub fn send(&self, r: &mut Ren, x: Val, to: u32) -> Option<u32> {
    pub fn shared_again(&mut self, t: Tm, depth: u32) -> Tm {
    pub fn shift(&mut self, t: Tm, by: u32) -> Tm {
    pub fn shifted(&mut self, t: Tm, by: u32, under: u32) -> Tm {
    pub fn shortened(&mut self, t: Tm) -> Tm {
    pub fn shown_for(&self, record: Val) -> Option<Val> {
    pub fn sorted(&self) -> Vec<(u32, u32)> {
    pub fn stamp(&mut self) -> u32 {
    pub fn stays_open(&mut self, d: DefId) {
    pub fn tube_names(&mut self, tubes: Run<'h>) -> Vec<Name> {
    pub fn unread(&mut self, r: &Ren, v: Val) -> Vec<u32> {
    pub fn without_lets(&mut self, cx: Cx, t: Tm) -> Tm {
    pub fn zonk(&mut self, cx: Cx, t: Tm) -> Tm {
    pub fn zonk_but_names(&mut self, cx: Cx, t: Tm) -> Tm {
    pub home: Cx,
    pub lets: Val,
    pub notes: bool,
    pub occurs: Option<BlankId>,
    pub opens: bool,
    pub opens_all: bool,
    pub prefix: u32,
    pub src: u32,
    pub stamp: u32,
    pub through: Vec<DefId>,
    pub way: Way,
    pub why: Why,
    pub(crate) anywhere: Exact<3>,
    pub(crate) but: Val,
    pub(crate) fn as_applied(&self, v: Val) -> Option<(Val, Run<'h>)> {
    pub(crate) fn as_variable(&mut self, r: &Ren, v: Val) -> Option<u32> {
    pub(crate) fn bound_by(&mut self, t: Tm, level: u32) -> Val {
    pub(crate) fn cut_to(&mut self, (lists, [floor, ways], _, named): Mark) {
    pub(crate) fn finished(&mut self, key: [u64; 4]) -> Option<Tm> {
    pub(crate) fn folded_reading(&mut self, r: &Ren, v: Val, ty: Val) -> Tm {
    pub(crate) fn forget_texts(&mut self) {
    pub(crate) fn is_a_let(&self, v: Val) -> bool {
    pub(crate) fn is_large(&self, t: Tm) -> bool {
    pub(crate) fn is_let(&mut self, v: Val, level: u32) {
    pub(crate) fn is_the_let(&self, v: Val, n: u32) -> bool {
    pub(crate) fn keep_finished(&mut self, key: [u64; 4], t: Tm, tried: bool) {
    pub(crate) fn lasting_over(&mut self, t: Tm, mut f: impl FnMut(&mut Self, Tm) -> Tm) -> Tm {
    pub(crate) fn let_is_solved(&mut self, head: Val, v: Val) {
    pub(crate) fn mark(&self) -> Mark {
    pub(crate) fn may_recur(&mut self, d: DefId, body: Tm) {
    pub(crate) fn over_kids(
    pub(crate) fn read_afresh(&mut self, cx: Cx, t: Tm, ty: Val) -> Tm {
    pub(crate) fn readings(&self) -> usize {
    pub(crate) fn reset(&mut self) {
    pub(crate) fn stopped(&mut self, at: Mark) {
    pub(crate) fn strays(&mut self, cx: Cx, v: Val) -> bool {
    pub(crate) fn without_redex(&mut self, mut t: Tm) -> Tm {
    pub(crate) fn words(&self) -> usize {
    pub(crate) fn write_applied(&mut self, id: BlankId, ty: Tm) {
    pub(crate) folds: bool,
    pub(crate) fronts: Exact<2>,
    pub(crate) lasts: bool,
    pub(crate) listed: usize,
    pub(crate) memos: Vec<Exact<2>>,
    pub(crate) names_stay: bool,
    pub(crate) of: Val,
    pub(crate) over: Vec<(bool, u64)>,
    pub(crate) seen: Set<Tm>,
    pub(crate) solutions: Exact<1>,
    pub(crate) tried: u32,
    pub(crate) within: Exact<1>,
    renamed: Exact<3>,
    Scan,
    Scope,
    sealed: Map<DefId, (DefId, bool)>,
    shows: bool,
    Some(if dimension { Node::Zero } else { Node::Bot })
    Some(match terms.tag(t) {
    spare: Vec<Exact<1>>,
    stack: Vec<Tm>,
    stamps: u32,
    strictly: Exact<1>,
    taken: Exact<3>,
    Text(Scope, usize, usize, Tm, bool),
    texts: Exact<5>,
    turned: Exact<2>,
    Untyped,
    use tag::*;
    use tag::*;
    values: Exact<3>,
    way: u32,
    ways: Vec<(Val, u32, Why, Option<BlankId>)>,
    wholes: Map<Val, Val>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    };
#[derive(Clone)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq, Eq)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! environment. Closures are read by substitution into their texts, and text that does not move is used again.
//! Values back to terms, with calls left folded: the read-back, which under a renaming is also the inversion of a blank's
/// A cofibration, or its text under `binders` from one place to another; with the mark, the dimension that is 0.
/// From this weight on a text's reading is remembered.
/// How the variables of a value are written.
/// In a key: no eliminator is written as a call; matches are left as they stand.
/// In what is kept: it may be written otherwise at another depth.
/// Lets are put in around so many others at most: each moves all that stands in it.
/// No term that is written by levels is so deep.
/// Of the variables around a text, those that read as themselves.
/// Some closed node of the sort of child `k`, if that is a dimension or a cofibration.
/// The face under which child `k` stands, whether it is a dimension that is 0, and how many of the node's binders are over it.
/// The work that it may take to see that a function takes some values.
/// Where variables go, by their levels, with the binder whose variable is meant: see `Machine::send`.
/// Why a value has no reading.
const BOUND: u32 = 1 << 20;
const FAILED: u64 = 1 << 32;
const LETTER: u64 = 3 << 37;
const LOCAL: u64 = 1 << 63;
const NESTED_LETS: u64 = 16;
const SHARED: u8 = if crate::share::ALWAYS { 3 } else { 40 };
const TYPES: u64 = 1 << 12;
enum Face {
enum Same {
fn atom_at(of: u8, k: usize) -> Option<Node<'static>> {
impl Extend<(u32, u32)> for Sent {
impl FromIterator<(u32, u32)> for Sent {
impl Reading {
impl Ren {
impl Sent {
impl<'h> Machine<'h> {
pub enum Way {
pub enum Why {
pub fn face_over(terms: &Terms, t: Tm, k: usize) -> Option<(Tm, bool, usize)> {
pub struct Reading {
pub struct Ren {
pub struct Sent(Map<u32, (u32, Option<u32>)>);
pub struct Stop {
pub type Read = Result<Tm, Stop>;
pub(crate) type Mark = ([usize; 5], [usize; 2], (usize, Val), Option<Val>);
type Rewrites<'f, 'h> = dyn FnMut(&mut Machine<'h>, Tm, u32) -> Option<Tm> + 'f;
type Stays = fn(&Terms, Tm, u32) -> bool;
use crate::bitset::BitSet;
use crate::cof::Subst;
use crate::cube::FIELDS;
use crate::globals::{ConId, DataId, DefId, RecId};
use crate::hash::{Map, Set};
use crate::hold::Held as Holds;
use crate::limit::{Limit, limit};
use crate::machine::{Exact, FEW, Machine, OPENED, READ};
use crate::scope::{Cx, Entry, Scope};
use crate::term::{
use crate::value::*;
use crate::view::View;
}
}
}
}
}
}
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
