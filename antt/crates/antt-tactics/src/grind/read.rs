













































                        (ask.v, Is::Part),
                        (self.tc.m).data_value(d, con.sort, Lenv::NONE, &[])
                        ..ask.part(cases, Place::Is(last))
                        1,
                        [v, shown],
                        break;
                        cases: Some(sort),
                        false => [self.tc.m.mk_frame(Kind::App, 0, all.get(0), args); 2],
                        false if front == 1 => [self.tc.m.like(v, all.to(1 + k).iter()); 2],
                        Kind::Ext | Kind::RecTy | Kind::Sub | Kind::V | Kind::HComType
                        let (d, _, con, _) = self.tc.m.con_of(c);
                        None,
                        return [folded, v, last];
                        return Some(known);
                        s.terms.folded.insert(head, on);
                        self.tc.m.kind(v),
                        self.terms.counted = had;
                        true => [v, shown],
                    (ask.v, Is::Part),
                    (plan.parts.iter()).any(|it| self.tc.m.terms.var(it.text) == Some(x));
                    (v.tag(), s.view(v))
                    )));
                    );
                    ..ask.part(x, Place::Field(former, v, k))
                    .then(|| self.shorter(v));
                    // A former that lacks arguments is known by those that it has.
                    // Forcing puts the head form in place of what is applied, projected or matched, so the folded form is noted first.
                    1,
                    [v, shown],
                    _ => Code::RecTy,
                    _ => self.type_at(ask.v, place),
                    _ => unreachable!(),
                    all.push(self.read_at(v, Place::Left((closure, ty), call, x)));
                    antt_values::limit::limit(antt_values::Limit::Nesting)
                    Ask {
                    ask.part(a, Place::Is(ty)),
                    ask.part(b, Place::Is(ty)),
                    ask.told(on),
                    ask.told(ty),
                    break;
                    break;
                    continue;
                    continue;
                    done.push(n);
                    done.truncate(from);
                    f = self.node_of(Head::App, &[f, x], forms, Val::NONE);
                    false => (is, parts) = (Some(Head::Suc), vec![ask.told(fields.get(0))]),
                    false => Val::NONE,
                    Head::Con(c) if !typed => {
                    if head.neutral() {
                    if k < n {
                    if let Some(&known) = self.terms.read_typed.get(&(v, of_type)) {
                    if s.is_too_costly(v) {
                    let (former, args) = (m.constant_node(v), m.function(v).1);
                    let (ty, x) = (self.type_of(n), self.tc.m.out().var(x));
                    let args = all.from(1).to(k).iter();
                    let forms = match k == n {
                    let from = done.len() - it.parts;
                    let had = self.terms.counted;
                    let head = s.force(on);
                    let n = self.finish(&it, &done[from..]);
                    let next = s.tc.m.replay(v, head);
                    let places = Vec::from_iter((0..args.len() as u32).map(|x| m.out().var(x)));
                    m.out().app(former, &places)
                    None,
                    of_type = self.type_at(ask.v, place);
                    parts = arguments(v, args);
                    parts.extend(vars.into_iter().map(|x| ask.told(x)));
                    return None;
                    return self.unread(ask, place, work);
                    return self.unread(ask, place, work);
                    return Some(known);
                    row: ask.row + 1,
                    self.met.wants.deep_code = true;
                    self.met.wants.long_functions = self.terms.functions[0];
                    self.met.wants.long_functions = self.terms.functions[1];
                    self.terms.closures.entry(n).or_default().push((v, call));
                    self.terms.functions[0] = true;
                    self.terms.functions[1] = true;
                    self.terms.left.push(n);
                    self.terms.left_by.insert(v, last);
                    self.terms.type_met.entry(v).or_insert(ty);
                    Tag::Lam => Code::Lam,
                    Tag::Pi => Code::Pi,
                    text
                    todo.extend(types.then(|| self.tc.m.part(x, 0)));
                    true => return Some(self.numeral_term(&Int::ZERO)),
                    true => self.type_at(ask.v, place),
                    v = s.tc.m.open(next);
                    vars.push(x);
                    View::Con(c, fields) => (Head::Con(c), fields),
                    View::Rec(labels, fields) => (Head::Rec(labels), fields),
                    work.push(Work::Make(Begun::new(
                    work.push(Work::Read(ask.part(f, place)));
                    || matches!(
                    }
                    }
                    }
                    }
                    }
                    },
                    };
                (is, parts) = (Some(Head::Op(d)), arguments(v, args));
                (is, parts) = (Some(Head::Proj(label)), vec![ask.told(folded(self, r))])
                (is, parts, typed) = (Some(head), its, kind == Code::Lam);
                )));
                *part = self.the_proof(*part);
                // (a value that names no variable of a lemma may stand outside it, where its type names none)
                // (last, since the value may stand at another type here)
                // Terms that wait for their parts count as nested computations.
                ];
                ];
                _ => todo.extend(self.tc.m.parts(x).iter().rev()),
                all.push(shown);
                any |= (plain || suc || code && !built) && self.show_unread(n);
                continue;
                f
                false => m.elim_part(v, Some(sort)),
                FAR_DOWN
                for (k, &x) in (1..).zip(&parts[1..]) {
                if !is_a_part && self.is_in_scope(v) {
                if code {
                if kind == Code::Lam && self.code_plan(kind, v).parts.iter().any(|it| !it.plain) {
                if kind == Code::Lam {
                if let (Tag::Flex, View::Elim(_, on, ..) | View::App(on, _) | View::Proj(on, _)) =
                if let Some(&known) = self.terms.read_typed.get(&(v, former)) {
                if let Some(call) = self.terms.left_by.remove(&v) {
                if let Some(f) = shorter.flatten() {
                if self.is_plain_code(v) =>
                if self.tc.m.is_operation(v) && self.is_whole(v) =>
                if self.terms.unread.insert(v, n) != Some(n) {
                if ty != Val::NONE && v.tag() != Tag::Con0 && !outside {
                if v.tag() == Tag::Lam && self.node(n).holes {
                IN_CODE[0]
                is = Some(head);
                is = Some(Head::Const(d, self.tc.m.levels_at(v)))
                is = Some(Head::Data(d, sort, self.tc.m.levels_at(v)));
                is = Some(Head::Elim(sort));
                is = Some(Head::Path);
                is = Some(Head::Record(r, self.tc.m.levels_at(v)));
                is = Some(Head::Unknown(text));
                last = v;
                let (front, all) = (usize::from(self.tc.m.has_lenv(v)), self.tc.m.parts(v));
                let (head, fields) = match self.view(v) {
                let (head, its) = self.code(kind, (v, of_type), ask, last);
                let (mut f, n) = (parts[0], parts.len() - 1);
                let (on, cases) = (folded(self, on), self.tc.m.open(cases));
                let (ty, args) = m.function(whole);
                let (ty, args) = m.function(whole);
                let before = args.len() - (m.parts(frame).len() - 2) + k as usize;
                let built = matches!(head.tag(), Tag::Con | Tag::Rec);
                let built = matches!(it.is, Is::Head(Head::Con(_) | Head::Rec(_)));
                let cases = self.tc.m.cases_as_written(cases);
                let dom = m.pi_dom(ty);
                let each = indices.iter().zip(0..);
                let field = |(x, k)| Ask {
                let fields = self.tc.m.parts(known).iter().zip(0..);
                let fits = |&it: &Val| self.is_in_scope(it) || self.tc.names_a_rigid(opened);
                let former = self.force(ty);
                let is_a_part =
                let is_a_type = matches!(v.tag(), Tag::Pi | Tag::Data | Tag::Imm | Tag::Dim)
                let it = self.numeral_term(&n);
                let key = if built { self.force(ty) } else { ty };
                let kind = match v.tag() {
                let m = &mut *self.tc.m;
                let met = self.terms.type_met.get(&opened).copied();
                let n = self.tc.number(v).expect("a numeral");
                let next = s.tc.m.step(v);
                let opened = self.tc.m.open(v);
                let outside = self.node(n).holes && !self.tc.names_a_rigid(v);
                let plain = head.stuck() || matches!(head.tag(), Tag::Nat | Tag::Lit | Tag::Con0);
                let shorter = (v.tag() == Tag::Lam && !self.how.means.long_functions)
                let Some(head) = self.far_head(n) else {
                let suc = matches!(self.view(head), View::Con(c, _) if c == self.kit.suc);
                let text = if let Some(Kind::RecordPart | Kind::DataPart) = m.kind_of(v) {
                let ty = (self.type_before(v)).or_else(|| self.type_in_the_call(v, call));
                let ty = match head {
                let ty = match typed {
                let ty = self.force(ty);
                let ty = self.type_of_place(x, place);
                let ty = ty.or_else(|| met.filter(fits));
                let ty = ty.or_else(|| self.at_a_look(BY_USE, used)?);
                let used = |s: &mut Self| s.type_by_use(code, part, opened);
                let whole = m.elim_whole(frame, 0);
                let whole = m.var(depth as usize, ty);
                let x = m.variable(depth, dom).1;
                m.along(ty, args.to(before), true)
                m.along(ty, args.to(k as usize), true)
                m.kind_of(x),
                m.terms.var(t).into_iter().for_each(|x| meet(x - d));
                match fields.is_empty() {
                Node::Pi(..) | Node::RecTy(..) | Node::Ext(..)
                of_type = ty;
                of_type = ty;
                parts = arguments(v, args);
                parts = arguments(v, args);
                parts = vec![
                parts = vec![
                parts.extend(arguments(v, args));
                parts.extend(arguments(v, args));
                parts.extend(each.map(|(x, k)| ask.part(x, Place::Index(v, k))));
                parts.extend(fields.iter().zip(0..).map(field));
                parts.extend(typed.then(|| ask.its_type(of_type)));
                parts.extend(typed.then(|| ask.its_type(ty)));
                parts.extend(typed.then(|| ask.its_type(ty)));
                parts.push(ask.told(folded(self, f)));
                parts.push(ask.told(self.tc.m.call_value(d, lv, &[])));
                Place::Left((closure, ty), last, it.text),
                place[x as usize] = used.len() as u32;
                return None;
                return Ok(true);
                return self.type_of_place(x, place).some();
                return Some(it);
                self.at_a_look((self.how.steps / 100).clamp(IN_CODE[0], IN_CODE[1]), work)
                self.at_a_look(self.until.saturating_sub(self.steps()) / 8, work)
                self.came_of(it, shown);
                self.numeral_term(&(k + &Int::ONE))
                self.tc.m.later_in(at, it.text),
                self.terms.read.insert(it.of, n);
                self.terms.read.insert(v, n);
                self.terms.read_typed.insert((v, key), n);
                Some(Kind::Native | Kind::Delay | Kind::Line | Kind::DimClo)
                Tag::Var => {
                terms.node(t),
                todo.extend(fields.map(|(y, k)| (y, Place::Field(ty, known, k))));
                todo.extend(m.terms.kids(t).map(|(it, k)| (it, d + k)));
                true => v,
                ty.unwrap_or(Val::NONE)
                typed = !(v.neutral() && v.tag() != Tag::Pi || is_a_type);
                typed = !matches!(head, Head::Con(c) if !self.typed(c));
                unreachable!("cases")
                used.push(x);
                v = s.tc.m.open(next);
                vec![m.pi_cod(ty, x)]
                Vec::from_iter((0..m.tele(ty, FIELDS).len()).map(|k| m.field_type(ty, whole, k)))
                work.push(Work::Make(Begun::new(
                work.push(Work::Read(ask.told(p)));
                Work::Make(it) => {
                Work::Read(_) if !self.tc.m.meter.may_nest(work.len() as u32) => {
                Work::Read(ask) => done.extend(self.begin(ask, &mut work)),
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
                } else if let Some((text, vars)) = self.written_out(v, ty) {
                } else if s.tc.m.kind(v) == Kind::Op {
                } else if v.tag() != Tag::Call {
                } else {
                };
                };
                };
                };
                };
                };
                };
            && !self.node(n).holes;
            (_, None) => {
            (_, Some(ty)) => {
            (ask.v, is),
            (head, args.iter().zip(0..).map(each).collect(), part)
            (Is::Cases(_, sort), _) => _ = self.terms.cases.insert((it.of, *sort), n),
            (Is::Head(Head::Unread(_)), _) => {
            (Is::Part, _) => {}
            (self.at_sort(head, sort), parts, val)
            (true, false) if brought => self.at_a_look(FAR_DOWN / 3, work),
            (true, false) if let Some(most) = ask.most => self.at_a_look(most, work),
            (true, true) => {
            (true, true) if self.reads_at_length() => {
            )
            )
            )
            ..ask
            ..ask.part(
            ..own
            ..self
            ..self.told(ty)
            .then_some(())?;
            // (a hypothesis that the goal binds is first met as a part of its code)
            // An eliminator whose arguments are values: each is a part.
            // The top is still read, since callers count on its head.
            1,
            [folded, s.as_a_lambda(v).unwrap_or(v), last]
            [known; 2],
            _ => return false,
            _ => Some(work(self)),
            _ => {
            _ if left == 0 => return false,
            calls: true,
            cases: None,
            cases: None,
            codes: 0,
            codes: 0,
            codes: ask.codes + u8::from(kind != Code::Cases && !written(it.text)),
            deep: 0,
            deep: 0,
            deep: self.deep + 1,
            dst: n,
            f = self.node_of(Head::App, &[f, x], [front; 2], Val::NONE);
            false => bits.saturating_add(by),
            false => IN_A_ROW,
            false => limbs.saturating_mul(limbs) / 3,
            false => self.head_forms(ask),
            for &n in &all {
            for (x, v) in (free.into_iter()).zip(self.tc.m.parts(closure).from(1).iter()) {
            for _ in 0..OPENED {
            for part in &mut parts.to_mut()[from..] {
            forms,
            Head::Code(kind, plan.skeleton),
            if all.len() < CALLS && !all.contains(&shown) {
            if any {
            if m.terms.loose(t) > d && seen.insert((t, d)) {
            if place[x as usize] == u32::MAX {
            if self.node(n).holes {
            if x == v || known == v {
            if x.flags() & OPEN == 0 || !seen.insert(x) {
            is,
            Is::Applied => {
            Is::Head(head) | Is::Cases(head, _) => self.node_of(head, parts, [v, shown], Val::NONE),
            Is::Head(Head::Rec(_)) if let Some(whole) = self.all_fields_of(v, parts) => whole,
            Is::Head(Head::Suc) if let Some(k) = self.numeral(parts[0]) => {
            Is::Part => parts[0],
            let (head, parts) = self.code(Code::Cases, (v, Val::NONE), ask, last);
            let (ls, args) = (m.levels_at(part), m.parts(part).from(2));
            let (mut v, mut last) = (folded, Val::NONE);
            let (x, place) = *todo.get(at)?;
            let all = self.terms.calls.entry(n).or_default();
            let e = m.elim_node(DataId(m.aux(part)), sort, ls);
            let each = args.iter().zip(0..);
            let each = |(x, k)| ask.part(x, Place::Argument(part, k));
            let folded = s.tc.fold(ask.v);
            let free = Vec::from_iter(self.tc.m.free(text, false));
            let from = usize::from(matches!(it.is, Is::Applied | Is::Head(Head::Elim(_))));
            let front = self.tc.m.like(call, self.tc.m.parts(call).to(k + 2).iter());
            let head = Head::Code(Code::Cases, self.tc.app(e, &vars));
            let known = self.tc.as_known(x);
            let mut any = false;
            let part = m.elim_part(v, Some(sort));
            let Place::Is(last) = ask.place else {
            let plan = self.code_plan(Code::Lam, closure);
            let text = self.tc.m.text_in(closure);
            let untold = self.node_of(Head::Untold, &[], [Val::NONE; 2], Val::NONE);
            let v = s.force(v);
            let val = match written == Some(sort) {
            let vars = Vec::from_iter((0..args.len() as u32).map(|x| m.out().var(x)));
            let written = m.terms.cases(m.text_in(v)).map(|it| it.0);
            let x = self.force(args.get(0));
            let x = self.read_at(args.get(k), Place::Argument(call, k as u32));
            let x = self.tc.number(x);
            match next {
            match x.tag() {
            matches!(
            matches!(
            matches!(v.tag(), Tag::Con | Tag::Rec)
            most,
            of,
            parts,
            place,
            place,
            Place::Argument(whole, k) => {
            Place::Field(ty, value, k) => self.type_of_field(ty, value, k as usize),
            Place::Index(frame, k) => {
            Place::Is(ty) => ty,
            Place::Left(code, call, part) => {
            plan.parts.iter().map(part).collect(),
            quick: ask.quick || !it.plain,
            quick: ask.quick || down,
            quick: false,
            quick: true,
            return false;
            return false;
            return false;
            return false;
            return first;
            return known;
            return n;
            return n;
            return n;
            return n;
            return None;
            return None;
            return self.begin_cases(ask, sort, work);
            return self.unread(ask, place, work);
            return Some(known);
            return Some(known);
            return Some(known);
            return Some(self.finish(&begun, &[]));
            return Some(self.node_of(Head::Unread(ask.v), &[untold], [ask.v; 2], Val::NONE));
            return true;
            row: 0,
            row: 0,
            self.broken.at(Count::Steps);
            self.came_of(known, shown);
            self.has_steps()?;
            self.head(n),
            self.note_twins(unread, n);
            self.spares_the_tries(2 * cost as u64);
            self.terms.proofs.insert(n, n);
            self.terms.proofs.insert(ty, n);
            self.terms.read.insert(ask.v, known);
            self.toil(1);
            self.type_of(n),
            Some(Val::NONE),
            src: self.cx.depth,
            stamp,
            true => (bits - u128::from(two)).saturating_mul(by),
            true => FAR,
            true => limbs,
            true => None,
            typed,
            unreachable!("a call")
            v,
            v,
            Var(..) | Const(..) | App | Proj(_) | Elim(_) | Rec(_)
            vars.extend(m.atoms_in(v));
            Vec::from_iter(each.map(|(x, k)| ask.part(x, Place::Argument(whole, k))))
            View::App(f, args) => {
            View::Char(_) | View::Str => is = Some(Head::Lit(self.tc.m.quote(self.call.cx, v))),
            View::Con(..) | View::Rec(..) => {
            View::Con(c, fields) if self.tc.m.con_ref(c).data == self.kit.nat.0 => {
            View::Data(..) => return m.is_an_empty_type(ty),
            View::Data(d, sort, _, args) => {
            View::Dim(l) | View::CofVar(l) => is = Some(Head::Var(l, u32::MAX)),
            View::Elim(sort, on, cases, indices) => {
            View::Ext(..) if let Some([ty, a, b]) = self.path_of(v) => {
            View::ExtLam(f) if let Some(p) = self.path_applied(v, f, place) => {
            View::Lam(Binder::Term, _) | View::Pi(..) | View::RecTy(..)
            View::Nat(_) | View::Big => {
            View::Nothing => is = Some(Head::Untold),
            View::Pi(..) => {
            View::Proj(r, label) => {
            View::Record(..) | View::RecTy(..) => {
            View::Record(r, _, args) => {
            View::Rigid(d, _, args) if args.is_empty() => {
            View::Rigid(d, _, args) | View::Call(d, _, args)
            View::Rigid(d, lv, args) => {
            View::Type(l) => is = Some(Head::Type(self.tc.m.solved_level(l))),
            View::Var(l) => is = Some(Head::Var(l, self.tc.m.binder_of(v))),
            View::Var(l) if l >= RIGID => is = Some(Head::Hole(l)),
            x.is_some_and(|x| self.costs_too_much(power.is_some(), &x, &y))
            {
            {
            || down && built(self.tc.as_known(ask.v))
            || power.is_none() && !self.tc.name_of(d.0).ends_with("shift_left")
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if matches!(known.tag(), Tag::Con | Tag::Rec) {
            } else {
            },
            };
            };
        !(m.terms.rooted(m.text_in(closure)) || m.parts(closure).iter().any(cube))
        &mut self,
        &mut self,
        (
        (closure, ty): (Val, Val),
        (fields.iter().zip(self.tc.m.terms.labels(labels)).all(its)).then_some(())?;
        (p.stuck() && dims.len() == 1 && dims.get(0) == i && !m.atoms_in(p).contains(&i))
        (parts.into_iter()).all(|it| self.ends_in_nothing(it, depth + 1, left - 1))
        (self.read(own, Val::NONE) == ty).then_some(whole)
        (self.written_over(v, ty, false)).or_else(|| self.written_over(v, ty, true))
        (vars.iter().zip(0..)).for_each(|(&x, k)| _ = m.send(&mut r, x, n - 1 - k));
        )
        )));
        );
        );
        // (a lemma's own values are read on where its keys are chosen and fitted)
        // (what an instance brings may compute for long at large numerals)
        // A variable that the reading has dropped is no part. The others go in the order of the text, which equal values share.
        // Its own type may have other faces.
        all
        Ask {
        Ask {
        ask: Ask,
        Begun {
        done.or_broken(&self.broken)
        done[0]
        f
        false
        for (closure, call) in self.terms.closures.get(&n).cloned().unwrap_or_default() {
        for at in 0..IN_A_CALL {
        for code in [false, true] {
        for k in 0..args.len() {
        head.or_broken(&self.broken)
        if !self.has_one_proof(ty) {
        if all > 1 << 30 || cost > left(self.until.max(self.ends)) {
        if args.len() != 2 || power.is_some_and(|it| it != K::Pow) {
        if ask.deep > 0 && self.reads_no_more() {
        if bits <= u128::from(power) {
        if let Some(&first) = self.terms.proofs.get(&ty) {
        if let Some(&known) = self.terms.cases.get(&(v, sort)) {
        if let Some(&known) = self.terms.read.get(&ask.v) {
        if let Some(&known) = self.terms.read.get(&v) {
        if let Some(&known) = self.terms.read.get(&v) {
        if let Some(sort) = ask.cases {
        if let Some(unread) = unread.filter(alike) {
        if m.kind_of(shown) == Some(Kind::Call) && !shut() {
        if parts.is_empty() {
        if self.far_head(n).is_none() {
        if self.how.means.one_proof && !matches!(it.is, Is::Part | Is::Head(Head::Proj(_))) {
        if v.flags() & ATOMS != 0 {
        if y.as_nat().is_some_and(|it| it < 64)
        it
        kind: Code,
        last: Val,
        let (&ty, fields) = parts.split_last()?;
        let (down, built) = (ask.row > far, |v: Val| {
        let (head, parts, val) = if m.kind(v) == Kind::Cases && !m.terms.rooted(m.text_in(v)) {
        let (m, val) = (&*self.tc.m, self.node(n).val);
        let (mut parts, mut typed, mut is) = (Vec::new(), false, None);
        let (mut todo, mut seen, mut used) = (vec![(text, 0)], Set::default(), Vec::new());
        let (mut todo, mut seen, mut vars) = (vec![v], Set::default(), Vec::new());
        let (mut work, mut done) = (vec![Work::Read(first)], Vec::new());
        let (n, stamp) = (vars.len() as u32, m.stamp());
        let (name, levels) = (self.tc.m.call_value(d, lv, &[]), self.tc.m.levels_at(call));
        let (own, its) = (self.needs(n), self.needs(ty));
        let (own, wanted) = (m.type_of(p), self.type_at(path, place));
        let (parts, [v, shown]) = (&*parts, it.forms);
        let (plan, at) = (self.code_plan(kind, closure), self.tc.m.scope_of(closure));
        let (ty, most) = (
        let alike = |&u: &N| u != n && (it.typed.is_none() || self.kids(u).last() == parts.last());
        let all = match power {
        let all = Vec::from_iter(self.terms.left.iter().copied().filter(unread));
        let args = self.tc.m.parts(call.some()?).from(1);
        let arguments = |whole: Val, args: antt_values::Run| {
        let ask = Ask {
        let at = m.app(f, i);
        let at = m.open(at);
        let begun = Begun::new((ask.v, is), parts.len(), [v, shown], typed);
        let bits = u128::from(x.bits());
        let brought = self.terms.brought.tall > 0 && !self.reads_at_length();
        let by = y.to_i128().map_or(u128::MAX, |it| it as u128);
        let code = ask.codes >= CODES[usize::from(self.how.means.deep_code)];
        let cost = match two && all <= 1 << 23 {
        let cube = |x| {
        let done = crate::tc::within(self, |it| it.tc, steps, work);
        let far = match self.how.means.far || !self.may_be_put_off() {
        let first = Ask {
        let folded = |s: &Self, v| s.terms.folded.get(&v).copied().unwrap_or(v);
        let forms = match ask.deep > DEEP && (ask.deep > 4 * DEEP || !self.reads_at_length())
        let head = v.and_then(|v| self.tc.a_look(FAR_DOWN, |tc| tc.m.force(v)));
        let Head::Unread(v) = self.head(n) else {
        let i = Val::dim(m.fresh(path.flags()));
        let is = is.map_or(Is::Applied, Is::Head);
        let is = Is::Cases(head, sort);
        let is = Is::Head(Head::Unread(known));
        let it = self.read_within(v, Place::Is(ty), Some(most));
        let its = |(&x, &label)| self.head(x) == Head::Proj(label) && self.kid(x, 0) == whole;
        let known = self.tc.as_known(ask.v);
        let left = |end: u64| u128::from(self.tc.more(end.saturating_sub(self.steps())));
        let limbs = all / 64 + 1;
        let look = |s: &mut Self| s.ends_in_nothing(ty, s.cx.depth, 12);
        let m = &*self.tc.m;
        let m = &mut *self.tc.m;
        let m = &mut *self.tc.m;
        let m = &mut *self.tc.m;
        let m = &mut *self.tc.m;
        let m = &mut *self.tc.m;
        let may = (may || matches!(self.head(n), Code(super::terms::Code::Lam, _)))
        let may = matches!(
        let met = self.tc.met_a_bound;
        let mut all = Vec::new();
        let mut f = self.node_of(Head::Const(d, levels), &[], [name; 2], Val::NONE);
        let mut meet = |x: u32| {
        let mut of_type = Val::NONE;
        let mut parts = std::borrow::Cow::from(parts);
        let mut place = vec![u32::MAX; vars.len()];
        let mut r = Ren {
        let mut todo = Vec::from_iter(args.iter().zip(0..).map(placed));
        let n = match it.is {
        let own = Ren::own(Cx::empty(self.cx.env.lv));
        let own = self.type_of(whole).some()?;
        let part = |it: &Part| Ask {
        let parts = match m.view(ty) {
        let place = self.keeps_its_type(ask.v).map_or(ask.place, Place::Is);
        let placed = |(x, k)| (x, Place::Argument(call, k));
        let power = self.kit.operation(d);
        let shut = || m.kind_of(val) == Some(Kind::Rigid) && m.aux(val) == m.aux(shown);
        let Some([shown, v, last]) = forms.filter(|it| !(down && built(it[1]))) else {
        let Some(ty) = may.then(|| self.type_of(n).some()).flatten() else {
        let terms = self.tc.m.terms;
        let text = m.read_at(&r, v, ty, self.cx.depth).ok()?;
        let text = m.substitute(text, &|m, x| m.out().var(place[x as usize]));
        let two = !power || *x == Int::pow2(x.bits() - 1);
        let ty = self.force(ty);
        let ty = self.read(ty, Val::NONE);
        let ty = self.tc.m.type_of(v);
        let ty = self.type_at(ask.v, place);
        let ty = self.type_of_place(v, place).some();
        let typed = typed.then_some(of_type);
        let unread = self.terms.unread.get(&v).copied();
        let unread = |&n: &N| matches!(self.head(n), Head::Unread(_)) && self.is_added(n);
        let v = (!self.terms.slow.contains(&n)).then(|| self.node(n).val);
        let v = ask.v;
        let v = v.waits().then(|| self.tc.m.open(v))?;
        let vars = Vec::from_iter(used.iter().map(|&x| vars[x as usize]));
        let View::Call(d, _, args) = self.view(call) else {
        let View::Call(d, lv, args) = self.view(call) else {
        let View::ExtApp(p, dims) = m.view(at) else {
        let View::Rec(labels, _) = self.view(record) else {
        let whole = *self.kids(*fields.first()?).first()?;
        let work = |s: &mut Self| {
        let written = |t| {
        let y = self.force(args.get(1));
        m.terms.all_free(text).into_iter().for_each(meet);
        match (&it.is, it.typed) {
        match (ask.v.waits(), ask.quick) {
        match place {
        match self.view(v) {
        n
        n
        None
        None
        None
        None
        Ok(false)
        self.at_a_look(BY_USE, look) == Some(true)
        self.came_of(n, shown);
        self.force(ty).tag() != Tag::Pi
        self.met.wants.far |= ask.most != Some(IN_CODE[0]) && !self.tc.names_a_rigid(ask.v);
        self.note_twins(n, it);
        self.one_type(own, wanted).then_some(p)
        self.part(v, Place::Is(Val::NONE))
        self.probe();
        self.probe();
        self.probe();
        self.read_at(v, Place::Is(ty))
        self.read_within(v, place, None)
        self.tc.met_a_bound = met;
        self.tc.number(y).is_some_and(|y| {
        self.tc.own_type(v)
        self.terms.counted / READ > self.most(TERMS) || self.tries == 0 && self.has_steps().is_err()
        self.terms.slow.extend(head.is_none().then_some(n));
        self.terms.twins.entry(read).or_insert(unread);
        self.terms.twins.insert(unread, read);
        self.toil(1);
        self.toil(seen.len() as u64);
        Some((self.tc.unnamed(text), vars))
        ty.or_else(|| self.type_before(v)).unwrap_or(Val::NONE)
        ty: Val,
        types: bool,
        use Head::*;
        v: Val,
        while let Some((t, d)) = todo.pop() {
        while let Some(next) = work.pop() {
        while let Some(x) = todo.pop() {
        work.extend(parts.into_iter().rev().map(Work::Read));
        work.extend(parts.into_iter().rev().map(Work::Read));
        work.push(Work::Make(begun));
        work.push(Work::Make(Begun::new(
        work.push(Work::Make(Begun::new((v, is), parts.len(), [val; 2], None)));
        work.push(Work::Read(ask.its_type(ty)));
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
        } else if cost > left(self.until) / 2 {
        } else if self.proofs.both(its, own) == its {
        } else {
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
        };
        };
    ) -> (Head, Vec<Ask>) {
    ) -> Option<(antt_values::Tm, Vec<Val>)> {
    /// `most`: the steps in which each part has to come to its head form, or else is left unread.
    /// `types`: over the variables in their types too, since the end of a path is read off its type.
    /// A late means: reads the unread values that soon come to a number, a stuck term or a constant; failing those, to code.
    /// a part of a closure, which comes with its type and the call that has computed to it
    /// A power or a left shift at numerals for which the steps that are left cannot pay.
    /// argument k of an application or a constant
    /// Cases are read as a function of the indices and the subject, at the sort of the match.
    /// field k of a value of this type
    /// how many terms stand around it
    /// If the record's fields are the projections of one term of its type: that term.
    /// index k of a match
    /// It ends in an empty type.
    /// It has all its arguments.
    /// It holds no blank, and nothing that only an operation of the cube can use.
    /// it is the cases of a match of this sort, and its place holds the call that computed to the match
    /// it stands in code or far down, and is computed only if that is quick
    /// Its type by the place that it has among the arguments of the call, or in their fields.
    /// Notes the call of a definition that has computed to the term.
    /// Reads an unread value one stretch further, unless it is slow to compute.
    /// set if the value does not tell its type: that type, or `NONE`
    /// The call as it is written: its definition, applied. It converts with what the call computes to.
    /// The first term of its type, if that type ends in an empty one, so that all its elements convert.
    /// the function, then its arguments
    /// The search is about to end, and what is new is left unread.
    /// the steps in which it has to come to its head form, if these are bounded
    /// The term if it is at hand; else the work for it is pushed.
    /// The term of a value of type `ty`, which may be `NONE` if the value is a type or tells its type. It is not yet in sight.
    /// The type of a value that does not tell it.
    /// The type that the value tells before it is computed.
    /// The value as a text over its variables, of which the first is the innermost.
    /// the value is read as its one part
    /// The value with calls folded, its head form, and the last call that was opened. None if it had few steps and needs more.
    /// The values of the variables that a λ names only inside calls: they come into sight with it, though the calls do not.
    /// What `work` gives within so many steps. Running out of them does not count as a bound that the call has met.
    /// Whether the steps left cannot pay for `x ^ y`, or for `x` shifted left by `y`.
    /// η for paths: `p` for `λ i. p i`, where `p` is stuck, does not name `i` and has the type of the place.
    Applied,
    Argument(Val, u32),
    Cases(Head, u32),
    cases: Option<u32>,
    codes: u8,
    deep: u32,
    Field(Val, Val, u32),
    fn all_fields_of(&mut self, record: Val, parts: &[N]) -> Option<N> {
    fn begin(&mut self, ask: Ask, work: &mut Vec<Work>) -> Option<N> {
    fn begin_cases(&mut self, ask: Ask, sort: u32, work: &mut Vec<Work>) -> Option<N> {
    fn came_of(&mut self, n: N, shown: Val) {
    fn code(
    fn ends_in_nothing(&mut self, ty: Val, depth: u32, left: u32) -> bool {
    fn far_head(&mut self, n: N) -> Option<Val> {
    fn finish(&mut self, it: &Begun, parts: &[N]) -> N {
    fn head_forms(&mut self, ask: Ask) -> Option<[Val; 3]> {
    fn is_plain_code(&self, closure: Val) -> bool {
    fn is_too_costly(&mut self, call: Val) -> bool {
    fn is_whole(&mut self, v: Val) -> bool {
    fn its_type(self, ty: Val) -> Ask {
    fn new((of, is): (Val, Is), parts: usize, forms: [Val; 2], typed: Option<Val>) -> Begun {
    fn note_twins(&mut self, unread: N, read: N) {
    fn part(self, v: Val, place: Place) -> Ask {
    fn path_applied(&mut self, path: Val, f: Val, place: Place) -> Option<Val> {
    fn read_at(&mut self, v: Val, place: Place) -> N {
    fn read_within(&mut self, v: Val, place: Place, most: Option<u64>) -> N {
    fn the_proof(&mut self, n: N) -> N {
    fn told(self, v: Val) -> Ask {
    fn type_at(&mut self, v: Val, place: Place) -> Val {
    fn type_before(&mut self, v: Val) -> Option<Val> {
    fn type_in_the_call(&mut self, v: Val, call: Val) -> Option<Val> {
    fn type_of_place(&mut self, v: Val, place: Place) -> Val {
    fn unread(&mut self, ask: Ask, place: Place, work: &mut Vec<Work>) -> Option<N> {
    fn written_out(&mut self, v: Val, ty: Val) -> Option<(antt_values::Tm, Vec<Val>)> {
    fn written_over(
    forms: [Val; 2],
    Head(Head),
    Index(Val, u32),
    Is(Val),
    is: Is,
    Left((Val, Val), Val, Tm),
    let t = m.as_computed(t);
    let t = m.read_at(&Ren::own(cx), v, ty, cx.depth).ok()?;
    Make(Begun),
    most: Option<u64>,
    of: Val,
    Part,
    parts: usize,
    place: Place,
    pub fn at_a_look<T>(&mut self, steps: u64, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
    pub fn call_as_written(&mut self, call: Val) -> N {
    pub fn costs_too_much(&mut self, power: bool, x: &Int, y: &Int) -> bool {
    pub fn has_one_proof(&mut self, ty: Val) -> bool {
    pub fn named_in_calls(&mut self, n: N) -> Vec<N> {
    pub fn read(&mut self, v: Val, ty: Val) -> N {
    pub fn read_far_down(&mut self) -> Try<bool> {
    pub fn read_on(&mut self, n: N) -> N {
    pub fn reads_no_more(&self) -> bool {
    quick: bool,
    Read(Ask),
    row: u16,
    Some(m.zonk(cx, t))
    typed: Option<Val>,
    v: Val,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! From a value to its term. The reading is a loop, so no depth of value fills the stack.
/// A term whose parts are being read.
/// as a rule and under `Means::deep_code`. What lies below is left unread.
/// How many calls are noted that have computed to one term.
/// How many constructors and records in a row are read, as a rule and under `Means::far`, and how many codes one inside the other,
/// How many of a call's arguments and their fields are gone through for the type of a value.
/// How many terms of any kind are read one inside the other.
/// So many calls at a value's head are opened one by one, so that a power is seen before it is computed.
/// The steps for a value far down that is read at last; a third of them for one that an instance brings.
/// The steps in which a value that stands in code or far down must come to its head form: a hundredth of the search's, within these.
/// The steps in which to see what type a text gives to its part.
/// The value as a term of the context, if it has one there.
/// What tells the type of a value, if that should be wanted.
const BY_USE: u64 = 2_000;
const CALLS: usize = 16;
const CODES: [u8; 2] = [3, 100];
const DEEP: u32 = 2_000;
const FAR: u16 = 256;
const FAR_DOWN: u64 = 30_000;
const IN_A_CALL: usize = 24;
const IN_A_ROW: u16 = 10;
const IN_CODE: [u64; 2] = [300, 3_000];
const OPENED: u32 = 8;
enum Is {
enum Place {
enum Work {
impl Ask {
impl Begun {
impl Search<'_, '_, '_> {
pub fn quoted(m: &mut Machine, cx: Cx, v: Val, ty: Val) -> Option<Tm> {
struct Ask {
struct Begun {
use antt_values::cube::FIELDS;
use antt_values::value::{ATOMS, OPEN};
use antt_values::{Binder, Cx, DataId, Kind, Lenv, Machine, Node, Ren, Set, Tag, Tm, Val, View};
use crate::int::Int;
use crate::omega::kit::{K, Numerals};
use crate::tc::RIGID;
use super::code::Part;
use super::equal::{READ, TERMS};
use super::terms::{Code, Head, N};
use super::told::{Count, OrBroken};
use super::{Search, Try};
}
}
}
}
}
}
}
}
}
