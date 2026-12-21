








































                        .path_con(ConId(aux), Lenv::of(self.m.part(d, 0)), all),
                        let (at, cod) = (w.m.app(v, Val::STAR), w.m.pi_cod(d, Val::STAR));
                        let (r, s) = (self.atomic(p(1))?, self.atomic(p(2))?);
                        let [r, a, b, e] = self.v_parts(cx, parts.from(1))?;
                        let args = self.arguments(cx, ty, parts.from(1))?;
                        let at = w.walk(inner, at, cod)?;
                        let cod = w.m.pi_cod(v, Val::STAR);
                        let cod = w.walk(inner, cod, SORT)?;
                        let dims = self.atomics(parts.from(1))?;
                        let dims = self.run(dims);
                        let tubes = self.run(tubes);
                        let tubes = self.tubes(cx, parts.from(4), SORT)?;
                        let ty = self.m.type_of(on);
                        let ty = self.walk(cx, p(3), SORT)?;
                        let u = w.m.app(u, Val::STAR);
                        let u = w.walk(cx, u, ty)?;
                        let whole = self.constant(cx, whole)?;
                        let whole = self.m.elim_whole(v, 0);
                        return self.end(v, d);
                        rows.push([self.text(inner, clause), u]);
                        self.m.app(whole, new)
                        self.m.apps(new, args)
                        self.m.cap(r, s, ty, tubes, new)
                        self.m.ext_app(new, dims, Val::NONE)
                        self.m.vproj(r, a, b, e, new)
                        Some(w.text(cx, u))
                        Some(w.text(inner, at))
                        Some(w.text(inner, cod))
                    && let Some(call) = self.constant(cx, v)
                    && self.barred.constants.is_none()
                    && v.tag() == Tag::Call
                    (inner, x) = self.m.assume(inner, field);
                    .call(DefId(self.m.aux(v)), Lenv::of(front.get(0)), new)
                    .fold(body, |t, _| self.m.out().mk(Node::ExtLam(t)));
                    .is_some_and(|it| !it.is_an_axiom(self.m.outer_id(aux).1)) =>
                    .iter()
                    .m
                    .names_one_of(ty, &moved, reach, &mut Default::default())
                    _ => self.m.coe(r, s, line, arg),
                    _ => self.m.out_s(v),
                    _ => {
                    App => {
                    Cap => {
                    d
                    earlier.push(x);
                    ExtApp => {
                    FCoe => self.m.fcoe(r, s, line, arg),
                    fields.push(self.text(inner, witness));
                    fields.push(self.walk(cx, field, ty)?);
                    for (clause, u) in each? {
                    if let (Some(Ended::At(_, None)), false) = (self.ended, d == PRINCIPAL) {
                    it.atoms.push(a);
                    it.flags |= atom_bit(a);
                    it.flags |= OPEN;
                    it.levels.push(m.aux(x));
                    let (field, ty) = (self.m.proj(v, label), self.m.field_type(d, v, k));
                    let (inner, _) = self.m.assume(cx, dom);
                    let (phi, body) = (self.atomic(phi)?, self.joined(inner, &all));
                    let all = self.branches(inner, phi, [v, d], |w, inner, [v, d]| {
                    let all = self.branches(inner, phi, [v], |w, inner, [v]| {
                    let cod = self.m.pi_cod(v, x);
                    let cod = self.walk(inner, cod, SORT)?;
                    let each = self.branches(inner, faces.get(k), there, |w, cx, [u, ty]| {
                    let field = self.m.entry_type(v, FIELDS, k, |_, j| earlier[j]);
                    let phi = self.atomic(phi)?;
                    let phi = self.m.part(dom, 0);
                    let phi = self.m.part(dom, 0);
                    let phi = self.text(cx, phi);
                    let there = [faces.get(k + 1), family];
                    let witness = self.walk(inner, field, SORT)?;
                    let x;
                    OutS => self.m.out_s(new),
                    p(2)
                    Proj => self.m.proj(new, Name(aux)),
                    return None;
                    return None;
                    return Some(call);
                    return Some(self.lam(cx, Binder::Proof(phi), body));
                    self.joined(inner, &all)
                    self.m
                    self.text(inner, cod)
                    sides.extend([phi, self.partial(cx, phi, [whole, d], |_, d| d)?]);
                    Val::TOP => self.m.app(p(self, 2), Val::STAR),
                    VProj => {
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    });
                    })?;
                    })?;
                && el
                && now != v =>
                )
                all.extend([clause, self.lam(cx, Binder::Dim, body)]);
                all.extend([phi, line]);
                all.extend(self.atomics(dims)?);
                all.extend(self.entries(cx, d, at, fields)?);
                all.push((clause, part(self, inner, values)?));
                before,
                behind.push(h.1);
                client,
                continue;
                for (k, &label) in names.iter().enumerate() {
                for k in (0..faces.len()).step_by(2) {
                for k in 0..self.m.terms.labels(labels).len() {
                for phi in tubes.iter().step_by(2) {
                headed_by: None,
                if !names.is_empty()
                if !on.neutral() {
                if (self.barred.constants)
                if self.m.kind_of(dom) == Some(Kind::ProofSort) {
                let (a, phi) = (self.walk(cx, p(0), SORT)?, self.atomic(p(1))?);
                let (arg, indices) = (self.walk(cx, p(3), from)?, self.run(indices));
                let (at, cod) = (self.m.app(v, x), self.m.pi_cod(d, x));
                let (at, fields, dims) = self.m.path_parts(v);
                let (dom, name) = (self.text(cx, dom), self.m.terms.binder(self.m.text_in(v)));
                let (family, at) = (self.m.family(d, dims), self.m.ext_app(v, dims, d));
                let (family, faces) = (self.m.family(v, dims), self.m.boundary(v, dims));
                let (former, _) = self.m.function(d);
                let (inner, dims) = self.dims_of(cx, d);
                let (inner, dims) = self.dims_of(cx, v);
                let (inner, values) = (self.m.under(cx, s), values.map(|v| self.m.subst(v, s)));
                let (inner, x) = self.m.assume(cx, dom);
                let (inner, x) = self.m.assume(cx, dom);
                let (inner, z) = self.m.assume(cx, Val::INTERVAL);
                let (labels, mut inner) = (self.m.labels(v), cx);
                let (line, from) = (self.lam(cx, Binder::Dim, sort), self.m.app(p(2), r));
                let (line, from) = (self.line_value(cx, p(2), SORT)?, self.m.app(p(2), r));
                let (mut earlier, mut fields) = (Vec::new(), Vec::new());
                let (mut sides, whole) = (Vec::new(), self.m.mk(Kind::Delay, 0, [v]));
                let (phi, whole) = (self.m.cof_eq(r, Val::ZERO), self.m.mk(Kind::Delay, 0, [v]));
                let (r, a, b) = (self.atomic(p(self, 0))?, p(self, 1), p(self, 2));
                let (r, s) = (self.atomic(p(0))?, self.atomic(p(1))?);
                let (r, s) = (self.atomic(p(0))?, self.atomic(p(1))?);
                let (r, s) = (self.atomic(p(0))?, self.atomic(p(1))?);
                let (r, s) = (self.atomic(p(self, 0))?, self.atomic(p(self, 1))?);
                let (ty, cap) = (self.walk(cx, of, SORT)?, self.walk(cx, p(3), of)?);
                let (whole, ty) = (self.m.mk_box(r, s, cap, sides), self.walk(cx, d, SORT)?);
                let (whole, ty) = (self.m.vin(r, u, there), self.walk(cx, d, SORT)?);
                let [r, a, b, e] = self.v_parts(cx, parts)?;
                let all = self.run(all);
                let arg = self.walk(cx, p(3), from)?;
                let at = self.m.con_ref(ConId(aux)).at;
                let at = self.walk(inner, at, cod)?;
                let at = self.walk(inner, at, family)?;
                let body = self.text(inner, at);
                let body = self.text(inner, at);
                let cap = self.m.cap(r, s, p(self, 3), tubes, v);
                let cap = self.walk(cx, cap, p(self, 3))?;
                let cod = if self.m.kind_of(dom) == Some(ProofSort) {
                let dom = self.m.pi_dom(d);
                let dom = self.m.pi_dom(v);
                let dom = self.walk(cx, dom, SORT)?;
                let family = self.text(inner, family);
                let family = self.walk(inner, family, SORT)?;
                let fields = self.entries(cx, d, at, parts)?;
                let fields = self.run(fields);
                let from = self.at_its_parameters(from);
                let from = self.m.apps(from, parts.from(4).iter());
                let indices = self.entries(cx, from, INDICES, parts.from(4))?;
                let inside = match p(self, 1) {
                let inside = self.walk(cx, inside, p(self, 0))?;
                let labels = self.m.labels(d);
                let mut all = self.arguments(cx, former, self.m.params(d))?;
                let mut fields = Vec::new();
                let mut rows = Vec::new();
                let names = self.m.terms.labels(labels);
                let new = self.run(new);
                let of = if kind == FHCom && d != PRINCIPAL {
                let on = self.m.open(p(0));
                let phi = self.atomic(p(0))?;
                let rows = branches.iter().map(|&(c, t)| [self.m.quote(cx, c), t]);
                let rows = Vec::from_iter(rows);
                let sides = self.run(sides);
                let Some(new) = self.walk(cx, on, PRINCIPAL) else {
                let sort = self.at_its_parameters(sort);
                let sort = self.constant(inner, sort)?;
                let sort = self.m.app(p(2), z);
                let sort = self.text(inner, sort);
                let t = dims
                let t = self.m.out().mk(Node::Ext(dims.len() as u32, family, &rows));
                let t = self.m.out().mk(Node::RecTy(labels, &fields));
                let t = self.m.out().pi(name, dom, cod);
                let there = self.m.vproj(r, a, b, p(self, 3), v);
                let there = self.walk(cx, there, b)?;
                let tubes = self.m.parts(d).from(4);
                let tubes = self.run(tubes);
                let tubes = self.tubes(cx, parts.from(4), of)?;
                let u = self.partial(cx, p(1), [p(2), p(0)], |_, a| a)?;
                let u = self.partial(cx, phi, [whole, a], |m, a| m.app(a, Val::STAR))?;
                let v = self.m.app(v, Val::dim(z));
                let v = self.m.open(v);
                let z = self.m.fresh(v.flags() | self.barred.flags);
                names: before,
                None
                None => {
                part: typed(part, at),
                return Some(entry);
                self.dropped = true;
                self.end(v, d)
                self.ended = self.m.blocker(v).map(Ended::Waits).or(self.ended);
                self.m
                self.m.out().mk(Node::Sys(&rows))
                self.names(now)
                self.names(v)
                self.names(v)
                Some(
                Some(a) => {
                Some(match kind {
                Some(match kind {
                Some(self.lam(cx, binder_at(dom), body))
                Some(self.m.con(ConId(aux), fields))
                Some(self.m.eval_in(cx.env, t))
                Some(self.m.eval_in(cx.env, t))
                Some(self.m.eval_in(cx.env, t))
                Some(self.m.eval_in(cx.env, t))
                Some(self.m.hcom(r, s, ty, cap, tubes))
                Some(self.m.mk(Kind::InS, 0, [inside]))
                Some(self.m.mk(Kind::Rec, labels.0, fields))
                Some(self.m.mk(ProofSort, 0, [phi]))
                Some(self.m.mk(Sub, 0, [a, phi, u]))
                Some(self.m.tcoe(r, s, line, indices, arg))
                Some(self.m.typed(whole, ty))
                Some(self.m.typed(whole, ty))
                Some(self.m.v_type(r, a, b, e))
                value: typed(v, ty),
                w.line(inner, l, ty)
                witness: typed(found, ty),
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
                } else {
                } else {
                })
                })
                };
                };
                };
                };
            && !self.m.is_cof(v)
            && least.is_none_or(|&x| x >= self.m.reach(v, self.reach))
            && v.flags() != 0
            && v.tag() != Tag::Var
            && v.tag() > Tag::Lit
            (cx, z) = self.m.assume(cx, Val::INTERVAL);
            *arg = self.walk(cx, *arg, dom)?;
            ..self
            [first, rest @ ..] if rest.iter().all(|it| it.1 == first.1) => first.1,
            _ => self.by_form(cx, v, d),
            _ => self.by_type(cx, v, ty),
            _ => self.end(v, d),
            _ => self.m.like(v, front.iter().chain(new)),
            _ => self.m.parts(v).iter().any(|p| self.names(p)),
            _ => {
            _ if let now = self.m.peek(v)
            App | Proj | ExtApp | OutS | VProj | Cap | Elim => {
            barred,
            Blank => {
            Call | Op | Rigid
            Call | Op | Rigid | Data | Record => self.constant(cx, v),
            Coe | StuckCoe | FCoe => {
            CofEq | CofAnd | CofOr => self.atomic(v),
            Con if self.m.kind_of(d) == Some(Data) => {
            constants: Some(looks),
            dims.push(z);
            dropped: false,
            ended: None,
            Err(Ended::At(part, at)) => self.stop(Stopped::internal(Fault::NoWitness {
            Err(Ended::Waits(b)) => self.waits(On::Blank(b)),
            Ext => {
            for (clause, body) in each? {
            found: Map::default(),
            HCom | StuckHCom | FHCom | HComType => {
            if !self.names(entry) {
            if !self.names(phi) && !self.names(line) {
            if rho.puts().iter().all(|it| it.0 != h.0)
            if self.names(clause) {
            Kind::Call | Kind::Op | Kind::Rigid => {
            Kind::DimClo => {
            Kind::Link => self.m.entries_from(v, 0).into_iter().any(|x| self.names(x)),
            Kind::Moved | Kind::Put => {
            let (h, el) = ((h, self.bound(h).val), &mut *self.el);
            let (phi, line) = (tubes.get(k), tubes.get(k + 1));
            let (ty, reach) = (el.m.type_of(h.1), &mut el.matches.reach);
            let (u, ty) = (w.m.app(u, Val::STAR), ty(w.m, of));
            let a = m.app(m.part(sides, 0), Val::STAR);
            let clause = self.m.clause(s);
            let dom = self.m.pi_dom(pi);
            let each = self.branches(cx, phi, [line, ty], |w, inner, [l, ty]| {
            let entry = all.get(k);
            let of = self.m.entry_type(ty, which, k, |_, j| all.get(j));
            let pi = self.m.force(ty);
            let u = w.walk(inner, u, ty)?;
            let z;
            m,
            m.equiv_type(a, m.part(sides, 1))
            match atom(x) {
            moved.add(self.el.m, self.bound(x).val, Val::NONE);
            named: Map::default(),
            Ok(found) => self.stop(Stopped::internal(Fault::WitnessNames {
            Ok(found) if !walk.names(found) => Ok(found.into()),
            Ok(found) if found == v => Ok(v.into()),
            PathCon if self.m.kind_of(d) == Some(Data) => {
            Pi => {
            ProofSort => {
            reach,
            RecTy => {
            return false;
            return false;
            return known;
            return known;
            return None;
            return self.atomic(v);
            return self.atomic(v);
            return self.barred.atoms.contains(&x);
            return self.barred.levels.binary_search(&self.m.aux(v)).is_ok();
            return self.end(v, SORT);
            return Some(found);
            return Some(line);
            return Some(u);
            return Some(v);
            return Some(v);
            return Some(v);
            return sort;
            return true;
            return v;
            return v;
            SegEntry::Cube(dims) => dims.clone(),
            SegEntry::Variable(x) => vec![(x.var, x.value)],
            self.m.force(v)
            self.m.step(v)
            self.walk(cx, entry, of)
            self.without_these(v, all)
            Some(Kind::Ext) => {
            Some(Kind::HComType) => {
            Some(Kind::Pi) => {
            Some(Kind::ProofSort) => Some(Val::STAR),
            Some(Kind::RecTy | Kind::Record) => {
            Some(Kind::Sub) => {
            Some(Kind::V) => {
            Some(w.text(inner, u))
            SORT | PRINCIPAL => self.by_form(cx, v, ty),
            Sub => {
            Subject::Type(ty) => (ty, None),
            Subject::Value(it) => (it.value, Some(self.amb(it.ty.val))),
            TCoe | StuckTCoe => {
            ty = self.m.pi_cod(pi, *arg);
            unreachable!("an extension type")
            v
            V => {
            Var => self.end(v, d),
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
            } else {
            })),
            })),
            });
        &mut self,
        &mut self,
        &mut self,
        (!self.dropped || self.m.conv(depth, ty, v, found)).then_some(found)
        (0..all.len()).map(each).collect()
        (_, Some((Imm::CofVar, x))) => Some(x),
        (cx, self.run(dims))
        (Tag::Dim, _) => v.atom(),
        [u, of]: [Val; 2],
        _ => Binder::Term,
        _ => None,
        all.iter().map(|r| self.atomic(r)).collect()
        Barred {
        before: X,
        client: Client,
        cx: Cx,
        cx: Cx,
        for &(x, _) in rho.puts() {
        for &h in &self.hypotheses {
        for _ in 0..n {
        for arg in &mut all[..last.map_or(0, |k| k + 1)] {
        for k in (0..tubes.len()).step_by(2) {
        for s in self.m.clauses(phi) {
        for x in vars {
        found
        found.ok_or(self.ended.unwrap_or(Ended::At(v, ty)))
        from: &Segment<K>,
        if !self.m.is_cof(v) {
        if !self.names(line) {
        if !self.names(u) {
        if !self.names(v) {
        if !self.names(v) {
        if !self.names(v) {
        if !v.neutral() || !Walk::new(self.el.m, &mut self.el.matches.reach, &barred).names(v) {
        if let Some(&known) = self.found.get(&(v, ty)) {
        if let Some(&known) = self.named.get(&v) {
        if let Some(found) = self.by_parts(cx, v, d) {
        if let Some(x) = atom(v) {
        if matches!(d, Val::INTERVAL | Val::COF_SORT) {
        if next == v {
        if self.barred.constants.is_some()
        if self.hypotheses.is_empty() {
        if v.flags() & self.barred.flags == 0 {
        if v.flags() & self.barred.flags == OPEN
        if v.tag() == Tag::Var {
        it
        it
        it.levels.sort_unstable();
        let (barred, v) = (Barred::of(self.el.m, hypotheses), self.el.m.open(v));
        let (binders, v) = (Vec::from_iter(binders), self.amb(value.val));
        let (depth, ty) = (cx.depth as usize, ty.unwrap_or(SORT));
        let (inner, z) = self.m.assume(cx, Val::INTERVAL);
        let (kind, parts) = (self.m.kind(v), self.m.parts(v));
        let (mut moved, mut behind) = (Puts::default(), Vec::new());
        let (parts, aux) = (self.m.parts(v), self.m.aux(v));
        let (r, sides) = (self.atomic(r)?, self.m.mk_tuple([a, b]));
        let (ty, args) = self.m.function(v);
        let (value, ty) = match of {
        let [r, a, b, e] = [0, 1, 2, 3].map(|k| parts.get(k));
        let a = self.partial(cx, phi, [a, a], |_, _| SORT)?;
        let all = self.branches(cx, phi, [u, of], |w, inner, [u, of]| {
        let all = self.m.mk_tuple(all);
        let all = Vec::from_iter(self.hypotheses.iter().map(|&h| self.bound(h).val));
        let at = self.m.app(line, z);
        let at = self.walk(inner, at, ty)?;
        let barred = Barred::of(self.el.m, binders.iter().map(|x| x.1.val));
        let binders = from.entries.iter().flat_map(|entry| match entry {
        let body = self.joined(cx, &all);
        let body = self.line(cx, line, ty)?;
        let clauses = Vec::from_iter(clauses.into_iter().map(|s| self.m.clause(s)));
        let clauses = Vec::from_iter(self.m.clauses(v));
        let d = self.m.force(ty);
        let e = self.partial(cx, phi, [e, sides], |m, sides| {
        let each = |k| {
        let former = self.m.closed(Lenv::new(Levels::NONE, lv.held()), former);
        let former = self.m.reference(Node::Data(d, k, lv.levels()));
        let found = match ty {
        let found = self.walk(cx, v, ty.unwrap_or(SORT));
        let found = self.witness(cx, v, ty).ok()?;
        let front = parts.to(parts.len() - args.len());
        let it = match self.m.kind(v) {
        let kept = Vec::from_iter(clauses.into_iter().filter(|&c| !self.names(c)));
        let last = (0..args.len()).rposition(|k| self.names(args.get(k)));
        let least = self.barred.levels.first();
        let mut all = args.to_vec();
        let mut all = Vec::new();
        let mut all = Vec::new();
        let mut dims = Vec::new();
        let mut it = Barred::default();
        let mut walk = Walk::new(self.el.m, &mut self.el.matches.reach, &barred);
        let mut walk = Walk::new(self.el.m, &mut self.el.matches.reach, &barred);
        let new = self.arguments(cx, ty, args)?;
        let next = if v.waits() {
        let Node::Ext(n, ..) = self.m.terms.node(self.m.text_in(ext)) else {
        let p = |k| parts.get(k);
        let p = |w: &Self, k| w.m.part(d, k);
        let phi = self.m.cof_eq(r, Val::ZERO);
        let Some(kind) = self.m.kind_of(v) else {
        let sort = self.m.force(sort);
        let t = self.m.out().lam(Name(0), binder, body);
        let t = self.m.out().mk(Node::Delay(body));
        let ty = (ty != SORT && ty != PRINCIPAL).then_some(ty);
        let ty = self.el.m.type_of(v);
        let v = if v.waits() {
        let v = self.m.force(v);
        let v = self.m.open(v);
        let View::Data(d, k, lv, _) = self.m.view(sort) else {
        match branches {
        match kind {
        match self.m.kind_of(d) {
        match walk.witness(self.cx.k, v, ty) {
        mut part: impl FnMut(&mut Self, Cx, [Val; N]) -> Option<Tm>,
        None
        of: Subject<V>,
        phi: Val,
        phi: Val,
        self.computed(v, &mut Map::default())
        self.dropped = true;
        self.ended = Some(Ended::At(v, ty));
        self.found.insert((v, ty), found);
        self.going()?;
        self.m.apps(former, self.m.params(sort).iter())
        self.m.deeper();
        self.m.deeper();
        self.m.eval_in(cx.env, t)
        self.m.parts(all)
        self.m.quote(inner, body)
        self.named.insert(v, it);
        self.walk(cx, next, d)
        self.without_these(v, behind)
        Some([r, a, self.walk(cx, b, SORT)?, e])
        Some(all)
        Some(all)
        Some(all)
        Some(match kind {
        Some(self.lam(cx, Binder::Dim, body))
        Some(self.m.cof_any(kept))
        Some(self.m.eval_in(cx.env, t))
        Some(self.text(inner, at))
        ty: impl Fn(&mut Machine<'h>, Val) -> Val,
        use Kind::*;
        Val::COF_SORT => Binder::Cof,
        Val::INTERVAL => Binder::Dim,
        values: [Val; N],
        Walk {
        walk.witness(self.cx.k, v, Some(ty)).unwrap_or(v)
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
        } else {
        } else {
        })
        });
        })?;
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
    ) -> Ask<V> {
    ) -> Option<Val> {
    ) -> Option<Vec<(Val, Tm)>> {
    /// [r, A, B, e]
    /// `body`, a value of `inner`, as a term.
    /// `Some`: what does not unfold is barred too, but an axiom, and so are open blanks
    /// a clause that names a barred variable was left out
    /// A definition, a declared type or an eliminator at arguments.
    /// A dimension, a cofibration or a proof.
    /// A family, less the indices that the line of a `tcoe` may have and does not read.
    /// A function of a dimension, whose values have this type.
    /// A partial element on `phi`, of the type that `ty` gives there.
    /// Arguments, each at its domain.
    /// at this part, with its type if it is no type
    /// By the value's own form; failing that, one layer down.
    /// Each is a variable of terms, of the interval or of cofibrations.
    /// Entries of the telescope `which` of a record or data type.
    /// For each clause of `phi` that names no barred dimension: the clause, and what `part` gives under it.
    /// From the type alone, or as its introduction.
    /// it, if it can be.
    /// One term that is right under all the branches.
    /// The same, where it is not known that there is one: what was left out must not matter.
    /// The value at a face may name a hypothesis that is no entry, and is not bound again where its type moves: it is written without
    /// The value at a face, as a type writes it: with no hypothesis of the match.
    /// The witness of `v` at `ty`, or of the type `v`.
    /// Whether the value, as it is spelled, may name a barred variable.
    /// φ, line, φ, line…: a tube for each branch.
    At(Val, Option<Val>),
    atoms: Vec<Atom>,
    barred: &'w Barred<'w>,
    Binder, BlankId, ConId, Cx, DefId, Kind, Lenv, Levels, Machine, Name, Node, Puts, Reach, Run,
    constants: Option<&'a dyn Looks>,
    dropped: bool,
    ended: Option<Ended>,
    flags: u64,
    fn arguments(&mut self, cx: Cx, mut ty: Val, args: Run<'h>) -> Option<Vec<Val>> {
    fn at_its_parameters(&mut self, sort: Val) -> Val {
    fn atomic(&mut self, v: Val) -> Option<Val> {
    fn atomics(&mut self, all: Run<'h>) -> Option<Vec<Val>> {
    fn branches<const N: usize>(
    fn by_form(&mut self, cx: Cx, v: Val, d: Val) -> Option<Val> {
    fn by_parts(&mut self, cx: Cx, v: Val, d: Val) -> Option<Val> {
    fn by_type(&mut self, cx: Cx, v: Val, ty: Val) -> Option<Val> {
    fn constant(&mut self, cx: Cx, v: Val) -> Option<Val> {
    fn dims_of(&mut self, mut cx: Cx, ext: Val) -> (Cx, Run<'h>) {
    fn end<T>(&mut self, v: Val, ty: Val) -> Option<T> {
    fn entries(&mut self, cx: Cx, ty: Val, which: u32, all: Run<'h>) -> Option<Vec<Val>> {
    fn joined(&mut self, cx: Cx, branches: &[(Val, Tm)]) -> Tm {
    fn lam(&mut self, cx: Cx, binder: Binder, body: Tm) -> Val {
    fn line(&mut self, cx: Cx, line: Val, ty: Val) -> Option<Tm> {
    fn line_value(&mut self, cx: Cx, line: Val, ty: Val) -> Option<Val> {
    fn partial(
    fn run(&mut self, all: impl IntoIterator<Item = Val>) -> Run<'h> {
    fn text(&mut self, inner: Cx, body: Val) -> Tm {
    fn tubes(&mut self, cx: Cx, tubes: Run<'h>, ty: Val) -> Option<Vec<Val>> {
    fn v_parts(&mut self, cx: Cx, parts: Run<'h>) -> Option<[Val; 4]> {
    fn walk(&mut self, cx: Cx, v: Val, ty: Val) -> Option<Val> {
    fn without_these(&mut self, v: Val, hypotheses: Vec<Val>) -> Val {
    found: Map<(Val, Val), Option<Val>>,
    let (value, ty) = (value.into(), ty.unwrap_or(value).into());
    levels: Vec<u32>,
    m: &'w mut Machine<'h>,
    match (v.tag(), v.as_imm()) {
    match dom {
    named: Map<Val, bool>,
    pub fn and_constants(self, looks: &'a dyn Looks) -> Barred<'a> {
    pub fn if_any(&mut self, cx: Cx, v: Val, ty: Option<Val>) -> Option<Val> {
    pub fn names(&mut self, v: Val) -> bool {
    pub fn new(m: &'w mut Machine<'h>, reach: &'w mut Reach, barred: &'w Barred<'w>) -> Self {
    pub fn of(m: &Machine, vars: impl IntoIterator<Item = Val>) -> Barred<'a> {
    pub fn value_at_a_face(&mut self, v: Val) -> Val {
    pub fn without_what_stays_behind(&mut self, v: Val, rho: &Rho<K>) -> Val {
    pub fn witness(
    pub fn witness(&mut self, cx: Cx, v: Val, ty: Option<Val>) -> Result<Val, Ended> {
    reach: &'w mut Reach,
    Tag, Tm, Val, View,
    Typed { value, ty }
    Waits(BlankId),
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
//! The witness (matches §17): of a value that does not hang on some variables, one that converts with it and does not name them.
/// In place of a type: the part is a type.
/// In place of a type: the part is what a frame eliminates.
/// The variables that may not be named.
/// Where the last attempt ended.
const PRINCIPAL: Val = Val::STAR;
const SORT: Val = Val::NONE;
fn atom(v: Val) -> Option<Atom> {
fn binder_at(dom: Val) -> Binder {
fn typed(value: Val, ty: Option<Val>) -> Typed<V> {
impl Judge<'_, '_, '_> {
impl<'a> Barred<'a> {
impl<'w, 'h> Walk<'w, 'h> {
pub enum Ended {
pub struct Barred<'a> {
pub struct Walk<'w, 'h> {
use antt_matches::sem::{Ask, Client, Rho, SegEntry, Segment, Subject, Typed};
use antt_matches::stop::Stopped;
use antt_matches::why::Fault;
use antt_tree::looks::Looks;
use antt_values::cube::{FIELDS, INDICES};
use antt_values::hash::Map;
use antt_values::value::{Atom, Imm, OPEN, atom_bit};
use antt_values::{
use crate::wait::On;
use super::{Judge, K, V, X};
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
