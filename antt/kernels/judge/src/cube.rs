













































                            _ => self.cap(r, s, a, self.pushed(mark), x),
                            Node::HCom(..) => self.hcom(r, s, a, x, self.pushed(mark)),
                        let (a, x) = (self.later(env, a), self.later(env, x));
                        let (line, x) = (self.short_line(env, tube), self.later(env, x));
                        let env = self.bind(env, s);
                        let env = self.on_top(env, t);
                        let indices = self.values(crate::eval::Args::Terms(env, ix));
                        let k = labels.iter().position(|&l| l == Name(self.aux(n)));
                        let labels = self.terms.labels(self.labels(below));
                        let x = self.eval(env, x);
                        match node {
                        return ty;
                        self.coe(s, r, line, x)
                        self.eval(env, tube)
                        self.field_type(below, parts.get(0), k.expect("a field"))
                        self.meter.words(labels.len());
                        self.sp = mark;
                        self.tcoe(r, s, line, indices, x)
                        self.vproj(r, a, b, e, x)
                        ty = self.eval(env, a);
                        }
                    && matches!(self.terms.node(Tm(self.aux(motive))), Node::Lam(_, t) if self.terms.mask(t) & 1 == 0);
                    (_, Some(tube)) => {
                    (Node::HCom(..), Some(tube)) => {
                    .derived
                    .expect("installed")
                    .former_ty,
                    .get()
                    _ => self.cof_or(a, b),
                    _ => self.fcoe(r, s, line, x),
                    _ => self.v_type(r, a, b, e),
                    _ => {
                    _ => {
                    break;
                    if dom {
                    Kind::ExtApp => self.family(below, parts.from(1)),
                    Kind::OutS => self.as_kind(below, &[Kind::Sub]).get(0),
                    let r = self.dimension(env, r);
                    n,
                    Node::And(..) => self.cof_and(a, b),
                    Node::Coe(_) => self.coe(r, s, line, x),
                    Node::TCoe(_, ix) => {
                    Node::VProj([.., x]) => {
                    p.get(0),
                    p.get(1),
                    p.get(2),
                    p.get(3),
                    part,
                    phi,
                    return self.eval(env, if r == s { cap } else { side });
                    return self.eval(env, x);
                    return self.later(env, x);
                    return self.rule(Rule::ElimFHCom, &args[..7]);
                    return Some(body);
                    self.cofibration(env, c),
                    self.delay(env, u),
                    self.delay(env, u),
                    self.dimension(env, r),
                    self.force(self.part(v, 3));
                    self.later(env, a),
                    self.later(env, v),
                    self.part(part, 2 + data.params.len() + data.sorts.len() + at as usize);
                    self.push(face);
                    self.push(r);
                    self.push(Val::nat(body.0.into()));
                    self.sp = mark;
                    Val::NONE,
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                #[cfg(antt_lower_at_once)]
                &[p.get(0), p.get(1), part, p.get(2), p.get(3)],
                &self.data_decl(DataId(id)).sorts[(self.part(ty, 1).0 >> 1) as usize].indices
                (env, t, args) = (self.bind(env, args.get(0)), b, args.from(1));
                (self.data_decl(DataId(id)).info().sorts[sort()].former_ty, 2)
                );
                .all(|r| r.tag() == Tag::Dim)
                .expect("a face of the system holds"),
                .first_face(env, faces)
                .rev()
                .take(decl.dims as usize)
                // a nest of composites is gone into by the cap, from this small frame
                0,
                0,
                0,
                1,
                [lv.word()].into_iter().chain(all.iter()),
                [r, s, cap].into_iter().chain(Self::possible(sides)),
                [r, s, ty, cap].into_iter().chain(Self::possible(tubes)),
                [r, s, ty].into_iter().chain(Self::possible(tubes)),
                ];
                ];
                _ => unreachable!("a record type"),
                _ => unreachable!(),
                args[7] = self.mk(Kind::Delay, 0, [ty]);
                assert!(self.g.con(ConId(self.aux(on))).data == d);
                c.0,
                e = self.app(self.as_kind(e, &[Kind::ExtLam]).get(0), r);
                e = self.force(e);
                face => {
                for &r in rs {
                if !constant || cfg!(antt_plain_way) {
                if args.is_empty() {
                if let end @ (Val::ZERO | Val::ONE) = self.dimension(env, r) =>
                if let Some(side) = self.push_faces(env, sides.iter().map(|x| [x[0], x[2]]), false)
                if r == s {
                if r == s {
                if ty.tag() == Tag::Data && self.data_decl(DataId(self.aux(ty))).info().plain {
                Kind::Box,
                Kind::Cap,
                Kind::HCom,
                Kind::PathCon,
                let (a, b) = (self.cofibration(env, a), self.cofibration(env, b));
                let (b, e) = (self.later(env, b), self.delay(env, e));
                let (d, (at, fields, dims)) = (DataId(self.aux(part)), self.path_parts(on));
                let (data, mark) = (self.data_decl(d), self.sp);
                let (e, x) = (self.eval(env, e), self.later(env, x));
                let (line, x) = (self.short_line(env, a), self.later(env, x));
                let (r, a) = (self.dimension(env, r), self.delay(env, a));
                let (r, s) = (self.dimension(env, r), self.dimension(env, s));
                let (r, s) = (self.dimension(env, r), self.dimension(env, s));
                let (r, s) = (self.dimension(env, r), self.dimension(env, s));
                let (r, s) = (self.dimension(env, r), self.dimension(env, s));
                let (r, u, v) = (
                let (ty, args) = self.function(n);
                let [phi, n] = self.phi_n(p.from(4));
                let args = self.values(crate::eval::Args::Terms(env, kids));
                let below = self.force(below);
                let below = self.type_of(parts.get(0));
                let c = self.cofibration(env, c);
                let cap = self.later(env, cap);
                let constant = self.kind(motive) == Kind::Clo
                let cube = self.apps(method, self.pushed(mark).iter());
                let e = self.eval(env, e);
                let line = self.line(env, body);
                let method =
                let motive = self.apps(motive, indices.iter());
                let motive = self.force(motive);
                let motive = self.part(part, 2 + self.params(part).len() + sort as usize);
                let mut args = [
                let n = self.open(n);
                let p = self.parts(v);
                let part = self.elim_part(parts.get(1), None);
                let parts = [
                let ty = self.app(motive, Val::NONE);
                let ty = self.force(self.part(v, 2));
                let x = self.eval(env, x);
                let x = self.later(env, x);
                match (node, self.push_faces(env, tubes.iter().copied(), true)) {
                match kind {
                match node {
                match node {
                match node {
                Node::RecTy(_, fields) => fields,
                Node::RecTy(labels, _) => labels,
                return (self.def_type(DefId(id), lv), parts.from(1));
                return self.pi_dom(ty);
                Rule::ElimFCoe,
                self.along(ty, args, false)
                self.audit(n, crate::held::Held::NONE, ty);
                self.cof_eq(r, s)
                self.compute_hcom(v)
                self.compute_tcoe(p.get(0), p.get(1), p.get(2), p.from(4), p.get(3))
                self.conv.types.put(n, n, ty)
                self.delay(env, body)
                self.equiv_app(e, x)
                self.eval(env, if end == Val::ZERO { a } else { b })
                self.ext_app(cube, dims, Val::NONE)
                self.ext_app(e, self.pushed(mark), Val::NONE)
                self.meter.many(fields.len());
                self.mk(Kind::ExtLam, 0, [line])
                self.mk(Kind::InS, 0, [x])
                self.mk(Kind::ProofSort, 0, [c])
                self.mk(Kind::Sub, 0, parts)
                self.mk_box(r, s, cap, self.pushed(mark))
                self.motive(part, self.aux(n), parts.from(2), parts.get(0))
                self.out_s(x)
                self.prim(op, args)
                self.push_fields(cases, d, &data.info().cons[at as usize], fields);
                self.record_decl(RecId(id))
                self.rule(Rule::RecFHCom, &args)
                self.short_line(env, body)
                self.sp = mark;
                self.tcoe_type(parts.get(0), parts.get(1), parts.get(2), parts.from(4))
                self.tick();
                self.type_of(n)
                self.vin(r, u, v)
                sym,
                Tag::Obj,
                v,
                Val::BOT => {}
                Val::TOP => {
                {
                || ty.tag() == Tag::Data && self.data_decl(DataId(self.aux(ty))).info().closed
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
            && let (Node::Var(f @ 1..), Node::Var(0)) = (self.terms.node(f), self.terms.node(z))
            (_, INDICES) => {
            (_, t) => match self.terms.node(Tm(t)) {
            (Kind::Record, _) => &self.record_decl(RecId(id)).fields,
            (Kind::Record, r) => self.record_decl(RecId(r)).labels,
            (Kind::RecTy, _) => match self.terms.node(Tm(id)) {
            )
            ),
            ),
            ),
            ),
            ),
            .from(2)
            .to(self.data_decl(DataId(self.aux(ty))).params.len())
            .unwrap_or_else(|| self.mk_frame(Kind::ExtApp, 0, e, dims.iter()))
            _ => &self.data_decl(DataId(id)).info().cons[which as usize].fields,
            _ => self.as_kind(v, &[Kind::VIn]).get(2),
            _ => self.cap(p(1), p(2), p(3), parts.from(4), on),
            _ => self.close(Kind::Thunk, env, t),
            _ => self.cofibration(env, t) == Val::TOP,
            _ => self.frame(lv, self.params(ty).iter()),
            _ => self.inst_native(f, r),
            _ => self.mk(Kind::V, 0, [r, a, b, e]),
            _ => self.mk(Kind::VIn, 0, [r, u, v]),
            _ => self.mk_frame(Kind::OutS, 0, v, []),
            _ => unreachable!("a form of the cube"),
            _ => unreachable!("an application"),
            _ => {
            _ => {
            _ => {
            _ if r == s => cap,
            _ if r == s => cap,
            _ if self.terms.weight(t) < u8::MAX => self.eval(env, t),
            _ if v.neutral() => self.mk_frame(Kind::VProj, 0, v, [r, a, b, e]),
            all.iter()
            arg
            arg
            assert!(ty.tag() == Tag::Pi);
            con.at,
            false => self.as_kind(v, &[Kind::Box]).get(2),
            false => {
            for r in dims.iter() {
            if args.is_empty() {
            Kind::App => return (self.type_of(parts.get(0)), parts.from(1)),
            Kind::Coe => self.compute_coe(v),
            Kind::Coe | Kind::StuckCoe => self.app(parts.get(2), parts.get(1)),
            Kind::Data | Kind::DataPart => {
            Kind::DimClo => self.inst_dim_clo(f, r),
            Kind::Elim => {
            Kind::ElimPart => (self.elim_type(DataId(id), sort() as u32), 2),
            Kind::ExtApp => self.ext_app(on, parts.from(1), Val::NONE),
            Kind::FCoe => self.rule(
            Kind::FHCom => {
            Kind::HCom | Kind::StuckHCom => parts.get(2),
            Kind::Moved => self.carry_out(v),
            Kind::OutS => self.out_s(on),
            Kind::Record => (
            Kind::Record => self.frame(lv, self.parts(ty).from(1).iter()),
            Kind::RecTy => self.enter(ty).0,
            Kind::Rigid | Kind::Call | Kind::Op => {
            Kind::Rigid | Kind::Call | Kind::Op | Kind::App => {
            Kind::TCoe => {
            Kind::TCoe | Kind::StuckTCoe => {
            Kind::Thunk | Kind::Moved | Kind::Put => {
            Kind::VProj => self.vproj(p(1), p(2), p(3), p(4), on),
            Kind::VProj | Kind::Cap => parts.get(3),
            known = self.force(known);
            known = self.type_of(e);
            let (mut env, mut t) = self.enter(ty);
            let body = if lines {
            let body = Tm((self.slot(at).get() >> 1) as u32);
            let e = self.app(e, Val::STAR);
            let mut e = e;
            let sym = if self.g.sym(con.data.0) != 0 { SYM } else { 0 };
            let value = earlier(self, k - 1 - x as usize);
            match self.cofibration(env, face) {
            node @ (Node::And(a, b) | Node::Or(a, b)) => {
            node @ (Node::Coe([r, s, a, x])
            node @ (Node::HCom([r, s, a, x], tubes) | Node::Cap([r, s, a, x], tubes)) => {
            node @ (Node::V([r, a, b, e]) | Node::VProj([r, a, b, e, _])) => {
            Node::Bot => Val::BOT,
            Node::Box([r, s, _, cap], sides) => {
            Node::CofSort => Val::COF_SORT,
            Node::Eq(r, s) => self.dimension(env, r) == self.dimension(env, s),
            Node::Eq(r, s) => {
            Node::ExtApp(e, rs) => {
            Node::ExtLam(body) => {
            Node::InS(x) => {
            Node::Interval => Val::INTERVAL,
            Node::One => return Val::ONE,
            Node::One => Val::ONE,
            Node::OutS(x) => {
            Node::PrfSort(c) => {
            Node::Prim(op, kids) => {
            Node::Star => Val::STAR,
            Node::Sub(a, c, u) => {
            Node::Sym(p) => Val::imm(Imm::Symbol, p.0),
            Node::Sym(p) if self.symbol_holds(env.lv.held(), p) => Val::TOP,
            Node::Sys(faces) => self
            Node::Top => Val::TOP,
            Node::VIn([r, .., a, b]) | Node::V([r, a, b, _])
            Node::VIn([r, .., u, v]) => {
            Node::VProj([r, .., e, x]) if self.dimension(env, r) == Val::ZERO => {
            Node::VProj([r, .., x]) if self.dimension(env, r) == Val::ONE => self.eval(env, x),
            Node::Zero => return Val::ZERO,
            Node::Zero => Val::ZERO,
            None => self.mk(
            None => self.mk(
            rest.from(con.fields as usize),
            rest.to(con.fields as usize),
            return e;
            return known;
            return self.as_kind(v, &[Kind::InS]).get(0);
            return self.coe(s, r, tube, v);
            return self.equiv_app(e, v);
            return self.fetch(env, f - 1);
            return self.part(n, 0);
            return v;
            self.cell(n)
            self.conv.types.get(n, n).unwrap_or(Val::NONE)
            self.make(
            self.mk(Kind::Coe, 0, [r, s, line, arg])
            self.mk(Kind::FCoe, 0, [r, s, line, arg])
            self.slot(at).set(body.0);
            self.slot(env.top - 1 - x as usize).set(value.0);
            self.sp = mark;
            self.tick();
            Some(side) => self.app(side, Val::STAR),
            Some(tube) => self.app(tube, s),
            true => self.mk_frame(
            true => self.set_cell(n, ty),
            ty = self.eval(env, t);
            ty = self.force(ty);
            ty.tag() == Tag::Imm
            unreachable!("an extension type")
            Val::ONE => b,
            Val::ONE => v,
            Val::ONE => v,
            Val::TOP => self.app(self.part(ty, 2), Val::STAR),
            Val::ZERO => self.app(a, Val::STAR),
            Val::ZERO => self.app(u, Val::STAR),
            while let Node::Pi(a, b) = self.terms.node(t) {
            {
            | Node::FCoe([r, s, a, x])
            | Node::TCoe([r, s, a, x], _)) => {
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            },
            },
            };
        &mut self,
        &mut self,
        (
        (self.frame(env.lv, dims.iter()), family, faces)
        (ty, parts.from(front))
        )
        );
        assert!(
        assert!(dims.len() == n as usize);
        assert!(n.neutral());
        assert!(r.tag() == Tag::Dim);
        assert!(self.is_cof(c));
        c
        env.top += k;
        env: Env,
        face.unwrap_or_else(|| {
        faces: impl Iterator<Item = [Tm; 2]>,
        for [face, body] in faces {
        for at in (mark + 1..self.sp).step_by(2) {
        for x in self.free(entry, false).filter(|&x| (x as usize) < k) {
        if !e.neutral() {
        if !v.neutral() {
        if known != Val::NONE && !cfg!(antt_plain_way) {
        if known == Val::NONE {
        if let Node::App(f, &[z]) = self.terms.node(t)
        if let Some(tube) = self.live(tubes) {
        if n.tag() == Tag::Var {
        if r == s {
        if r == s {
        if r == s || self.kind(line) == Kind::Delay && closed(self.part(line, 0)) {
        if r == Val::ZERO {
        k: usize,
        let (con, mark) = (self.g.con(c), self.sp);
        let (entry, mark) = (self.tele(ty, which)[k], self.sp);
        let (env, _, faces) = self.enter_ext(ty, dims);
        let (env, family, _) = self.enter_ext(ty, dims);
        let (env, t) = self.enter(ty);
        let (id, parts) = (self.aux(v), self.parts(v));
        let (kind, parts) = (self.kind(n), self.parts(n));
        let (lv, sort) = (Lenv::of(parts.get(0)), || (parts.get(1).0 >> 1) as usize);
        let (part, p) = (self.elim_part(cases, Some(sort)), self.parts(on));
        let (ty, front) = match self.kind(v) {
        let [_, body] = faces.iter().find(|f| self.holds(env, f[0]))?;
        let at = faces.iter().step_by(2).position(|c| c == Val::TOP)?;
        let c = self.atomic(env, t);
        let closed = |ty: Val| {
        let con = self.g.con(ConId(self.aux(p)));
        let decl = &self.data_decl(con.data).cons[con.at as usize];
        let e = self.open(e);
        let env = self.frame(lv, all.iter());
        let f = self.proj(e, self.rules().first);
        let face = self.first_face(env, &decl.boundary);
        let id = self.aux(ty);
        let known = if n.stuck() {
        let labels = self.terms.labels(self.labels(ty));
        let lv = Lenv::of(self.part(ty, 0));
        let mark = self.sp;
        let mark = self.sp;
        let mark = self.sp;
        let mark = self.sp;
        let mark = self.sp;
        let motive = self.part(part, 2 + self.params(part).len() + sort as usize);
        let mut env = self.enter_tele(ty);
        let Node::Ext(n, family, faces) = self.terms.node(t) else {
        let p = |k| parts.get(k);
        let pairs = (0..faces.len() / 2).map(move |k| [faces.get(2 * k), faces.get(2 * k + 1)]);
        let parts = self.as_kind(p, &[Kind::PathCon]);
        let r = self.atomic(env, t);
        let r = self.force(a);
        let rest = parts.from(1 + self.data_decl(con.data).params.len());
        let ty = match kind {
        let ty = self.force(ty);
        let ty = self.later(Env { top: self.sp, lv }, ty);
        let ty = self.type_of(v);
        let v = match self.terms.node(t) {
        let v = self.eval(env, entry);
        let v = self.eval(env, family);
        let v = self.first_face(env, faces);
        let v = self.open(v);
        let v = self.open(v);
        let v = self.open(v);
        lines: bool,
        match (self.kind(ty), self.aux(ty)) {
        match (self.kind(ty), which) {
        match kind {
        match n.stuck() {
        match r {
        match r {
        match r {
        match self.as_kind(ty, &[Kind::Sub]).get(1) {
        match self.kind(f) {
        match self.kind(on) {
        match self.kind(ty) {
        match self.kind(v) {
        match self.live(sides) {
        match self.live(tubes) {
        match self.terms.node(t) {
        match self.terms.node(t) {
        match v.neutral() {
        mut earlier: impl FnMut(&mut Self, usize) -> Val,
        None
        pairs.filter(|p| p[0] != Val::BOT).flatten()
        r
        self.app(f, u)
        self.apps(motive, indices.iter().chain([on]))
        self.as_kind(ty, &[Kind::Data, Kind::DataPart, Kind::ElimPart])
        self.as_kind(ty, &[Kind::Ext]);
        self.as_kind(ty, if which == FIELDS { RECORDS } else { SORTS });
        self.as_kind(ty, RECORDS);
        self.cube_frame(self.kind(frame), on, self.parts(frame))
        self.entry_type(ty, FIELDS, k, |m, j| m.proj(record, labels[j]))
        self.force(v)
        self.line(env, t)
        self.meter.many(faces.len());
        self.meter.many(faces.size_hint().0);
        self.meter.probe();
        self.meter.probe();
        self.meter.words(faces.len());
        self.on_a_face(known, dims)
        self.parts(ty).from(2 + self.params(ty).len())
        self.raise_sp(env.top);
        self.sp = mark;
        self.sp = mark;
        self.sp = mark;
        self.sp = mark;
        self.tick();
        Some(faces.get(2 * at + 1))
        Some(self.eval(env, *body))
        ty
        ty
        ty: Val,
        v
        v
        v
        which: u32,
        while !args.is_empty() || dom {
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
        } else {
        } else {
        } else {
        })
        };
        };
        };
        };
        };
        };
    ) -> Option<Tm> {
    ) -> Val {
    // Telescopes, and the type of a neutral.
    /// `a` and `e` are partial elements on r = 0.
    /// `e @ r̄`. `known`: the type of `e` in head form, if it is in hand.
    /// A `DimClo` or a `Native` at one argument.
    /// A `Moved`, `Coe`, `TCoe` or `HCom` cell, computed; the result may wait.
    /// A constructor with dimensions at its parameters, fields and dimensions.
    /// A dimension or a cofibration. A large text is evaluated once for all its mentions.
    /// A function of the dimension; of `z. f z`, f.
    /// An `ExtApp`, `OutS`, `VProj` or `Cap` frame, made on `on`.
    /// An extension type's parts at dimensions. Whoever asks puts `sp` back.
    /// At a sort that has indices.
    /// e.0 u
    /// Every node from `Interval` to `VProj` but `Ext`, and `Prim`.
    /// Of a sort at its parameters, with or without its indices.
    /// Put off, but for the rules that read the ends and the faces alone. `tubes`: φ, line, φ, line…
    /// Put off, but where the ends meet, or the line shows itself constant at a universe or a closed declaration.
    /// The body of the first face that holds.
    /// The constructor's place, its fields and its dimensions.
    /// The eliminator at a `PathCon`, `FHCom` or `FCoe`.
    /// The environment of a type's telescopes. Whoever asks puts `sp` back.
    /// The faces that can still hold.
    /// The line or partial element of the first face that holds.
    /// The motive of an `ElimPart` of this sort at indices and a scrutinee.
    /// The same from the frame's parts, the first of which is not read.
    /// The telescope `which` of a record or data type in head form, without its environment.
    /// The text under the first face that holds; if none does, pushes each face that can, with its line or partial element.
    /// The type of a neutral (extension-types.md, 12).
    /// The type of entry `k`. `earlier` is asked for the entries that it names.
    /// The type of field `k` of `record : ty`.
    /// The type of the function in an application or a constant at arguments, and the arguments.
    /// What is left of a function type after these arguments, or with `dom` the domain that comes next.
    fn atomic(&mut self, env: Env, t: Tm) -> Val {
    fn dimension(&mut self, env: Env, t: Tm) -> Val {
    fn first_face(&mut self, env: Env, faces: &[[Tm; 2]]) -> Option<Val> {
    fn holds(&mut self, env: Env, t: Tm) -> bool {
    fn possible(faces: Run<'h>) -> impl Iterator<Item = Val> + 'h {
    fn push_faces(
    fn short_line(&mut self, env: Env, t: Tm) -> Val {
    pub fn cap(&mut self, r: Val, s: Val, ty: Val, tubes: Run<'h>, v: Val) -> Val {
    pub fn coe(&mut self, r: Val, s: Val, line: Val, arg: Val) -> Val {
    pub fn elim_cube(&mut self, sort: u32, cases: Val, indices: Run<'h>, on: Val) -> Val {
    pub fn equiv_app(&mut self, e: Val, u: Val) -> Val {
    pub fn eval_cube(&mut self, env: Env, t: Tm) -> Val {
    pub fn ext_app(&mut self, e: Val, dims: Run<'h>, mut known: Val) -> Val {
    pub fn fcoe(&mut self, r: Val, s: Val, line: Val, arg: Val) -> Val {
    pub fn force_cube(&mut self, v: Val) -> Val {
    pub fn hcom(&mut self, r: Val, s: Val, ty: Val, cap: Val, tubes: Run<'h>) -> Val {
    pub fn inst_cube(&mut self, f: Val, a: Val) -> Val {
    pub fn mk_box(&mut self, r: Val, s: Val, cap: Val, sides: Run<'h>) -> Val {
    pub fn out_s(&mut self, v: Val) -> Val {
    pub fn path_con(&mut self, c: ConId, lv: Lenv, all: Run<'h>) -> Val {
    pub fn replay_cube(&mut self, frame: Val, on: Val) -> Val {
    pub fn type_of(&mut self, n: Val) -> Val {
    pub fn v_type(&mut self, r: Val, a: Val, b: Val, e: Val) -> Val {
    pub fn vin(&mut self, r: Val, u: Val, v: Val) -> Val {
    pub fn vproj(&mut self, r: Val, a: Val, b: Val, e: Val, v: Val) -> Val {
    pub(crate) fn along(&mut self, mut ty: Val, mut args: Run<'h>, dom: bool) -> Val {
    pub(crate) fn cofibration(&mut self, env: Env, t: Tm) -> Val {
    pub(crate) fn cube_frame(&mut self, kind: Kind, on: Val, parts: Run<'h>) -> Val {
    pub(crate) fn enter_ext(&mut self, ty: Val, dims: Run<'h>) -> (Env, Tm, &'h [[Tm; 2]]) {
    pub(crate) fn enter_tele(&mut self, ty: Val) -> Env {
    pub(crate) fn entry_type(
    pub(crate) fn family(&mut self, ty: Val, dims: Run<'h>) -> Val {
    pub(crate) fn field_type(&mut self, ty: Val, record: Val, k: usize) -> Val {
    pub(crate) fn function(&mut self, v: Val) -> (Val, Run<'h>) {
    pub(crate) fn indices(&self, ty: Val) -> Run<'h> {
    pub(crate) fn labels(&self, ty: Val) -> Labels {
    pub(crate) fn live(&mut self, faces: Run) -> Option<Val> {
    pub(crate) fn motive(&mut self, part: Val, sort: u32, indices: Run<'h>, on: Val) -> Val {
    pub(crate) fn on_a_face(&mut self, ty: Val, dims: Run<'h>) -> Option<Val> {
    pub(crate) fn params(&self, ty: Val) -> Run<'h> {
    pub(crate) fn path_parts(&self, p: Val) -> (u32, Run<'h>, Run<'h>) {
    pub(crate) fn tele(&self, ty: Val, which: u32) -> &'h [Tm] {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
//! The forms of the cube: how they evaluate, and the rules that need no look at a type's former. The type of a neutral.
/// Which telescope of a type is meant: a constructor's fields by its place, or one of these.
const RECORDS: &[Kind] = &[Kind::RecTy, Kind::Record];
impl<'h> Machine<'h> {
pub const FIELDS: u32 = u32::MAX - 1;
pub const INDICES: u32 = u32::MAX;
pub const SORTS: &[Kind] = &[Kind::Data, Kind::DataPart];
use crate::globals::{ConId, DataId, DefId, RecId};
use crate::kan::Rule;
use crate::machine::Machine;
use crate::term::{Labels, Name, Node, Tm};
use crate::value::*;
}
