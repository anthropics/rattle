







































                            Rule::CoeVAlong
                            Rule::CoeVToOne
                            self.frame(Lenv::of(self.part(x, 0)), self.parts(x).from(1).iter());
                        "j"
                        "z"
                        (Rule::CoeArrow, self.pi_cod(ty, Val::NONE))
                        (self.aux(x), fields, dims)
                        .chain(dims.iter()),
                        .chain(fields.iter())
                        .into_iter()
                        .is_some_and(|it| self.same_literal(it, tree))
                        cofs.extend(faces.iter().map(|f| self.atomic(env, f[0])));
                        let (_, fields, dims) = self.path_parts(x);
                        let boundary = self.boundary(first, dims);
                        let con = self.con_ref(ConId(self.aux(x)));
                        let env =
                        let f = self.rule(rule, &args);
                        let faces = &self.data(con.data).cons[con.at as usize].boundary;
                        let free = matches!(self.terms.node(self.text_in(ty)), Node::Ext(_, _, []));
                        let rule = if free { Rule::CoeExtFree } else { Rule::CoeExt };
                        let rule = if s == Val::ONE {
                        self.as_kind(x, &[Kind::PathCon]);
                        self.cof_any(boundary.iter().step_by(2))
                        self.compute_tcoe(r, s, args[2], Run::EMPTY, arg)
                        self.cube(ty, f)
                        self.rule(rule, &[r, s, a, b, e, arg])
                        } else {
                        };
                       (= r 0) [y (@ (app (.1 (app (.1 (e s *)) N)) (, u (⟨⟩ [_ N]))) y)]
                       (= r 1) [y (.0 (app (.1 (e s *)) N))])]) [O
                       (= r r') [v=z (coe v z [y:D (D y)] (coe t' v [y:D (D y)] M))])]) [Q
                       ∀φ [v=z (coe v z [y:D (D y)] (coe t' v [y:D (D y)] (coe r r' [x:B (B x (S' x))] M)))]
                    &[r, s, from, to, a, b, always, meet, arg],
                    &[r, s, line, e, c.get(0), c.get(1), phi, n, c.get(3)],
                    &[r, s, line, f.get(0), f.get(1), f.get(2), f.get(3)],
                    (false, false) => self.rule(Rule::TCoePath, &[r, s, line, e, x, xi]),
                    (false, true) => self.rule(Rule::TCoePathFree, &[r, s, line, e, x, xi]),
                    (true, false) => self.rule(Rule::TCoePoint, &[r, s, line, x]),
                    (true, true) => self.stage(line, r, x, s, false),
                    .1
                    .expect("a constructor")
                    .get(number(a(1)) as usize)
                    .hcom_plain(cell, ty)
                    .unwrap_or_else(|| formal(self, Kind::StuckHCom)),
                    [c.get(0), c.get(1), c.get(3), phi, b].map(|v| along(self, v));
                    [Val::nat(c.into())]
                    _ => (Rule::CoePi, ty),
                    _ => self.elim(sort, first, indices, last),
                    _ => self.ext_app(a(1), dims, first),
                    _ => self.rule(Rule::CoeData, &args),
                    _ if self.indices(ty).is_empty() => {
                    at.as_flattened(),
                    cap,
                    cap,
                    clause,
                    dims.push(self.part(first, 2));
                    faces,
                    first = self.open(self.part(first, 0));
                    j => self.rule(Rule::CoeVAcross, &[r, s, j, a, b, e, arg]),
                    j if j == Val::dim(z) => {
                    Kind::Ext => {
                    let entry = self.filler(ty, FIELDS, k, [r, s, phi, n, cap]);
                    let field = self.proj(arg, label);
                    line,
                    lines,
                    n,
                    n,
                    Node::Pi(_, b) if !self.names_inner(b, 1) => {
                    None => {
                    number(self.as_kind(first, &[Kind::ElimPart]).get(1)),
                    p(self, 0),
                    p(self, 0),
                    p(self, 1),
                    p(self, 1),
                    p(self, 2),
                    p(self, 3),
                    p(self, 3),
                    phi,
                    phi,
                    Prim::Bdry => self.on_a_face(first, dims).expect("a face holds"),
                    Prim::Face => {
                    Prim::Fam => self.family(first, dims),
                    Prim::Motive => self.motive(first, sort, indices, last),
                    r,
                    r,
                    return self.name(if number(parts.get(1)) == FIELDS {
                    Rule::TCoeFCoe,
                    Rule::TCoeFHCom,
                    s,
                    s,
                    self.as_con(tube).filter(|it| it.0 == c)?.1,
                    self.cof_eq(c.get(0), c.get(1))
                    self.ground(tube, &mut nodes)
                    self.indices(ty),
                    self.push(entry);
                    self.push(field);
                    self.tick();
                    Some((c, fields)) => (c.0, fields, Run::EMPTY),
                    tube,
                    Val::BOT
                    }
                    }
                    }
                    }
                    }
                    }
                    } else {
                    });
                  δ [x:A (coe x r' [y:A (A y)] (coe r x [y:A (A y)] M))]) [P
                  ∀φ [x:A (coe x r' [y:A (A y)] (let (B x) [E (coe (S' x) (S x) [v:E (E v)] (coe r x [y:B (B y (S' y))] M))]))]
                 (face (L r) i) [z:L (coe z s [w:L (fam (L w) i)] (bdry (L z) i))])])"
                &data.info().cons[at as usize].target,
                )
                )
                ));
                );
                );
                .concat();
                .copied()
                .get(&self.line_key(line))
                .unwrap_or_default()
                ]
                ];
                ];
                _ => break,
                arg
                assert!(matches!(ty.as_imm(), Some((Imm::Type, _))));
                assert!(ty.stuck(), "a line of Kan types");
                CALLED => parts.get(1),
                env,
                false => formal(self, Kind::FHCom),
                FILLING => parts.get(5),
                FILLING if parts.get(4) == Val::BOT => {
                for &label in self.terms.labels(labels) {
                for k in 0..self.tele(ty, FIELDS).len() {
                found.push((
                gains |= line != tubes.get(k + 1) && tube.flags() & (OPEN | clause.dom & SYM) != 0;
                Kind::StuckCoe
                Kind::StuckTCoe
                last,
                let (c, fields, dims) = match self.as_con(x) {
                let (fields, from) = (self.pushed(mark), self.sp);
                let (line, labels, mark) = (along(self, ty), self.labels(ty), self.sp);
                let (mut cofs, mark) = (Vec::new(), self.sp);
                let (mut dims, mut first) = (vec![r], f);
                let (point, xi) = (cofs.is_empty(), self.cof_any(cofs));
                let (r, s, indices) = (self.force(a(1)), self.force(a(2)), self.force(last));
                let (r, x, y) = (self.force(a(1)), self.force(a(2)), self.force(last));
                let (rule, rest) = match self.terms.node(self.text_in(ty)) {
                let (s, indices) = (self.force(a(1)), self.force(a(3)));
                let (sort, indices) = (
                let (ty, which) = (self.force(p(0)), number(p(1)));
                let (ty, which, tuple) = (self.at(p(0), r), number(p(1)), self.open(p(4)));
                let [a, b, e] = [1, 2, 3].map(|k| along(self, self.part(ty, k)));
                let [faces, lines] = self.phi_n(self.parts(ty).from(4));
                let [from, to, a, phi, b] =
                let [phi, b] = self.phi_n(c.from(4));
                let [phi, n] = self.phi_n(c.from(4));
                let [phi, n] = self.phi_n(tubes);
                let always = self.for_all(z, phi);
                let args = [
                let args = [
                let args = [
                let args = [r, s, along(self, ty), arg];
                let at = [r, s].map(|end| [from, to, phi, b].map(|line| self.app(line, end)));
                let c = self.parts(ty);
                let c = self.parts(x);
                let con = self.force(last);
                let constant = c.get(0) != Val::dim(z) && c.get(1) != Val::dim(z);
                let dims = self.as_kind(dims, &[Kind::Rec]);
                let dims = self.force(last);
                let dims = self.mk_tuple(dims.into_iter().rev());
                let dom = along(self, dom);
                let dom = self.pi_dom(ty);
                let entry = self.entry_type(ty, which, k, |_, _| Val::NONE);
                let f = self.mk(Kind::Native, CUBE, [f, left, r]);
                let f = self.parts(x);
                let f = self.rule(Rule::HComExt, &[r, s, ty, phi, n, cap]);
                let field = self.filler(ty, which, k, [r, s, phi, n, cap]);
                let filler = |m: &mut Self, j| m.filler(ty, which, j, [p(3), r, p(4), p(5), p(6)]);
                let filler = |m: &mut Self, j| m.moved_entry(p(0), which, j, p(3), r, tuple);
                let left = Val::nat(u64::from(number(p(1))) - 1);
                let line = m.called(line, found[k].3);
                let line = m.dim_clo(j, of(k), Subst::ID);
                let line = self.subst(tubes.get(k + 1), clause);
                let mark = self.sp;
                let meet = if constant {
                let rest = along(self, rest);
                let tube = self.at(line, Val::dim(j));
                let tubes = lines(self, &|at| found[at].1);
                let tubes = lines(self, &|at| found[at].2.get(k));
                let ty = self.force(a(1));
                let x = self.mk_tuple(
                m.called(part, line)
                m.frame(Lenv::NONE, [face, line]);
                match (point, indices.is_empty()) {
                match kind {
                match op {
                match op {
                match self.part(ty, 0) {
                MOVING => parts.get(0),
                part
                self.app(self.part(first, 0), dims)
                self.as_con(con)
                self.as_kind(ty, SORTS);
                self.as_kind(ty, SORTS);
                self.cof_any(tubes.iter().step_by(2)),
                self.cube(ty, f)
                self.data(DataId(self.aux(ty))).info().cons[which as usize].dependent[k]
                self.entry_type(ty, which, number(p(2)) as usize, filler)
                self.entry_type(ty, which, number(p(2)) as usize, filler)
                self.filler(ty, which, k, [r, s, phi, n, cap])
                self.hcom(r, s, entry, fields.get(k), tubes)
                self.mk(Kind::ExtLam, 0, [f])
                self.mk(Kind::Native, TUBES, tubes.iter()),
                self.mk(Kind::Rec, labels.0, self.pushed(from).iter())
                self.mk(Kind::Rec, self.labels(ty).0, self.pushed(mark).iter())
                self.mk(Kind::StuckCoe, 0, parts.iter())
                self.push(field);
                self.push_moved(line, FIELDS, r, s, fields);
                self.rule(
                self.rule(
                self.rule(rule, &[r, s, rest, arg, dom])
                self.rule(Rule::CoeComposite, &args)
                self.rule(Rule::HComComposite, &args)
                self.rule(Rule::HComV, &args)
                self.sp = mark;
                self.stage(first, r, x, y, matches!(op, Prim::Target))
                self.tcoe(first, s, a(2), self.as_kind(indices, &[Kind::Rec]), last)
                self.tcoe_type(r, s, first, self.as_kind(indices, &[Kind::Rec]))
                self.terms.labels(self.labels(first))[number(a(1)) as usize],
                tree = tree.filter(|&tree| {
                true => self
                TUBES if !parts.is_empty() => Self::live(parts).unwrap_or(parts.get(1)),
                while self.header(first).len() == 3 {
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
                });
                };
                };
                };
             (= i 0) [y (app (.0 (e *)) (hcom r y (A *) b φ [z (N z)]))]
             (= i 1) [y (hcom r y B b φ [z (N z)])]))"
             (= j 0) [z (coe z s [w (B w)] (app (.0 (e z *)) (coe r z [w (A w *)] u)))]
             (= j 1) [z (coe z s [w (B w)] (coe r z [w (B w)] u))]))"
             (= s s') [y (hcom r y A b ψ [w (N w)])])
             (hcom 1 s (B s) N (= r 0) [y N] (= r s) [y N] (= s 0) [y (@ (.1 (O *)) y)]))])])"
             φ [y (coe s' s [z (B z)] (hcom r y (B s') b ψ [w (N w)]))]
             φ [y (vproj i (A *) B (e *) (N y))]
             ψ [y (cap s s' A (N y) φ [z (B z)])]
            && self.kind_of(opened) == Some(Kind::Native)
            (from, tuple)
            (Val::NONE, Val::NONE)
            ));
            ),
            .dependent
            .enumerate()
            .iter()
            // (a reader is shown the call)
            2 => [tubes.get(0), tubes.get(1)],
            [ty, Val::nat(which.into()), k, r, phi, n, b],
            ],
            _ => [
            _ => return Self::is_literal(v).then_some(v),
            _ => {
            _ => {
            _ => {
            _ => {
            _ => {
            assert!(matches!(ty.as_imm(), Some((Imm::Type, _))));
            CALLED => self.app(p(0), r),
            const ALL: &[Prim] = &[$(Prim::$name),*];
            CUBE => {
            CUBE if number(p(1)) == 1 => {
            false => 512,
            false => line,
            FIELDS => k > 0,
            FILLING,
            for (k, &face) in faces.iter().enumerate() {
            for clause in self.clauses(tubes.get(k)) {
            for k in 0..fields.len() {
            if v.tag() == Tag::Dim || m.is_cof(v) {
            Kind::Data,
            Kind::Ext => {
            Kind::HComType => {
            Kind::Native,
            Kind::Pi => self.rule(Rule::HComPi, &[r, s, ty, phi, n, cap]),
            Kind::V => {
            let (face, body) = (self.atomic(env, face), self.delay(env, body));
            let [phi, n] = self.phi_n(tubes);
            let entry = self.moved_entry(line, which, k, from, to, tuple);
            let env = Env { top: self.sp, lv };
            let field = if dependent {
            let field = self.ground(field, nodes)?;
            let from = m.sp;
            let indices = self.values(crate::eval::Args::Terms(
            let kind = if indices.is_empty() {
            let part = m.dim_clo(z, v, Subst::ID);
            let parts = self.parts(opened);
            let pi = self.force(self.held_at(f, 3));
            let x = if self.names_lines { arg } else { x };
            line = match self.aux(opened) {
            m.pushed(from)
            MOVING => {
            None => {
            own,
            parts.from(4),
            parts.get(0),
            parts.get(0),
            parts.get(1),
            parts.get(1),
            parts.get(3),
            Prim::Cod => self.pi_cod(first, last),
            Prim::Entry => self.proj(
            Prim::Entry if first.tag() == Tag::Data => {
            Prim::Fam | Prim::Face | Prim::Bdry | Prim::At => {
            Prim::Indices => self.mk_tuple(self.indices(first).iter()),
            Prim::Land => {
            Prim::Motive | Prim::Elim => {
            Prim::Target | Prim::Stage => {
            Prim::TCoe => {
            pub const WORDS: &[&str] = &[$($word),*];
            return formal(self, Kind::HComType);
            return formal(self, Kind::StuckHCom);
            return match self.data(DataId(self.aux(ty))).info().plain {
            return None;
            return None;
            return self.coe(r, s, line, arg);
            return self.mk(kind, 0, [r, s, line, x].into_iter().chain(indices.iter()));
            return Some(known);
            return Some(self.con(c, self.pushed(mark)));
            return Some(self.pi_dom(pi));
            return tree;
            Rule::FillCom
            Rule::FillHCom
            self.aux(end),
            self.con(c, self.pushed(mark + data.params.len()))
            self.conv.trees = (self.meter.spent() + worth, (2 * worth).min(1 << 50));
            self.force(parts.get(2)),
            self.force(parts.get(3)),
            self.frame(lv, dims.iter());
            self.mk_tuple(indices.iter())
            self.path_con(c, lv, self.pushed(mark))
            self.push(body);
            self.push(entry);
            self.push(face);
            self.push(field);
            self.push(field);
            self.pushed(mark).iter(),
            self.sp = mark + k;
            self.tick();
            self.written_lines
            Some(kind @ (Kind::Ext | Kind::Data)) => {
            Some(Kind::Data) if self.data(DataId(self.aux(ty))).info().closed => arg,
            Some(Kind::FCoe) => {
            Some(Kind::FHCom) => {
            Some(Kind::HComType) => {
            Some(Kind::Pi) => {
            Some(Kind::RecTy | Kind::Record) => {
            Some(Kind::V) => {
            Tag::Con => self.aux(v),
            Tag::Con0 => return plain(self, v.payload() as u32).then_some(v),
            Tag::Data,
            tree = self.computed_tree(cap);
            true => self.mk(Kind::Native, CALLED, [line, name]),
            true => u32::MAX,
            TUBES => self.app(Self::live(parts).expect("a face holds"), r),
            unreachable!()
            v = self.cell(v);
            v = self.force(v);
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            };
            };
            };
            };
           (box t t' (A r') (hcom t t' (A r') P ψ [v=z (coe v t [y:D (D y)] (Q v))] (= r r') [v=z (O v)]) ψ [y:D (D y)] (Q t'))])])])"
           (coe r s [l=j (motive E T (hcom r l T b φ [k:N (N k)]))] (elim E T b))
           (hcom r r' A (cap s s' A b φ [z (B z)])
           (hcom r s (B s) (coe r s [z (B z)] (vproj j (A r *) (B r) (e r *) u))
           (hcom r s B (vproj i (A *) B (e *) b)
           (vin s (A s *) (B s) (e s *) (.0 (O *))
           ξ [y (fcoe y r [z:L (land L z s (target L r x z))] (tcoe y s L (target L r x y) (stage L r x y)))])"
           φ [j:N (coe j s [l=j (motive E T (hcom r l T b φ [k:N (N k)]))] (elim E T (N j)))])"
           φ [z:B (B z)] (hcom r r' (B s') b ψ [w (N w)]))"
          (let (hcom r r' (A r') (coe r r' [y:A (A y)] (O s))
          (let (λ [_ (hcom 1 0 (× (A s *) [a (Path (B s) (app (.0 (e s *)) a) N)]) (.0 (app (.1 (e s *)) N))
          (let (λ [z (hcom t z (D z) (coe t z [y:D (D y)] P)
        "(box s s' A
        "(coe r s [z (B z)] (vproj r (A r *) (B r) (e r *) u))"
        "(coe r s [z=w (motive E (L z) (fcoe r z [w:L (L w)] v))] (elim E (L r) v))"
        "(fcoe r s [z:D (land D z s (indices (D z)))] (tcoe r s D (indices (D r)) v))"
        "(fcoe s r [z:L (land L z s (target L r x z))] (stage L r x s))"
        "(fcoe u v [y:F (land L r s (indices (F y)))] (tcoe r s L (indices (F u)) w))"
        "(hcom r s (motive E T (hcom r s T b φ [k:N (N k)]))
        "(hcom r s (P s) (coe r s [l=j (P l)] (elim E T b)) φ [j:N (coe j s [l=j (P l)] (elim E T (N j)))])"
        "(hcom r z (A z) (coe r z [w:A (A w)] (entry T k b)) φ [j:N (coe j z [w:A (A w)] (entry T k (N j)))])"
        "(hcom r z (A z) (entry T k b) φ [j:N (entry T k (N j))])"
        "(hcom s r (land L r s e) (fcoe s r [z:L (land L z s (target L r x z))] (stage L r x s))
        "(hcom s r (land L r s e) (stage L r x s) ξ [y (tcoe y s L e (stage L r x y))])"
        "(hcom u v (land L r s e) (tcoe r s L e w) φ [j:N (tcoe r s L e (N j))])"
        "(let (coe r s [z (B z)] (vproj r (A r *) (B r) (e r *) u)) [N
        "(let (λ [z (hcom s' z (A r) (cap s s' (A r) M φ [z:C (C z)]) φ [v=z (coe v s [z:C (C z)] (coe s' v [z:C (C z)] M))])]) [O
        "(vin i (A *) B (e *) (hcom r s (A *) b φ [z (N z)])
        "(vin j (A s *) (B s) (e s *) (coe r s [z (A z *)] u)
        "(λ [i (coe r s [w:L (fam (L w) i)] (at (L r) e i))])"
        "(λ [i (hcom r s (fam (L s) i) (coe r s [w:L (fam (L w) i)] (at (L r) e i))
        "(λ [i (hcom r s (fam T i) (at T e i) (face T i) [_ (bdry T i)] φ [z:N (at T (N z) i)])])"
        "(λ [x (coe r s [z:B (B z)] (f (coe s r [w:A (A w)] x)))])"
        "(λ [x (coe r s [z:P (cod (P z) (coe s z [w:A (A w)] x))] (f (coe s r [w:A (A w)] x)))])"
        "(λ [x (hcom r s (cod T x) (f x) φ [j:N (N j x)])])"
        #[derive(Clone, Copy)]
        #[derive(Clone, Copy)]
        &mut self,
        (is(Rule::CoePi) || is(Rule::CoeArrow)).then_some(())?;
        (self.kind(f) == Kind::Native && self.aux(f) == CUBE).then(|| number(self.part(f, 1)))
        );
        );
        );
        );
        *nodes = nodes.checked_sub(1)?;
        .collect();
        .iter()
        .map(|[params, text]| crate::text::read(g, pen, params, text))
        // (the first entry's type reads nothing of the others)
        // (under its clause a tube may name variables at other types, or more symbols: then it stays as it is written)
        // a ground tree that the cap and all tubes are is what the rule gives in the end
        /// The operations that a text may name.
        assert!(self.con_ref(c).data.0 == self.aux(ty));
        assert!(self.con_ref(c).data.0 == self.aux(ty));
        const TEXTS: &[[&str; 2]] = &[$([$params, $text]),*];
        first: b.name(b"0"),
        for &[face, body] in faces {
        for (k, &dependent) in self.data(DataId(self.aux(ty))).info().cons[which as usize]
        for field in self.parts(v).iter() {
        for k in (0..tubes.len()).step_by(2) {
        for k in 0..entries.len() {
        from,
        from: Val,
        if !plain(self, c) {
        if gains {
        if is(Rule::HComPi) {
        if kind == Kind::Data {
        if let Some(known) = self.conv.grounds.get(v, v) {
        if r == s || indices.is_empty() {
        if self.conv.grounding {
        if self.conv.grounding || self.meter.spent() < from {
        if tree.is_none() && tubes.is_empty() && cap.flags() & (OPEN | ATOMS) == 0 {
        if tree.is_none() {
        if tree.is_some() {
        if ty.stuck() {
        if x.stuck() {
        impl Prim {
        k: usize,
        let ((c, fields), j) = (self.as_con(cap)?, self.fresh_for(cell));
        let (c, rest) = (ConId(number(x.get(0))), x.from(1));
        let (end, mark) = (self.at(line, s), self.sp);
        let (env, _, faces) = self.enter_ext(ty, dims);
        let (fields, dims) = (rest.to(count), rest.from(count));
        let (first, last) = (self.force(a(0)), a(args.len() - 1));
        let (from, worth) = self.conv.trees;
        let (mut found, mut gains) = (Vec::new(), false);
        let (r, s, cap, tubes) = (
        let (r, s, ty, cap) = (
        let (start, all) = if k == 0 {
        let (ty, mark) = (self.at(line, y), self.sp);
        let (which, mark) = (self.con_ref(c).at, self.sp);
        let [phi, n] = self.phi_n(parts.from(4));
        let [r, s, line, arg] = [0, 1, 2, 3].map(|k| parts.get(k));
        let a = |k| args.get(k);
        let all = self.mk_tuple(self.pushed(from).iter());
        let along = |m: &mut Self, v: Val| {
        let args = self.raw([a, b]);
        let at = self.con_ref(c).at;
        let by_com = match which {
        let c = match v.tag() {
        let count = data.cons[at as usize].fields.len();
        let data = self.data(DataId(self.aux(ty)));
        let e = self.mk_tuple(indices.iter());
        let env = self.frame(Lenv::NONE, args.iter().copied());
        let f = self.mk(Kind::Native, CUBE, [f, Val::nat(n.into())]);
        let face = matches!(self.terms.tag(t), tag::ITYPE..=tag::PRF);
        let faces = Vec::from_iter(found.iter().map(|it| self.clause(it.0)));
        let formal = |m: &mut Self, kind| m.mk(kind, 0, parts.iter());
        let from = self.sp;
        let front = self.as_kind(end, SORTS).to(2 + self.params(end).len());
        let is = |rule: Rule| self.rules().texts[rule as usize] == t;
        let k = Val::nat(k as u64);
        let levels = self.levels(&[level]);
        let lines = |m: &mut Self, of: &dyn Fn(usize) -> Val| {
        let lv = Lenv::new(self.rules().zero, Held::NONE);
        let lv = Lenv::of(self.part(ty, 0));
        let mark = self.sp;
        let mark = self.sp;
        let mark = self.sp;
        let mut nodes = match self.conv.grounding {
        let mut tree = self.ground(cap, &mut nodes);
        let Node::Ext(n, ..) = self.terms.node(self.text_in(ty)) else {
        let op = Prim::ALL[op as usize];
        let own = end.flags() & (SYM | META);
        let p = |k| parts.get(k);
        let p = |m: &Self, k| m.part(ty, k);
        let parts = [line, Val::nat(which.into()), Val::nat(k as u64), start, all];
        let parts = [r, s, line, arg].into_iter().chain(indices.iter());
        let parts = self.parts(cell);
        let parts = self.parts(cell);
        let parts = self.parts(cell);
        let parts = self.parts(f);
        let plain = |m: &Self, c| m.data(m.con_ref(ConId(c)).data).info().plain;
        let rule = if by_com {
        let Some(kind) = self.kind_of(ty) else {
        let t = self.text_in(f);
        let tree = self.con(ConId(c), self.pushed(mark));
        let tree = self.trial(worth, |m| m.ground(v, &mut { u32::MAX }));
        let tuple = self.mk_tuple(entries.iter());
        let ty = self.at(line, Val::dim(z));
        let ty = self.make(
        let types = self.mk(
        let types = self.mk(Kind::Native, MOVING, parts);
        let v = if target {
        let v = self.app(line, r);
        let v = self.eval(env, self.rules().texts[rule as usize]);
        let worth = worth.max(1 << 12);
        let written = || {
        let x = self.as_kind(x, &[Kind::Rec]);
        let x = self.force(arg);
        let z = self.fresh_for(line);
        line.as_nat().map_or_else(written, |n| Name(n as u32))
        line: Val,
        match kind {
        match op {
        match self.aux(f) {
        match self.kind_of(ty) {
        match self.kind_of(x) {
        match self.names_lines && line != name {
        match tubes.len() {
        pub enum Prim { $($name),* }
        pub enum Rule { $($name),* }
        self.as_kind(ty, SORTS);
        self.aux(f) != TUBES || Self::live(self.parts(f)).is_some()
        self.call(DefId(2), lv, args)
        self.call_value(DefId(2), Lenv::new(levels, Held::NONE), &[a, b])
        self.coe(from, to, types, self.part(tuple, k))
        self.conv.grounding = false;
        self.conv.grounding = true;
        self.conv.grounds.put(v, v, tree);
        self.force(v)
        self.frame(Lenv::NONE, front.iter());
        self.frame(lv, self.params(ty).iter());
        self.g.rules.get().expect("the rules")
        self.meter.probe();
        self.meter.probe();
        self.mk(Kind::ExtLam, 0, [f])
        self.mk(Kind::Rec, 0, entries)
        self.mk(Kind::TCoe, 0, parts)
        self.parts(all)
        self.push_moved(line, at, r, y, fields);
        self.push_moved(line, INDICES, r, s, indices);
        self.rule(rule, &[r, z, phi, n, b, types, ty, k])
        self.rules().texts.last().is_some_and(|last| t <= *last)
        self.sp = mark;
        self.sp = mark;
        self.sp = mark;
        self.sp = mark;
        self.sp = mark;
        self.terms.flags(t) & DIM != 0 && self.is_of_a_rule(t) && t > self.rules().from && !face
        self.tick();
        Some(self.app(self.held_at(f, 0), self.held_at(f, 3)))
        Some(self.con(c, self.pushed(mark)))
        Some(tree)
        texts,
        to: Val,
        tree?
        tuple: Val,
        ty
        v
        v
        which: u32,
        while let opened = self.open(line)
        while v.waits() {
        zero: b.levels(&[zero]),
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
        } else if dims.is_empty() {
        } else {
        } else {
        } else {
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
    #[inline(never)]
    #[inline(never)]
    ($($name:ident $params:literal $text:literal)*) => {
    ($($name:ident $word:literal)*) => {
    ) -> Val {
    // (stage L r x y): the constructor x, given at r, at the parameters and the fields' fillers at y
    // entry k of a tuple in the telescope T: A is its type at the fillers of the earlier entries
    // s, s', φ and C are the ends, faces and tubes at r; t, t', ψ and D those at r'
    // the same where the motive does not read the scrutinee: P is the constant line
    // what CoeVAlong gives at s = 1
    // ∀φ is ∀x.φ(x), and δ is ∀x.(S x = S' x)
    /// A native function may be given a dimension where it stands.
    /// An extension type's faces at these dimensions, each with its partial element.
    /// as much other work is done first, and the next may take twice as much.
    /// At a plain declaration, where one constructor heads the cap and every tube wherever its face can hold.
    /// Entry k of the coercion of a tuple along a line of telescopes (Cavallo and Harper's mcoe).
    /// Entry k of the composition of a tuple in a telescope, at [r, z, φ, N, b].
    /// It is part of a rule's text.
    /// Of the function that a Kan operation at a Π has come to: its domain.
    /// Of the function under a `⟨i⟩` that a Kan operation has made: how many dimensions it takes.
    /// Such a part that is no term of the theory as it stands: its lets have no types, its λs no classes, its faces may be ⊥.
    /// target's indices there.
    /// The constructor x = [its number, fields at r…, dimensions…] at the parameters and the fillers of its fields at y; or its
    /// The line, with a name for its dimension if names are kept: a number, or a line that has it.
    /// The same as it is written, for types of this level.
    /// The same of a closed value, computed all the way down within an allowance. After a trial that was cut short
    /// The type of `tcoe r s (z. X (ps z)) ⟨ē⟩ t`: X (ps s) (mcoe r s ē). The line may give the sort with indices too.
    /// The value as a tree of literals and constructors of plain declarations, if that shows within so many new nodes.
    /// Total-space coercion (kan-data.md, "Coercion"), put off.
    /// what the built-in definitions are made of lies below
    /// φ and N of these tubes.
    /// ⟨ī⟩ f ī, for the extension type `ty`.
    Cod "cod" Fam "fam" Face "face" Bdry "bdry" At "at" Entry "entry" Indices "indices" Motive "motive"
    CoeArrow "r s B f A"
    CoeComposite "r r' S S' A B ∀φ δ M s s' φ C t t' ψ D"
    CoeData "r s D v"
    CoeExt "r s L e"
    CoeExtFree "r s L e"
    CoePi "r s P f A"
    CoeVAcross "r s j A B e u"
    CoeVAlong "r s A B e u"
    CoeVToOne "r s A B e u"
    crate::text::put_built_in(g, pen);
    Elim "elim" Land "land" TCoe "tcoe" Target "target" Stage "stage"
    ElimFCoe "r s E L v"
    ElimFHCom "r s E T φ N b"
    FillCom "r z φ N b A T k"
    FillHCom "r z φ N b A T k"
    fn at(&mut self, line: Val, r: Val) -> Val {
    fn computed_tree(&mut self, v: Val) -> Option<Val> {
    fn cube(&mut self, ty: Val, f: Val) -> Val {
    fn filler(&mut self, ty: Val, which: u32, k: usize, [r, z, phi, n, b]: [Val; 5]) -> Val {
    fn ground(&mut self, mut v: Val, nodes: &mut u32) -> Option<Val> {
    fn hcom_plain(&mut self, cell: Val, ty: Val) -> Option<Val> {
    fn moved_entry(
    fn push_moved(&mut self, line: Val, which: u32, from: Val, to: Val, entries: Run<'h>) {
    fn stage(&mut self, line: Val, r: Val, x: Val, y: Val, target: bool) -> Val {
    from: Tm,
    HComComposite "r r' s s' A φ B ψ N b"
    HComExt "r s T φ N e"
    HComPi "r s T φ N f"
    HComV "r s i A B e φ N b"
    let from = Tm(g.terms.build(pen).name(b"the rules").0);
    let mut b = g.terms.build(pen);
    let texts = TEXTS
    let zero = b.level_nat(0);
    pub first: Name,
    pub fn boundary(&mut self, ty: Val, dims: Run<'h>) -> Run<'h> {
    pub fn compute_coe(&mut self, cell: Val) -> Val {
    pub fn compute_hcom(&mut self, cell: Val) -> Val {
    pub fn compute_tcoe(&mut self, r: Val, s: Val, line: Val, indices: Run<'h>, arg: Val) -> Val {
    pub fn dimensions_to_come(&self, f: Val) -> Option<u32> {
    pub fn equiv_at(&mut self, level: Level, a: Val, b: Val) -> Val {
    pub fn equiv_type(&mut self, a: Val, b: Val) -> Val {
    pub fn inst_native(&mut self, f: Val, r: Val) -> Val {
    pub fn is_of_a_rule(&self, t: Tm) -> bool {
    pub fn line_name(&mut self, mut line: Val) -> Name {
    pub fn mk_tuple(&mut self, entries: impl IntoIterator<Item = Val>) -> Val {
    pub fn phi_n(&mut self, tubes: Run<'h>) -> [Val; 2] {
    pub fn prim(&mut self, op: u32, args: Run<'h>) -> Val {
    pub fn rule(&mut self, rule: Rule, args: &[Val]) -> Val {
    pub fn rules(&self) -> &'h Rules {
    pub fn takes_a_dimension(&self, f: Val) -> bool {
    pub fn tcoe(&mut self, r: Val, s: Val, line: Val, indices: Run<'h>, arg: Val) -> Val {
    pub fn tcoe_type(&mut self, r: Val, s: Val, line: Val, indices: Run<'h>) -> Val {
    pub(crate) fn called(&mut self, line: Val, name: Val) -> Val {
    pub(crate) fn domain_by_rule(&mut self, f: Val) -> Option<Val> {
    pub(crate) fn is_run_alone(&self, t: Tm) -> bool {
    RecFHCom "r s E T φ N b P"
    Rules {
    TCoeFCoe "r s L u v F w"
    TCoeFHCom "r s L e u v φ N w"
    TCoePath "r s L e x ξ"
    TCoePathFree "r s L e x ξ"
    TCoePoint "r s L x"
    texts: Vec<Tm>,
    v.as_nat().expect("a number") as u32
    zero: Levels,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The functions of a dimension that are no text.
//!
//! A rule's right side is a text (text.rs), after cubical.md, universe.md and kan-data.md. In the texts a line is a
//! first tube whose face holds; A and e of a V type are functions of `*`; dimensions, fields and indices come as tuples.
//! function of the dimension; a composition's tubes are one cofibration φ and one function N, which gives at j the
//! The Kan operations at each type former.
/// (φ, tube)…
/// [function of the tuple, how many dimensions are to come], or [the one before, how many, the last dimension]
/// [line of types, telescope, entry, start, tuple]: the entry's type along the coercion of the tuple
/// [line, name]
/// [type, telescope, entry, r, φ, N, b]: the entry's type along the composition
/// Puts the three built-in items into the table and makes the rules' terms.
const CALLED: u32 = 4;
const CUBE: u32 = 1;
const FILLING: u32 = 3;
const MOVING: u32 = 2;
const TUBES: u32 = 0;
fn number(v: Val) -> u32 {
impl<'h> Machine<'h> {
macro_rules! prims {
macro_rules! rules {
prims! {
pub struct Rules {
pub(crate) fn start(g: &Globals, pen: &mut Pen) -> Rules {
rules! {
use crate::cof::Subst;
use crate::cube::{FIELDS, INDICES, SORTS};
use crate::globals::{ConId, DataId, DefId, Globals};
use crate::held::Held;
use crate::machine::Machine;
use crate::term::{DIM, Level, Levels, Name, Node, Pen, Tm, tag};
use crate::value::*;
}
}
}
}
}
}
}
}
