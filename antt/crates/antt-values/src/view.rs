































































                        both(self, first, rest)
                        let cod = self.pi_cod(ty, x);
                        let rest = self.sort_of(depth + 1, cod);
                        let x = self.var(depth as usize, dom);
                    .atom()
                    .map_or(if v == Val::ZERO { Zero } else { One }, Dim);
                    1 => Star,
                    2 => Interval,
                    3 => CofSort,
                    4 => Top,
                    5 => Bot,
                    6 => Type(Level(n)),
                    7 => CofVar(n),
                    8 => Symbol(SymId(n)),
                    9 => Char(n),
                    _ => Nothing,
                    all = both(self, all, own);
                    earlier.push(self.var(d as usize, field));
                    first => {
                    let field = self.eval_with(at, &earlier, field);
                    let own = self.sort_of(d, field);
                    Sort::Pre | Sort::Binder => Sort::Pre,
                    }
                _ = kind;
                _ => return None,
                _ => unreachable!(),
                all
                ElimPart | DataPart | RecordPart | PathConPart | Data | Record | PathCon
                Entry::Cof => Binder::Cof,
                Entry::Dim => Binder::Dim,
                Entry::Var => Binder::Term,
                for (&field, d) in fields.iter().zip(depth..) {
                Function
                let (at, mut earlier) = (self.scope_of(ty), Vec::new());
                let dims = Vec::from_iter((depth..depth + n).map(Val::dim));
                let dom = self.pi_dom(ty);
                let family = self.eval_with(self.scope_of(ty), &dims, family);
                let l = self.data(d).universe;
                let l = self.level_in(lv, l);
                let l = self.level_in(lv, l);
                let l = self.record(r).universe;
                let l = self.solved_level(l);
                let mut all = Sort::Kan(self.level_nat(0));
                let ty = self.open(self.part(v, 0));
                match self.sort_of(depth, dom) {
                Node::Ext(n, family, faces) => Ext(n, family, faces),
                Node::Lam(binder, body) => Lam(binder, body),
                Node::Pi(a, b) => Pi(a, b),
                Node::RecTy(labels, fields) => RecTy(labels, fields),
                None
                return (ty.tag() == Tag::Data || ty.as_universe().is_some()).then_some(l.into());
                return match v.payload() & 15 {
                return None;
                return v
                return v;
                self.audit.busy,
                self.audit.finishing,
                self.conv.heads.put(v, v, head);
                self.data(d);
                self.elim_type(d, s)
                self.forgets_late,
                self.kind(v),
                self.lazily,
                self.leaves_matches,
                self.meter.look();
                self.reads_empty_types,
                self.sort_of(depth + n, family)
                Sort::Kan(self.level_succ(l))
                Sort::Kan(self.solved_level(l))
                Sort::Kan(self.solved_level(l))
                u => universe(self, u),
                Val::NONE => Sort::Open(self.blocker(ty)),
                }
                }
                };
            "_" => Name(0),
            (open @ Sort::Open(_), _) | (_, open) => open,
            (Sort::Kan(k), Sort::Kan(l)) => Sort::Kan(m.level_max(k, l)),
            (Sort::Pre | Sort::Binder, _) | (_, Sort::Pre | Sort::Binder) => Sort::Pre,
            )
            ..term::SMALL => self.out().mk(Node::Nat(n)),
            .expect("a numeral is decimal digits");
            .or(payload.downcast_ref().map(String::as_str));
            // (on a blank that has moved on it may compute)
            0 => (self.lv_bit(lv), Lenv::new(lv.levels(), Held::NONE)),
            0 => {}
            0 if ty.meta() => self.blanks.sorts.get(now),
            1 << 32 | u64::from(if ty.meta() { self.moves() } else { 0 }),
            1 => return Sort::Pre,
            2 << 32 | u64::from(if ty.meta() { self.moves() } else { 0 }),
            2 => return Sort::Open(None),
            3 << 32 | u64::from(if v.meta() { self.moves() } else { 0 }),
            ],
            _ => (self.lv_bit(lv) | SYM, lv),
            _ => 1,
            _ => match self.type_of(ty) {
            _ => None,
            _ => None,
            _ => return None,
            _ => return None,
            _ => return None,
            _ => self.out().mk(Node::Big(&[n as u32, (n >> 32) as u32])),
            _ => self.out().name(text.as_bytes()),
            _ => String::from_utf8_lossy(&self.terms.bytes(n)).into(),
            _ => true,
            _ => unreachable!("a declared type"),
            _ => unreachable!("a reference"),
            _ => {}
            _ if !ty.neutral() => Sort::Open(None),
            _ if matches!(v.tag(), Tag::Nat | Tag::Con0) => return Some(v.0),
            b => return Sort::Open(Some(BlankId(b as u32))),
            conv: self.conv.mark(),
            Err(stopped) => stopped.go_on(),
            Err(Stopped::Limit(Limit::Steps)) if own => {
            frames: [self.sp, self.base, self.floor, self.outer_calls, self.older],
            frozen: self.frozen_below(),
            if !v.waits() || v.tag() != Tag::Cell && folded(self) {
            if k <= 8 || k % 8 == 0 {
            kind => Cube(kind),
            kind if v.neutral() => Kan(kind),
            kind if v.tag() == Tag::Lam => {
            Kind::App => App(p(0), from(1)),
            Kind::Big => Big,
            Kind::Blank => Blank(BlankId(aux), self.place_of(v)),
            Kind::Call | Kind::Op => Call(DefId(aux), lv(), from(1)),
            Kind::CofAnd => And(p(0), p(1)),
            Kind::CofEq => Eq(p(0), p(1)),
            Kind::CofOr => Or(p(0), p(1)),
            Kind::Con => Con(ConId(aux), from(0)),
            Kind::Data => Data(DataId(aux), (p(1).0 >> 1) as u32, lv(), from(2)),
            Kind::Elim => Elim(aux, p(0), p(1), from(2)),
            Kind::ExtApp => ExtApp(p(0), from(1)),
            Kind::ExtLam => ExtLam(p(0)),
            Kind::InS => InS(p(0)),
            Kind::OutS => OutS(p(0)),
            Kind::PathCon => PathCon(ConId(aux), lv(), from(1)),
            Kind::Pi | Kind::RecTy | Kind::Ext | Kind::Clo => match self.terms.node(Tm(aux)) {
            Kind::Proj => Proj(p(0), Name(aux)),
            Kind::ProofSort => ProofSort(p(0)),
            Kind::Rec => Rec(Labels(aux), from(0)),
            Kind::Record => Record(RecId(aux), lv(), from(1)),
            Kind::Rigid => Rigid(DefId(aux), lv(), from(1)),
            Kind::Str => Str,
            Kind::Sub => Sub(p(0), p(1), p(2)),
            Kind::Thunk | Kind::Moved | Kind::Put => Lazy,
            Kind::Var => Var(aux),
            known => known,
            l if l >> 32 == 0 => return Sort::Kan(Level(l as u32)),
            lazily: [
            let (class, x) = self.variable(depth, dom);
            let binder = match class {
            let body = self.only_element(depth + 1, cod)?;
            let cod = self.pi_cod(ty, x);
            let cod = self.pi_cod(ty, x);
            let dom = self.pi_dom(ty);
            let field = self.entry_type(ty, crate::cube::FIELDS, k, |_, j| values[j]);
            let folded = |m: &mut Self| m.principal_of(v).tag() == Tag::Call;
            let known = (walked > 4).then(|| self.conv.heads.get(v, v));
            let known = known.flatten().filter(|&head| self.peek(head) == head);
            lists: [self.pending.len(), self.calls.len()],
            meter: self.meter.mark(),
            Name(0) => "_".into(),
            Node::App(it, _) | Node::Proj(it, _) | Node::ExtApp(it, _) | Node::OutS(it) => Some(it),
            Node::Data(_, _, ls) | Node::Elim(_, _, ls, ..) => Some(ls),
            Node::Data(d, s, _) => Node::Data(d, s, ls),
            Node::Data(d, s, _) => self.data(d).info().sorts[s as usize].former_ty,
            Node::Def(_, ls) | Node::Record(_, ls) | Node::PathCon(_, ls) => Some(ls),
            Node::Def(d, _) => Node::Def(d, ls),
            Node::Def(d, _) => self.type_text(d),
            Node::Elim(d, s, ..) => {
            Node::Elim(d, s, _, a, b) => Node::Elim(d, s, ls, a, b),
            Node::PathCon(c, _) => Node::PathCon(c, ls),
            Node::PathCon(c, _) => self.con_of(c).3.path.as_ref()?.ty,
            Node::Record(r, _) => Node::Record(r, ls),
            Node::Record(r, _) => self.record(r).derived.get()?.former_ty,
            None => Val::NONE,
            None if self.away(ty).is_some() => self.blank_type(ty),
            Ok(it) => Some(it),
            reading: self.reading.mark(),
            return (known > 1).then_some(known);
            return (known > 1).then_some(Tm(known as u32));
            return known == 1;
            return None;
            return self.kind_of(ty) == Some(Kind::Sub);
            return self.nat_node(n);
            return self.sort_anew(depth, ty);
            return Some(self.out().mk(Node::Lam(binder, body)));
            return Sort::Kan(self.solved_level(l));
            ring: self.ring_mark(),
            self.assert_kind(v, is)
            self.audit.busy,
            self.audit.finishing,
            self.forgets_late,
            self.is_pretype(depth + 1, cod)
            self.kind_of(ty),
            self.lazily,
            self.leaves_matches,
            self.note_the_unfinished();
            self.reads_empty_types,
            self.recurring = self.under_way(at.lists).or(self.recurring);
            self.uncover(ty)
            self.weigh();
            Some((f, args)) => self.along(self.part(f, 1), args, false),
            Some((h.rotate_left(23) ^ self.print_of(x)?).wrapping_mul(0x9E37_79B9_7F4A_7C15))
            Some(Kind::Pi | Kind::Record | Kind::RecTy)
            Sort::Binder => 0,
            Sort::Kan(l) => !self.terms.has_blank(l),
            Sort::Kan(l) => l.0.into(),
            Sort::Kan(l) => Ok(l),
            Sort::Open(_) => false,
            Sort::Open(None) => 2,
            Sort::Open(on) => Err(on),
            Sort::Open(Some(b)) => 1 << 32 | u64::from(b.0),
            Sort::Pre => 1,
            Sort::Pre | Sort::Binder => Err(None),
            Stopped::Broke => resume_unwind(Box::new(())),
            Stopped::Limit(it) => crate::limit::limit(it),
            t = f;
            Tag::Con0 => return Con(ConId(v.payload() as u32), Run::EMPTY),
            Tag::Dim => {
            Tag::Imm => {
            Tag::Nat => return Nat(v.0 >> 1),
            terms.push(self.only_element(depth, field)?);
            ty
            ty.0,
            ty.0,
            u => Sort::Open(m.blocker(u)),
            u if let View::Type(l) = m.view(u) => Sort::Kan(m.solved_level(l)),
            unreachable!("an extension type")
            unrolling: (self.unrolling, self.conv.grounding),
            v = known.unwrap_or_else(|| self.open(self.part(v, 0)));
            v = self.open(self.part(v, 0));
            v = self.open(v);
            v = self.step(v);
            v.0,
            values.push(self.closed(Lenv::NONE, terms[k]));
            View::Con(..) => 0,
            View::Con(c, x) if c.0 == self.zero.0 + 1 && self.open(x.get(0)).tag() == Tag::Nat => {
            View::Cube(Kind::HComType) => self.sort_of(depth, self.part(ty, 3)),
            View::Cube(Kind::V) => self.sort_of(depth, self.part(ty, 2)),
            View::Data(..) | View::Record(..) => 1,
            View::Data(d, _, lv, _) => {
            View::Data(d, s, ..) => self.data(d).info().sorts[s as usize].former_ty,
            View::Ext(n, ..) => n as usize,
            View::Ext(n, family, _) => {
            View::Interval | View::CofSort | View::ProofSort(_) => Sort::Binder,
            View::Pi(..) => {
            View::Record(_, lv, params) => self.push_all(Scope::empty(lv), params.iter()),
            View::Record(r, ..) => self.record(r).derived.get().expect("installed").former_ty,
            View::Record(r, lv, _) => {
            View::RecTy(..) => self.scope_of(ty),
            View::RecTy(_, fields) => {
            View::Sub(..) => Sort::Pre,
            View::Type(l) => {
            View::Var(l) => {
            walked += 1;
            || matches!(
            || matches!(self.kind(v), Rigid | Call | Op)
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            },
            },
            };
        (it.data, data, &data.cons[at], &data.info().cons[at])
        (self.blanks.sorts).put(if lasts || !ty.meta() { lasting } else { now }, kept);
        (self.unrolling, self.conv.grounding) = at.unrolling;
        ) {
        // (a pile grows by a few frames at a time, and is read from the top down)
        // (what turns on a blank holds until one is solved)
        [
        [self.sp, self.base, self.floor, self.outer_calls, self.older] = at.frames;
        ] = at.lazily;
        ];
        ];
        ];
        assert!(kind.is_some_and(is), "a value of another kind: {kind:?}");
        catch(self, |m| m, work)
        done
        for k in 0..self.tele(ty, crate::cube::FIELDS).len() {
        for k in 1..if walked > 32 { walked } else { 0 } {
        head
        holder: &mut S,
        if !matches!(
        if !matches!(ty.tag(), Tag::Pi | Tag::Obj) {
        if crate::hold::HOLDS {
        if let known @ 1.. = self.blanks.sorts.get(key) {
        if let known @ 1.. = self.blanks.sorts.get(key) {
        if let known @ 1.. = self.blanks.sorts.get(key) {
        if let Ok(n) = digits.parse() {
        if let Some(l) = self.force(stated).as_universe() {
        if payload.downcast_ref() == Some(&Limit::Nesting) {
        if payload.downcast_ref() == Some(&Limit::Steps) {
        if self.meter.is_due() {
        if ty.tag() != Tag::Pi {
        if ty.tag() == Tag::Pi {
        is
        it
        let (class, x) = self.variable(depth, dom);
        let (felt, new) = (self.need.felt, met.filter(|it| !own(it)));
        let (head, mut v) = (v, start);
        let (kind, own) = (self.kind(v), v.flags() & (SYM | META));
        let (lasting, now) = ([ty.0, 0], [ty.0, u64::from(self.moves()) + 1]);
        let (mut parts, first) = (self.parts(v).from(front).iter(), self.header(v).0);
        let (mut terms, mut values) = (Vec::new(), Vec::new());
        let (mut v, mut walked) = (start, 0);
        let (own, lv) = self.constant_flags(d.0, lv);
        let (own, lv) = self.constant_flags(r.0, lv);
        let all = self.mk_tuple(vs.iter().copied());
        let asked = machine(holder).pen.asked_so_far();
        let at = it.at as usize;
        let at = match self.view(ty) {
        let aux = header.aux();
        let both = |m: &mut Self, a: Sort, b: Sort| match (a, b) {
        let data = self.data(it.data);
        let dom = self.open(dom);
        let dom = self.pi_dom(ty);
        let done = work(holder);
        let from = |k| self.words_of(v).from(k);
        let front = [lv.word(), Val::nat(sort.into())];
        let front = match self.view(v) {
        let header = self.header(v);
        let is = class != Entry::Var || self.is_pretype(depth, dom) || {
        let it = parts.try_fold(first, mix).map(|h| h.max(2));
        let it = self.con_ref(c);
        let k = labels.iter().position(|&l| l == label)?;
        let kept = match sort {
        let key = [
        let key = [
        let key = [
        let kind = self.kind_of(v);
        let known = match self.blanks.sorts.get(lasting) {
        let labels = self.labels(ty);
        let labels = self.terms.labels(self.labels(ty));
        let lasts = match sort {
        let lv = || Lenv::of(self.part(v, 0));
        let mark = self.sp;
        let met = payload.downcast_ref().copied();
        let mix = |h: u64, x| {
        let n = v.number();
        let one = self.element_anew(depth, ty);
        let own = self.meter.widen(it.0);
        let own = |it: &Limit| matches!(it, Limit::Steps | Limit::Nesting | Limit::Body);
        let p = |k| self.part(v, k);
        let parts = [lv.word()].into_iter().chain(args.iter().copied());
        let parts = front.into_iter().chain(args.iter().copied());
        let result = result.map_err(|payload| self.stopped(it.1, payload));
        let row = self.def_row(d);
        let said = (payload.downcast_ref::<&str>().copied())
        let sort = self.sort_anew(depth, ty);
        let stated = match self.as_applied(ty) {
        let ty = if self.kind_of(ty) == Some(Kind::Thunk) {
        let ty = self.force(ty);
        let ty = self.open(ty);
        let ty = self.open(ty);
        let universe = |m: &mut Self, u: Val| match m.force(u) {
        let v = f(self, self.pushed(mark));
        let v = self.open(v);
        let View::Ext(n, ..) = self.view(ext) else {
        let wide = num_bigint::BigUint::parse_bytes(digits.as_bytes(), 10)
        loop {
        machine(holder).pen.asked_no_more(asked);
        machine: impl Fn(&mut S) -> &mut Self,
        Marks {
        match header.kind() {
        match known {
        match n {
        match n {
        match result {
        match self {
        match self {
        match self.node(t) {
        match self.node(t) {
        match self.sym(item) {
        match self.view(former) {
        match self.view(ty) {
        match self.view(ty) {
        match text {
        match v.tag() {
        matches!(self.kind_of(ty), Some(Kind::RecTy | Kind::Record)).then_some(())?;
        met.map_or(Stopped::Broke, Stopped::Limit)
        Narrowed(self.meter.narrow(units), self.marks())
        one
        return Err(it);
        self.assert_kind(v, Kind::is_closure);
        self.blanks.sorts.put(key, 2 - u64::from(is));
        self.blanks.sorts.put(key, it.unwrap_or(1));
        self.blanks.sorts.put(key, one.map_or(1, |t| t.0.into()));
        self.broke.extend(said.map(String::from));
        self.calls.truncate(at.lists[1]);
        self.conv.cut_to(at.conv);
        self.deeper();
        self.deeper();
        self.deeper();
        self.deeper();
        self.frame(Lenv::NONE, vs.iter().copied());
        self.freeze_below(at.frozen);
        self.is_closure(v)
        self.kind(v).is_closure()
        self.make(kind, kind.tag(), self.aux(v), own, parts)
        self.make(Kind::Data, Tag::Data, d.0, own, parts)
        self.make(Kind::Record, Tag::Obj, r.0, own, parts)
        self.meter.back_to(at.meter);
        self.meter.charge((digits.len() as u64 / 64 + 1).pow(2));
        self.meter.charge(1 + self.pen.price());
        self.meter.charge(4 + self.pen.price());
        self.meter.look();
        self.meter.look();
        self.meter.look();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.tick(walked / 4);
        self.meter.walk(1);
        self.mk(Kind::Rec, labels.0, fields.iter().copied())
        self.need.felt = felt.filter(|&it| it != Limit::Steps).or(new).or(felt);
        self.on_stack(args, |m, args| m.call(d, lv, args))
        self.on_stack(dims, |m, dims| m.ext_app(e, dims, Val::NONE))
        self.on_stack(fields, |m, fields| m.con(c, fields))
        self.open_body(row, held)
        self.out().mk(Node::Big(&wide.to_u32_digits()))
        self.parts(all)
        self.pending.truncate(at.lists[0]);
        self.reading.stopped(at.reading);
        self.reference(match self.node(t) {
        self.ring_back_to(at.ring);
        self.run_of(&Vec::from_iter((depth..depth + n).map(Val::dim)))
        self.sp = mark;
        self.terms.build(&mut self.pen)
        self.terms.node(t)
        Some((at, self.tele(ty, crate::cube::FIELDS), self.labels(ty)))
        Some(match self.terms.node(t) {
        Some(self.field_type(ty, record, k))
        Some(self.out().mk(Node::Rec(labels, &terms)))
        sort
        Stopped::Broke | Stopped::Limit(Limit::Body) => stopped.go_on(),
        Stopped::Limit(it) => *machine(holder).meter.reader_met.insert(it),
        t
        Tm(self.aux(v))
        use Kind::*;
        use View::*;
        v
        v.neutral() && self.kind(v).tag() == Tag::Flex
        while let Some((f, _)) = self.app(t) {
        while self.is_frame(v) {
        within(self, |m| m, units, work)
        work: impl FnOnce(&mut S) -> T,
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline]
    #[inline]
    #[inline]
    #[inline]
    #[track_caller]
    #[track_caller]
    #[track_caller]
    ) -> T {
    // Eliminations, stuck (`Val::stuck`) or waiting (`Val::waits`).
    /// `assert_kind` in test builds alone, for places where it would cost too much.
    /// `e @ r̄`.
    /// `NONE` or `DEAD`
    /// a computation put off: `open`
    /// A constructor's declaration, its row there, and what is derived from it.
    /// A declared constant like `v`, with these parts.
    /// A declared record type at all its parameters.
    /// A definition at arguments, folded.
    /// a definition, folded
    /// a function of the dimension
    /// A number that equal values share, of a value that is made of declared types, constructors and variables that are read.
    /// A sort at all its parameters and indices.
    /// A subtype, or a Π with one, or over 𝕀, 𝔽 or a proof.
    /// a λ as it was written
    /// A, φ, a partial element
    /// an axiom, or a sealed constant outside its face
    /// An elimination of part 0.
    /// an ill-typed value was met, or the code is wrong
    /// any other function that is no neutral: a line, a partial element, cases, a constant short of arguments
    /// Asked by each rule of the core.
    /// Asked by whatever recurses: a step, and a look at the stack.
    /// closures: `scope_of` has their environment
    /// Err: it hangs on this blank; or there is none.
    /// How many variables a Π or an extension type binds.
    /// Its part 0 is levels and symbols.
    /// Its text is `aux`, and `scope_of` has its environment.
    /// New variables, from this level on, for the dimensions of an extension type.
    /// not known yet
    /// not read through solutions: `solved_level`
    /// Of a record type in head form: the environment and telescope of its fields, and their labels.
    /// Of a reference: its levels.
    /// Of decimal digits.
    /// Panics unless `v` is an object of such a kind.
    /// parameters, fields, dimensions
    /// parameters, then indices
    /// sort, scrutinee, cases (`elim_part` spells them out), indices
    /// The builder of the task's terms, for one expression. References are made by `reference`.
    /// The element, which is closed, of a record type all of whose fields have just one, or of a function type into such.
    /// The head under all applications.
    /// The nodes that `work` makes are not priced.
    /// The same reference at other levels.
    /// The sort of a type whose variables are below `depth`.
    /// The text of a closure.
    /// The text of a reference's type, closed under its levels.
    /// The text of the type of the former of a data or record type.
    /// The text that it unfolds to where these symbols hold; read.
    /// The two halves of `within`, around a `catch_unwind` of the work.
    /// The type of `record.label`, where `ty` is in head form.
    /// Through what waits, up to a folded call (perhaps under frames) or a head form.
    /// Unwinds further.
    /// V, VIn, Box, HComType, FHCom, FCoe
    /// Values side by side, until the task ends.
    /// VProj, Cap, and coercions and compositions that are stuck or put off
    /// What `work` gives, if it takes no more than so many units of work.
    /// What `work` gives, or how it stopped; the machine may be used again, and what was finished stays.
    /// What an application, projection, path application or `out` eliminates.
    /// What the frames of a neutral stand on.
    /// 𝕀, 𝔽 or a sort of proofs
    And(Val, Val),
    App(Val, Run<'h>),
    Big,
    Binder,
    Blank(BlankId, Scope),
    Bot,
    Broke,
    Call(DefId, Lenv, Run<'h>),
    Char(u32),
    CofSort,
    CofVar(Atom),
    Con(ConId, Run<'h>),
    conv: crate::conv::Mark,
    Cube(Kind),
    Data(DataId, u32, Lenv, Run<'h>),
    Dim(Atom),
    done.map_err(|stopped| match stopped {
    Elim(u32, Val, Val, Run<'h>),
    Eq(Val, Val),
    Ext(u32, Tm, &'h [[Tm; 2]]),
    ExtApp(Val, Run<'h>),
    ExtLam(Val),
    fn constant_flags(&self, item: u32, lv: Lenv) -> (u64, Lenv) {
    fn element_anew(&mut self, depth: u32, ty: Val) -> Option<Tm> {
    fn marks(&self) -> Marks {
    fn on_stack(&mut self, vs: &[Val], f: impl FnOnce(&mut Self, Run<'h>) -> Val) -> Val {
    fn sort_anew(&mut self, depth: u32, ty: Val) -> Sort {
    fn stopped(&mut self, at: Marks, payload: Box<dyn std::any::Any + Send>) -> Stopped {
    frames: [usize; 5],
    frozen: [u32; 2],
    Function,
    holder: &mut S,
    holder: &mut S,
    holder: &mut S,
    if let Some(it) = machine(holder).meter.reader_met {
    InS(Val),
    Interval,
    Kan(Kind),
    Kan(Level),
    Lam(Binder, Tm),
    lazily: [bool; 6],
    Lazy,
    let at = machine(holder).marks();
    let before = machine(holder).meter.apart();
    let done = catch(holder, &machine, work);
    let narrowed = machine(holder).narrow(units);
    let result = catch_unwind(AssertUnwindSafe(|| work(holder)));
    let result = catch_unwind(AssertUnwindSafe(|| work(holder)));
    Limit(Limit),
    lists: [usize; 2],
    machine(holder).meter.back(before);
    machine(holder).widen(narrowed, result)
    machine: impl Fn(&mut S) -> &mut Machine<'h>,
    machine: impl Fn(&mut S) -> &mut Machine<'h>,
    machine: impl Fn(&mut S) -> &mut Machine<'h>,
    meter: (u64, u32),
    Nat(u64),
    Nothing,
    One,
    Open(Option<BlankId>),
    Or(Val, Val),
    OutS(Val),
    PathCon(ConId, Lenv, Run<'h>),
    Pi(Tm, Tm),
    Pre,
    Proj(Val, Name),
    ProofSort(Val),
    pub fn a_rule(&mut self) {
    pub fn at_levels(&mut self, t: Tm, ls: Levels) -> Tm {
    pub fn binds(&self, former: Val) -> usize {
    pub fn body_text(&mut self, d: DefId, held: Held) -> Option<Tm> {
    pub fn call_value(&mut self, d: DefId, lv: Lenv, args: &[Val]) -> Val {
    pub fn catch<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> Result<T, Stopped> {
    pub fn con_of(&mut self, c: ConId) -> (DataId, &'h Data, &'h Con, &'h ConInfo) {
    pub fn con_value(&mut self, c: ConId, fields: &[Val]) -> Val {
    pub fn data_value(&mut self, d: DataId, sort: u32, lv: Lenv, args: &[Val]) -> Val {
    pub fn deeper(&mut self) {
    pub fn eliminated(&self, t: Tm) -> Option<Tm> {
    pub fn ext_at(&mut self, e: Val, dims: &[Val]) -> Val {
    pub fn field_by_name(&mut self, ty: Val, record: Val, label: Name) -> Option<Val> {
    pub fn former_text(&mut self, ty: Val) -> Tm {
    pub fn go_on(self) -> ! {
    pub fn has_lenv(&self, v: Val) -> bool {
    pub fn head_of(&self, mut t: Tm) -> Tm {
    pub fn is_closure(&self, v: Val) -> bool {
    pub fn is_frame(&self, v: Val) -> bool {
    pub fn is_pretype(&mut self, depth: u32, ty: Val) -> bool {
    pub fn level(self) -> Result<Level, Option<BlankId>> {
    pub fn levels_at(&self, t: Tm) -> Option<Levels> {
    pub fn like(&mut self, v: Val, parts: impl IntoIterator<Item = Val>) -> Val {
    pub fn name(&mut self, text: &str) -> Name {
    pub fn narrow(&mut self, units: u64) -> Narrowed {
    pub fn nat_node(&mut self, n: u64) -> Tm {
    pub fn new_dims(&mut self, depth: u32, ext: Val) -> Run<'h> {
    pub fn node(&self, t: Tm) -> Node<'h> {
    pub fn numeral_node(&mut self, digits: &str) -> Tm {
    pub fn only_element(&mut self, depth: u32, ty: Val) -> Option<Tm> {
    pub fn out(&mut self) -> Builder<'_> {
    pub fn principal_of(&mut self, start: Val) -> Val {
    pub fn print_of(&mut self, v: Val) -> Option<u64> {
    pub fn record_fields(&mut self, ty: Val) -> Option<(Scope, &'h [Tm], Labels)> {
    pub fn record_type(&mut self, r: RecId, lv: Lenv, args: &[Val]) -> Val {
    pub fn record_value(&mut self, labels: Labels, fields: &[Val]) -> Val {
    pub fn run_of(&mut self, vs: &[Val]) -> Run<'h> {
    pub fn sort_of(&mut self, depth: u32, ty: Val) -> Sort {
    pub fn text_in(&self, v: Val) -> Tm {
    pub fn text_of(&self, n: Name) -> String {
    pub fn to_call(&mut self, mut v: Val) -> Val {
    pub fn type_of_reference(&mut self, t: Tm) -> Option<Tm> {
    pub fn view(&self, v: Val) -> View<'h> {
    pub fn widen<T>(&mut self, it: Narrowed, result: std::thread::Result<T>) -> Option<T> {
    pub fn with_terms_for_nothing<S, T>(
    pub fn within<T>(&mut self, units: u64, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
    pub(crate) fn assert_kind(&self, v: Val, is: impl FnOnce(Kind) -> bool) {
    pub(crate) fn assert_kind_in_tests(&self, v: Val, is: impl FnOnce(Kind) -> bool) {
    reading: crate::read::Mark,
    Rec(Labels, Run<'h>),
    Record(RecId, Lenv, Run<'h>),
    RecTy(Labels, &'h [Tm]),
    result.map_err(|payload| machine(holder).stopped(at, payload))
    Rigid(DefId, Lenv, Run<'h>),
    ring: (usize, u32),
    Star,
    Str,
    Sub(Val, Val, Val),
    Symbol(SymId),
    Top,
    Type(Level),
    units: u64,
    unrolling: (u32, bool),
    Var(u32),
    work: impl FnOnce(&mut S) -> T,
    work: impl FnOnce(&mut S) -> T,
    work: impl FnOnce(&mut S) -> T,
    Zero,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
) -> Option<T> {
) -> Result<T, Limit> {
) -> Result<T, Stopped> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What the core matches on, and what it builds values and terms with.
/// `Machine::catch` for whoever holds the machine.
/// How a piece of work ended short of its result.
/// Once it has met one, no more of it is begun. For want of a body the task ends, to be made again with it.
/// The outermost form of a value as it stands: nothing is computed to give it. Where no parts are given, `Kind` lays them out.
/// The same of `Machine::within`.
/// What `narrow` hands to `widen`.
/// What a type is a type of.
/// Work for a reader alone. It has the step limit to itself, and where it meets a limit the task goes on; what it holds stays the task's.
impl Machine<'_> {
impl Sort {
impl Stopped {
impl Terms {
impl<'h> Machine<'h> {
pub enum Sort {
pub enum Stopped {
pub enum View<'h> {
pub fn catch<'h, S, T>(
pub fn for_a_reader<'h, S, T>(
pub fn within<'h, S, T>(
pub struct Narrowed(crate::limit::Allowance, Marks);
struct Marks {
use crate::data::ConInfo;
use crate::globals::*;
use crate::held::Held;
use crate::limit::Limit;
use crate::machine::Machine;
use crate::scope::{Entry, Scope};
use crate::term::{self, Binder, BlankId, Builder, Labels, Level, Levels, Name, Node, Terms, Tm};
use crate::value::*;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
}
}
}
}
}
}
}
}
}
}
}
}
