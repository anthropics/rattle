







































                        new.push(self.binder(Val::INTERVAL, Hint::Like(was.0)));
                        rho = rho.and(was.0, new[new.len() - 1].1);
                    _ => Ok(SortOf::Kan(l)),
                    for was in dims {
                    let mut new = Vec::new();
                    let new = Bound::fresh(self, ty, Hint::Like(was.var));
                    let ty = self.moved(was.ty.val, &rho).into();
                    rho = rho.and(was.var, new.value);
                    SegEntry::Cube(new)
                    SegEntry::Variable(new)
                    Some(on @ On::Blank(_)) if !self.el.is_left_by_helpers(l) => self.waits(on),
                    }
                &Ren::own(k),
                .el
                .iter()
                .labels(labels)
                .m
                .position(|&it| it == f)
                .terms
                _ => m.check_in(k, t, ty).is_ok(),
                _ if a_type => m.sort_in(k, t).is_ok(),
                _ if ty == Val::COF_SORT || (0..k.depth).any(dead) => true,
                asked: None,
                false => _ = state.prepared.remove(&k),
                id: m.data_id(prim.id.data),
                if a_type { Val::NONE } else { ty },
                invariant: Invariant::Telescope,
                j: m.def_id(prim.j),
                j_sym: m.def_id(prim.j_sym),
                k.depth,
                let elim = self.eliminator((prim.id, 0), &levels);
                let v = self.value_at_a_face(v);
                m.entry_at(k, l) == Entry::Dead && m.terms.mentions(t, k.depth - 1 - l, k.depth - l)
                match self.el.first_open(ty) {
                Ok(true)
                refl: m.con_id(prim.refl.data, prim.refl.con),
                return false;
                return head.motive;
                return it.1;
                SegEntry::Cube(dims) => {
                SegEntry::Variable(was) => {
                self.before_the_faces.get_or_insert(self.cx.k);
                self.closed(elim)
                self.cx = self.el.face(self.cx, s);
                self.face = self.el.m.compose(self.face, s);
                state: Vec::new(),
                true => state.used.push(k),
                unit: m.record_id(prim.unit),
                v,
                value = self.node(E::Quote(v, k));
                value,
                }
                }
                }
            && let Node::Pi(_, cod) = self.el.m.node(t)
            && let Some(k) = self
            && ty.val != found.val
            (None, _) => Ok(false),
            (self.refusal, self.drive.waited),
            (self.stopped, self.first),
            (Some(s), None) => {
            ) else {
            .collect()
            .faces
            .flatten();
            .into()
            .into()
            .iter()
            .map(|&it| self.binder(Val::INTERVAL, it))
            .map_or(Val::STAR, |it| Val::con0(it.refl.0))
            .of_a_call
            .then(|| self.text_written_out(v))
            // (a call is served beside values of the node's telescope as it stood)
            // (a function has no later text to wait for, and is not compiled at a type that is a hole)
            _ = self.broken::<()>("this match needs Prim, which isn't checked yet");
            _ => self.node(E::Var(x)),
            _ => self.stop(Stopped::internal(Fault::StateBroken {
            _ => {}
            assert!(args.len() >= takes as usize, "a body at all its arguments");
            base: cx.depth(),
            before_the_faces: None,
            Binder::Proof(_) => self.constant(Node::Star),
            cx,
            drive: Default::default(),
            el,
            entries.push(match entry {
            evaluates: false,
            face: Subst::ID,
            faces: Default::default(),
            false => Ok(()),
            false => Ok(()),
            false => self.stop(Stopped::internal(Fault::IllTypedToAJudgment {
            first: None,
            functions: &[],
            h = f;
            Hint::Below => self.records.push(new.0),
            Hint::Hypothesis(_) => self.hypotheses.push(new.0),
            hypotheses: Vec::new(),
            if k == head.sort.1 {
            if let E::Quote(v, k) = self.read(value) {
            if let Some(it) = head.siblings.iter().find(|it| it.0.1 == k) {
            JForm::J => {
            JForm::JPrime => self.written_out(prim.j_sym, &levels, None),
            left,
            let (now, rest) = args.split_at(takes as usize);
            let at = self.el.m.push_on(at, arg.val);
            let dead = |l| {
            let f = self.node(E::BodyAt(body, now));
            let fields = self.run(fields);
            let m = &mut *self.el.m;
            let motive = self.el.m.out().lams(sort.indices.len() as u32 + 1, unit);
            let now = self.run(now.iter().copied());
            let Ok(t) = m.read_at(
            let part = self.written_at(parts[k], cx);
            let unit = self.unit_type(head.motive_level);
            match () {
            match k <= made {
            Of::Kan(l) => Ok(SortOf::Kan(l)),
            Of::Kan(l) if !self.text.local && self.el.m.terms.has_blank(l) => {
            Of::Open(None) => self.broken("the universe of a type in this match isn't known"),
            Of::Open(Some(b)) => self.waits(On::Blank(b)),
            Of::Pre | Of::Binder => Ok(SortOf::Pretype),
            on_fields,
            on_parameters: names_one(k) || on_fields.iter().any(|&j| names_one(j)),
            own: Vec::new(),
            records: Vec::new(),
            refusal: None,
            return args[0];
            return f;
            return Ok(());
            return Ok(());
            return Ok(false);
            return Ok(known);
            return Ok(part);
            return Ok(self.binder_by_binder(at, cod).into());
            return self.app(f, rest.to_vec());
            return self.node(E::Con(c, fields));
            rows.extend([self.node(E::Quote(face, self.cx.k)), value]);
            self.again.mark(),
            self.below.mark(),
            self.calls.mark(),
            self.case_left_open.into(),
            self.clauses.mark(),
            self.closed(motive)
            self.drive.witnessed.push([ty.val, found.val]);
            self.el.hover_field(self.cx, at, Some(record), k, false);
            self.el.matches.prim = Some(Prim {
            self.faces.components.insert(key, part);
            self.first = Some(why);
            self.heads.insert(h);
            self.late_forms.len(),
            self.node(E::ExtLam(i, self.bound(i).name, body))
            self.refusal.get_or_insert(no);
            self.stop(Stopped::refused_outside())
            stopped: false,
            Subject::Type(ty) => Typed::a_type(ty),
            Subject::Value(it) => it,
            terms.mentions(fields[k], (k - 1 - j) as u32, (k - j) as u32)
            text,
            told: Default::default(),
            true => Err(Stop::made_by_the_implementation()),
            true => Ok(()),
            true => subject(self)?.map_or(Ok(()), |it| self.debug_check(it, gone)),
            }
            }
            }
            }
            }
            }
            }
            }
            })),
            })),
            });
            });
            };
            };
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (
        (dims.iter().rev()).fold(body, |body, &i| {
        (found, self.faces.owed.is_some())
        (self.face, self.before_the_faces, self.evaluates) = outer;
        (self.first.take()).unwrap_or_else(|| Stopped::internal(Fault::NothingStopped))
        (self.stopped, self.first, self.drive.waited) = (false, None, None);
        ) = (stop, why);
        // (what a call writes for a component goes into the term as it is written)
        [
        ]
        a: T,
        above: (&[X], &Trail<K>),
        alone: bool,
        at: At,
        b: T,
        base: T,
        before: X,
        cfg!(antt_audit_read_back)
        check(self);
        client: Client,
        Err(Stop::made_by_the_implementation())
        f(self);
        for (face, mut value) in faces {
        for entry in &seg.entries {
        for k in state.used.split_off(used) {
        form: JForm,
        found
        found.or_else(|no| {
        from: &Segment<K>,
        gone: &Segment<K>,
        gone: impl Fn(antt_tree::syntax::TmId, antt_values::Tm) -> bool,
        head: &ElimHead<K>,
        hints
        if !cfg!(antt_audit_read_back) || self.stopped {
        if !closed(self, v) || !closed(self, ty) {
        if !std::mem::replace(&mut self.stopped, true) {
        if args.is_empty() {
        if let (None, Some(prim)) = (self.el.matches.prim, self.el.looks.prim()) {
        if let E::Body(takes, body) = self.read(f) {
        if let Elim { .. } = tree[h] {
        if let Some(&known) = self.faces.components.get(&key) {
        if let Some((at, t)) = self.rest_of_a_method(c)
        if let Some((Node::Rec(labels, parts), cx)) = text.map(|it| (self.el.m.node(it.0), it.1))
        if let Some(at) = label.map(antt_tree::made::Hovered::Token) {
        if let Subject::Type(ty) = of
        if self.con_decl(c).dims == 0 {
        if self.drive.dry || !self.text.local && self.el.reads_blanks(self.cx) {
        if self.el.matches.prim.is_none() {
        indices.push(scrutinee);
        Judge {
        k: Level,
        l: Level,
        let (binders, parts) = parts.into_iter().unzip();
        let (cx, state) = (self.cx, &self.el.matches);
        let (decl, levels, ps) = (self.con_decl(con), lv.to_vec(), ps.to_vec());
        let (dims, rows) = (self.vars(dims.iter().copied()), self.run(rows));
        let (fields, dims) = (Tele { of, len }, decl.dims as usize);
        let (fields, terms) = (&self.el.m.record(r).fields, self.el.m.terms);
        let (k, free) = (self.cx.k, self.is_free_of(v, gone));
        let (labels, fields) = (self.places(fields.len()), self.run(fields));
        let (levels, args) = ([l, k], vec![ty, a, motive, base, b, q]);
        let (made, used) = (state.numbers, state.used.len());
        let (mut rho, mut entries) = (self.numbered(Vec::new()), Vec::new());
        let (of, len) = (TeleOf::Fields { con, levels, ps }, decl.fields.len());
        let (taken, here) = antt_matches::judge::map::Taken::of(case);
        let (witnessed, hypotheses) = (self.drive.witnessed.len(), self.hypotheses.len());
        let [big, small] = [big, small].map(|l| self.el.m.solved_level(l));
        let [f, arg] = [f, arg].map(|v| self.amb(v.val));
        let [v, ty] = [value.value, value.ty].map(|it| self.amb(it.val));
        let a_type = matches!(subject, Subject::Type(_));
        let args = self.run(args);
        let cases = self.cases(head, methods);
        let cases = self.cases(head, methods);
        let closed = |j: &mut Self, v| j.el.m.open_in(v) == antt_values::Open::Nothing;
        let copies = Segment { entries };
        let dims = self.run(dims);
        let dom = self.constant(Node::Interval);
        let each = |(k, on_fields): (usize, Vec<usize>)| FieldRests {
        let each = |(sort, k): (&antt_values::globals::Sort, u32)| {
        let face = self.amb(face);
        let found = checks(self);
        let found = f(self);
        let found = self.ext_at(ty, dims)?;
        let found = self.witness(of, before, from, client)?;
        let head = match form {
        let head = self.constant(Node::PathCon(c, lv));
        let id = self.constant(id);
        let id = self.prim().map_or(Node::Star, |it| Node::Data(it.id, 0, l));
        let id = |j: &mut Self, it: Prim| j.family((it.id, 0), &[level], [ty.val, a.val, b.val]);
        let key = (v.text.0, f, self.face);
        let l = self.levels(&[l]);
        let labels = self.places(n + 1);
        let left = self.left_open.is_some().into();
        let lv = self.levels(lv);
        let mut clauses = self.el.m.clauses(face);
        let mut rows = Vec::new();
        let names = self.el.m.out().labels(&names);
        let names = Vec::from_iter(dims.iter().map(|&i| self.bound(i).name));
        let names_one = |k: usize| terms.loose(fields[k]) > k as u32;
        let new = self.binder(ty.val, hint);
        let on = rests_on(fields.len(), |k, j| {
        let outer = (self.face, self.before_the_faces, self.evaluates);
        let outer = self.el.open_a_guard();
        let outer = std::mem::replace(&mut self.drive.dry, true);
        let outer = std::mem::replace(&mut self.told.in_a_trial, true);
        let pairs = self.vars(pairs.into_iter().flat_map(|(a, b)| [a, b]));
        let refl = self.prim().map_or(Node::Star, |it| Node::Con(it.refl, &[]));
        let Some(prim) = self.prim() else {
        let sorts = &self.el.m.data(head.sort.0).sorts;
        let state = &mut self.el.matches;
        let stop = (std::mem::take(&mut self.stopped), self.first.take());
        let text = self
        let ty = self.amb(ty);
        let ty = ty.val;
        let typed = self.el.m.unaudited(|m| {
        let unit = self.unit_type(lv);
        let v = self.amb(v.val);
        let v = self.without_what_stays_behind(v.val, rho);
        let value = match subject {
        let why = (self.refusal.take(), self.drive.waited.take());
        levels: &[Level],
        make: impl FnOnce(&mut Self) -> Ask<T>,
        match (clauses.next(), clauses.next()) {
        match cfg!(antt_audit_read_back) {
        match free && typed {
        match hint {
        match self.bound(x).class {
        match self.el.m.sort_of(self.cx.depth(), ty) {
        match self.stopped {
        methods: Vec<T>,
        motive: T,
        mut indices: Vec<T>,
        new
        of: Subject<V>,
        Ok(ConTele { fields, dims })
        Ok(Copied { rho, copies })
        Ok(found)
        Ok(found)
        Ok(self.amb(a.val) == self.amb(b.val))
        Ok(self.el.m.app(f, arg).into())
        Ok(self.el.m.level_max(big, small) == big)
        Ok(self.el.m.pi_cod(c, arg.val).into())
        Ok(self.el.m.proj(v, f).into())
        Ok(self.entry_of(tele, &vals(earlier))?.into())
        Ok(self.moved(face, rho))
        Ok(self.moved(v.val, rho).into())
        Ok(self.neutral(ty.val, false)?.is_some())
        Ok(self.quote_tm(v))
        Ok(self.rest_of(tele, &vals(earlier))?.into())
        Ok(self.type_of_method(c, head, earlier)?.into())
        Ok(self.value_of(*t).into())
        on.into_iter().enumerate().map(each).collect()
        pats::label(self.el, f)
        q: T,
        scrutinee: T,
        self.a_case_is_missing(&taken, here);
        self.a_split_is_empty(y.var);
        self.admitted_once(term, ty)
        self.again.back_to(read);
        self.app(cases, indices)
        self.app(head, [ps, fields].concat())
        self.app(head, args)
        self.app(id, vec![ty, a, b])
        self.at_a_leaf(leaf)
        self.at_dims(e, dims)
        self.below.back_to(made);
        self.block_alone(reading)
        self.calls.back_to(met);
        self.calls.forget(since, alone, |it| gone(it.0, it.2));
        self.calls.mark()
        self.case_left_open &= case == 1;
        self.clauses.back_to(noted);
        self.clauses.carried
        self.clauses.refused = the_last_definition;
        self.closed(unit)
        self.con_value(c, lv, &vals(ps), &vals(fields)).into()
        self.constant(Node::Type(lv))
        self.constant(refl)
        self.converts(None, a.val, b.val)
        self.converts(Some(ty.val), a.val, b.val)
        self.cx
        self.cx = cx;
        self.derived_tm(s, which, lv)
        self.drive.cases_of = Some(c);
        self.drive.dry = outer;
        self.drive.waited = Some(on);
        self.drive.witnessed.truncate(witnessed);
        self.el.m.holds_beside(bytes);
        self.el.m.level_max(a, b)
        self.el.m.meter.charge(steps as u64);
        self.el.m.meter.look();
        self.el.m.meter.probe();
        self.el.m.meter.probe();
        self.el.m.reads_empty_types = does;
        self.el.matches.prim
        self.el.wording && !self.told.in_a_trial
        self.evaluates |= !found.faces.is_empty();
        self.face_check_waits(face, found, demanded, goal, at)
        self.faces.owed = self.el.close_run(outer);
        self.faces.waits.clear();
        self.facts(s)
        self.facts_by(c)
        self.family(s, lv, ps.iter().chain(indices).map(|v| v.val))
        self.going()?;
        self.going()?;
        self.going()?;
        self.going()?;
        self.going()?;
        self.going()?;
        self.going()?;
        self.going()?;
        self.going()?;
        self.going()?;
        self.going()?;
        self.going()?;
        self.going()?;
        self.heads_of_layers(layers, kappa)
        self.hidden[hidden as usize].outside
        self.hypotheses.truncate(hypotheses);
        self.is_free_of(v.val, seg)
        self.late_forms.truncate(late);
        self.layers(target, scrutinee)
        self.left_open.take_if(|_| left == 0);
        self.let_in(e, ty, cases, body)
        self.may_be_written(record, k)
        self.may_keep()
        self.neutral(v.value.val, true)
        self.node(E::App(f, args))
        self.node(E::Ext(dims, names, family, rows))
        self.node(E::ExtApp(e, dims))
        self.node(E::Lam(x, self.bound(x).name, body))
        self.node(E::Let(x, self.bound(x).name, ty, value, body))
        self.node(E::Pi(x, self.bound(x).name, dom, cod))
        self.node(E::Proj(t, f))
        self.node(E::Proj(t, self.el.m.terms.labels(labels)[n]))
        self.node(E::Rec(labels, fields))
        self.node(E::Renamed(pairs, body))
        self.node(E::The(ty, t))
        self.numbered(puts.to_vec())
        self.once(which, levels, make)
        self.one_element(ty.val)
        self.other_steps(head, given)
        self.outside(Err(Finding::internal(self.text.at, what)))
        self.own.truncate((cx.depth() - self.base) as usize);
        self.pi(x, dom, cod)
        self.places_of(c, true)
        self.prim()
        self.prim().map_or(ty, |it| id(self, it).into())
        self.record_value(ty.val, &vals(fields)).into()
        self.sigma_tm(binders, parts)
        self.sigma_tm(Vec::new(), parts)
        self.stands_for(whole, ty, above, at)
        self.stop(Stopped::waits_on(on))
        self.takes(clause, covers)
        self.target_of(tele, &vals(fields))
        self.told.in_a_trial = outer;
        self.type_head(ty.val)
        self.value_head(v)
        Sem::under(self, v.into(), rho)
        since: usize,
        sorts.iter().zip(0..).map(each).collect()
        subject: impl FnOnce(&mut Self) -> Ask<Option<Subject<V>>>,
        trial(self);
        ty: T,
        ty: T,
        use antt_tree::syntax::Tm::{App, Elim, Let, Proj, ProjN};
        V { val, text: T::NONE }
        which: AtAFamily<K>,
        while let App(f, _) | Proj(f, _) | ProjN(f, ..) | Let { body: f, .. } = tree[h] {
        whole: T,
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
        })
        })
        });
        });
        };
        };
        };
        };
        };
    ) -> Ask<()> {
    ) -> Ask<T> {
    ) -> Ask<T> {
    ) -> Ask<V> {
    ) -> T {
    ) -> T {
    ) {
    /// a clause was left open, with the refusal that is told if other text has decided it
    /// A motive for each sort; `λ ȳ x. Unit {κ}` at one that computes nothing.
    /// After the first stop nothing is answered.
    /// by a substitution's number
    /// by level from there on: the binder, if the match made it
    /// in the clause at hand a face has met a case that was left open
    /// None, and a stop, while they are being declared.
    /// the `elim`s with which an application, a projection or an `elim` that is checked begins
    /// the bodies beneath are evaluated: they stand under a cube with a face, or in a case of a type with paths
    /// the context in which the match assumed its first face
    /// the definition whose mark `pattern` is held
    /// the faces that are assumed
    /// the first level of the match's own
    /// the forms that have waited in a recursive call
    /// the hypotheses that are bound, entries of the match or not
    /// the records of hypotheses
    /// The recursive calls that were met since, and are `gone` by text and term, tell nothing. `alone`: nothing has waited in between.
    /// the stand-ins for subtrees whose faces are owed
    /// The stop is forgotten (matches 16.6 (b)).
    /// the types of an eliminator's parameters, motives and methods
    /// The value does not name these binders, as it is spelled.
    /// those that head a pattern of the group, the longest first
    /// those that hold something
    /// what a face waits for outside its form, the stand-in, and the refusal
    /// What a subject's name stands for outside its case.
    /// What a trial that is dropped has noted and made once goes with it.
    /// what is compiled, for a refusal's place
    /// what the elaborator refused in a body
    /// What the elaborator says, with its refusal as a stop.
    /// where the group writes `_` in a pattern
    /// Γ and every binder that is in force
    again: again::State,
    below: below::State,
    Binder, ConId, DataId, DefId, Entry, Held, Level, Levels, Name, Node, RecId, Ren, Subst, Val,
    blank_patterns: Option<Rc<antt_values::hash::Set<At>>>,
    bodies: Map<(DefId, Levels, Option<antt_values::Tm>), (u32, antt_values::Tm)>,
    calls: calls::State,
    case_left_open: bool,
    clauses: clauses::State,
    declared: Map<(SortId, Held), Rc<Declared<K>>>,
    faces_wait: Vec<(On, antt_values::BlankId, Finding)>,
    first: Option<Stopped<K>>,
    fn a_call_may_keep(&mut self) -> bool {
    fn a_face_check_waits(&mut self, face: Val, found: V, demanded: V, goal: V, at: At) -> Waited {
    fn apart(&mut self, check: impl FnOnce(&mut Self)) {
    fn app(&mut self, f: T, args: Vec<T>) -> T {
    fn apply(&mut self, f: V, arg: V) -> Ask<V> {
    fn ascribe(&mut self, ty: T, t: T) -> T {
    fn assume(&mut self, face: Val) -> Ask<bool> {
    fn bind(&mut self, puts: &[(X, V)]) -> Rho<K> {
    fn body(&mut self, leaf: Leaf<K>) -> Ask<T> {
    fn checks_what_computes(&self) -> bool {
    fn compares_with_a_copy(&mut self, does: bool) {
    fn con(&mut self, c: ConId, lv: &[Level], ps: &[V], fields: &[V]) -> V {
    fn con_target(&mut self, tele: &ConTele<K>, fields: &[V]) -> Ask<Vec<Typed<V>>> {
    fn con_tele(&mut self, con: ConId, lv: &[Level], ps: &[V]) -> Ask<ConTele<K>> {
    fn con_tm(&mut self, c: ConId, lv: &[Level], ps: Vec<T>, fields: Vec<T>) -> T {
    fn converts_plainly(&mut self, a: V, b: V, ty: V) -> Ask<bool> {
    fn copy(&mut self, seg: &Segment<K>) -> Ask<Copied<K>> {
    fn data_type(&mut self, s: SortId, lv: &[Level], ps: &[V], indices: &[V]) -> V {
    fn debug_check(&mut self, subject: Subject<V>, gone: &Segment<K>) -> Ask<()> {
    fn debug_check_of(
    fn declared(&mut self, s: SortId, _: At) -> Ask<Rc<Declared<K>>> {
    fn declared_by(&mut self, c: ConId, _: At) -> Ask<Rc<Declared<K>>> {
    fn derived(&mut self, s: SortId, which: Derived<K>, lv: &[Level], _: At) -> Ask<T> {
    fn dims_equal(&mut self, a: V, b: V) -> Ask<bool> {
    fn elim(
    fn eval(&mut self, t: &T) -> Ask<V> {
    fn ext(&mut self, dims: &[X], family: T, faces: Vec<(Val, T)>) -> T {
    fn ext_app(&mut self, e: T, dims: Vec<T>) -> T {
    fn ext_apply(&mut self, e: V, dims: &[V]) -> Ask<V> {
    fn ext_at_plainly(&mut self, ty: V, dims: &[V], _: Key) -> Ask<ExtAt<K>> {
    fn ext_lam(&mut self, dims: &[X], body: T) -> T {
    fn fields_rest_on(&mut self, r: RecId) -> Vec<FieldRests> {
    fn first_stop(&mut self) -> Stopped<K> {
    fn fresh(&mut self, ty: V, hint: Hint<K>) -> (X, V) {
    fn fresh_dims(&mut self, hints: &[Hint<K>]) -> Vec<(X, V)> {
    fn from(val: Val) -> V {
    fn heads_at_once(&mut self, layers: &Layers<K>, kappa: Level) -> T {
    fn here(&self) -> Cx {
    fn holds(&mut self, bytes: usize) {
    fn id(&mut self, l: Level, ty: T, a: T, b: T) -> T {
    fn id_type(&mut self, level: Level, ty: V, a: V, b: V) -> V {
    fn in_a_trial(&mut self, trial: impl FnOnce(&mut Self)) {
    fn inst(&mut self, c: Val, arg: V) -> Ask<V> {
    fn is_empty(&mut self, y: antt_matches::why::WhyEntry<K>) {
    fn is_missing(&mut self, case: antt_matches::why::FailedOf<Self>) {
    fn j(
    fn label_of(&self, f: Name, _: usize) -> FieldLabel<K> {
    fn lam(&mut self, x: X, body: T) -> T {
    fn let_eliminator(&mut self, e: X, ty: T, head: &ElimHead<K>, methods: Vec<T>, body: T) -> T {
    fn let_in(&mut self, x: X, ty: T, value: T, body: T) -> T {
    fn lv_absorbs(&mut self, big: Level, small: Level) -> Ask<bool> {
    fn lv_join(&mut self, a: Level, b: Level) -> Level {
    fn made_once(
    fn may_write(&mut self, record: RecId, k: usize, label: Option<At>) -> MayWrite {
    fn method_type(&mut self, c: ConId, head: &ElimHead<K>, earlier: &[T]) -> Ask<V> {
    fn motives(&mut self, head: &ElimHead<K>) -> Vec<T> {
    fn neutral_plainly(&mut self, v: Typed<V>, _: Key) -> Ask<Option<Neutral<K>>> {
    fn one_element_plainly(&mut self, ty: V) -> Ask<bool> {
    fn pi(&mut self, x: X, dom: T, cod: T) -> T {
    fn pi_dim(&mut self, x: X, cod: T) -> T {
    fn probe_stack(&mut self) {
    fn product(&mut self, parts: Vec<T>) -> T {
    fn proj(&mut self, t: T, f: Name) -> T {
    fn proj_nth(&mut self, t: T, n: usize) -> T {
    fn project(&mut self, v: V, f: Name) -> Ask<V> {
    fn quote(&mut self, v: V) -> Ask<T> {
    fn read_the_block(&mut self, reading: Reading<K>) -> Ask<()> {
    fn reading_no_body(&mut self, f: impl FnOnce(&mut Self)) {
    fn refl(&mut self) -> T {
    fn refl_at(&mut self, _: V, _: V) -> V {
    fn renamed(&mut self, pairs: Vec<(X, X)>, body: T) -> T {
    fn scope<R>(&mut self, f: impl FnOnce(&mut Self) -> R) -> R {
    fn seeking(&self) -> bool {
    fn shared(&mut self, term: T, ty: T) -> Ask<T> {
    fn shared_layers(&mut self, target: V, scrutinee: V) -> Option<Layers<K>> {
    fn sigma(&mut self, parts: Vec<(X, T)>) -> T {
    fn sort(&mut self, ty: V) -> Ask<SortOf<Level>> {
    fn stands_for_what_is_owed(
    fn steps_beside(&mut self, head: &ElimHead<K>, given: &[(SortId, T)]) -> Vec<T> {
    fn surely_free_of(&mut self, v: V, seg: &Segment<K>, _: Key) -> bool {
    fn takes_steps(&mut self, steps: usize) {
    fn takes_the_case(&mut self, clause: ClauseId, covers: &Covers<K>) -> Ask<()> {
    fn target_in_full(&mut self, c: ConId, _: At) -> Ask<Vec<Place<K>>> {
    fn tele_rest(&mut self, tele: &Tele<K>, earlier: &[V]) -> Ask<V> {
    fn tele_type(&mut self, tele: &Tele<K>, earlier: &[V]) -> Ask<V> {
    fn the_faces_of_a_node<R>(&mut self, checks: impl FnOnce(&mut Self) -> R) -> (R, bool) {
    fn tuple(&mut self, ty: V, fields: &[V]) -> V {
    fn tuple_tm(&mut self, fields: Vec<T>) -> T {
    fn turns_to_the_cases_of(&mut self, c: ConId) {
    fn type_head_plainly(&mut self, ty: V, _: Key) -> Ask<TypeHead<K>> {
    fn type_is_inert_plainly(&mut self, ty: V, _: Key) -> Ask<bool> {
    fn types_convert_plainly(&mut self, a: V, b: V) -> Ask<bool> {
    fn under(&mut self, v: V, rho: &Rho<K>) -> Ask<V> {
    fn under_at_a_face(&mut self, v: V, _: (Val, Val), rho: &Rho<K>) -> Ask<V> {
    fn under_face(&mut self, face: Val, rho: &Rho<K>) -> Ask<Val> {
    fn unit(&mut self, lv: Level) -> T {
    fn universe(&mut self, lv: Level) -> T {
    fn value_head_plainly(&mut self, v: Typed<V>, _: Key) -> Ask<ValueHead<K>> {
    fn var(&mut self, x: X) -> T {
    fn witness_plainly(
    heads: antt_values::hash::Set<antt_tree::syntax::TmId>,
    hidden: Vec<drive::Hidden>,
    late_forms: Vec<antt_tree::syntax::TmId>,
    leaves: Vec<Rc<given::AtALeaf>>,
    left_open: Option<Finding>,
    marked: Option<Rc<abbrev::Spelled>>,
    named: Rc<[(antt_tree::Item, At, Rc<abbrev::Spelled>)]>,
    numbers: u64,
    prepared: Map<u64, antt_values::Puts>,
    prim: Option<Prim>,
    pub base: u32,
    pub before_the_faces: Option<antt_values::Cx>,
    pub const NONE: T = T(0);
    pub cx: Cx,
    pub drive: drive::State,
    pub el: &'j mut El<'a, 'h>,
    pub evaluates: bool,
    pub face: Subst,
    pub faces: faces::State,
    pub fn back_to(&mut self, [noted, made, left, read, met, late, case]: [usize; 7]) {
    pub fn broken<R>(&mut self, what: &'static str) -> Ask<R> {
    pub fn calls_met(&self) -> usize {
    pub fn carried(&self) -> (u32, u32) {
    pub fn forget_calls(
    pub fn go_on(&mut self) {
    pub fn going(&self) -> Ask<()> {
    pub fn heads_a_check(&mut self, tree: &antt_tree::Tree, mut h: antt_tree::syntax::TmId) {
    pub fn mark(&self) -> [usize; 7] {
    pub fn new(el: &'j mut El<'a, 'h>, cx: Cx, text: &'j drive::Text) -> Self {
    pub fn outside(&self, hidden: u32) -> crate::Named {
    pub fn outside<R>(&mut self, found: crate::Res<R>) -> Ask<R> {
    pub fn prim(&mut self) -> Option<Prim> {
    pub fn refused(&mut self, the_last_definition: bool) {
    pub fn stop<R>(&mut self, why: Stopped<K>) -> Ask<R> {
    pub fn waits<R>(&mut self, on: On) -> Ask<R> {
    pub functions: &'j [antt_matches::text::Function<K>],
    pub hypotheses: Vec<X>,
    pub id: DataId,
    pub j: DefId,
    pub j_sym: DefId,
    pub own: Vec<Option<X>>,
    pub reach: antt_values::Reach,
    pub records: Vec<X>,
    pub refl: ConId,
    pub refusal: Option<Finding>,
    pub text: &'j drive::Text,
    pub text: T,
    pub unit: RecId,
    pub val: Val,
    pub(crate) owed: Vec<antt_values::BlankId>,
    rests: Vec<(antt_values::Scope, antt_values::Tm)>,
    seen: faces::Seen,
    shared: Map<DataId, Rc<[antt_values::Tm]>>,
    shared_by_clauses: stated::Shared,
    spelled: Map<antt_tree::Item, Rc<abbrev::Spelled>>,
    stopped: bool,
    store: tm::Store,
    told: told::State,
    type At = At;
    type Clo = Val;
    type Cof = Val;
    type Con = ConId;
    type Field = Name;
    type Here = Cx;
    type Kernel = ();
    type Limit = ();
    type Lv = Level;
    type Meta = On;
    type Record = RecId;
    type Sort = SortId;
    type T = K;
    type Tm = T;
    type V = V;
    type Var = X;
    unwritten: Vec<Name>,
    used: Vec<u64>,
    vs.iter().map(|v| v.val).collect()
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone, Copy, PartialEq)]
#[derive(Clone, Copy, PartialEq, Eq)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Clauses and `elim`, by the compiler of matches: its trait `Sem` over the values.
/// A binder that a match has made.
/// A value, and the term of which it is the value if the author wrote it.
/// An emitted term (tm.rs).
/// One match, or one call that is served.
/// The family of types that cross to the compiler.
/// The prelude's items, by the machine's ids.
fn vals(vs: &[V]) -> Vec<Val> {
impl From<Val> for V {
impl Sem for Judge<'_, '_, '_> {
impl State {
impl T {
impl Types for K {
impl<'j, 'a, 'h> Judge<'j, 'a, 'h> {
mod again;
mod below;
mod blanks;
mod called;
mod calls;
mod clauses;
mod declared;
mod drive;
mod faces;
mod given;
mod heads;
mod pats;
mod scope;
mod stated;
mod subject;
mod tm;
mod told;
mod witness;
pub mod abbrev;
pub struct Judge<'j, 'a, 'h> {
pub struct K;
pub struct Prim {
pub struct State {
pub struct T(u32);
pub struct V {
pub struct X(u32);
pub type SortId = (DataId, u32);
use antt_matches::judge::Key;
use antt_matches::sem::*;
use antt_matches::state::Trail;
use antt_matches::stop::{Stop, Stopped};
use antt_matches::text::{ClauseId, FieldLabel};
use antt_matches::why::{Fault, Invariant};
use antt_tree::{Finding, Place as At};
use antt_values::hash::Map;
use antt_values::view::Sort as Of;
use antt_values::{
use crate::wait::On;
use crate::{Cx, El};
use std::rc::Rc;
use tm::E;
}
}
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
