

































































                            dims.push(i);
                            further
                        _ => break,
                        above.push((v, false));
                        asked.push((t, t));
                        asked.push((t, ts.rebuild(t, &vec![star; parts.len()])))
                        At::Layer(further, i) => {
                        break;
                        continue;
                        continue;
                        continue;
                        if labels == self.m.labels(ty) =>
                        new::FIELDS
                        self.m.con_ref(c).at
                        v = below;
                        v = self.m.step(v);
                        }
                    (None, _) => {
                    (Some(_), Some(&known)) => v = known,
                    (Some(below), None) => {
                    (ty, left) = (self.m.family(ext, left.to(n)), left.from(n));
                    (View::Con(c, _), View::Data(of, ..)) if self.m.con_ref(c).data == of => {
                    (View::Rec(labels, _), View::RecTy(..) | View::Record(..))
                    .chain(last.map(|_| 0))
                    .collect(),
                    .into_iter()
                    .iter()
                    .map(|it| self.later(at, it))
                    .map(|k| (v, k)),
                    .rev()
                    .rev()
                    .rfold(0u64, |n, b| n.saturating_mul(256) | u64::from(*b));
                    _ => return None,
                    _ => {
                    above.push((frame, true));
                    frames,
                    head = self.m.open(self.m.part(head, 0));
                    head: v,
                    holders,
                    if !(on.waits() && self.is_a_frame(v) && self.m.part(v, 0) == on) {
                    let ext = self.former(&At::Type(ty), &[Kind::Ext])?;
                    let n = Some(self.m.binds(ext)).filter(|n| *n <= left.len())?;
                    let on = v;
                    None
                    round = match *round {
                    self.came_to.insert(frame, v);
                    self.m.kind_of(head),
                    Some(Kind::Call | Kind::Op | Kind::Rigid)
                    Some(m)
                    Tm::App(..) => {}
                    Tm::Con(..) | Tm::Rec(_) | Tm::Proj(..) if !parts.is_empty() => {
                    v = frame;
                    v = self.m.replay(frame, on);
                    {
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                "char",
                (0..args.len() as u32)
                (self.m.tele(ty, which).len() == parts.len()).then_some(())?;
                (Tm::RecordTy(RecordId(self.m.outer_id(id).1), ls), 1)
                );
                ..new
                .apps(parts.get(0), parts.from(1).to(k as usize).iter()),
                .m
                .map(|k| ts.add(Tm::Var(Ix(k)))),
                .rev()
                _ => (Run::EMPTY, None),
                _ => None,
                _ => None,
                char::from_u32(c).expect("a character").to_string().into(),
                char::from_u32(u32::try_from(n).ok()?)?;
                dims.reverse();
                form,
                frames.reverse();
                glued: false,
                holders.reverse();
                if done {
                Kind::App | Kind::Proj | Kind::ExtApp | Kind::Elim
                let (mut dims, mut round) = (Vec::new(), at);
                let (mut ty, mut left) = (self.type_at(round)?, self.m.run_of(&dims));
                let (ty, args) = self.m.function(holder);
                let below = self.is_a_frame(v).then(|| self.m.open(self.m.part(v, 0)));
                let glued = matches!(
                let k = own.binary_search_by_key(&m.0, |it| it.0).expect("listed");
                let mut head = v;
                let mut open = matches!(ts.get(t), Tm::Meta(_));
                let n = given[0]
                let parts = self.m.parts(whole);
                let parts = ts.children(t);
                let pi = self.former(round, &[Kind::Pi])?;
                let sub = self.former(round, &[Kind::Sub])?;
                let ty = self.former(round, &[Kind::RecTy, Kind::Record, Kind::Data])?;
                let ty = self.type_at(round)?;
                let which = match (self.m.view(whole), self.m.view(ty)) {
                loop {
                match (below.filter(|it| it.waits()), self.came_to.get(&v)) {
                match ts.get(t) {
                None => self.m.out().app(parts[0], &parts[1..]),
                order.push(t);
                own.extend(if let Tm::Meta(m) = ts.get(it) {
                return Spine {
                return Whnf { v, glued };
                self.m.along(ty, args.to(k as usize), true).some()
                self.m.call(d, lv, args.to(k as usize))
                self.m.kind(v),
                self.m.meter.tick(frames.len() as u64 / 8);
                self.open.extend(open.then_some(t));
                Some(&form) => self.m.out().remake(form, &parts),
                Some(self.m.entry_type(ty, which, k, |_, j| parts.get(j)))
                Some(self.m.part(sub, 0))
                Some(self.m.pi_cod(pi, x))
                Some(self.m.subst(ty, s))
                Some(ts.add(Tm::Var(Ix(under + k as u32))))
                Some(ty)
                spine
                Tm::Lit(l) => Some(ts.get_lit(l).bytes),
                Tm::SubTy(_, _, u) if it.body == DefBody::Sealed => Some(head_of(self.ts, u)),
                todo.extend(parts.into_iter().map(|it| (it, false)));
                todo.push((t, true));
                todo.push((t, true));
                ts.each_child(it, &mut |part| todo.push(part));
                ts.each_child(t, &mut |it| open |= self.open.contains(&it));
                ts.each_child(t, &mut |it| todo.push((it, false)));
                View::App(_, args) => (args, None),
                View::Call(.., args) | View::Rigid(.., args) => (args, None),
                View::Elim(..) => (Run::EMPTY, Some(Frame::Elim(v))),
                View::ExtApp(..) => (Run::EMPTY, Some(Frame::ExtApp(v))),
                View::Proj(_, label) => (Run::EMPTY, Some(Frame::Proj(label))),
                while !left.is_empty() {
                while self.is_a_frame(head) {
                }
                }
                }
                }
                }
                }
                } else if v == self.m.open(self.m.part(frame, 0)) {
                } else {
                } else {
                });
                };
                };
            && matches!(
            (0..parts.len() as u32)
            (self.ts).level(Level::from_summands(n, &pairs).expect("a level"))
            )
            ),
            );
            );
            ..Unfolding::Nothing.into()
            .add(self.meta_at(level).map_or_else(bound, Tm::Meta))
            .and_then(|d| self.g.def(d))
            .and_then(|it| match self.ts.get(it.ty) {
            // (an extension type takes as many of the layers' dimensions as it binds, and its family the rest)
            // (what a proof field states: the number is a character's)
            _ => ("nat", self.m.as_wide(v).to_bytes_le()),
            _ => (Tm::PathCon(self.con(new::ConId(id)), ls), 1),
            _ => new,
            _ => None,
            _ => None,
            _ => self
            _ if k == 0 => self.m.open(parts.get(0)),
            as_it_stands: false,
            asked: None,
            At::Applied(round, x) => {
            At::Arg(holder, k) => {
            At::Base(round) => {
            At::Cod(pi, x) => Some(self.m.pi_cod(pi, x)),
            At::Layer(..) => {
            At::Part(round, whole, k) => {
            At::Type(ty) => ty.some(),
            At::Under(round, s) => {
            At::Unknown => At::Unknown,
            At::Unknown => None,
            bound: Vec::new(),
            calls: None,
            came_to: Map::default(),
            data: DataId(r.m.outer_id(id).1),
            data_alone: None,
            eliminators_as_written: false,
            face: (0, 0),
            fired,
            form,
            frames.extend(args.iter().rev().map(Frame::App).chain(last));
            g,
            has_a_share: false,
            head = f;
            holders.extend(
            if !self.is_a_frame(v) {
            if !self.taken.contains_key(&it) && seen.insert(it) {
            if above.is_empty() {
            if done {
            if done {
            if kinds.contains(&Field::Proof) {
            if v.waits() && v.tag() != Tag::Call {
            in_position: false,
            Kind::Data | Kind::DataPart => (Tm::DataTy(sort(self), ls), 2),
            Kind::ElimPart => (Tm::Elim(sort(self), ls), 2),
            Kind::Record | Kind::RecordPart => {
            known => inner(known),
            let (args, last) = match self.m.view(v) {
            let (n, pairs) = (self.m.terms.level_constant(l), Vec::from_iter(pairs));
            let (now, (since, off)) = (self.m.meter.spent(), self.successors);
            let bytes = bytes.into();
            let bytes = scalar.construct(con.con, &given);
            let each = Vec::from_iter((0..spine.len() as u32).rev().map(|k| self.m.out().var(k)));
            let ext = natives.ext_of_data(con.data)?;
            let form = self.m.out().app(each[0], &each[1..]);
            let given = fields.iter().zip(*kinds).filter(|it| *it.1 != Field::Proof);
            let given = given.map(payload).collect::<Option<Vec<_>>>()?;
            let given = Vec::from_iter(given.iter().map(|it| &**it));
            let its = now.saturating_sub(since).min(A_STEP + 1);
            let kinds = scalar.shape().get(con.con as usize)?;
            let made = match self.taken.get(&t) {
            let pairs = self.m.terms.level_pairs(l).map(|(p, k)| (LevelParam(p), k));
            let parts = Vec::from_iter(ts.children(t).iter().map(|it| self.taken[it]));
            let payload = |(&t, _): (&TmId, _)| match ts.get(t) {
            let scalar = natives.scalar(ext)?;
            levels: Map::default(),
            m,
            map_nodes_of_a_graph(ts, free, t, false, put)
            meets_no_meta: false,
            metas: Default::default(),
            moved: false,
            names: Map::default(),
            names_through: None,
            None => Some(v),
            now = self.m.principal_of(v);
            open: Set::default(),
            own,
            own_names: Vec::new(),
            parts.into_iter().map(|it| self.later(at, it)).collect(),
            price: 0,
            proofs,
            read: 0,
            return (
            return (self.by_its_parts(t), Vec::new());
            return known;
            return None;
            return self.taken(t, false);
            return Some(v);
            return Whnf {
            room: room.into(),
            self.m.holds_beside(A_NODE << 16);
            self.m.holds_beside(bytes.len());
            self.successors = (now, off + its.saturating_sub(A_STEP / 2));
            self.taken.insert(t, made);
            self.upto(s, n)
            self.values.insert((at, t), v);
            sharing: None,
            so_far,
            solved_except: None,
            Some(Tm::Def(it, _)) if new.glued && e == Some(it) => self.unfolding(new),
            Some(Tm::Lit(ts.lit(Lit { ext, bytes }).0))
            Some(x) => self.m.literal(x, v),
            sort: parts.get(1).as_nat().expect("a sort") as u32,
            spine.push(a);
            spine.push(head);
            successors: (0, 0),
            t
            taken: Map::default(),
            Tm::App(..) | Tm::Con(..) | Tm::Rec(_) | Tm::Proj(..)
            Tm::Meta(m) => {
            Tm::Var(i) if i.0 >= under => Some(ts.add(Tm::Var(Ix(i.0 + more)))),
            ts.get(t),
            ts: g.terms(),
            unfolding,
            v = self.m.open(self.m.part(v, 0));
            v = self.m.open(v);
            v = self.m.step(v);
            values: Map::default(),
            variables: None,
            View::Call(d, lv, _) | View::Rigid(d, lv, _) => Some((self.def(d), lv)),
            View::Call(d, lv, args) | View::Rigid(d, lv, args) => {
            View::Char(c) => (
            View::Nat(0) => ("nat", Vec::new()),
            View::Str => ("string", self.m.as_text(v).into_bytes()),
            while let Some((frame, done)) = above.pop() {
            whole
            within: None,
            written: None,
            written: self.within.and_then(|it| it.own),
            written_calls: None,
            || !self.is_open(t)
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if !self.taken.contains_key(&t) && !self.open.contains(&t) && seen.insert(t) {
            } else if !self.taken.contains_key(&t) && seen.insert(t) {
            });
            };
            };
            };
            };
        (
        (of, bytes.into())
        (self.by_its_parts(t), values)
        (self.ts.add(head), parts.from(front))
        (self.written_calls.filter(|_| counts)).map_or(0, |calls| calls.left_out(head))
        )
        ) || self.meets_no_meta
        );
        *(self.names.entry(n)).or_insert_with(|| self.ts.name(&self.m.text_of(n)))
        *self.levels.entry(l).or_insert_with(|| {
        // (an operation that does not compute, or a body that never came)
        // (applied one at a time, a long spine is copied at each argument)
        // the frames that wait for what is below them, or with `true` for what has come of that
        At::Arg(self.holders[k].0, self.holders[k].1)
        clippy::disallowed_fields,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        ConRef { data, con: it.at }
        counting.zip(self.written_calls)
        DefId(self.m.outer_id(d.0).1)
        for t in order {
        How {
        How {
        if !matches!(
        if !more.is_empty() {
        if d == e && !new.v.waits() {
        if let At::Unknown = at {
        if let Some(&known) = self.values.get(&(at, t)) {
        if let Tm::Meta(_) = ts.get(head) {
        if self.meets_no_meta {
        if self.read == 0 {
        if shape.is_some_and(|it| it.1 == con.con) {
        kinds.contains(&self.m.kind_of(ty)?).then_some(ty)
        let (form, more) = self.over_its_parts(at, t);
        let (head, front) = match self.m.kind(v) {
        let (holder, k) = s.holders[n];
        let (id, parts) = (self.m.aux(v), self.m.parts(v));
        let (mut frames, mut holders) = (Vec::new(), Vec::new());
        let (mut head, mut spine) = (t, Vec::new());
        let (mut todo, mut order, mut asked) = (vec![(whole, false)], Vec::new(), Vec::new());
        let (mut todo, mut seen) = (vec![t], Set::new());
        let (mut v, mut now) = (w.v, head);
        let (of, bytes) = match self.m.view(v) {
        let (of, bytes) = self.payload(v);
        let (proofs, own, fired) = (None, None, None);
        let (sort, parts) = (self.m.aux(frame), self.m.parts(frame));
        let (t, more) = self.over_its_parts(at, t);
        let (t, more) = self.taken(t, false);
        let (ts, mut own) = (self.ts, Vec::new());
        let (ts, mut todo, mut seen) = (self.ts, vec![(whole, false)], Set::new());
        let (ts, natives) = (self.ts, self.g.native_bindings());
        let (ts, star) = (self.ts, self.ts.add(Tm::Prf));
        let (until, links) = (u64::MAX, 0);
        let [d, e] = [head, self.m.principal_of(new.v)].map(|it| self.reference(it).map(|it| it.0));
        let all = self.m.terms.levels(ls);
        let all = Vec::from_iter(all.iter().map(|&l| self.level(l)));
        let at = self.m.push_all(at, more);
        let bound = || Tm::Var(Ix(q.lvl - 1 - level));
        let counting = self.asked?.counting.as_ref().filter(|it| !it.get());
        let counts = (self.asked).is_some_and(|it| it.counting.as_ref().is_some_and(Cell::get));
        let data = DataId(self.m.outer_id(it.data.0).1);
        let delayed = self.m.delay_in(at, t);
        let each = Vec::from_iter(
        let ext = self.g.natives().registry().get(of).expect("enabled").0;
        let form = self.by_its_parts(ts.rebuild(t, &each));
        let forms = super::taken(self.g, self.m, &Vec::from_iter(asked.iter().map(|it| it.1)));
        let free = &mut Uncounted::in_a_task(self.g.limits().stack);
        let head = self.m.principal_of(w.v);
        let holder = d
        let is = |it: &&Frame| matches!(it, Frame::App(_));
        let it = self.m.con_ref(c);
        let ls = self.level_args(Lenv::of(parts.get(0)).levels());
        let ls = self.level_args(lv.levels());
        let lvl = self.lvl + 1;
        let more = own.len() as u32;
        let mut above = Vec::new();
        let mut all = [Extension::Nat, Extension::Char, Extension::String].into_iter();
        let mut folded = || {
        let mut seen = Set::new();
        let new = self.force(v);
        let of = Some(self.m.con_place(c).0);
        let part = self.m.elim_part(parts.get(1), Some(sort));
        let parts = self.m.parts(holder);
        let parts = ts.children(t);
        let put = &mut |_: &mut _, under, t| match ts.get(t) {
        let shape = self.g.data(con.data).and_then(antt_text::copy::unary_shape);
        let sort = |r: &Self| SortRef {
        let t = if more == 0 {
        let ts = self.ts;
        let ty = self.m.force(ty);
        let ty = self.type_at(at)?;
        let v = if n < s.frames.len() {
        let v = self.head_form(v);
        let v = self.m.force(v);
        let v = self.m.later_with(at, &more, form);
        let values = own.iter().rev().map(|&m| self.meta_as(m, full)).collect();
        let View::Con(c, _) = self.m.view(v) else {
        loop {
        loop {
        m.names_lines = true;
        match *at {
        match all.find(|&x| self.m.literal_sort(x) == of) {
        match holder.map(|it| self.ts.get(it)) {
        match self {
        match self.m.view(head) {
        match self.m.view(holder) {
        own.dedup();
        own.sort_by_key(|m| m.0);
        Q { lvl, ..self }
        Q { lvl, until, links }
        Q { until, ..self }
        Reader {
        reason = "a binding is made with its data type, which the value holds"
        reason = "a value holds the literal, so its extension is enabled"
        reason = "the machine notes what it opens"
        self.frames.iter().take_while(is).count()
        self.m.apps(part, parts.from(2).iter())
        self.m.aux(a) == self.m.aux(b) && self.m.parts(a).from(1).same(self.m.parts(b).from(1))
        self.m.deeper();
        self.m.deeper();
        self.m.eval_with(at, &more, t)
        self.m.meter.probe();
        self.m.meter.spent().saturating_sub(self.successors.1) / A_STEP
        self.m.meter.tick(A_STEP - 1);
        self.m.meter.tick(bytes.len() as u64 / 8);
        self.m.part(delayed, 0)
        self.m.type_of(v).some()
        self.open.contains(&whole)
        self.read = self.read.wrapping_add(1);
        self.step();
        self.step();
        self.taken.extend(asked.iter().map(|it| it.0).zip(forms));
        self.taken[&whole]
        self.ts
        self.ts.add(Tm::Def(d, ls))
        self.ts.add(Tm::Lit(self.ts.lit(Lit { ext, bytes }).0))
        self.ts.level_args(&all)
        self.until(until.min(self.until))
        std::cell::Ref::map(self.so_far.0.borrow(), |it| &it.0)
        std::cell::Ref::map(self.so_far.0.borrow(), |it| &it.0)
        super::note_reads(self.g, self.m, self.so_far);
        t = f;
        ts.add(folded().unwrap_or_else(|| Tm::Con(con, ts.args(fields))))
        v
        v.neutral()
        while let Some((t, done)) = todo.pop() {
        while let Some((t, done)) = todo.pop() {
        while let Some(it) = todo.pop() {
        while let Tm::App(f, a) = ts.get(head) {
        while v.waits() && now == head {
        Whnf { v, glued: false }
        Within {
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
        } else {
        } else {
        })
        };
        };
        };
        };
        };
        };
        };
        };
    #[expect(
    #[expect(
    #[expect(
    #[expect(clippy::disallowed_methods, reason = "the value holds it")]
    #[inline(always)]
    )]
    )]
    )]
    // Head forms and spines.
    // Names and items.
    /// [`Self::taken`]; but a form that binds nothing and holds a metavariable stands over the values of its parts.
    /// `sharing` has been told of this value; it holds for the value alone
    /// A cell, whatever the term is.
    /// a computed form has shown something else than a call as it stood
    /// A literal's extension, and its bytes in the extension's own form.
    /// a number for the faces under which the reading stands, and the last that was given
    /// A numeral is tidied, copied and printed as one thing: opened and read, a successor counts for half a step.
    /// a reading is under way that has a share of its steps alone
    /// All that the task has read.
    /// argument `k` of this application or constant
    /// As far as [`Self::reads`] has been asked.
    /// beneath how many constructors of one field the reading stands
    /// Each application, constructor, record and projection is made of its parts, which are kept: a walk down a term takes each part again.
    /// How many of the first frames are arguments.
    /// how many λs have bound their variable at a type that came down from the place of a form that is being read
    /// It checks the stack too.
    /// no term that it is given holds a metavariable, so none is searched for one
    /// of a data declaration that the session does not hold: each constructor's name and its sort's
    /// of a reference, the object that holds its first arguments
    /// one more than the values that may still be read; 0 once the room has ended
    /// part `k` of this record or constructor
    /// set if calls are opened by the rule of the computed goal, with where the value stands
    /// such a form is kept if it used nothing of its place; else it is read once more where it is met again, with no type asked for
    /// the body of a `⟨i⟩`
    /// the codomain of this Π at this argument
    /// The constructor at fields that have been read; of a sort that has literals, the literal, if they are.
    /// The definition that heads a spine, with what it is read under.
    /// the definitions whose calls are read through
    /// the elimination itself: its dimensions are its parts from 1 on
    /// The eliminator of the frame, at all but what it eliminates.
    /// the eliminators' own arguments are read as one graph
    /// The head form of a closed value; of a sort that has literals, the literal, however it was made. `None`: a constructor of such a sort over something stuck.
    /// The head of a declared constant, and its arguments.
    /// The machine's term for `t`, and the values of the further variables that stand for its metavariables; `full`: their solutions.
    /// the machine's terms for those with no metavariable
    /// the object that holds each frame, and the argument's place there
    /// the operand of an `in_s`
    /// the own arguments of an eliminator are read folded
    /// the reading ends at what is no constructor, record or literal, and this is set
    /// The type of `whole`, whose spine is `s`, without its frames from number `n` on.
    /// The value without its frames from number `n` on, which it has.
    /// the variables that ways to a refusal have bound, each with its type and the place after the one around it
    /// this stuck value is read as it stands; it holds for the value alone
    /// those known to hold one; and the values of such terms, by scope
    /// Two eliminators with the same cases.
    /// Up to a folded reference under arguments, fields, dimensions and eliminators.
    /// values read since they were last weighed
    /// what a frame came to that waited for what is below it
    /// What a glued form unfolds to; a reference that has no body here, to itself. One to a sealed constant is looked through with the call that it equals.
    /// what a value costs, in steps of the task's limit, beside the work of reading it
    /// what had been spent at the last successor of a numeral, and what these have been let off
    /// where nothing else is unfolded: solved metavariables are read through, but for these
    /// Where the type of the argument that is frame `k` is to be had.
    /// Whether it holds a metavariable.
    /// Which arguments of `head` a reading passes over that only counts words.
    /// While a reading checks that a form can be written: the cell to set if it cannot.
    App(Val),
    Applied(&'a At<'a>, Val),
    Arg(Val, u32),
    Base(&'a At<'a>),
    came_to: Map<Val, Val>,
    Cod(Val, Val),
    ConRef, DataId, DefId, Ix, LevelArgs, LevelId, Lit, MetaId, Name, RecordId, SortRef, Terms, Tm,
    Elim(Val),
    Everything,
    ExtApp(Val),
    fn by_its_parts(&mut self, whole: TmId) -> new::Tm {
    fn from(unfolding: Unfolding) -> Self {
    fn is_a_frame(&self, v: Val) -> bool {
    fn is_open(&mut self, whole: TmId) -> bool {
    fn over_its_parts(&mut self, at: Scope, t: TmId) -> (new::Tm, Vec<Val>) {
    holders: Vec<(Val, u32)>,
    Layer(&'a At<'a>, Val),
    levels: Map<new::Level, LevelId>,
    names: Map<new::Name, Name>,
    Nothing,
    open: Set<TmId>,
    Part(&'a At<'a>, Val, usize),
    Proj(new::Name),
    pub(crate) as_it_stands: bool,
    pub(crate) asked: Option<&'a Asked<'a>>,
    pub(crate) calls: Option<Stands>,
    pub(crate) data_alone: Option<Cell<bool>>,
    pub(crate) eliminators_as_written: bool,
    pub(crate) fired: Option<&'a super::fired::FiredCalls<'a>>,
    pub(crate) fn arguments(&self) -> usize {
    pub(crate) fn at(&self, k: usize) -> At<'static> {
    pub(crate) fn bind(self) -> Q {
    pub(crate) fn checks(&self) -> Option<(&'a Cell<bool>, &'a WrittenCalls<'a>)> {
    pub(crate) fn con(&self, c: new::ConId) -> ConRef {
    pub(crate) fn constant(&mut self, v: Val) -> (TmId, Run<'h>) {
    pub(crate) fn constructor_at(&mut self, con: ConRef, fields: &[TmId]) -> TmId {
    pub(crate) fn datum(&mut self, v: Val) -> Option<Val> {
    pub(crate) fn def(&self, d: new::DefId) -> DefId {
    pub(crate) fn eliminator(&mut self, frame: Val) -> Val {
    pub(crate) fn eval(&mut self, at: Scope, t: TmId) -> Val {
    pub(crate) fn for_an_eliminators_own(&self) -> How<'a> {
    pub(crate) fn force(&mut self, mut v: Val) -> Whnf {
    pub(crate) fn force_full(&mut self, v: Val) -> Whnf {
    pub(crate) fn former(&mut self, at: &At<'_>, kinds: &[Kind]) -> Option<Val> {
    pub(crate) fn later(&mut self, at: Scope, t: TmId) -> Val {
    pub(crate) fn level(&mut self, l: new::Level) -> LevelId {
    pub(crate) fn level_args(&mut self, ls: new::Levels) -> LevelArgs {
    pub(crate) fn literal(&mut self, v: Val) -> TmId {
    pub(crate) fn name(&mut self, n: new::Name) -> Name {
    pub(crate) fn new(lvl: u32) -> Q {
    pub(crate) fn part(&'a self, inner: impl FnOnce(&'a At<'a>) -> At<'a>) -> At<'a> {
    pub(crate) fn payload(&mut self, v: Val) -> (&'static str, Arc<[u8]>) {
    pub(crate) fn quote_def_ref(&mut self, d: DefId, lv: Lenv) -> TmId {
    pub(crate) fn reads(&mut self) -> std::cell::Ref<'a, antt_terms::trace::Trace> {
    pub(crate) fn reads_noted(&self) -> std::cell::Ref<'a, antt_terms::trace::Trace> {
    pub(crate) fn reference(&self, head: Val) -> Option<(DefId, Lenv)> {
    pub(crate) fn room(room: u64) -> Self {
    pub(crate) fn same_eliminator(&self, a: Val, b: Val) -> bool {
    pub(crate) fn spine(&mut self, mut v: Val) -> Spine {
    pub(crate) fn step(&mut self) {
    pub(crate) fn steps(&self) -> u64 {
    pub(crate) fn stuck_type_under(&mut self, whole: Val, s: &Spine, n: usize) -> Option<Val> {
    pub(crate) fn thunk(&mut self, at: Scope, t: TmId) -> Val {
    pub(crate) fn type_at(&mut self, at: &At<'_>) -> Option<Val> {
    pub(crate) fn uncounted(&self, head: Tm) -> u64 {
    pub(crate) fn unfolding(&mut self, w: Whnf) -> Whnf {
    pub(crate) fn until(self, until: u64) -> Q {
    pub(crate) fn upto(&mut self, s: &Spine, n: usize) -> Val {
    pub(crate) fn variable(&self, q: Q, level: u32) -> TmId {
    pub(crate) fn within(self, until: u64) -> Q {
    pub(crate) frames: Vec<Frame>,
    pub(crate) g: &'a Globals,
    pub(crate) glued: bool,
    pub(crate) has_a_share: bool,
    pub(crate) head: Val,
    pub(crate) in_position: bool,
    pub(crate) links: u32,
    pub(crate) lvl: u32,
    pub(crate) m: &'a mut Machine<'h>,
    pub(crate) meets_no_meta: bool,
    pub(crate) moved: bool,
    pub(crate) names_through: Option<&'a dyn Fn(DefId) -> bool>,
    pub(crate) own: Option<&'a Written>,
    pub(crate) price: u64,
    pub(crate) proofs: Option<&'a Proofs<'a>>,
    pub(crate) room: Cell<u64>,
    pub(crate) sharing: Option<&'a super::share::Sharing>,
    pub(crate) solved_except: Option<&'a [MetaId]>,
    pub(crate) ts: &'a Terms,
    pub(crate) unfolding: Unfolding,
    pub(crate) until: u64,
    pub(crate) v: Val,
    pub(crate) variables: Option<Variables<'a>>,
    pub(crate) within: Option<&'a Within<'a>>,
    pub(crate) written: Option<&'a Written>,
    pub(crate) written_calls: Option<&'a WrittenCalls<'a>>,
    pub(super) bound: Vec<(new::Name, Val, u32)>,
    pub(super) by_places: bool,
    pub(super) by_the_place: Cell<u64>,
    pub(super) face: (u32, u32),
    pub(super) fn new(g: &'a Globals, m: &'a mut Machine<'h>, so_far: &'a super::SoFar) -> Self {
    pub(super) fn note_a_successor(&mut self, con: ConRef) {
    pub(super) fn taken(&mut self, t: TmId, full: bool) -> (new::Tm, Vec<Val>) {
    pub(super) for_a_place: RefCell<Set<(Val, u32)>>,
    pub(super) metas: super::metas::Metas,
    pub(super) own_names: Vec<[String; 2]>,
    pub(super) so_far: &'a super::SoFar,
    pub(super) terms: RefCell<Map<(Val, u32), TmId>>,
    read: u16,
    successors: (u64, u64),
    t
    taken: Map<TmId, new::Tm>,
    TmId,
    Type(Val),
    Under(&'a At<'a>, Subst),
    Unknown,
    values: Map<(Scope, TmId), Val>,
    while let Tm::App(f, _) = ts.get(t) {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq, Eq)]
#[derive(Clone, Copy, PartialEq, Eq)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Values back to the session's terms, to be shown: closures are entered, and a face is put into what stands under it.
/// A head form. `glued`: a reference as it stands, which has not been asked what it unfolds to.
/// A neutral or a folded call: a variable, a reference or a stuck form of the cube, under frames.
/// About the bytes that a value takes once it is written.
/// How many units of the machine's work a step of a reading is.
/// How many variables there are, and the count of steps after which everything is left out.
/// The level of the first metavariable.
/// What a reading as a graph has written, by value and depth; but for the forms that the type of their place has a hand in.
/// What one reading may still read, and which calls it may leave folded.
/// Where the type of a value is to be had. It is worked out where a λ is met, whose variable takes its boundaries from it.
const A_NODE: usize = 40;
fn head_of(ts: &Terms, mut t: TmId) -> TmId {
impl From<Unfolding> for How<'_> {
impl Q {
impl Spine {
impl Within<'_> {
impl<'a, 'h> Reader<'a, 'h> {
impl<'a> At<'a> {
impl<'a> How<'a> {
pub(crate) const A_STEP: u64 = 2;
pub(crate) const METAS: u32 = 1 << 28;
pub(crate) enum At<'a> {
pub(crate) enum Frame {
pub(crate) enum Unfolding {
pub(crate) struct How<'a> {
pub(crate) struct Q {
pub(crate) struct Reader<'a, 'h> {
pub(crate) struct Spine {
pub(crate) struct Whnf {
pub(crate) struct Within<'a> {
pub(crate) struct Written {
use antt_terms::globals::DefBody;
use antt_terms::Globals;
use antt_terms::level::{Level, LevelParam};
use antt_terms::native::Field;
use antt_terms::syntax::{
use antt_text::readback::Stands;
use antt_values::globals::Extension;
use antt_values::{self as new, Kind, Lenv, Machine, Run, Scope, Subst, Tag, Val, View};
use crate::elab::termmap::{Uncounted, map_nodes_of_a_graph};
use crate::hash::{Map, Set};
use std::cell::{Cell, RefCell};
use std::sync::Arc;
use super::calls::{Asked, WrittenCalls};
use super::lets::Variables;
use super::proofs::Proofs;
}
}
}
}
}
}
}
}
}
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
