




































                            .for_each(|found| self.has_an_instance(w, found));
                            continue;
                            |tc: &mut Tc| it.fits_late(tc, cx, (side, place), (paid, looks_up));
                        (found.into_iter().flatten())
                        continue;
                        if self.s.instances.found[w].1 || !paid && unpaid(self) {
                        it.borne_out(tc, cx, (side, place), notes)
                        it.stands == For::Argument && found.notes.of(it.var.key).is_none()
                        let found = self.tc.a_later_step(left.max(SMALL), look);
                        let left = until.saturating_sub(self.tc.steps());
                        let look =
                        let notes = tc.candidate(cx, vars, (side.val, it.ty), place)?;
                        let paid = left > 0;
                        let place = self.place(n);
                        let unpaid = |cc: &mut Self| looks_up || !cc.may_fit(side, n);
                        None => self.does_not_fit(&it, key, shown),
                        None => self.s.instances.put_off.push(n),
                        Some(found) => _ = found.map(|found| self.has_an_instance(w, found)),
                        Some(open) => self.not_determined(it.entry, "AnEntry", Ok(open.blank)),
                        }
                    &[]
                    &self.pattern.in_brackets
                    break;
                    for side in &it.sides {
                    if self.s.instances.found[w].1 || !self.may_fit(side, n) {
                    let (cx, place) = (self.cx, self.place(n));
                    let look = |tc: &mut Tc| {
                    let unseen = it.open.iter().find(unseen).filter(|_| it.may_be_copied);
                    let unseen = |it: &&Open| {
                    let vars = Vars::new(&it.pattern.terms, &it.pattern.levels, true);
                    match self.tc.a_look(if short { SMALL } else { u64::MAX }, look) {
                    return Err(match unseen {
                    self.goes_in_its_place(it.entry, equation.term, found.stated)
                    settle(self.tc, &entry, false)?;
                    tc.read_a_place_on(cx, vars, (side.val, place.0), &mut notes)?;
                    }
                    }
                    }
                    });
                    };
                    };
                && (anywhere || shown.contains(&it.0))
                && self.tc.m.solution(it.0).is_none()
                ((false, true), ..) => applied.0 = true,
                (_, false, true) => fired.on = true,
                (found.notes.terms.iter()).find(|it| self.tc.reading(outer, it.1).is_none());
                (None, _) => self.solved(&it, &found.notes)?,
                (Some(&(key, shown)), _) => {
                (Some(_), By::Instance { copied: true, .. }) => {
                ..LooksUp::default()
                .copied()
                .filter(|it| it.stands != For::Recursion),
                .map(|n| s.graph[n].term)
                .map_or_else(Came::No, |()| Came::Proof(it)),
                .sides
                == written
                _ => return all,
                fired: Some(&fired),
                for &n in &places {
                for side in it.sides.iter().filter(|it| !it.local) {
                if !self.tc.stands.tried && self.tc.is_the_last_run() {
                if looks_up && !(had_none && self.s.instances.found[w].0.is_empty()) {
                if reads_on && notes.unread {
                in_brackets: if looks_up {
                let applied = |it: &Frame| matches!(it, Frame::App(_) | Frame::ExtApp(_));
                let at = self.tc.tree.at(entry.text);
                let heads = tc.heads_within(Some(&pattern.terms), val);
                let key = tc.key_of(it.head);
                let local = tc.called(folded).is_some_and(|d| tc.locals.contains(&d));
                let open = it.first_open(self.tc).filter(|_| none)?;
                pattern.levels.push(p);
                pattern.terms.iter().any(|it| Some(it.key) == key) && it.frames.iter().all(applied)
                return (!m.terms.hole(t)).then_some(t);
                return Err(not_determined(at, "AnEntry", Part::Val(self.tc.cx, by)).about(open));
                return Err(self.does_not_fit(it, check.var.key, shown));
                return Err(self.not_determined(entry, "AnEntry", Ok(own.0)));
                return Err(self.not_determined(it.entry, "AnEntry", Ok(b)));
                return Ok(false);
                self.borne_out(tc, cx, (side, place), notes)
                self.type_of(Id(n as u32));
                shown.filter(|&it| !self.tc.unify(Some(check.var.ty), check.val, it))
                sides.push(Side { val, heads, local });
                Some(self.not_determined(it.entry, "AnEntryWithNoInstance", open))
                }
                }
                }
                }
                }
                }
                }
                } else {
                },
            "cc-proof-wants-several-instances-of-an-entry",
            "cc-what-a-term-shows-does-not-fit",
            && (shared || !fits_all && lasts_may_fit(heads.last, place.last))
            && place.1.is_some_and(|it| tc.m.conv_ty(depth, ty, it))
            && tc.m.conv(depth, ty, side, place.0);
            ("among", Part::Number(it.open.len() as i128)),
            ("named", Part::Absent),
            ("nth", Part::Number(nth as i128 + 1)),
            (it.entry, all)
            .any(|it| it.1 == Not::OpenEntry);
            .collect()
            .collect()
            .collect();
            .filter(|it| !it.1.is_empty())
            .filter(|it| it.1.1)
            .filter_map(|&l| Some(tc.m.terms.atom(l)?.0))
            .iter()
            .iter()
            .iter()
            .laws
            .levels
            .map(own)
            .map(|(form, fields)| Part::Form(form, fields))
            .map(|it| Ok(it.blank))
            .map(|it| quoted(self.entries[it.0.entry].text));
            .not_concluded
            .or_else(|| Some(Err(*level()?)))
            .s
            .then_some(())?;
            .then_some(())?;
            // (what fits as it stands comes before what a look-up finds)
            all.extend(notes.and_then(|mut notes| {
            all.sort_unstable();
            blamed.flatten().or_else(|| {
            Class::EntryUnusable,
            Class::EntryUnusable,
            code,
            code,
            copied: copy.is_some(),
            entry,
            entry: it.entry,
            equation,
            Err(_) => Came::No(self.ill_typed(&first, "NotSinceAnEntryWaits")),
            Err(_) if not_copied.is_empty() => Came::IllTyped(first, "NotSinceAnEntryWaits"),
            false => Not::OpenEntry,
            for &n in &places {
            for looks_up in [false, true] {
            found.push((it.blank, it.var.own, tc.reading(cx, notes.of(it.var.key)?)?));
            if !bare {
            if !self.s.graph[Id(n as u32)].tells {
            if entry.blanks.iter().any(|it| it.0 == b && it.1.is_a_hole()) {
            if let Some((open, by)) = self.tc.hangs_on(entry.ty) {
            if let Some(own) = (it.blanks.iter()).find(|it| written.contains(&Ok(it.0))) {
            if let Some(shown) =
            if tc.m.level_is_open(p) && !pattern.levels.contains(&p) {
            it.1 == For::Recursion
            keys.map(|it| it.var.key).collect(),
            Kind::RewriteUndetermined,
            Kind::RewriteUndetermined,
            let &(_, own, note) = found.iter().find(|it| it.0 == b)?;
            let (at, shown) = (tc.tree.at(it.text), Part::Val(tc.cx, it.ty));
            let (name, dom) = (tc.name_at(l), tc.m.type_at(cx, l));
            let all = &self.s.instances.found[w].0;
            let bare = tc.spine(folded).is_some_and(|it| {
            let blamed = (apart || none).then(|| self.a_recursive_call_waits(it.entry, barred));
            let dom = tc.m.quote(tc.m.outer(cx, l), dom);
            let equation = self.s.equations[found.equation as usize].clone();
            let folded = tc.fold_calls(val);
            let found = all.iter().find(|it| taken.contains(&it.equation));
            let found = found.unwrap_or(&all[0]).clone();
            let had_none = self.s.instances.found[w].0.is_empty();
            let how = LooksUp {
            let inner =
            let mut all = Vec::from_iter(taken.iter().copied().filter(of));
            let mut written = Vec::new();
            let Node::Blank(b) = m.node(t) else {
            let none = self.s.instances.found[w].0.is_empty();
            let note = m.shift(note, under + own);
            let notes = how.late_candidate(tc, cx, vars, (side.val, self.ty), place, &mut applied);
            let of = |e: &u32| matches!(self.s.equations[*e as usize].by, By::Instance { entry, copied: false } if entry == it.entry);
            let outer = self.tc.cx;
            let shown = notes.of(check.var.key);
            let Some(outside) = tc.first_open(tc.cx, it.ty) else {
            levels.copied().collect(),
            match (applied, fired.on, fired.wanted.get()) {
            match (inner, equation.by) {
            may_be_copied,
            n += 1;
            None => Ok(()),
            notes,
            Ok(it) => (self.solves(&it, |entry| !ahead(entry)))
            open,
            open.iter()
            pattern,
            places.append(&mut self.s.instances.put_off);
            places.dedup();
            places.sort_unstable();
            return !fits_all && lasts_may_fit(heads.last, Last::Con(c));
            return Came::No(no);
            return Came::No(self.wants_several(*entry, all));
            return Err(not_determined(at, "AnEntry", shown).about(outside));
            return Err(self.does_not_fit(it, Key::Blank(b), shown));
            return false;
            return heads.defs.contains(&d) || heads.last == Last::UnderAProjection;
            return no;
            return Ok(false);
            return true;
            return true;
            return;
            return;
            return;
            s.equations[it.equation as usize]
            s.instances.found[w].1 = true;
            self.entries[entry].text,
            self.entries[it.entry].text,
            self.tc.tree.at(text),
            self.tc.tree.at(text),
            sides,
            Some(m.out().lams(own, note))
            Some(open) => Err(self.not_determined(it.entry, "AnEntry", open)),
            stated,
            stated,
            tc.m.every_open_in_term(it.term, &mut Set::default(), &mut written);
            term = tc.m.out().lam(name, Binder::Term, term);
            true => Not::IllTyped,
            true if self.are_shown_equal(from) => return true,
            ty = tc.m.out().pi(name, dom, ty);
            ty,
            wanted,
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
            })
            }));
            });
            };
            };
            };
        !self.waiting.is_empty()
        &mut self,
        &self,
        &self,
        (!tc.is_open(cx, whole)).then_some(term)
        (it.may_be_copied && notes.has_each_of(&it.pattern.levels)).then_some(())?;
        (it.term, it.ty) = (term, tc.m.eval_in(outer.env, ty));
        (keys.iter().all(|&it| notes.of(it).is_some()) && notes.has_each_of(levels))
        (reads_on, looks_up): (bool, bool),
        (self.val(n), (ty != Val::DEAD).then_some(ty))
        (self.waiting.clone().iter().enumerate()).find_map(|(w, it)| {
        (side, place): (&Side, Place),
        (side, place): (&Side, Place),
        )
        )
        );
        );
        );
        );
        .with("argument", Part::Row(argument))
        .with("entry", quoted(text))
        .with("entry", quoted(text))
        .with("instances", Part::List(instances))
        .with("shown", Part::Val(self.cx, shown))
        // (an entry that has no copy is a proof only once it is solved)
        // (it serves only where what was there before does not)
        ];
        all.filter(|it| it.1.first_open(self.tc).is_some())
        before < self.instances()
        blank
        cx: antt_values::Cx,
        cx: antt_values::Cx,
        entry: usize,
        false
        fits.then_some((notes, stated))
        for (w, it) in self.unsolved() {
        for (w, it) in self.unsolved() {
        for (w, it) in self.unsolved().into_iter().filter(|it| these(it.1.entry)) {
        for check in checks {
        for it in &it.open {
        for l in (outer.depth..cx.depth).rev() {
        for p in it
        for val in ends {
        heads.as_many_arguments(&place)
        if !self.an_entry_waits() {
        if !self.an_entry_waits() {
        if !short {
        if let Err((b, shown)) = self.tc.commit(&others, notes) {
        if let Err(no) = self.solves(&first, ahead) {
        if let Shape::Con(c) = self.s.graph[n].shape {
        if let Some((entry, all)) = not_copied.iter().find(|it| it.1.len() > 1) {
        if let Some(d) = self.tc.called(v) {
        if let Some(no) = self.a_recursive_call_waits(entry, true) {
        if open.is_empty() && pattern.levels.is_empty() {
        if s.instances.found[w].0.iter().any(known) {
        if s.instances.found[w].0.len() == AT_MOST {
        if self.tc.m.open_blanks() == [0; 2] {
        Is::Name(heads) => (heads.first()).and_then(|head| tc.named_opened(it.text, head)),
        Is::Where(_, Some(read)) | Is::Where(read, None) | Is::Term(read) => Some(tc.opened(read)),
        let (before, places, cx) = (self.instances(), self.places(0), self.cx);
        let (checks, others): (Vec<Open>, Vec<Open>) = it.open.iter().partition(|it| checked(it));
        let (copy, equation) = (self.copy(&it, &notes), self.s.equations.len() as u32);
        let (cx, outer, tc) = (self.cx, self.tc.cx, &mut *self.tc);
        let (cx, outer, tc) = (self.cx, self.tc.cx, &mut *self.tc);
        let (it, cx) = (self.waiting[w].clone(), self.cx);
        let (it, tc) = (self.entries[entry].clone(), &mut *self.tc);
        let (keys, levels) = &self.wanted;
        let (mut all, mut fired, mut applied) = (Vec::new(), HeldBack::new(false), (false, false));
        let (mut term, mut ty) = (copy, tc.m.quote(cx, stated));
        let (s, term) = (&mut self.s, self.entries[it.entry].term);
        let (text, code) = (
        let (text, code) = (
        let [side, ty, stated] = [filled(side.val)?, filled(self.ty)?, filled(self.stated)?];
        let ahead = |entry| not_copied.iter().any(|it| it.0 == entry);
        let all = self.waiting.iter().cloned().enumerate();
        let all = self.waiting.iter().zip(&self.s.instances.found);
        let apart = !self.s.classes.same(self.goal.sides[0], self.goal.sides[1]);
        let argument = vec![
        let argument = |it: &Open| !matches!(it.stands, For::Check | For::Guard);
        let at = self.tc.tree.at(it.text);
        let barred = self
        let blank = (self.open.iter()).find(|it| tc.m.solution(it.blank).is_none());
        let by = By::Instance {
        let call = self.entries[entry].blanks.iter().find(waits)?.0;
        let checked = |it: &Open| matches!(it.stands, For::Check | For::Guard);
        let depth = cx.depth as usize;
        let entry = self.entries[it.entry].clone();
        let first = self.read_off(self.goal.sides, ty, Manner::FIRST);
        let fits = !tc.is_open(cx, stated)
        let fits_all = matches!(heads.last, Last::Any | Last::NoPattern);
        let instances = all.iter().map(|&e| self.taken(e));
        let instances = instances
        let it = &mut self.entries[entry];
        let it = &self.entries[entry];
        let keys = sought.iter().filter(|it| named.contains(&Ok(it.blank)));
        let known = |it: &Instance| {
        let level = || self.pattern.levels.iter().find(|&&p| tc.m.level_is_open(p));
        let levels = pattern.levels.iter().filter(|&&p| named.contains(&Err(p)));
        let may_be_copied = open.iter().all(argument) && pattern.levels.iter().all(own);
        let more = all
        let mut filled = |v| tc.written_in(cx, v, terms, &notes.terms, &notes.levels);
        let mut found = Vec::new();
        let mut n = from;
        let mut named = Vec::new();
        let mut no = self.not_determined(entry, "AnEntry", Ok(call));
        let mut pattern = tc.pattern_of(&sought, it.term);
        let mut places = self.places(self.s.instances.sought);
        let mut sides = Vec::new();
        let new = Instance {
        let not_copied = self.not_copied(&first);
        let nth = it.open.iter().position(|it| it.var.key == key).unwrap_or(0);
        let open = tc.left_open(it.term, &it, &[ends[0], ends[1], ty]);
        let own = |&p: &u32| !(FIRST_BLANK..FIRST_BLANK + tc.outside.1).contains(&p);
        let own = |it: &Rc<Waits>| {
        let place = self.tc.heads(None, v);
        let proof = self.read_off(from, ty, Manner::FIRST);
        let shared = place.defs.iter().any(|d| heads.defs.contains(d));
        let short = self.shares.small || self.s.instances.sought == 0;
        let shown = self.tc.open_blanks(self.entries[entry].ty);
        let Some((ends, ty)) = equation(self.tc, cx, stated) else {
        let Some(heads) = &side.heads else {
        let sought = Vec::from_iter(
        let stated = it.ty;
        let stated = self.tc.m.quote(self.tc.cx, entry.ty);
        let taken = proof.takes();
        let taken = proof.takes();
        let term = copy.unwrap_or_else(|| self.tc.m.shift(term, cx.depth - self.tc.cx.depth));
        let term = tc.m.rewrite(term, &mut |m, t, under| {
        let term = tc.m.shift(term, cx.depth - outer.depth);
        let term = tc.m.zonk(outer, self.entries[it.entry].term);
        let term = tc.with_levels(term, &notes.levels);
        let terms = &self.pattern.terms;
        let ty = self.ty(from[0]);
        let ty = self.ty(n);
        let ty = self.written(self.goal.ty, Val::NONE);
        let ty = self.written(ty, Val::NONE);
        let until = self.tc.steps() + FOR_THE_WIDE_LOOK;
        let v = self.val(n);
        let vars = Vars::new(&self.pattern.terms, &self.pattern.levels, true);
        let waits = |it: &&(BlankId, For)| {
        let wanted = (
        let whole = self.tc.m.later_in(self.tc.cx.env, entry.term);
        let whole = tc.m.later_in(cx.env, term);
        let why = match self.not_copied(&proof).is_empty() {
        let written = ends.map(|it| self.written(it, ty));
        loop {
        match self.some_proof(&MANNERS, &mut Set::default()) {
        match self.tc.first_open(self.tc.cx, whole) {
        mut notes: Binds,
        no.says_little = Some(antt_tree::call::No::STANDS);
        No::new(
        No::new(
        not_determined(at, what, Part::Tm(self.tc.cx, it.term)).about(open)
        Ok(())
        Ok(true)
        open: Result<BlankId, u32>,
        Part::List(more.collect())
        self.close()
        self.s.classes.close(&self.s.graph);
        self.s.graph.ids().skip(from).collect()
        self.s.instances.found.iter().any(|it| it.0.is_empty())
        self.s.instances.found.iter().map(|it| it.0.len()).sum()
        self.s.instances.found.push(Default::default());
        self.s.instances.found[w].0.push(new);
        self.s.instances.sought = self.s.graph.len();
        self.s.laws.not_concluded.push((from, why));
        self.s.laws.refused.insert(from);
        self.takes(term, (ends, ty), by);
        self.tc.commit_joined(&others, notes);
        self.tc.commit_levels(entry.term, &notes.levels);
        self.tc.commit_levels(stated, &notes.levels);
        self.tc.give_units();
        self.waiting
        self.waiting.iter().any(|it| it.entry == entry)
        self.waiting.push(Rc::new(Waits {
        settle(self.tc, &entry, true)?;
        Some(no)
        tc.m.every_open(it.ty, &mut Set::default(), &mut named);
        tc.noted_well(cx, &self.pattern, &mut notes, true)
        tc: &mut Tc,
        tc: &mut Tc,
        what: &'static str,
        while n < self.s.graph.len() {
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
        })
        }));
        });
        };
        };
        };
        };
        };
        };
        };
        };
    ) -> Box<No> {
    ) -> Option<(Binds, Val)> {
    ) -> Vec<(Binds, Val)> {
    // (no term shows what a text that has not been checked stands for)
    /// A copy of the entry under the goal's binders goes to the kernel.
    /// A term that may still compute is held against a side that has a call of the same definition; what it comes to is in sight once it has been computed.
    /// all that its term leaves open, and those of them that a term may show
    /// Gives the unknowns of these entries their values, from the earliest instance that the proof takes, or else that was found.
    /// how many terms have been looked at, and those at which a short look was broken off
    /// In a call that has no second try, a law serves only once it has its proof.
    /// It is a call of a local definition, whose code may have copies: it comes last.
    /// its type, and that of its sides
    /// no check or comparison waits in it, and it names no level that is open outside
    /// of each entry that waits, and whether more fitted than were taken
    /// Seeks instances among the terms that are new. Whether the sides are joined.
    /// Takes it for an equation, if it is new.
    /// The entries of which more instances fitted than were taken.
    /// The entry's term with the notes put in, if that leaves nothing open.
    /// the entry's type there
    /// The instances that the proof takes and that are no copies, by entry.
    /// The last look: the matcher's late fits, calls of local definitions, reading under binders, look-ups. Whether it has found one.
    /// The notes and the entry's type at them, if all is found that the type names, and the side so filled converts with the place.
    /// The refusal that blames it: `anywhere` in the entry, or only if the entry's type shows it.
    /// The sides are joined, and each entry has an instance.
    /// The terms in sight from this one on, with the types of those that do not tell them.
    /// those that its type names: an instance has to show them all
    /// Those that still wait, each with its number.
    /// What is told before the sides are told apart.
    /// Whether the entry, an equation with these ends, leaves something open. It is noted if so.
    entry.ty = tc.determined(tc.cx, entry.ty).unwrap_or(entry.ty);
    entry: usize,
    equation: u32,
    fn a_recursive_call_waits(&mut self, entry: usize, anywhere: bool) -> Option<Box<No>> {
    fn borne_out(
    fn copy(&mut self, it: &Waits, notes: &Binds) -> Option<Tm> {
    fn does_not_fit(&mut self, it: &Waits, key: Key, shown: Val) -> Box<No> {
    fn first_open(&self, tc: &Tc) -> Option<Result<BlankId, u32>> {
    fn fits_late(
    fn goes_in_its_place(&mut self, entry: usize, copy: Tm, stated: Val) {
    fn has_an_instance(&mut self, w: usize, (notes, stated): (Binds, Val)) {
    fn may_fit(&mut self, side: &Side, n: Id) -> bool {
    fn not_copied(&self, proof: &Proof) -> Vec<(usize, Vec<u32>)> {
    fn not_determined(
    fn place(&mut self, n: Id) -> (Val, Option<Val>) {
    fn places(&mut self, from: usize) -> Vec<Id> {
    fn solved(&mut self, it: &Waits, notes: &Binds) -> Res {
    fn solves(&mut self, proof: &Proof, these: impl Fn(usize) -> bool) -> Res {
    fn unsolved(&self) -> Vec<(usize, Rc<Waits>)> {
    fn wants_several(&mut self, entry: usize, all: &[u32]) -> Box<No> {
    found: Vec<(Vec<Instance>, bool)>,
    heads: Option<Heads>,
    let entry = match &it.is {
    let mut entry = entry.ok_or_else(unusable)?;
    let shown = tc.open_blanks(entry.ty);
    let unchecked = |it: &(BlankId, For)| it.1 == For::Check && shown.contains(&it.0);
    let unusable = || No::new(Kind::DependsOnUnadmitted, Class::EntryUnusable, "", it.at);
    local: bool,
    may_be_copied: bool,
    notes: Binds,
    Ok(entry)
    open: Vec<Open>,
    pattern: Pattern,
    pub fn an_entry_has_no_instance(&self) -> bool {
    pub fn an_entry_is_at_fault(&mut self) -> Option<Box<No>> {
    pub fn an_entry_waits(&self) -> bool {
    pub fn has_waited(&self, entry: usize) -> bool {
    pub fn instances(&self) -> usize {
    pub fn may_conclude(&mut self, from: [Id; 2]) -> bool {
    pub fn more_fitted(&self) -> Part {
    pub fn proof_with_instances(&mut self) -> Came {
    pub fn seeks_instances(&mut self) -> bool {
    pub fn seeks_instances_widely(&mut self) -> bool {
    pub fn waits(&mut self, entry: usize, (ends, ty): ([Val; 2], Val)) -> Res<bool> {
    put_off: Vec<Id>,
    settle(tc, &entry, entry.blanks.iter().any(unchecked))?;
    sides: Vec<Side>,
    sought: usize,
    stated: Val,
    stated: Val,
    tc.give_units();
    ty: Val,
    val: Val,
    wanted: (Vec<Key>, Vec<u32>),
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[derive(Clone)]
#[derive(Clone, Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Entries that leave something open. A term in sight that a side fits gives an instance, which is an equation like any other.
//! Nothing is solved until the goal's sides are joined.
/// A side that is a pattern.
/// An entry that waits.
/// How many instances of one entry are taken.
/// The entry, with the checks run that need not wait.
/// The steps for reading under binders and for looking instance arguments up.
const FOR_THE_WIDE_LOOK: u64 = 500_000;
impl Cc<'_, '_, '_> {
impl Waits {
pub const AT_MOST: usize = 16;
pub fn opened(tc: &mut Tc, it: &Entry) -> Res<Opened> {
pub struct Instances {
pub struct Waits {
struct Instance {
struct Side {
type Place = (Val, Option<Val>);
use antt_tree::call::For;
use antt_tree::finding::Kind;
use antt_values::{Binder, BlankId, FIRST_BLANK, Node, Set, Tm, Val};
use crate::added::*;
use crate::list::{Entry, Is, Opened};
use crate::matcher::{Binds, Frame, Heads, HeldBack, Key, Last, LooksUp, Vars, lasts_may_fit};
use crate::motive::Pattern;
use crate::no::{Class, Part};
use crate::rw::open::{Open, settle};
use crate::{No, Res, Tc};
use std::rc::Rc;
use super::graph::{Id, Shape};
use super::laws::Not;
use super::means::{Came, MANNERS};
use super::proof::{Manner, Proof};
use super::shares::SMALL;
use super::told::{not_determined, quoted};
use super::{By, Cc, equation};
}
}
}
}
}
}
}
