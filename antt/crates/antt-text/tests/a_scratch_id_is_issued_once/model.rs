


















































                                    .collect();
                                    .map(|_| model.terms[model.some_term(rng, driver)].made.handle)
                                (seat.reads(&run, Some(FIELDS)), rng.below(fields.len()));
                                anywhere(&mut model, rng, driver, &mut tasks);
                                ended_by = Some((keeping, result, None));
                                ended_by = Some((keeping, result, Some(said)));
                                guard = Some(open);
                                guard = Some(open);
                                guard = Some(open);
                                let (roots, said) = model.roots(rng, driver);
                                let given = (0..rng.below(4))
                                let mut keeping = model.before_a_keep(driver, given);
                                let mut keeping = model.before_a_keep(driver, roots.to_vec());
                                let result = outcome(|| keep(driver.ts, open, &mut keeping.held));
                                let result = outcome(|| keep(driver.ts, open, &mut keeping.held));
                                model.universe(rng, g, driver.makes);
                                open.seal();
                                sealed = true;
                                ts.level_arg_id(run.handle, i)
                            .collect();
                            .collect();
                            .map(|_| self.levels[self.some_interned(rng, seat)].0)
                            .map(|_| self.names[self.some_interned(rng, seat)].0)
                            0 => drop(open),
                            1 => {
                            2 | 3 => {
                            2 | 4 if rng.one_in(2) => Tm::Sys(run.handle),
                            2..=4 if rng.one_in(2) => Tm::ExtApp(run.handle),
                            4 | 5 => {
                            6 => {
                            _ => Tm::Con(SOME_CON, run.handle),
                            _ => {
                            let (held, i) =
                            let (held, i) = (held(&run), rng.below(levels.len()));
                            let (held, i) = (seat.reads(&run, Some(ARGS)), rng.below(terms.len()));
                            let read = self.call("arg", seat, held, || ts.arg(run.handle, i));
                            let read = self.call("arg_vec", seat, held, || ts.arg_vec(run.handle));
                            let read = self.call("field", seat, held, || ts.field(run.handle, i));
                            let read = self.call("level_arg_id", seat, held, || {
                            names.iter().map(|x| x.handle).zip(terms).collect();
                            return;
                            return;
                            return;
                            Seat::driver(g.terms(), region)
                            Seat::under_the_seal(g.terms(), region)
                            self.agrees(read, fields[i]);
                            self.agrees(read, levels[i]);
                            self.agrees(read, terms);
                            self.agrees(read, terms[i]);
                            self.args.push((seat.made(run, ARGS), terms));
                            self.call("level_args", seat, allowed, || ts.level_args(&levels))
                            self.enter_run(seat, Run::Args(run));
                            self.enter_run(seat, Run::Fields(run));
                            self.enter_run(seat, Run::LevelArgs(run));
                            self.fields.push((seat.made(run, FIELDS), fields));
                            self.level_args.push((seat.made(run, LEVEL_ARGS), levels));
                            self.level_args[some_run(rng, &self.level_args, held)].clone();
                            }
                            }
                            }
                            }
                            }
                            });
                        if let Some(run) =
                        if let Some(run) = self.call("args", seat, held, || ts.args(&terms)) {
                        if let Some(run) = self.call("fields", seat, allowed, || ts.fields(&fields))
                        if reading && !fields.is_empty() {
                        if reading && !levels.is_empty() {
                        if reading && !terms.is_empty() {
                        let (run, fields) = self.fields[k].clone();
                        let (run, levels) =
                        let (run, terms) = self.args[k].clone();
                        let allowed = held && names.iter().all(|x| seat.holds(x, None));
                        let allowed = levels.iter().all(|l| seat.holds(l, None));
                        let driver = if sealed {
                        let fields: Vec<(Name, TmId)> =
                        let held = seat.holds_run(&run, ARGS, terms.is_empty());
                        let held = seat.holds_run(&run, FIELDS, terms.is_empty());
                        let held = seat.holds_run(&run, LEVEL_ARGS, levels.is_empty());
                        let held = |run: &Made<LevelArgs>| seat.reads(run, Some(LEVEL_ARGS));
                        let k = some_run(rng, &self.args, |run| seat.reads(run, Some(ARGS)));
                        let k = some_run(rng, &self.fields, |run| seat.reads(run, Some(FIELDS)));
                        let levels: Vec<LevelId> = levels.iter().map(|l| l.handle).collect();
                        let levels: Vec<Made<LevelId>> = (0..n)
                        let names: Vec<Made<Name>> = (0..n)
                        let node = [Tm::RecTy(run.handle), Tm::Rec(run.handle)][rng.below(2)];
                        let node = match terms.len() {
                        let node = Tm::Def(DefId(0), run.handle);
                        let terms: Vec<TmId> = fields.iter().map(|f| f.1).collect();
                        match rng.below(50) {
                        model.submit(&mut g, [ty, body], said, 1);
                        self.add_over("add over a field run", seat, node, held, &terms);
                        self.add_over("add over a level run", seat, node, held, &[]);
                        self.add_over("add over an argument run", seat, node, held, &terms);
                        {
                        {
                        }
                        }
                        }
                        }
                        }
                        }
                        }
                        } else {
                        };
                        };
                    "what is published"
                    "{}: refused, but in these words: {said}",
                    && (!names_it || seat.holds(&name, None));
                    (arena.level(value.clone()), value),
                    (arena.lit(payload.clone()).0, payload),
                    (arena.name(&spelled), spelled),
                    (Tm::I0, true),
                    (Tm::Lit(lit.handle), seat.holds(&lit, None)),
                    (Tm::Type(level.handle), seat.holds(&level, None)),
                    (Tm::Var(Ix(rng.below(3) as u32)), true),
                    0 => {
                    0 if !self.args.is_empty() => {
                    1 => {
                    1 if !self.fields.is_empty() => {
                    2 if !self.level_args.is_empty() => {
                    _ => {
                    _ => {}
                    arena,
                    driver.ts.shared().len(),
                    here(self)
                    if let (true, Some(said), [Some(ty), Some(body)]) = (kept, to_submit, copies) {
                    known.made.handle,
                    known.node,
                    let (mut guard, mut sealed) = (Some(g.terms().scratch()), false);
                    let copies = [keeping.held.first(), keeping.held.last()].map(|t| t.copied());
                    let g: &Globals = &g;
                    let kept = model.after_a_keep(keeping, g.terms(), result);
                    Maker::Task(number),
                    node(name.handle, &children) != node(self.names[0].0.handle, &children);
                    number,
                    return;
                    says_the_handle_names_nothing(&said),
                    seat.reads(&known.made, Some(NODES)),
                    self.call(&format!("add of {form}"), seat, allowed, || ts.add(node))
                    self.enter(seat, t, node, 1);
                    self.enter(seat, t, node, depth);
                    snapshot,
                    snapshot[NODES],
                    while let Some(open) = guard.take() {
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                "seed {}, call {}, {what} in the arena that makes {makes:?}",
                "{}: everything shown was alive there, and it was refused: {}",
                "{}: something shown names nothing there, and it answered {answer:?}",
                );
                );
                );
                );
                .collect()
                .get(&old)
                .map(|_| model.terms[model.some_term(rng, seat)].made.handle)
                .map_or(DEEPEST, |&k| self.terms[k].depth);
                .place
                // (the first name is held everywhere, so it is no matter whether the form names it)
                // a keep that ended the guard, and what its roots said if they are to be submitted
                ][rng.below(4)];
                assert!(
                assert_eq!(
                g.discard_open_terms();
                g.terms().settle();
                here(self)
                here(self),
                if depth > DEEPEST {
                if let Some((keeping, result, to_submit)) = ended_by {
                if let Some(t) =
                if let Some(t) = self.call("add of a leaf", seat, allowed, || ts.add(node)) {
                let (form, n, node) = DIRECT[rng.below(DIRECT.len())];
                let (level, lit) = (self.levels[k].0, self.lits[k].0);
                let (level, value) = self.levels[self.some_interned(rng, seat)].clone();
                let (lit, payload) = self.lits[self.some_interned(rng, seat)].clone();
                let (name, _) = self.names[self.some_interned(rng, seat)].clone();
                let (name, spelled) = self.names[self.some_interned(rng, seat)].clone();
                let (node, allowed) = [
                let (number, arena) = (model.serial, Terms::over(driver.ts.shared()));
                let (roots, said) = model.roots(rng, driver);
                let (t, node, allowed) = (
                let allowed = children.iter().all(|&c| self.holds_term(seat, c))
                let children = some_terms(self, rng, n);
                let depth = 1 + self.depth(&children);
                let held = seat.holds(&level, None);
                let held = seat.holds(&lit, None);
                let held = seat.holds(&name, None);
                let held = terms.iter().all(|&t| self.holds_term(seat, t));
                let k = self.some_interned(rng, seat);
                let known = &self.terms[self.some_term(rng, seat)];
                let mut ended_by = None;
                let n = rng.below(5);
                let names_it =
                let node = node(name.handle, &children);
                let node = Tm::Type(self.levels[n].0.handle);
                let payload = literal(&number.to_le_bytes());
                let read = self.call("get", seat, allowed, || ts.get(t));
                let read = self.call("get_level", seat, held, || ts.get_level(level.handle));
                let read = self.call("get_lit", seat, held, || ts.get_lit(lit.handle));
                let read = self.call("name_str", seat, held, || ts.name_str(name.handle));
                let reading = rng.one_in(2);
                let region = Maker::Region(serial);
                let said = words(&*refusal);
                let snapshot = arena.final_lengths();
                let spelled = format!("minted-{number}");
                let t = driver.ts.add(node);
                let task = &tasks[rng.below(tasks.len())];
                let terms = some_terms(self, rng, n);
                let value = Level::param(LevelParam(number as u32), 1);
                made.end <= self.snapshot.expect("a task's arena has one")[table]
                match rng.below(3) {
                match rng.below(3) {
                meaning(driver.ts, t, &mut said);
                model.act(rng, Seat::of(task));
                model.mints(
                model.seed, model.calls
                model.serial += 1;
                model.submit(&mut g, roots, said, 0);
                n - 1 - rng.below(n.min(48))
                None
                rng.below(n)
                self.admitted[way] += 1;
                self.agrees(read, node);
                self.agrees(read, payload);
                self.agrees(read, value);
                self.agrees(read.map(|s| s.to_string()), spelled);
                self.enter(driver, t, node, 1);
                self.installed(g, d, said);
                self.refusals += 1;
                t
                tasks.push(Task {
                tasks.remove(rng.below(tasks.len()));
                words(&*refusal)
                {
                {
                }
                }
                }
                }
                }
                }
                }
                });
            !again,
            !again,
            !held || seat.snapshot.is_some() || terms.iter().all(|&t| self.holds_term(seat, t)),
            "OVER_FIELDS" | "OVER_LEVELS" | "OVER_ARGS" => {}
            "seed {seed}: {what}: {answered} answered, {refused} refused"
            "seed {}, call {}: the driver holds a run and not a term it names",
            "seed {}, call {}: {run:?} was issued twice",
            "seed {}, call {}: {t:?} was issued twice",
            "seed {}: {maker:?} was issued an id again",
            "{refusals} refusals in {calls} calls"
            "{run:?} from {:?}",
            "{t:?} from {:?}",
            (0, 0) => lately(rng, self.terms.len()),
            (0..n)
            (_, seen) => finals[lately(rng, seen)],
            (false, Err(refusal)) => {
            (false, Ok(answer)) => panic!(
            (g.terms().level(value.clone()), value),
            (g.terms().lit(payload.clone()).0, payload),
            (g.terms().name(spelled), spelled.into()),
            (given.iter()).all(|t| driver.reads(&self.terms[self.place[t]].made, Some(NODES)));
            (Maker::Final, ..) => true,
            (Maker::Final, Maker::Task(_), Some(table)) => {
            (n, seen) if seen == 0 || (n > 0 && rng.one_in(2)) => own[lately(rng, n)],
            (roots.iter()).all(|t| driver.reads(&self.terms[self.place[t]].made, Some(NODES)));
            (scratch, makes, _) => scratch == makes,
            (true, Err(refusal)) => panic!(
            (true, Ok(answer)) => Some(answer),
            )
            ),
            ),
            *answered > 0 && *refused > 0,
            ..Seat::driver(ts, Maker::Final)
            .collect()
            .collect();
            .collect();
            .entry(seat.makes)
            .filter(|_| scratch != Maker::Final)
            .map(|k| scope.spawn(move || random_walk(seed + k, calls)))
            .map(|old| *copy_of.get(old).unwrap_or(old))
            .map(|t| self.terms[self.place[t]].depth)
            .map(|w| w.join().unwrap_or_else(|p| std::panic::resume_unwind(p)))
            .max()
            .or_default()
            .push(self.terms.len());
            .unwrap_or(&nothing);
            .unwrap_or(0)
            // (a refusal may name a term: a handle that the kernel hands the caller)
            // add a leaf
            // add a node over a run, or read a run (an empty one has nothing to read)
            // add a node that names terms directly
            // close what is open and publish it
            // make a run
            // read a name, a level and a literal
            // read a term
            // the region, until its guard ends
            // the session's door
            0 if tasks.len() < 4 => {
            0..=2 => {
            0..=5 => {
            1 if !tasks.is_empty() => {
            10..=14 => {
            12..=14 => {
            15..=18 => {
            2 => driver.ts.settle(),
            3..=8 => {
            6 => {
            7..=11 => {
            9 => model.universe(rng, &g, Maker::Final),
            [0, 1].map(|_| self.terms[self.some_term(rng, driver)].made.handle)
            [1, 0].map(|n| {
            _ => anywhere(&mut model, rng, driver, &mut tasks),
            _ => model.act(rng, driver),
            _ => return None,
            _ => rng.below(3),
            _ => unreachable!("{node:?} is in none of the three tables"),
            _ => {
            _ if rng.one_in(6) => rng.below(self.names.len()),
            again, None,
            allowed,
            allowed,
            assert_eq!(read, remembered, "seed {}, call {}", self.seed, self.calls);
            depth,
            end: self.ts.final_lengths()[table],
            for &t in given.iter().filter(|&&t| is_scratch(t)) {
            format!(
            given,
            given,
            grows_by,
            grows_by,
            grows_by[table] += len;
            handle,
            held,
            held: given.clone(),
            if rng.one_in(2) {
            interned: 1 << 12,
            is_scratch(t),
            lengths,
            lengths: driver.ts.final_lengths(),
            let depth = self
            let end = 0;
            Made { handle, maker, end }
            made: seat.made(t, NODES),
            maker: self.makes,
            Maker::Final,
            makes,
            makes: Maker::Task(task.number),
            n - 1 - rng.below(n.min(24))
            n if n % 2 == 0 && !tasks.is_empty() => {
            node,
            nodes: 1 << 23,
            None => {}
            refusals > calls / 10 && refusals < calls / 2,
            region,
            region: driver.sealed.unwrap_or(driver.makes),
            return false;
            return lately(rng, self.terms.len());
            return;
            return;
            return;
            rng.below(n)
            roots.map(|t| meaning(g.terms(), t, &mut HashMap::new())),
            run.is_scratch(),
            Run::Args(r) => (ARGS, r.len()),
            Run::Args(r) => r.is_scratch(),
            Run::Fields(r) => (FIELDS, r.len()),
            Run::Fields(r) => r.is_scratch(),
            Run::LevelArgs(r) => (LEVEL_ARGS, r.len()),
            Run::LevelArgs(r) => r.is_scratch(),
            runs.extend(said.keys().filter_map(|&t| Run::of(driver.ts.get(t))));
            runs.retain(|run| !self.final_runs.contains(run));
            runs: 1 << 23,
            said,
            said,
            said,
            said.retain(|&t, _| is_scratch(t));
            sealed: None,
            sealed: None,
            sealed: Some(region),
            seat.makes
            seat.makes
            seat.makes != Maker::Final,
            seat.makes != Maker::Final,
            self.agrees(Some((held, ts.final_lengths())), (given, lengths));
            self.agrees(Some(meaning(ts, new, &mut says)), said[&old]);
            self.agrees(Some(new.index() as usize), lengths[NODES] + k);
            self.calls
            self.enter(Seat::driver(ts, Maker::Final), new, ts.get(new), depth);
            self.enter(Seat::driver(ts, makes), t, ts.get(t), DEEPEST);
            self.final_runs.insert(run);
            self.holds(run, Some(table))
            self.makes != Maker::Final
            self.minted.insert(maker, self.names.len());
            self.seed
            self.seed,
            self.seed, self.calls
            self.seed, self.calls
            self.seen.insert(what.to_string(), [0, 0]);
            snapshot: None,
            snapshot: Some(task.snapshot),
            Some(&own) if rng.one_in(2) => own,
            Some(Err(refusal)) => self.handed(g.terms(), Maker::Final, refusal.term),
            Some(Ok(d)) => {
            Tm::Con(_, r)
            Tm::Def(_, r)
            Tm::RecTy(r) | Tm::Rec(r) => Run::Fields(r),
            ts,
            ts: &task.arena,
            | Tm::Box(r)
            | Tm::Cap(r) => Run::Args(r),
            | Tm::DataTy(_, r)
            | Tm::Elim(_, r)
            | Tm::ExtApp(r)
            | Tm::HCom(r)
            | Tm::PathCon(_, r)
            | Tm::RecordTy(_, r) => Run::LevelArgs(r),
            | Tm::Spec(r)
            | Tm::Sys(r)
            | Tm::TCoe(r)
            | Tm::VIn(r)
            | Tm::VProj(r)
            || self.levels.iter().any(|l| l.0.handle == level.0)
            || self.lits.iter().any(|l| l.0.handle == lit.0);
            }
            }
            }
            }
            }
            }
            }
            }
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
        "four walks from seed {seed}: (calls, refusals) {walks:?}, {:?}",
        "seed {seed}: admitted as they were built, and as copies: {:?}",
        "{:?}",
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (roots, said)
        (self.next() >> 11) as usize % n
        (std::env::var(name).ok()).map_or(otherwise, |n| n.parse().expect("a number"))
        (walks.into_iter())
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        ..Default::default()
        .find(|&k| any || held(&all[k].0))
        .map(|_| draw())
        .unwrap_or(0)
        // (a node that the wire has no bytes for is a panic, and nothing is installed)
        // one copy of each scratch term and of each scratch run that is reached
        allowed: bool,
        allowed: bool,
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(task.arena.final_lengths(), task.snapshot);
        call: impl FnOnce() -> R,
        clock.elapsed()
        fn made<H>(handle: H, maker: Maker) -> Made<H> {
        for (k, &(old, new)) in copies.iter().enumerate() {
        for (table, len) in runs.into_iter().map(Run::table_and_len) {
        g.trust_report()
        g.trust_report().is_clean_under::<crate::judged::Decides>(),
        if !self.seen.contains_key(what) {
        if allowed {
        if depth >= DEEPEST {
        if empty && run.maker != Maker::Final {
        if let Some(read) = read {
        if let Some(t) = t.filter(|t| !self.place.contains_key(t)) {
        if maker != Maker::Final {
        if matches!(&result, Err(it) if words(&**it).contains("the kernel does not answer")) {
        if rng.one_in(2) {
        if rng.one_in(6) {
        if seat.makes == Maker::Final {
        Keeping {
        keeping: Keeping,
        let (mut said, mut runs) = (HashMap::new(), std::collections::HashSet::new());
        let (value, payload) = (Level::constant(n as u32), literal(&[n as u8]));
        let again = run.table_and_len().1 > 0 && !self.runs_issued.insert(run);
        let again = self.names.iter().any(|n| n.0.handle == name.0)
        let again = self.place.insert(t, self.terms.len());
        let allowed =
        let both = Tm::App(first, second);
        let copy_of: HashMap<TmId, TmId> = copies.into_iter().collect();
        let d = g.def(d).expect("it was admitted");
        let depth = 1 + self.depth(terms);
        let driver = Seat::driver(g.terms(), Maker::Final);
        let finals = &self.of[&Maker::Final];
        let grown = [NODES, FIELDS, LEVEL_ARGS, ARGS].map(|k| ts.final_lengths()[k] - lengths[k]);
        let here = |model: &Model| {
        let Keeping {
        let lately = |rng: &mut Rng, n: usize| {
        let mut grows_by = [said.len(), 0, 0, 0];
        let mut reached: Vec<TmId> = said.keys().copied().collect();
        let mut says = HashMap::new();
        let name = format!("d{}", self.serial);
        let node = Tm::Type(self.levels[rng.below(3)].0.handle);
        let nothing = Vec::new();
        let own = (self.of.get(&scratch))
        let read =
        let result = outcome(|| g.add_definition(&name, &[], roots[0], roots[1]));
        let rewritten: Vec<TmId> = (given.iter())
        let roots = [d.ty, d.body.term().expect("it was given a body")];
        let roots = if rng.one_in(4) {
        let said = read.then(|| roots.map(|t| meaning(driver.ts, t, &mut HashMap::new())));
        let scratch = seat.sealed.unwrap_or(seat.makes);
        let second = seat.ts.add(node);
        let seen = finals.partition_point(|&k| seat.holds(&self.terms[k].made, Some(NODES)));
        let serial = model.serial;
        let Some(copies) = self.judge("keep", region, allowed, result) else {
        let Some(first) = self.call(what, seat, held, || seat.ts.add(node)) else {
        let some_terms = |model: &Model, rng: &mut Rng, n: usize| -> Vec<TmId> {
        let t = g.terms().add(node);
        let ts = seat.ts;
        let walks: Vec<_> = (0..4)
        level: (LevelId, Level),
        Limits::on(antt_terms::StackBudget::UNLIMITED).with_arena(ArenaCapacity {
        lit: (LitId, Lit),
        Made {
        maker: Maker,
        makes: Maker,
        match (allowed, result) {
        match (made.maker, self.makes, table) {
        match (own.len(), seen) {
        match rng.below(100) {
        match rng.below(20) {
        match rng.below(60) {
        match self {
        match self {
        match self.judge("add_definition", Maker::Final, said.is_some(), result) {
        match self.minted.get(&seat.makes) {
        match table_of(node) {
        model.admitted
        model.admitted.iter().all(|&n| n > 20),
        model.mints(
        model.serial += 1;
        name: (Name, String),
        reached.sort_unstable();
        result: Result<R, Box<dyn Any + Send>>,
        result: Result<Vec<(TmId, TmId)>, Box<dyn Any + Send>>,
        Seat {
        Seat {
        Seat {
        seat.holds(&self.terms[self.place[&t]].made, Some(NODES))
        seat: Seat,
        seed,
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 << 17;
        self.0 ^= self.0 >> 7;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
        self.agrees(
        self.agrees(Some(copies.iter().map(|c| c.0).collect()), reached);
        self.agrees(Some(grown), grows_by);
        self.agrees(Some(held), rewritten);
        self.below(n) == 0
        self.calls += 1;
        self.calls += 1;
        self.calls += 2;
        self.enter(seat, first, node, depth);
        self.enter(seat, seat.ts.add(both), both, depth + 1);
        self.enter(seat, second, node, depth);
        self.enter(Seat::driver(g.terms(), makes), t, node, 1);
        self.holds(made, table) || self.sealed == Some(made.maker)
        self.judge(what, seat.makes, allowed, outcome(call))
        self.levels.push((made(level.0, maker), level.1));
        self.lits.push((made(lit.0, maker), lit.1));
        self.names.push((made(name.0, maker), name.1));
        self.of
        self.seen.get_mut(what).expect("just entered")[usize::from(!allowed)] += 1;
        self.serial += 1;
        self.terms.push(TermMade {
        Some(match node {
        true
        ts.iter()
        ts: &Terms,
        what: &str,
        what: &str,
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } = keeping;
        } else {
        } else {
        } else {
        })
        }),
        });
        };
        };
        };
        };
        };
        };
    #[track_caller]
    #[track_caller]
    #[track_caller]
    (0..8)
    (model.calls, model.refusals)
    ) -> bool {
    ) -> Option<R> {
    ) -> Option<R> {
    ) {
    ));
    );
    );
    );
    // (so that the walk cannot pass by never showing an arena anything stale, or only that)
    // of the task arenas, a task arena opened or dropped, a publication of what can be published.
    // What is done the same way whether the region is open or not: a call on the driver or on one
    /// [`Model::call`] for a call that has been made, on the arena that makes `makes`.
    /// [`Seat::holds`] for a run to build a node over. An EMPTY scratch run names nothing, so it is
    /// `Type 0`, newly built, which is admitted. Otherwise they are drawn at random.
    /// A definition that a door has admitted says what the caller gave the door.
    /// A term: one time in six any that was ever issued, otherwise one that the seat reads. Lately
    /// A type and a body to submit. With them, what they say, if the driver reads both: final
    /// added twice, with a third node that names both, so that a `keep` of the third
    /// Adds `node`, which is over a run of `terms`. The arena must hold the run (`held`). The DRIVER
    /// Adds a universe to the driver's arena.
    /// all of these that are not empty, and those that are final
    /// and the answer comes back; any other must be refused in words.
    /// are rewritten to the copies, and the copies are entered as final terms. If not, the call was
    /// arena if it lay within the snapshot of its `table`. (`None`: a name or a level that was
    /// arena made it and has not dropped it; a final thing always in the driver, and in a task's
    /// build on. Under a seal the driver does not hold what is in the region: it adds final things,
    /// by how much the call should make each of the final tables grow
    /// copy that says the same, the copies stand one after another in the originals' order, the
    /// Enters a name, a level and a literal that `maker` has interned for values that are new to
    /// Enters a run that an arena has just issued. No run but an empty one is issued twice.
    /// Enters a term that an arena has just issued. No handle is issued twice.
    /// Enters a term that the kernel itself has handed the caller, if the caller did not have it:
    /// final tables have grown by them and by one copy of each scratch run and no more, the handles
    /// for a final term or run, a length of its table at which it was in it
    /// for a task's arena, how long the four final tables were when it was opened
    /// for the call to rewrite
    /// for the driver under a seal, the region, which it still reads
    /// from now on it must read as it does now. (As deep as a term may be, so that nothing is built
    /// Holds one call against the rule: a call that shows the arena only what it holds must answer,
    /// how deep the term is, which the walk bounds
    /// how many definitions the door admitted as they were built, and how many as copies of what
    /// how often each kind of call was answered, and how often refused
    /// installs says the same. `way` is the place in [`Model::admitted`] to count it in.
    /// issued ones come more often.
    /// issued.
    /// its own arena minted.
    /// meets one run under two nodes.
    /// never stale: whoever made it, any node that is itself scratch may be built over it.
    /// on it: the model does not know what it names.)
    /// One call on `seat`, drawn at random: a read or a use of handles drawn from everything ever
    /// one that the seat holds, which is one of the three published at the start or the one that
    /// ones, and ones of its region, which it can copy. One time in four they are `Type 1` and
    /// published before the first task's arena was opened.) What an arena holds it reads, and may
    /// published run and not yet the terms it names: reading those is what it is then refused. It is
    /// refused in words and has left the handles and the final tables as they were. Returns
    /// Submits `ty` and `body` at the session's door, with no region open. The door takes them if
    /// The driver's seat while `region` is sealed: what it adds is final.
    /// The first half of a [`keep`] of `given` by the driver, whose region is open or sealed: notes
    /// The model's rule. Whether the arena in this seat holds the thing: a scratch thing if the
    /// The place of a name in `names` and of a level in `levels`: one time in six any, otherwise
    /// The place of its table in `Terms::final_lengths`, and how many entries it has.
    /// the place, in the three lists, of what each task's arena minted
    /// the places in `terms` of each maker's terms, in the order they were issued
    /// The run that a node names, if its form names one.
    /// The seat of a task's arena, whose snapshot must not have moved.
    /// The second half. If the driver read every term given, every scratch term they reach has a
    /// the session, at one place in the three lists. No id is issued twice.
    /// then holds the terms too, and the walk fails if it ever does not. A task's arena can hold a
    /// they are final (`said` is then what they say, or what they are copies of says), and what it
    /// was built in a region
    /// What a read answered, if it did, is what the model remembers.
    /// what each scratch term that the given ones reach says
    /// what they reach and say. The caller then makes the call on [`Keeping::held`].
    /// whether it was answered.
    /// Whether the arena in this seat reads the thing: what it holds, and under a seal the region.
    /// which name final things only.
    admitted: [u64; 2],
    allowed: bool,
    arena: Terms,
    ArenaCapacity, Args, DefId, Fields, Ix, LevelArgs, LevelId, Lit, LitId, Name, Terms, Tm, TmId,
    Args(Args),
    args: Vec<RunMade<Args, TmId>>,
    assert!(
    assert!(
    calls: u64,
    depth: u32,
    end: usize,
    Fields(Fields),
    fields: Vec<RunMade<Fields, (Name, TmId)>>,
    Final,
    final_runs: std::collections::HashSet<Run>,
    fn act(&mut self, rng: &mut Rng, seat: Seat) {
    fn add_over(&mut self, what: &str, seat: Seat, node: Tm, held: bool, terms: &[TmId]) {
    fn after_a_keep(
    fn agrees<T: PartialEq + Debug>(&self, read: Option<T>, remembered: T) {
    fn anywhere(model: &mut Model, rng: &mut Rng, driver: Seat, tasks: &mut Vec<Task>) {
    fn before_a_keep(&mut self, driver: Seat, given: Vec<TmId>) -> Keeping {
    fn below(&mut self, n: usize) -> usize {
    fn call<R: Debug>(
    fn depth(&self, ts: &[TmId]) -> u32 {
    fn driver(ts: &'a Terms, makes: Maker) -> Seat<'a> {
    fn enter(&mut self, seat: Seat, t: TmId, node: Tm, depth: u32) {
    fn enter_run(&mut self, seat: Seat, run: Run) {
    fn handed(&mut self, ts: &Terms, makes: Maker, t: Option<TmId>) {
    fn holds<H>(&self, made: &Made<H>, table: Option<usize>) -> bool {
    fn holds_run<R>(&self, run: &Made<R>, table: usize, empty: bool) -> bool {
    fn holds_term(&self, seat: Seat, t: TmId) -> bool {
    fn installed(&self, g: &Globals, d: DefId, said: Option<[u64; 2]>) {
    fn is_scratch(self) -> bool {
    fn judge<R: Debug>(
    fn made<H>(&self, handle: H, table: usize) -> Made<H> {
    fn mints(
    fn next(&mut self) -> u64 {
    fn of(node: Tm) -> Option<Run> {
    fn of(task: &'a Task) -> Seat<'a> {
    fn one_in(&mut self, n: usize) -> bool {
    fn reads<H>(&self, made: &Made<H>, table: Option<usize>) -> bool {
    fn roots(&mut self, rng: &mut Rng, driver: Seat) -> ([TmId; 2], Option<[u64; 2]>) {
    fn some_interned(&self, rng: &mut Rng, seat: Seat) -> usize {
    fn some_term(&self, rng: &mut Rng, seat: Seat) -> usize {
    fn submit(&mut self, g: &mut Globals, roots: [TmId; 2], said: Option<[u64; 2]>, way: usize) {
    fn table_and_len(self) -> (usize, usize) {
    fn under_the_seal(ts: &'a Terms, region: Maker) -> Seat<'a> {
    fn universe(&mut self, rng: &mut Rng, g: &Globals, makes: Maker) {
    for (calls, refusals) in walks {
    for (n, spelled) in ["x", "a", "b"].into_iter().enumerate() {
    for (what, [answered, refused]) in &model.seen {
    g.terms().settle();
    given: Vec<TmId>,
    grows_by: [usize; 4],
    handle: H,
    held: Vec<TmId>,
    lengths: [usize; 4],
    let any = rng.one_in(6);
    let calls = number("ANTT_SCRATCH_WALK_CALLS", 250_000);
    let clock = std::time::Instant::now();
    let first = g.terms().add(Tm::I0);
    let mut draw = || {
    let mut g = crate::judged::judged(Globals::with_limits(
    let mut model = Model {
    let mut tasks: Vec<Task> = Vec::new();
    let n = all.len();
    let number = |name: &str, otherwise: u64| {
    let rng = &mut Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1);
    let seed = number("ANTT_SCRATCH_WALK_SEED", 20_260_929);
    let walks: Vec<(u64, u64)> = std::thread::scope(|scope| {
    level_args: Vec<RunMade<LevelArgs, LevelId>>,
    LevelArgs(LevelArgs),
    levels: Vec<(Made<LevelId>, Level)>,
    lits: Vec<(Made<LitId>, Lit)>,
    made: Made<TmId>,
    maker: Maker,
    makes: Maker,
    minted: HashMap<Maker, usize>,
    model.enter(Seat::driver(g.terms(), Maker::Final), first, Tm::I0, 1);
    names: Vec<(Made<Name>, String)>,
    node: Tm,
    number: u64,
    of: HashMap<Maker, Vec<usize>>,
    place: HashMap<TmId, usize>,
    println!(
    refusals: u64,
    Region(u64),
    region: Maker,
    runs_issued: std::collections::HashSet<Run>,
    said: HashMap<TmId, u64>,
    sealed: Option<Maker>,
    seed: u64,
    seen: std::collections::BTreeMap<String, [u64; 2]>,
    serial: u64,
    snapshot: [usize; 4],
    snapshot: Option<[usize; 4]>,
    Task(u64),
    terms: Vec<TermMade>,
    ts: &'a Terms,
    while model.calls < calls {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    };
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
#[derive(Default)]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A long random walk against a model.
///
///
/// # Panics
/// A [`keep`] between its two halves ([`Model::before_a_keep`]).
/// A handle of any kind as the model remembers it.
/// A run of any of the three kinds.
/// A run, and what was put in it.
/// A small generator of its own, so that a seed means the same walk on every machine and toolchain.
/// A task's arena, its number, and how long it saw the four final tables to be when it was opened.
/// An arena that a call is made on, and who is the maker of what it adds now.
/// answered or never refused (the walk would then say nothing about it).
/// draws find one. Lately made ones come more often.
/// every age and origin passed between them: whatever a read answers for a handle is what was added
/// Everything that any arena of the session has handed the caller, and what it was handed for.
/// If a call's outcome is not what the model's rule says, or if some kind of call was never
/// lies in that place now.
/// other call is refused in words. No handle is issued twice. Under a seal the driver reads its
/// Over a million calls, in four walks, on the driver and up to four task arenas, with handles of
/// region and builds nothing on it, and what it copies out of the region says what the original said. (`ANTT_SCRATCH_WALK_CALLS` and `ANTT_SCRATCH_WALK_SEED` set the length of each
/// The place of a run in `all`: one time in six any, otherwise one that the seat holds, if a few
/// The places of the four tables in `Terms::final_lengths`.
/// the task arena number so and so.
/// The walk. Returns how many calls it made and how many of them were refused.
/// This fails if any arena ever answers for a handle that it did not issue or has dropped, whatever
/// under that handle, a call that shows an arena only what it holds is never refused, and every
/// walk and the first seed.)
/// Who made a thing: the driver in its final tables, the driver in its region number so and so, or
const ARGS: usize = 3;
const DEEPEST: u32 = 10;
const FIELDS: usize = 1;
const LEVEL_ARGS: usize = 2;
const NODES: usize = 0;
enum Maker {
enum Run {
fn random_walk(seed: u64, calls: u64) -> (u64, u64) {
fn some_run<R, E>(rng: &mut Rng, all: &[(Made<R>, E)], held: impl Fn(&Made<R>) -> bool) -> usize {
fn whatever_a_handle_reads_as_is_what_was_added_under_it() {
impl Model {
impl Rng {
impl Run {
impl<'a> Seat<'a> {
struct Keeping {
struct Made<H> {
struct Model {
struct Rng(u64);
struct Seat<'a> {
struct Task {
struct TermMade {
type RunMade<Run, Entry> = (Made<Run>, Vec<Entry>);
use antt_terms::Globals;
use antt_terms::level::{Level, LevelParam};
use antt_terms::store::Limits;
use antt_terms::syntax::{
use crate::common::*;
use std::any::Any;
use std::collections::HashMap;
use std::fmt::Debug;
}
}
}
}
}
}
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
