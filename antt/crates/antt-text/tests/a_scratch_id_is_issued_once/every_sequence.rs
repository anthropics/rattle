







































                                body: roots[1],
                                home: Home::Final,
                                matches!(op, Op::CopyAndSubmitHonest | Op::CopyAndSubmitFalse);
                                ty: roots[0],
                            &mut caller.false_twin
                            &mut caller.honest
                            *held = Some(Candidate {
                            clippy::mem_forget,
                            let submits =
                            reason = "the test asks what the kernel does after a leak"
                            to_submit = submits.then_some((op, roots));
                            });
                        #[expect(
                        )]
                        .is_clean_under::<crate::judged::Decides>(),
                        .is_clean_under::<crate::judged::Decides>(),
                        caller.leaked = true;
                        caller.sealed = true;
                        drop(open);
                        guard = Some(open);
                        guard = Some(open);
                        if kept.is_ok() {
                        kept
                        let c = held.expect("applicable");
                        let held = if matches!(op, Op::KeepHonest | Op::CopyAndSubmitHonest) {
                        let kept = outcome(|| ignore(keep(g.terms(), open, &mut roots)));
                        let mut roots = [c.ty, c.body];
                        let result = outcome(|| caller.with_the_session_shared(g, items, op));
                        Ok(())
                        Ok(())
                        Ok(())
                        open.seal();
                        result
                        std::mem::forget(open);
                        }
                        } else {
                        };
                    "{:?}",
                    "{:?}",
                    _ => {
                    break;
                    break;
                    caller.with_the_session_shared(g, items, op)
                    caller.with_the_session_to_itself(g, items, &name, op)
                    candidate(ts, items, items.boxed_empty, 0);
                    candidate(ts, items, items.boxed_unit, 1);
                    checking.worker(StackBudget::UNLIMITED).check(item);
                    cut_at = Some(at + 1);
                    found = ask(g, op, tally);
                    fx.g.trust_report()
                    fx.g.trust_report()
                    fx.g.trust_report()
                    fx.g.trust_report()
                    let [ty, body] = roots.map(|t| rendering(ts, &[t]));
                    Op::Drop => {
                    Op::KeepHonest
                    Op::Leak => {
                    Op::Seal => {
                    return Some(format!("{} : {ty} = {body}", d.name));
                    return Some(format!("{} cannot be read: {}", d.name, words(&*refusal)));
                    self.false_twin
                    self.false_twin
                    self.honest
                    self.honest
                    worker.check(item);
                    | Op::CopyAndSubmitFalse => {
                    | Op::CopyAndSubmitHonest
                    | Op::KeepFalse
                    }
                    }
                    }
                    }
                    }
                "a call panicked in words of neither kind",
                "a final node was built over a run of the sealed region",
                "a session was left unusable",
                "something other than the honest candidate was installed",
                "{start:?}: no stale handle met {way:?}"
                "{what}, {} times, first by\n{first_few}",
                &mut self.final_over_scratch,
                &mut self.other_panics,
                &mut self.sessions_left_unusable,
                &mut self.something_else_installed,
                (self.final_over_scratch).push(format!("{start:?} {so_far:?}"));
                (self.honest, self.runs) = (Some(c), Some(runs));
                );
                );
                *serial += 1;
                .expect("ANTT_SCRATCH_WALK_THREADS is a number of threads")
                .other_panics
                .push(format!("{start:?} {so_far:?}: {said}")),
                > troubles;
                all.is_empty(),
                all.len()
                assert!(
                assert!(
                assert_eq!([ty, body].map(is_scratch), [home != Home::Final; 2]);
                at += 1;
                break;
                caller.previous = Some(op);
                checking.worker(StackBudget::UNLIMITED).check(oldest);
                con: 0,
                data: items.boxed_unit,
                drop(region);
                drop(worker);
                Err(refusal) => {
                for item in std::mem::take(&mut self.prepared) {
                for item in std::mem::take(&mut self.prepared) {
                fx = Fixture::new();
                g.finish_checking(checking);
                g.finish_checking(checking);
                g.finish_checking(checking);
                if !caller.can(op) {
                if at == sequence.len() || found.is_some() {
                if guard.is_some() {
                if op.takes_the_session_to_itself() {
                ignore(g.add_definition(name, &[], c.ty, c.body));
                indices: vec![],
                interned: 1 << 10,
                keep(g.terms(), region, &mut roots);
                let (c, runs) = candidate(ts, items, items.boxed_unit, 0).made_in(home);
                let body = ts.add(Tm::Rec(runs.of_the_body));
                let c = c.expect("applicable");
                let c = c.expect("applicable");
                let c = if op == Op::PrepareHonest {
                let c = if op == Op::SubmitHonest {
                let checking = g.begin_checking(&[&oldest]);
                let checking = load(g, &self.prepared);
                let checking = load(g, &self.prepared);
                let mut worker = checking.worker(StackBudget::UNLIMITED);
                let oldest = self.prepared.pop_front().expect("applicable");
                let op = sequence[at];
                let prepared = g.prepare_definition(name, &[], c.ty, c.body);
                let region = g.terms().scratch();
                let result = match op {
                let runs = self.runs.expect("applicable");
                let shown = caller.shows(op);
                let t = ts.add(Tm::I0);
                let twin = candidate(ts, items, items.boxed_empty, 0);
                let twin = candidate(ts, items, items.boxed_unit, 1);
                let twins = |ts: &Terms| {
                let ty = ts.add(Tm::RecTy(runs.of_the_type));
                name: "x".into(),
                name: name.into(),
                nodes: 1 << 24,
                Ok(_) => {}
                Ok(says) if says != self.honest => {
                region.seal();
                return Some(format!("{} lies in a block that is not published", d.name));
                return tally;
                runs: 1 << 24,
                self.false_twin = Some(twin.made_in(home).0);
                self.false_twin = Some(twin.made_in(home).0);
                self.false_twin.map(|c| c.home)
                self.honest = Some(Candidate { ty, body, home });
                self.honest.map(|c| c.home)
                self.out_of_order += 1;
                self.prepared.push_back(PreparedItem::Def(prepared));
                self.stale_and_out_of_order += u64::from(shown == Shown::Stale);
                Shown::Good => (self.live_refused).push(format!("{start:?} {so_far:?}: {said}")),
                Shown::OfTheSealedRegion => self.sealed_refused += 1,
                Shown::Stale => *self.stale_refused.entry(op).or_default() += 1,
                tally.cut -= 1;
                tally.judge(start, &sequence[..at], shown, result);
                tally.sessions += 1;
                tally.something_else_installed.len() + tally.sessions_left_unusable.len();
                tally.stale_refused.contains_key(&way),
                true
                ts.add(Tm::Con(SOME_CON, ts.args(&[t])));
                ts.add(Tm::Lam(x, made)),
                ts.add(Tm::Pi(x, data(items.unit), data(items.boxed_unit))),
                ts.fields(&[(ts.name("b"), t)]);
                ts.level_args(&[constant(ts, 1)]);
                twins(g.terms());
                twins(g.terms());
                twins(g.terms());
                ty,
                | Op::Abandon
                | Op::Load
                | Op::LoadWithNoise
                | Op::PrepareFalse
                | Op::PrepareHonest
                | Op::SubmitFalse
                | Op::SubmitHonest
                | Op::SubmitPrepared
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
            "{start:?} {so_far:?}: afterward an honest candidate was refused"
            "{start:?}: the operations that installed something"
            (
            (
            (
            (
            ("a live handle was refused", &mut self.live_refused),
            ("a stale handle was accepted", &mut self.stale_accepted),
            (_, Err(said)) => self
            (_, Err(said)) if says_the_calls_are_out_of_order(&said) => {
            (caller.open, caller.sealed) = (None, false);
            (caller.open, caller.sealed, caller.leaked) = (None, false, false);
            (shown, Err(said)) if says_the_handle_names_nothing(&said) => match shown {
            (Shown::Good, Ok(())) => {}
            (Shown::OfTheSealedRegion, Ok(())) => {
            (Shown::Stale, Ok(())) => self.stale_accepted.push(format!("{start:?} {so_far:?}")),
            ),
            ),
            ),
            ),
            );
            );
            *self.installed_by.entry(op).or_default() += n;
            *self.stale_refused.entry(op).or_default() += n;
            *tally.installed_by.entry(op).or_default() += installed as u64;
            .collect();
            .expect("ANTT_SCRATCH_WALK_DEPTH is a number of calls")
            .into_iter()
            .map(|part| scope.spawn(move || walk(start, depth, part, threads)))
            .must_be_empty()
            .push(format!("{start:?} {so_far:?}: {}", words(&*refusal))),
            .zip(other.into_must_be_empty())
            // (every part meets a first call that cannot be written: one of them counts it)
            // a new session after any trouble, and before this one's tables or scratch ids run
            // short
            2
            [
            [c.ty, c.body].map(|t| meaning(g.terms(), t, &mut HashMap::new()))
            [universe(ts, 1), ts.add(Tm::Def(items.idt, levels))]
            [universe(ts, 2), universe(ts, 1)]
            ]
            _ => None,
            _ => unreachable!("{op:?} is a door, or is the walk's own to run"),
            _ => unreachable!("{op:?} is not a door"),
            _ if open => false,
            all.absorb(part.join().unwrap_or_else(|p| std::panic::resume_unwind(p)));
            assert!(
            assert!(
            at += 1;
            at += 1;
            base,
            base: self.base,
            body,
            boxed_empty,
            boxed_unit,
            break;
            caller.open = Some(*serial);
            caller.previous = Some(op);
            caller.previous = Some(op);
            cons,
            continue;
            continue;
            cut_at = Some(at + 1);
            cut_at.unwrap_or(depth)
            digits[place] += 1;
            digits[place] = 0;
            found = ask(g, op, tally);
            found = ask(g, op, tally);
            g,
            g.begin_checking(&prepared.iter().collect::<Vec<_>>())
            g.terms().add(Tm::DataTy(sort, g.terms().level_args(&[])))
            home,
            honest,
            honest: self.honest,
            idt,
            if cut_at == Some(1) && falls_to(digits[0], 0) != part {
            if d.block.end as usize > ts.shared().len() {
            if digits[place] < OPS.len() {
            if let Some(region) = region {
            if place == 0 {
            if trouble || fx.g.terms().len() > 1 << 23 || fx.serial > 4_000_000 {
            installed, doors,
            is_scratch(body),
            is_scratch(ty),
            items,
            let _region = g.terms().scratch();
            let c = candidate(g.terms(), items, boxed_unit, 0);
            let c = candidate(g.terms(), items, items.boxed_unit, 0);
            let cut_at = run(&mut fx, start, &sequence, &mut tally);
            let data = |d| ts.add(Tm::DataTy(SortRef { data: d, sort: 0 }, ts.level_args(&[])));
            let first_few = all.iter().take(5).cloned().collect::<Vec<_>>().join("\n");
            let g: &Globals = g;
            let levels = ts.level_args(&[constant(ts, 0)]);
            let made = ts.add(Tm::Con(mk, ts.args(&[ts.add(Tm::Var(Ix(0)))])));
            let mk = ConRef {
            let mut guard = Some(g.terms().scratch());
            let mut mk = constructor(&format!("{name}.mk"));
            let mut roots = [c.ty, c.body];
            let name = format!("d{serial}");
            let name = format!("d{serial}");
            let region = (n % 4 < 2).then(|| g.terms().scratch());
            let result = outcome(|| ignore(g.add_definition(&name, &[], ty, body)));
            let result = outcome(|| {
            let roots = [d.ty, d.body.term().expect("no door used here assumes")];
            let sequence: Vec<Op> = digits.iter().map(|&d| OPS[d]).collect();
            let shown = caller.shows(op);
            let sort = SortRef { data: d, sort: 0 };
            let trouble = tally.something_else_installed.len() + tally.sessions_left_unusable.len()
            let troubles =
            let x = ts.name("x");
            level: Level::constant(0),
            level_names: vec![],
            Limits::on(antt_terms::StackBudget::UNLIMITED).with_arena(ArenaCapacity {
            match outcome(|| roots.map(|t| meaning(ts, t, &mut known))) {
            mine.1.extend(theirs);
            mk.fields.push(FieldSig::Ext {
            n.parse()
            of_the_body,
            of_the_body,
            of_the_body.is_scratch(),
            of_the_type,
            of_the_type,
            of_the_type.is_scratch(),
            Op::Abandon => !self.prepared.is_empty() && self.previous != Some(Op::Abandon),
            Op::Abandon => g.abandon_prepared(),
            Op::BuildFalseBox => {
            Op::BuildFalseLevel => {
            Op::BuildHonest => {
            Op::BuildHonest | Op::BuildFalseBox | Op::BuildFalseLevel | Op::Junk | Op::JunkRuns => {
            Op::CloseOpenTerms
            Op::CloseOpenTerms => g.discard_open_terms(),
            Op::CloseOpenTerms => self.previous != Some(Op::CloseOpenTerms),
            Op::CopyAndSubmitFalse,
            Op::CopyAndSubmitHonest,
            Op::CopyAndSubmitHonest,
            Op::Drop | Op::Leak => open,
            Op::FromKeptRuns => self.runs.is_some(),
            Op::FromKeptRuns => self.runs.map(|r| r.home),
            Op::FromKeptRuns => {
            Op::FromKeptRuns,
            Op::Junk => ignore(ts.add(Tm::I0)),
            Op::JunkRuns => {
            Op::KeepFalse | Op::CopyAndSubmitFalse => open && self.false_twin.is_some(),
            Op::KeepFalse | Op::SubmitFalse | Op::PrepareFalse | Op::CopyAndSubmitFalse => {
            Op::KeepFalse,
            Op::KeepHonest | Op::CopyAndSubmitHonest => open && self.honest.is_some(),
            Op::KeepHonest | Op::SubmitHonest | Op::PrepareHonest | Op::CopyAndSubmitHonest => {
            Op::KeepHonest,
            Op::Load => {
            Op::Load,
            Op::LoadWithNoise => {
            Op::LoadWithNoise,
            Op::Open => self.open.is_none(),
            Op::PrepareFalse,
            Op::PrepareHonest | Op::PrepareFalse => {
            Op::PrepareHonest,
            Op::Seal => open && self.previous != Some(Op::Seal),
            Op::Settle => self.previous != Some(Op::Settle),
            Op::Settle => ts.settle(),
            Op::SubmitFalse | Op::PrepareFalse => self.false_twin.is_some(),
            Op::SubmitFalse,
            Op::SubmitHonest | Op::PrepareHonest => self.honest.is_some(),
            Op::SubmitHonest | Op::SubmitFalse => {
            Op::SubmitHonest,
            Op::SubmitHonest,
            Op::SubmitPrepared => {
            Op::SubmitPrepared | Op::Load | Op::LoadWithNoise => !self.prepared.is_empty(),
            Op::SubmitPrepared,
            params: vec![],
            place -= 1;
            plain(name, vec![mk])
            return (false, true);
            roots
            self,
            serial: 0,
            Shown::Good
            Shown::OfTheSealedRegion
            Shown::Stale
            sorts: vec![SortSig {
            tally.judge(start, &sequence[..at], shown, result);
            tally.judge(start, &sequence[..at], Shown::Good, result);
            ty,
            unit,
            while let Some(open) = guard.take() {
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }),
            });
            });
            },
            };
            }],
        "before its id was spent",
        "item is outstanding",
        "OUT OF ITS PLACE",
        &mut self,
        ("Type 1 = idt {0}", |ts, items| {
        ("Type 2 = Type 1", |ts, _| {
        ("U → BU = λx. BU.mk x", |ts, items| {
        (caller.honest, caller.runs) = (Some(c), Some(runs));
        (Candidate { ty, body, home }, runs)
        (self.open.filter(|_| !self.sealed)).map_or(Home::Final, Home::Region)
        (tally.something_else_installed).push(format!("{start:?} {so_far:?}: {found}"));
        (twin_admitted, admitted)
        )
        )),
        ));
        );
        *serial += 1;
        *serial += 1;
        .expect("it is well typed");
        // (a row that the call left empty is an id that it spent, and no definition)
        // (before it looks at what it is given)
        // sequence. The guard lives in this block and borrows the session, as a caller's would.
        // the guard has ended, so the ordinary door can be called on the copy
        // the next sequence that does not begin with the prefix just found to end
        // The region is there from here to the call that ends its guard, or to the end of the
        [
        ]
        ] {
        ];
        ];
        assert!(found.is_some(), "{kind}");
        assert!(tally.sealed_refused > 0, "{start:?}");
        assert_eq!(
        assert_eq!(scratch, [home != Home::Final; 4], "built in {home:?}");
        body,
        con: 0,
        d.parse()
        data: boxed,
        digits[advance_at..].fill(0);
        Err(refusal) => (tally.sessions_left_unusable)
        Fixture {
        for (&op, n) in &other.installed_by {
        for (&op, n) in &other.stale_refused {
        for (mine, theirs) in self
        for (what, all) in tally.must_be_empty() {
        for d in g.defs().from(from.max(self.base)).flatten() {
        for part in parts {
        for way in [
        fx.g.add_definition("other", &[], ty, body).expect(kind);
        g.abandon_prepared();
        g.discard_open_terms();
        g.discard_open_terms();
        g.terms().settle();
        g.terms().settle();
        if !caller.can(op) {
        if !caller.leaked {
        if caller.leaked && op.takes_the_session_to_itself() {
        if cut_at.is_some() {
        if depth < 5 {
        if installed > 0 {
        if let Some((op, [ty, body])) = to_submit {
        if op != Op::Open {
        if self.shows_a_stale_handle(op) {
        let (boxed, l) = [(items.boxed_empty, 0), (items.boxed_unit, 1)][(n % 2) as usize];
        let (c, runs) = candidate(g.terms(), items, items.boxed_unit, 0).made_in(home);
        let (ts, home) = (g.terms(), self.home());
        let [ty, body] = build(fx.g.terms(), fx.items);
        let _region = g.terms().scratch();
        let a = Level::param(LevelParam(0), 0);
        let above = g.terms().add(Tm::Type(g.terms().level(a.plus(1).unwrap())));
        let admitted = (g.add_definition(&format!("t{n}"), &[], roots[0], roots[1])).is_ok();
        let advance_at = if mine {
        let at = g.terms().add(Tm::Type(g.terms().level(a)));
        let base = g.defs().len();
        let boxed_empty = g.add_data(&boxing("BE", data(&g, empty))).unwrap();
        let boxed_unit = g.add_data(&boxing("BU", data(&g, unit))).unwrap();
        let boxing = |name: &str, ty: TmId| {
        let Built {
        let clock = std::time::Instant::now();
        let data = |g: &Globals, d: DataId| {
        let doors = [
        let empty = g.add_data(&plain("E", vec![])).unwrap();
        let found = fx.oracle().something_else_was_installed(&fx.g, fx.base);
        let from = std::mem::replace(&mut read, g.defs().len());
        let home = Home::Region(*serial);
        let home = match op {
        let home = self.runs.filter(|_| op == Op::FromKeptRuns && self.sealed);
        let honest = {
        let idt = g.add_definition("idt", &["a"], above, at).unwrap();
        let installed = g.defs().from(from).flatten().count();
        let installed: Vec<Op> = tally.installed_by.keys().copied().collect();
        let items = Items {
        let load = |g: &mut Globals, prepared: &std::collections::VecDeque<PreparedItem>| {
        let mine = depth < 2 || falls_to(digits[0], digits[1]) == part;
        let mut fx = Fixture::new();
        let mut g = crate::judged::judged(Globals::with_limits(
        let mut known = HashMap::new();
        let mut place = advance_at - 1;
        let mut tally = walk_on_threads(start, depth);
        let mut to_submit = None;
        let op = *so_far.last().expect("a call was made");
        let op = sequence[at];
        let open = self.open.is_some() && !self.leaked;
        let parts: Vec<_> = (0..threads)
        let plain = |name: &str, cons: Vec<ConSig>| DataSig {
        let roots = {
        let runs = Runs {
        let scratch = [
        let ts = g.terms();
        let twin = candidate(g.terms(), items, boxed, l);
        let twin_admitted = (g.add_definition(&format!("f{n}"), &[], twin.ty, twin.body)).is_ok();
        let unit = g.add_data(&plain("U", vec![constructor("U.tt")])).unwrap();
        loop {
        match (shown, result.map_err(|refusal| words(&*refusal))) {
        match op {
        match op {
        match op {
        matches!(
        matches!(home, Some(Home::Region(k)) if Some(k) != self.open)
        matches!(home, Some(Runs { home: Home::Region(k), .. }) if Some(k) == self.open)
        None
        None => tally.sequences += 1,
        of_the_body,
        of_the_type,
        Ok((_, false)) => (tally.sessions_left_unusable).push(format!(
        Ok((false, true)) => {}
        Ok((true, _)) => found = Some("afterward a false twin was admitted".into()),
        Oracle {
        oracle.something_else_was_installed(g, from)
        println!("{start:?}, {depth} calls, {:?}: {tally:?}", clock.elapsed());
        result: Result<(), Box<dyn Any + Send>>,
        self.cut += other.cut;
        self.installed_afterward += other.installed_afterward;
        self.must_be_empty().map(|(_, list)| std::mem::take(list))
        self.out_of_order += other.out_of_order;
        self.sealed_refused += other.sealed_refused;
        self.sequences += other.sequences;
        self.sessions += other.sessions;
        self.stale_and_out_of_order += other.stale_and_out_of_order;
        shown: Shown,
        so_far: &[Op],
        Some(_) => tally.cut += 1,
        start: Start,
        ty,
        {
        {
        |n| {
        || std::thread::available_parallelism().map_or(1, |n| n.get().min(8)),
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } = self;
        } else if self.builds_on_the_sealed_region(op) {
        } else {
        } else {
        }),
        }),
        }),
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
    ) {
    );
    *serial += 1;
    // after each call the oracle reads what that call installed, which is put down to the call
    // Afterward the session must still be good for something: with what is outstanding released,
    // at the end it reads everything that the sequence installed once more, and the six rows before,
    // in case something has been written over them
    // it every other time.
    // it refuses a false twin and admits an honest candidate, built in a region and copied out of
    ///
    /// # Panics
    /// [`keep`] of a candidate as the caller holds it, then `add_definition` of the copy
    /// `add_definition` and `prepare_definition` of a candidate as the caller holds it
    /// `None` if every definition from number `from` on, the fixture's own aside, lies in a block
    /// `std::mem::forget` of the guard: the region stays as it is until a door finds it and drops it
    /// `Terms::scratch`; `ScratchRegion::seal`; dropping the guard; [`keep`] of the honest or the
    /// `Terms::settle`, `Globals::discard_open_terms`
    /// A door: an operation that takes the session exclusively.
    /// a handle whose region is gone
    /// a load of the oldest prepared item alone; `abandon_prepared`; a load of all
    /// a load, with false twins built in a region, under its seal and outside it between the checks
    /// a run of the sealed region, to build a final node over
    /// add one node, or one node and a run of each kind, that belong to nothing
    /// An operation that needs only a shared reference to the session, so that it can be written
    /// and the end
    /// As a caller holds it that built it when what is added goes to `home`.
    /// build a false twin
    /// build the honest candidate, and remember its runs too
    /// calls refused for their order (a one-shot door while an item is prepared); and those among
    /// calls that asked for a final node over a run of the sealed region and were refused in words
    /// calls that showed a stale handle and were refused in words about it, by operation
    /// candidate says. Otherwise what was found.
    /// counts names and regions
    /// definitions installed, by the operation that did it; and by the honest candidate that is
    /// exclusively, which the guard's borrow of the arena forbids: while a guard is alive a call to
    /// false candidate as the caller holds it, wherever it was built, which ends the guard
    /// for its handles if it showed a stale one, or one of the sealed region to build on, and may be
    /// has been leaked
    /// here, a walk of five calls reaches what a walk of eight does from nothing.)
    /// Holds one call's outcome against what the caller showed the kernel. A call must be refused
    /// holds the candidate's handles and runs. (Three calls that every misuse begins with: begun
    /// how many definitions the session held before the first sequence
    /// If the handles are not of the kind that `home` says.
    /// is left to the small test of leaks.)
    /// it finds open or sealed, which only a leaked guard leaves.
    /// make new roots for the honest candidate over the remembered runs
    /// nothing final may name.
    /// one does not compile, so the walk has no such branch. (`Terms::scratch` over a leaked region
    /// only what is alive, to uses that it may be put to
    /// refused for its order. It may not panic otherwise.
    /// sequences run to their full length, and prefixes cut at a call that cannot be written there
    /// submitted after every sequence
    /// that is published (so nothing can take it back), can be read, and says what the honest
    /// The caller has opened a region, built the honest candidate in it and dropped it, and still
    /// The caller holds nothing.
    /// The lists of what must not happen, each with what it is a list of.
    /// the number of the region that is open or sealed, whether it is sealed, and whether its guard
    /// them that showed a stale handle too
    /// What `op` shows the kernel.
    /// what must not happen, each with the sequence that did it
    /// what the honest candidate's type and body say ([`meaning`])
    /// whatever state the region is in.
    /// Where what is added now goes.
    /// Whether `op` asks for a final node over a run of the sealed region, which is alive, and which
    /// Whether `op` can be written here and is not a plain repetition. A door takes the session
    /// Whether `op` shows the kernel a handle whose region is gone, which is the misuse.
    /// Whether this is a door: a call that takes the session exclusively, and so drops a region that
    ];
    ];
    Abandon,
    all
    ArenaCapacity, ConRef, DataId, DefId, Fields, Ix, SortRef, Terms, Tm, TmId,
    assert_eq!(fx.oracle().something_else_was_installed(&fx.g, base), None);
    base: usize,
    base: usize,
    body: TmId,
    body: TmId,
    boxed_empty: DataId,
    boxed_unit: DataId,
    BuildFalseBox,
    BuildFalseLevel,
    BuildHonest,
    Built {
    caller.prepared.clear();
    CloseOpenTerms,
    CopyAndSubmitFalse,
    CopyAndSubmitHonest,
    cut: u64,
    cut_at
    Drop,
    false_twin: Option<Candidate>,
    Final,
    final_over_scratch: Vec<String>,
    fn absorb(&mut self, other: Tally) {
    fn builds_on_the_sealed_region(&self, op: Op) -> bool {
    fn can(&self, op: Op) -> bool {
    fn home(&self) -> Home {
    fn into_must_be_empty(mut self) -> [Vec<String>; 6] {
    fn judge(
    fn made_in(self, home: Home) -> (Candidate, Runs) {
    fn must_be_empty(&mut self) -> [(&'static str, &mut Vec<String>); 6] {
    fn new() -> Fixture {
    fn oracle(&self) -> Oracle {
    fn shows(&self, op: Op) -> Shown {
    fn shows_a_stale_handle(&self, op: Op) -> bool {
    fn something_else_was_installed(self, g: &Globals, from: usize) -> Option<String> {
    fn takes_the_session_to_itself(self) -> bool {
    fn with_the_session_shared(&mut self, g: &Globals, items: Items, op: Op) {
    fn with_the_session_to_itself(&mut self, g: &mut Globals, items: Items, name: &str, op: Op) {
    for (kind, build) in kinds {
    for start in [Start::HoldingNothing, Start::HoldingADroppedCandidate] {
    FromKeptRuns,
    fx.g.add_definition("honest", &[], c.ty, c.body)
    g: Globals,
    Good,
    HoldingADroppedCandidate,
    HoldingNothing,
    home: Home,
    home: Home,
    honest: [u64; 2],
    honest: [u64; 2],
    honest: Option<Candidate>,
    idt: DefId,
    if let Some(found) = found.or_else(all) {
    if start == Start::HoldingADroppedCandidate {
    installed_afterward: u64,
    installed_by: std::collections::BTreeMap<Op, u64>,
    items: Items,
    Junk,
    JunkRuns,
    KeepFalse,
    KeepHonest,
    Leak,
    leaked: bool,
    let (items, base) = (fx.items, fx.base);
    let (mut found, mut cut_at, mut at) = (None, None, 0);
    let (oracle, items) = (fx.oracle(), fx.items);
    let (x, a, b) = (ts.name("x"), ts.name("a"), ts.name("b"));
    let all = || oracle.something_else_was_installed(g, first.saturating_sub(6));
    let arrow = ts.add(Tm::Pi(x, data(items.unit), data(boxed)));
    let at_l = ts.add(Tm::Def(items.idt, ts.level_args(&[constant(ts, l)])));
    let body = ts.add(Tm::Rec(of_the_body));
    let c = candidate(fx.g.terms(), items, items.boxed_unit, 0);
    let data = |d: DataId| ts.add(Tm::DataTy(SortRef { data: d, sort: 0 }, ts.level_args(&[])));
    let depth = (std::env::var("ANTT_SCRATCH_WALK_DEPTH").ok()).map_or(5, |d| {
    let falls_to = |first: usize, second: usize| (first * OPS.len() + second) % parts;
    let first = g.defs().len();
    let Fixture { g, serial, .. } = fx;
    let kinds: [Kind; 3] = [
    let made = ts.add(Tm::Con(mk, ts.args(&[ts.add(Tm::Var(Ix(0)))])));
    let mk = ConRef {
    let mut all = Tally::default();
    let mut ask = |g: &Globals, op: Op, tally: &mut Tally| {
    let mut caller = Caller::default();
    let mut digits = vec![0usize; depth];
    let mut fx = Fixture::new();
    let mut fx = Fixture::new();
    let mut read = first;
    let mut tally = Tally::default();
    let n = *serial;
    let of_the_body = ts.fields(&[(a, wrap), (b, at_l)]);
    let of_the_type = ts.fields(&[(a, arrow), (b, universe(ts, 1))]);
    let phrases = [
    let so_far = &sequence[..cut_at.unwrap_or(at).min(sequence.len())];
    let threads = (std::env::var("ANTT_SCRATCH_WALK_THREADS").ok()).map_or_else(
    let ty = ts.add(Tm::RecTy(of_the_type));
    let usable = outcome(|| {
    let wrap = ts.add(Tm::Lam(x, made));
    live_refused: Vec<String>,
    Load,
    LoadWithNoise,
    loop {
    match cut_at {
    match usable {
    of_the_body: Fields,
    of_the_body: Fields,
    of_the_type: Fields,
    of_the_type: Fields,
    OfTheSealedRegion,
    Op::Abandon,
    Op::BuildFalseBox,
    Op::BuildFalseLevel,
    Op::BuildHonest,
    Op::CloseOpenTerms,
    Op::CopyAndSubmitFalse,
    Op::CopyAndSubmitHonest,
    Op::Drop,
    Op::FromKeptRuns,
    Op::Junk,
    Op::JunkRuns,
    Op::KeepFalse,
    Op::KeepHonest,
    Op::Leak,
    Op::Load,
    Op::LoadWithNoise,
    Op::Open,
    Op::PrepareFalse,
    Op::PrepareHonest,
    Op::Seal,
    Op::Settle,
    Op::SubmitFalse,
    Op::SubmitHonest,
    Op::SubmitPrepared,
    Open,
    open: Option<u64>,
    other_panics: Vec<String>,
    out_of_order: u64,
    phrases.iter().any(|p| said.contains(p)) && !said.contains("KERNEL BUG")
    prepared: std::collections::VecDeque<PreparedItem>,
    PrepareFalse,
    PrepareHonest,
    previous: Option<Op>,
    Region(u64),
    runs: Option<Runs>,
    Seal,
    sealed: bool,
    sealed_refused: u64,
    sequences: u64,
    serial: u64,
    sessions: u64,
    sessions_left_unusable: Vec<String>,
    Settle,
    something_else_installed: Vec<String>,
    Stale,
    stale_accepted: Vec<String>,
    stale_and_out_of_order: u64,
    stale_refused: std::collections::BTreeMap<Op, u64>,
    std::thread::scope(|scope| {
    SubmitFalse,
    SubmitHonest,
    SubmitPrepared,
    tally.installed_afterward += g.defs().from(read).flatten().count() as u64;
    tally.sessions = 1;
    ty: TmId,
    ty: TmId,
    type Kind = (&'static str, fn(&Terms, Items) -> [TmId; 2]);
    unit: DataId,
    while at < sequence.len() && found.is_none() && cut_at.is_none() {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    });
    });
    };
    };
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, PartialEq, Eq)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
#[derive(Default)]
#[derive(Default, Debug)]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! and ill-typed twins of it, in the final tables or in the region, and seals, drops, copies, leaks,
//! Every short sequence of calls. This is the walk that first showed the misuse, on the API as it
//! is now. A caller builds a well-typed candidate definition
//! prepares, submits and loads in every order.
///
///
///   node over a run of the sealed region; no other call was refused for its handles;
/// - every call that showed a stale handle was refused, and so was every call that asked for a final
/// - no call panicked but to refuse such a handle or a call out of its order;
/// - no session was left unusable, and every trust report is clean.
/// - what was built was scratch with the region open, and final with it sealed or with none;
/// - whatever was installed is the honest candidate that the caller built;
/// [`walk`] on several threads, each with sessions of its own.
/// `parts`.
/// `{a : U → B; b : Type 1} = record {a = λx. B.mk x; b = idt {l}}`. It is well typed for `B = BU`
/// A candidate definition as it comes from [`candidate`]: its two roots, and the two field runs
/// A candidate's roots as a caller holds them, with where they were made.
/// A candidate's runs likewise.
/// A control on the oracle. It is silent on the honest candidate, and fires on three well-typed
/// A session holding [`Items`], in which many sequences are run one after another.
/// and `l = 0`, the HONEST candidate. Its two false twins differ from it in one id each: `B = BE`,
/// and so of its session.
/// definitions made of the candidate's own parts, installed here on purpose. They are what stale
/// empty `E`, and `idt {a} : Type (a + 1) = Type a`.
/// Every sequence of `depth` operations from `start` whose first two operations fall to `part` of
/// handles would get installed in the candidate's place if an id were issued twice.
/// How a sequence begins.
/// oracle after each. Returns how many calls that was, if not all.
/// Over every sequence of five calls (`ANTT_SCRATCH_WALK_DEPTH` sets another length), from a caller
/// Runs `sequence` in `fx`'s session as far as it can be written, judging every call and asking the
/// that holds nothing and from one that holds a dropped candidate:
/// that the walk cannot pass by doing nothing: a stale handle must have been shown in each way
/// The walk's oracle: every installed definition is the honest candidate that the caller built.
/// there is, and each door that can install the honest candidate must have.
/// This fails if a stale handle is ever read as something else. The last assertions are there so
/// This fails if the oracle compares less than it says.
/// under them, which are handles that a caller can keep as well.
/// What a call shows the kernel.
/// What a walk saw.
/// What the caller holds in the course of one sequence.
/// What the candidates are built from: `data U = tt`, `data BU = mk U`, `data BE = mk E` for an
/// Where a caller's handles were made: in the final tables, or in the region opened as number so
/// Whether `said` is one of the session's refusals of calls made out of their order.
/// whose constructor wants an `E`, and `l = 1`, which makes `b` a `Type 2`.
];
const OPS: [Op; 24] = [
enum Home {
enum Op {
enum Shown {
enum Start {
fn candidate(ts: &Terms, items: Items, boxed: DataId, l: u32) -> Built {
fn run(fx: &mut Fixture, start: Start, sequence: &[Op], tally: &mut Tally) -> Option<usize> {
fn says_the_calls_are_out_of_order(said: &str) -> bool {
fn the_oracle_fires_on_well_typed_definitions_that_are_not_the_honest_candidate() {
fn walk(start: Start, depth: usize, part: usize, parts: usize) -> Tally {
fn walk_on_threads(start: Start, depth: usize) -> Tally {
fn whatever_a_short_sequence_of_calls_installs_is_what_the_caller_built() {
impl Built {
impl Caller {
impl Fixture {
impl Op {
impl Oracle {
impl Tally {
struct Built {
struct Caller {
struct Candidate {
struct Fixture {
struct Items {
struct Oracle {
struct Runs {
struct Tally {
use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
use antt_terms::globals::PreparedItem;
use antt_terms::level::{Level, LevelParam};
use antt_terms::store::Limits;
use antt_terms::syntax::{
use antt_terms::{Globals, StackBudget};
use crate::common::*;
use std::any::Any;
use std::collections::HashMap;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
