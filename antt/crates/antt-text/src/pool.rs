





















































                        *in_hand = Some(t.index);
                        // the lock is held, before the guard is handed back
                        // the worker — and its arena's handles on the shared tables — goes while
                        break st;
                        drop(worker);
                        p.into_inner()
                        poisoned = true;
                        task = t;
                        ts.add(Tm::Type(ts.level(Level::constant(0)))),
                        ts.add(Tm::Type(ts.level(Level::constant(1)))),
                    (
                    )
                    .and_then(|l| l.take(me));
                    .as_mut()
                    .collect()
                    .filter(|&j| j < i)
                    .filter(|l| l.serial == serial)
                    .filter_map(|m| index.get(m).copied())
                    .iter()
                    .load
                    // an id at or past the item's own (only an API-built item can carry one) is
                    // not a dependency: the item's own check rejects it
                    break;
                    Err(p) => {
                    l.ready.insert(d);
                    l.threads_started += started;
                    let ts = g.terms();
                    None => {
                    Ok(st) => st,
                    Refusal::of(refused, over.expect("it has just checked")),
                    return None;
                    self.0.freed.notify_all();
                    self.0.wake.notify_all();
                    Some(t) => {
                    st.capacity = st.helpers.len();
                    st.helpers.push(h);
                    st.starting += 1;
                    started += 1;
                    unworded,
                    }
                    }
                    }
                "{limit_gib} GiB, {asked} asked for"
                (
                )
                *in_hand = None; // report() un-counts it, whatever else it does
                .all(|c| matches!(c, Checked::Admitted { .. }))
                .all(|c| matches!(c, Checked::Admitted { .. }))
                .all(|c| matches!(c, Checked::Admitted { .. }))
                .and_then(|l| l.take(&mut me).map(|t| (l.serial, t)));
                .as_mut()
                .as_mut()
                .as_ref()
                .checking,
                .expect("a thread takes an item only of the load in the pool")
                .expect("the caller's load stays until the caller takes it");
                .filter(|l| l.serial == serial)
                .iter()
                .iter()
                .iter()
                .load
                .load
                .lock()
                .name(format!("antt-check-{}", st.helpers.len() + 1))
                .shared
                .spawn(move || shared.helper());
                .stack_size(HELPER_STACK_BYTES)
                .state
                .unwrap_or_else(std::sync::PoisonError::into_inner);
                // (the serial cannot differ under this guard — the load leaves the pool only
                // once over, and this thread's item counted against that until the report above
                // — the filter is defensive)
                break st.load.take().expect("present");
                capacity: helpers,
                cost,
                dependents[j].push(i);
                Duration::from_micros(xorshift(&mut self.rng) % max_pause_micros)
                Err(_) => {
                error,
                got,
                helpers: Vec::new(),
                helpers_within(Some(limit_gib * GIB), asked),
                i
                if l.pending[d] == 0 && l.first_failed.is_none_or(|f| d < f) {
                if let Some(l) = st.load.as_mut() {
                if self.ready.is_empty() {
                if std::thread::panicking() {
                l.first_failed = Some(l.first_failed.map_or(i, |f| f.min(i)));
                l.pending[d] -= 1;
                l.running -= 1;
                let (ty, body) = {
                let (unworded, over) = (refused.is_unworded(), worker.last_check());
                let checked = task.run(&mut worker);
                let earned = (l.checked_micros / THREAD_START_MICROS) as usize;
                let i = *self.ready.iter().nth(k).expect("in range");
                let k = (xorshift(&mut self.rng) % self.ready.len() as u64) as usize;
                let mut st = self.lock();
                let next = st
                let started = self.start_helpers(st, worth);
                let worth = unserved.min(earned.saturating_sub(l.threads_started));
                load: None,
                loads: 0,
                match next {
                max_pause_micros, ..
                micros,
                None => self.sleep(st),
                Ok(h) => {
                p.mentions()
                PreparedItem::Def(g.prepare_definition(&format!("d{k}"), &[], ty, body))
                return;
                Schedule::Chaos { seed, .. } => seed | 1,
                Schedule::Fifo => 1,
                self.ready.remove(&i);
                self.report(&mut st, serial, checked);
                self.wake.notify_one();
                shutdown: false,
                sleeping: 0,
                Some((serial, first)) => self.stint(st, serial, first, stack, &mut me, &mut None),
                st = match self.shared.wake.wait(st) {
                st = shared.sleep(st);
                st = shared.stint(st, serial, first, stack, &mut me, &mut self.caller.in_hand);
                starting: 0,
                unworded,
                }
                }
                }
                }
                }
                }
                }
                };
                };
             only with an item in hand or under the lock, and every taken item was reported)",
             pool — join (or drop) that load's ticket first"
            "a thread still holds the load's Checking after the load is over (a handle is held \
            "pool: this thread is putting a load in while its own earlier load is still in the \
            &pool,
            &st.load
            (0, 7, 0),
            (1, 7, 0),
            (16, 2, 2),
            (16, 7, 3),
            (18, 7, 4),
            (5, 7, 0),
            (57, 63, 13),
            (6, 7, 1),
            (66, 63, 16),
            (8, 7, 1),
            (verdict, outcome.cost)
            );
            *me = Some(self.serial);
            .as_mut()
            .as_ref()
            .collect()
            .collect();
            .collect();
            .enumerate()
            .enumerate()
            .eq(load.checking.board().order().iter().copied()),
            .expect("a load leaves the pool only after every item taken of it is reported");
            .expect("the pool's state is poisoned: a thread panicked while scheduling")
            .expect("the pool's state is poisoned: a thread panicked while scheduling");
            .expect("the pool's state is poisoned: a thread panicked while scheduling");
            .filter(|l| l.serial == self.serial)
            .filter(|l| l.serial == serial)
            .freed
            .is_none_or(Load::over)
            .iter()
            .iter()
            .iter()
            .load
            .lock()
            .map(|(i, p)| (p.item(), i))
            .map(|(i, p)| {
            .map(|k| {
            .map(|p| p.as_ref().expect("untaken").item())
            .wait(st)
            .wait(st)
            .wake
            // a helper only panics on a poisoned lock, i.e. after another thread's panic, which
            // and every later one), so a load may have started one helper per that much checking
            // are dying, not reporting back, and waiting could be forever)
            // costs more in threads than its own checking time, a file that never has two items
            // it has already done, spent only when there is an unserved item. Thus no load ever
            // items nobody asleep or on the way can take: start helpers for them, if the pool may
            // let the helpers' checks in flight end (unless the lock is poisoned: then helpers
            // of process time to start and reap (and once started serves the rest of this load
            // parallel slack has all of them within its first millisecond; every later load finds
            // ready at once starts none, a tiny file at most one or two, and a file with real
            // still grow and the load has EARNED them — a thread costs about THREAD_START_MICROS
            // that thread has already reported
            // them asleep. No estimate of future work is involved.
            _ => Duration::ZERO,
            ahead.owner != std::thread::current().id(),
            assert!(Instant::now() < deadline, "no helper checked the load");
            assert_eq!(
            available,
            began: Instant::now(),
            checked
            checked
            checked
            Checked::Admitted { micros, .. } | Checked::Rejected { micros, .. } => *micros,
            Checked::Panicked(_) | Checked::NotChecked => 0,
            checked_micros: 0,
            checking,
            checking: Arc::new(checking),
            checking: Duration::from_micros(self.results.iter().map(|c| micros_of(c) as u64).sum()),
            critical_path: Duration::from_micros(longest.into_iter().max().unwrap_or(0) as u64),
            debug_assert_eq!(l.serial, serial);
            dependents,
            deps,
            drop(l.ready.split_off(&f));
            Err(p) => (p.into_inner(), true),
            Err(panic) => Checked::Panicked(panic),
            first_failed: None,
            fn drop(&mut self) {
            for &d in &l.dependents[index] {
            for &j in ds {
            for _ in 0..woken {
            freed: Condvar::new(),
            halted: false,
            if let Some(first) = l.take(&mut me) {
            if let Some(i) = self.in_hand {
            if st.shutdown {
            if unserved > 0 {
            in_hand: None,
            index,
            item: self.items[index].take().expect("an item is taken once"),
            items,
            items: items.into_iter().map(Some).collect(),
            l.checked_micros += micros;
            l.first_failed = Some(f);
            l.halted = true;
            let _ = h.join();
            let before = self.deps[i].iter().map(|&j| longest[j]).max().unwrap_or(0);
            let f = l.first_failed.map_or(index, |f| f.min(index));
            let first = st
            let l = st
            let mut st = self
            let mut task = first;
            let mut worker = handle.worker(stack);
            let outcome = worker.check(item);
            let shared = Arc::clone(self);
            let spawned = std::thread::Builder::new()
            let surplus = startable.saturating_sub(usize::from(takes_one));
            let unserved = (surplus - woken).saturating_sub(st.starting);
            let verdict = outcome.verdict.map_err(|refused| {
            let woken = surplus.min(st.sleeping);
            longest[i] = before + micros_of(&self.results[i]);
            loop {
            match spawned {
            Ok((Err((error, unworded)), cost)) => Checked::Rejected {
            Ok((Ok(()), cost)) => Checked::Admitted { micros, cost },
            Ok(st) => (st, false),
            owner: std::thread::current().id(),
            pause,
            pending: deps.iter().map(Vec::len).collect(),
            ready: (0..n).filter(|&i| deps[i].is_empty()).collect(),
            results: (0..n).map(|_| Checked::NotChecked).collect(),
            return None;
            rng: match schedule {
            running: 0,
            schedule,
            Schedule::Chaos {
            Schedule::Chaos { .. } => {
            Schedule::Fifo => self.ready.pop_first()?,
            Schedule::Fifo,
            self.start_helpers(st, 1);
            self.threads += 1;
            self.wake.notify_all();
            serial: 0, // set when the load enters the pool
            serial: None,
            shared,
            st = match first {
            st.load = None;
            st.shutdown = true;
            StackBudget::UNLIMITED,
            started,
            state: Mutex::new(State {
            std::mem::take(&mut st.helpers)
            std::thread::sleep(Duration::from_millis(1));
            std::thread::sleep(pause);
            threads: 0,
            threads: self.threads,
            threads_started: 0,
            wake: Condvar::new(),
            wall: self.began.elapsed(),
            while !poisoned && st.load.as_ref().is_some_and(|l| l.running > 0) {
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if l.over() {
            } else {
            } if max_pause_micros > 0 => {
            })
            })
            }),
            });
            },
            },
            };
         (`Globals::begin_checking`), in that order"
        "pool: the items given are not the items this `Checking` was begun with \
        (0..n)
        (checking, self.results, stats)
        (index, checked)
        (index, checked): (usize, Checked),
        );
        );
        );
        );
        );
        );
        );
        *in_hand = Some(first.index);
        ..load
        // (this process's own limit, if it has one, is what a pool goes by)
        // `ready` never holds an item at or past the first failure: such an item will not start,
        // ASLEEP would never touch it. Wake them all on the way out, so that nobody outlives a
        // backward, so one forward pass suffices)
        // being put in. The one started is not charged to the load (`threads_started`): it is
        // critical path: longest chain of checking time along dependency edges (deps point
        // dead pool waiting for it.
        // dependency edges within this load (anything else an item mentions is already published)
        // If this thread dies (a panic while scheduling — a bug here; a check's panic is caught),
        // lock only while it checks an item, and no item of any load is in hand while a load is
        // no helper asleep and none on its way means the pool HAS no thread: a helper is off the
        // not panic again (that would abort, losing the first panic's report)
        // now or later, whatever else is admitted
        // poison-tolerant: a pool dropped while its owner unwinds from a scheduling panic must
        // probes it (the calling thread's budget travels with the load instead)
        // the caller checked nothing: every thread that took an item is a helper
        // the determinism test wants every thread in play from the first item
        // the end of this function, under the lock: nowhere else
        // the handle is taken here, under the lock and with `first` in hand, and given up at
        // the lock is poisoned and every thread that next touches it fails loudly; but a thread
        // the worker `run`'s caller would have been, not one the load's checking has to earn.
        // this thread's own stack budget, measured here in its first frame: every item it checks
        /// (printed on the thread that checked, before its next check)
        /// `antt_terms::Error::is_unworded`
        ] {
        asked.min(limit.saturating_sub(TAKEN_AT_START) / 4 / HELPER_STACK_BYTES)
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(!ticket.is_over(), "nobody is there to check it");
        assert!((0..8).all(|k| g.lookup(&format!("d{k}")).is_some()));
        assert!(pool.started() >= 1 && (1..=pool.started()).contains(&stats.threads));
        assert_eq!((stats.threads, pool.started()), (1, 0));
        assert_eq!(g.finish_checking(checking), 4);
        assert_eq!(g.finish_checking(checking), 64);
        assert_eq!(g.finish_checking(checking), 8);
        assert_eq!(HELPER_STACK_BYTES, GIB);
        assert_eq!(helpers_within(None, 63), 63);
        assert_eq!(Pool::new(5).helpers(), here);
        began: Instant::now(),
        caller: Caller {
        const GIB: usize = 1 << 30;
        cost: TaskCost,
        drop(handle); // locked
        drop(st);
        drop(st);
        drop(st);
        drop(submit(&pool, checking, items, Schedule::Fifo));
        error: Refusal,
        first: Task,
        for (i, ds) in deps.iter().enumerate() {
        for (limit_gib, asked, got) in [
        for _ in 0..n.min(st.capacity.saturating_sub(st.helpers.len())) {
        for h in helpers {
        for i in 0..n {
        g.begin_checking(&refs)
        if !pause.is_zero() {
        if *me != Some(self.serial) {
        if l.over() || l.halted || matches!(l.schedule, Schedule::Chaos { .. }) {
        if l.startable() > 0 && st.sleeping == 0 && st.starting == 0 {
        if let Checked::Admitted { micros, .. } | Checked::Rejected { micros, .. } = &checked {
        if let Some(l) = st.load.as_mut().filter(|l| l.serial == serial) {
        if matches!(checked, Checked::Admitted { .. }) {
        if self.halted {
        if self.halted { 0 } else { self.ready.len() }
        impl Drop for WakeAllOnPanic<'_> {
        in_hand: &mut Option<usize>,
        l.results[index] = checked;
        l.running -= 1;
        let (checking, checked, _) = run(
        let (checking, checked, stats) = ticket.join(StackBudget::UNLIMITED);
        let (checking, checked, stats) = ticket.join(StackBudget::UNLIMITED);
        let (mut st, mut poisoned) = match self.shared.state.lock() {
        let (started, available) = (st.helpers.len(), st.capacity + 1);
        let _wake = WakeAllOnPanic(self);
        let all = st.capacity;
        let checked = match outcome {
        let checking = Arc::into_inner(self.checking).expect(
        let checking = begin(&mut g, &items);
        let checking = begin(&mut g, &items);
        let checking = begin(&mut g, &items);
        let checking = begin(&mut lost, &items);
        let deadline = Instant::now() + Duration::from_secs(30);
        let deps: Vec<Vec<usize>> = items
        let handle = Arc::clone(
        let helpers = helpers.min(data_limit().map_or(usize::MAX, room));
        let helpers = helpers_within(antt_terms::address_space_limit(), helpers);
        let helpers = {
        let here = helpers_within(antt_terms::address_space_limit(), 5);
        let index = match self.schedule {
        let index: Map<ItemRef, usize> = items
        let items = wide_load(&mut g, 4);
        let items = wide_load(&mut g, 64);
        let items = wide_load(&mut g, 8);
        let items = wide_load(&mut lost, 16);
        let l = st
        let load = loop {
        let micros = t0.elapsed().as_micros();
        let micros_of = |c: &Checked| match c {
        let mut dependents: Vec<Vec<usize>> = vec![Vec::new(); n];
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let mut longest: Vec<u128> = vec![0; n];
        let mut lost = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let mut me = None;
        let mut me = None; // the serial of the load this thread last took an item of
        let mut st = self.lock();
        let mut started = 0;
        let n = items.len();
        let n = self.results.len();
        let n = std::thread::available_parallelism().map_or(1, |n| n.get());
        let outcome = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let pause = match self.schedule {
        let pool = Pool::new(0);
        let pool = Pool::new(1);
        let pool = Pool::new(2);
        let refs: Vec<&PreparedItem> = items.iter().collect();
        let room = |data: usize| data.saturating_sub(KEPT_OF_DATA) / HELPER_STACK_BYTES;
        let serial = self.serial;
        let shared = Arc::new(Shared {
        let shared = self.shared;
        let Some(l) = st.load.as_ref() else { return };
        let Some(l) = st.load.as_ref() else { return };
        let Some(serial) = self.serial else { return };
        let st = self.caller.shared.lock();
        let st = self.caller.shared.lock();
        let st = {
        let stack = StackBudget::at_thread_entry(HELPER_STACK_BYTES);
        let startable = l.startable();
        let stats = Stats {
        let t0 = Instant::now();
        let Task { index, item, pause } = self;
        let ticket = submit(&pool, checking, items, Schedule::Fifo);
        let ticket = submit(&pool, checking, items, Schedule::Fifo);
        Load {
        load.finish(started, available)
        load.items
        loop {
        me: &mut Option<u64>,
        micros: u128,
        mut self,
        mut st: MutexGuard<'p, State>,
        Pool { shared }
        Pool::new(n.min(MAX_DEFAULT_THREADS) - 1)
        self.caller.serial = None; // the load is out of the pool: nothing for the guard to do
        self.rouse(st, false);
        self.rouse(st, true);
        self.running += 1;
        self.running == 0 && self.startable() == 0
        self.shared.freed.notify_all();
        self.shared.lock().capacity
        self.shared.lock().helpers.len()
        self.shared.wake.notify_all();
        self.shared.wake.notify_all();
        self.state
        self.work(st, stack)
        self: &'a Arc<Self>,
        self: &Arc<Self>,
        serial,
        serial: 0,
        serial: u64,
        serial: u64,
        shared,
        shared.freed.notify_all(); // a caller of another session may be waiting to begin its load
        shared.rouse(&mut st, true);
        shared.rouse_absent(&mut st);
        shared.start_helpers(&mut st, all);
        Some(Task {
        st
        st
        st = self
        st = shared
        st.load
        st.sleeping += 1;
        st.sleeping -= 1;
        st.starting -= 1; // arrived: from here on this thread is running or counted asleep
        st: &mut MutexGuard<'_, State>,
        st: MutexGuard<'a, State>,
        stack: StackBudget,
        stack: StackBudget,
        started
        struct WakeAllOnPanic<'a>(&'a Shared);
        unworded: bool,
        while !ticket.is_over() {
        write!(f, "Pool({} helpers)", self.helpers())
        }
        }
        }
        }
        }
        }
        }
        }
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
        }));
        });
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
    #[default]
    #[test]
    #[test]
    #[test]
    #[test]
    (ticket, st)
    ) -> (Checking, Vec<Checked>, Stats) {
    ) -> MutexGuard<'a, State> {
    ) {
    );
    *s = x;
    // and worked under ONE hold of the lock, sleepers roused only for the items beyond that one
    // Fates are reported in the order of `items` and installed in the board's. (Asked before the
    // lock is taken: a panic under it would poison the pool for every other session.)
    // made before the lock is taken so that, dropped after the guard, its `Drop` can take it
    // the caller takes the first item before any other thread has stirred: the load is put in
    //! `antt/tests/parallel_oracle.rs`, and `tests.rs` cover `run` itself).
    //! `submit` / `Ticket::join` against `run`'s contract (the corpus-wide determinism oracle,
    /// (`started`: helper threads the pool has by now; `available`: its capacity plus the
    /// (cgroup-aware), capped at `MAX_DEFAULT_THREADS` threads in all: the command line's default.
    /// `n` independent definitions `dₖ : Type 1 = Type 0`, prepared in order.
    /// `Pool::new` with room for one helper fewer than the parallelism available to the process
    /// `running`, and never to be reported.
    /// A helper thread's whole life: take an item of the current load when there is one to
    /// a pool goes by the process's own limit: `crates/antt/tests/cli_address_space_limit.rs`.)
    /// A pool of up to `helpers` threads (each with the kernel's stack). None exists yet: they
    /// A RANDOM ready item, a pause of up to `max_pause_micros` before checking it, and every sleeper
    /// A STINT: the calling thread has just taken `first` of load `serial` under `st`. It takes a
    /// a submitted load was over before its join), out of `available` (the pool's capacity and
    /// A ticket dropped unjoined (its holder unwinding) takes the load out of the pool, so the
    /// address-space limit, or if the system refused one), and how many it has started so far.
    /// Admitted (published into the board), in this many microseconds of checking, its task
    /// After a load was put in by [`submit`], its caller absent: rouse as [`Shared::rouse`]
    /// After the current load's ready set changed: wake as many sleepers as there are ready
    /// and checks `first` and every further item of that load it can take straight after
    /// are speed, not meaning.
    /// are started when a load has more items ready than threads to take them and has checked
    /// at all — nobody was asleep to wake, nobody is on the way — start ONE helper for it if the
    /// be: they are started when a load has more items ready than threads to take them and has
    /// becomes the item's fate rather than the thread's.
    /// Block on `wake`, counted among the sleepers while blocked.
    /// caller does, so that a load nobody else has touched is checked here, lowest ready item
    /// calling thread).
    /// Check the item away from the lock with the thread's `worker`, catching a panic so that it
    /// Dependencies not yet admitted, per item.
    /// Dependency edges within the load (anything else an item mentions was admitted before the
    /// does for a thread that takes nothing itself, and if that leaves the load with no thread
    /// done the checking to pay for them (`Shared::rouse`), so a process whose files never do pays for none.
    /// Each item until a thread takes it.
    /// enough to pay for them (`THREAD_START_MICROS`), and kept, asleep between loads, until the pool
    /// first (file order, under [`Schedule::Fifo`]) — and
    /// for it although the load has earned none — and the join then finds nothing left to do.
    /// From the load entering the pool (after any other session's load ahead of it) to its being
    /// handle on the load's `Checking`, makes itself a [`Worker`] (its own task arena)
    /// having taken what `cost` says (`antt_terms::globals::CheckOutcome`).
    /// Helper threads started so far (joined when the pool is dropped), and how many there may
    /// Helper threads the pool had started by the end of the load, out of `available - 1` it
    /// Helper threads this load has started (the pool's earlier ones cost it nothing).
    /// Helpers started that have not yet reached the lock for the first time: counted as takers
    /// helpers, and a caller with nothing to take, sleep here (counted in `State::sleeping`).
    /// How many helper threads this pool may run (started on demand; fewer than asked for under an
    /// How many items may be started now (`ready` holds none at or past a failure; `report`).
    /// in hand (counted in `running`) or holds the lock — so whoever observes the load over
    /// instead of sleeping through to the next one —, take it out of the pool, total up.
    /// is dropped. `Pool::new(0)` never starts one: loads
    /// it took from, for counting the threads a load used.
    /// items beyond the one the calling thread is about to take itself (`takes_one`), or all
    /// Items taken and not yet reported back.
    /// Items whose dependencies are all admitted, that no thread has taken, and that may still
    /// itself when it asks for a thread (`Shared::rouse`).
    /// load began): per item, the earlier items it mentions / the later items mentioning it.
    /// Loads begun so far: the next load's serial.
    /// lower bound on Phase B's wall however many threads there are.
    /// may start (`available` counts the calling thread too).
    /// more of its own work first; never needed for correctness.
    /// Never started: an item before it failed, or one it depends on did.
    /// Nothing running and nothing startable: nothing more can happen to this load.
    /// of them when the load just ended (its caller may be asleep), when it is halted, or under
    /// on their way, so that a burst of reports does not start a thread per report.
    /// over — the same loop a helper runs, except that this thread leaves when the load ends
    /// own sleeps here (uncounted, so a wake-up meant for a helper never lands on it).
    /// place the module's invariant is kept: a handle is out only while its holder has an item
    /// pool goes on serving: the next load runs.
    /// pool may grow, earned or not: it stands in for the caller that `run` would have had
    /// Record what became of an item and what it makes ready; wake whoever that concerns.
    /// refuses (a process or memory-map limit) lowers the capacity instead of failing: helpers
    /// repeatable (the interleaving, of course, is not).
    /// reporting the previous one, away from the lock; when a take finds nothing, the worker and
    /// run on their caller alone, in file order. Under an address-space limit the pool is no larger
    /// runs from the submit to here). `stack` is the calling thread's stack budget.
    /// Signaled when a load leaves the pool: a caller of another session waiting to begin its
    /// Signaled when the current load's ready set changes, when it ends, and at shutdown:
    /// start (below the first failure so far).
    /// Start up to `n` more helper threads, within the pool's capacity. A thread the system
    /// start): a join now would not check anything itself. For a driver deciding whether to do
    /// Summed over items: time inside the kernel's check.
    /// surplus ready items. How files are checked.
    /// Take an item to check, if one may start. `me` is the taking thread's note of the last load
    /// take the kernel's state back, with each item's fate and the phase's numbers (`wall`
    /// take, check it away from the lock, report back; otherwise sleep. Ends at shutdown.
    /// taken out: the end of [`run`], or of [`Ticket::join`] — for a submitted load, its caller's
    /// than [`helpers_within`] allows, and under a limit on data it leaves [`KEPT_OF_DATA`].
    /// than a helper — any thread will do — and one sent when every sleeper is already on its
    /// the 2 GiB taken at the start, whatever was asked for; with no limit, what was asked for. (That
    /// The caller left without finishing (it is unwinding): nothing more starts.
    /// the calling thread).
    /// the calling thread: the sequential load.
    /// the chaos schedule. A `notify_one` may land on the load's own caller rather
    /// The check panicked (a kernel bug); re-raised by the caller if it decides the load.
    /// The common second half of [`run`] and [`Ticket::join`]: under `st`, work until the load is
    /// the handle are dropped WITH THE LOCK STILL HELD and the guard is returned. This is the one
    /// the item it holds for its unwind guard ([`Caller`]); helpers pass a scratch one.
    /// The item this thread has taken and not reported, if it unwinds meanwhile: counted in
    /// The load being checked, if any. One at a time: a second caller waits for it to end.
    /// The load is over and out of the pool: take the kernel's state back and total up
    /// The longest chain of checking times along dependency edges among the checked items: a
    /// The lowest index that failed so far (rejected or panicked): nothing at or above it starts.
    /// The LOWEST ready item (with no helpers: exactly file order); sleepers woken only for
    /// The summed check time of the items reported so far: what the load has to show for
    /// the thread that put the load in — never one to wait for it to leave (`enqueue`)
    /// thread that made items ready takes one itself, and the end of a load is a `notify_all`.
    /// Threads blocked on `wake`: helpers between and during loads, a caller with nothing to take.
    /// Threads that checked at least one item of the load (the calling thread among them, unless
    /// Threads that have taken an item of this load.
    /// time away included.
    /// Under an address-space limit the helpers' stacks take at most a quarter of what it leaves beyond
    /// under the lock holds the only handle (`Load::finish`). `in_hand` is the caller's note of
    /// way costs nothing; what the rule guarantees is progress, not an exact head-count: the
    /// Whether every item of the load has met its fate (nothing running, nothing left to
    /// With helpers a submitted load is checked while its caller is away — one thread is started
    /// With no helpers a submitted load waits, whole, for its join, which checks every item on
    /// woken whenever anything changes — for the determinism test; `seed` makes the choices
    /// Work the load to its end on the calling thread — taking items exactly as [`run`]'s
    /// working. (A pool of no helpers starts none; the load waits for its join.)
    addresses.into_iter().chain(data_limit()).min()
    Admitted { micros: u128, cost: TaskCost },
    assert!(
    began: Instant,
    caller: Caller<'p>,
    caller_works: bool,
    capacity: usize,
    Chaos { seed: u64, max_pause_micros: u64 },
    checked_micros: u128,
    checking: Arc<Checking>,
    checking: Checking,
    checking: Checking,
    checking: Checking,
    data.split_whitespace().next()?.parse().ok()
    dependents: Vec<Vec<usize>>,
    deps: Vec<Vec<usize>>,
    drop(st);
    Fifo,
    first_failed: Option<usize>,
    fn a_dropped_ticket_frees_the_pool() {
    fn a_submitted_load_is_checked_while_its_caller_is_away() {
    fn begin(g: &mut Globals, items: &[PreparedItem]) -> Checking {
    fn drop(&mut self) {
    fn drop(&mut self) {
    fn finish(self, started: usize, available: usize) -> (Checking, Vec<Checked>, Stats) {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn helper(self: &Arc<Self>) {
    fn helpers_stacks_fit_a_quarter_of_an_address_space_limit() {
    fn lock(&self) -> MutexGuard<'_, State> {
    fn new(checking: Checking, items: Vec<PreparedItem>, schedule: Schedule) -> Load {
    fn over(&self) -> bool {
    fn report(
    fn rouse(self: &Arc<Self>, st: &mut State, takes_one: bool) {
    fn rouse_absent(self: &Arc<Self>, st: &mut State) {
    fn run(self, worker: &mut Worker<'_>) -> (usize, Checked) {
    fn sleep<'a>(&'a self, mut st: MutexGuard<'a, State>) -> MutexGuard<'a, State> {
    fn start_helpers(self: &Arc<Self>, st: &mut State, n: usize) -> usize {
    fn startable(&self) -> usize {
    fn stint<'a>(
    fn submit_then_join_on_a_pool_of_none_is_the_sequential_load() {
    fn take(&mut self, me: &mut Option<u64>) -> Option<Task> {
    fn wide_load(g: &mut Globals, n: usize) -> Vec<PreparedItem> {
    fn work(
    freed: Condvar,
    halted: bool,
    helpers: Vec<std::thread::JoinHandle<()>>,
    if caller_works {
    if matches!(schedule, Schedule::Chaos { .. }) {
    in_hand: Option<usize>,
    index: usize,
    item: PreparedItem,
    items: Vec<Option<PreparedItem>>,
    items: Vec<PreparedItem>,
    items: Vec<PreparedItem>,
    items: Vec<PreparedItem>,
    let (ticket, st) = enqueue(pool, checking, items, schedule, false);
    let (ticket, st) = enqueue(pool, checking, items, schedule, true);
    let addresses = antt_terms::address_space_limit();
    let data = (limits.lines()).find_map(|it| it.strip_prefix("Max data size"))?;
    let limits = std::fs::read_to_string("/proc/self/limits").ok()?;
    let load = Load::new(checking, items, schedule);
    let mut st = shared.lock();
    let mut ticket = Ticket {
    let mut x = *s;
    let serial = st.loads;
    let shared = &pool.shared;
    limit.map_or(asked, |limit| {
    load: Option<Load>,
    loads: u64,
    NotChecked,
    owner: std::thread::ThreadId,
    Panicked(Box<dyn std::any::Any + Send + 'static>),
    pause: Duration,
    pending: Vec<usize>,
    pool: &'p Pool,
    pool: &Pool,
    pool: &Pool,
    pub available: usize,
    pub checking: Duration,
    pub critical_path: Duration,
    pub fn default_parallel() -> Pool {
    pub fn helpers(&self) -> usize {
    pub fn is_over(&self) -> bool {
    pub fn join(self, stack: StackBudget) -> (Checking, Vec<Checked>, Stats) {
    pub fn new(helpers: usize) -> Pool {
    pub fn started(&self) -> usize {
    pub started: usize,
    pub threads: usize,
    pub wall: Duration,
    ready: BTreeSet<usize>,
    Rejected {
    results: Vec<Checked>,
    rng: u64,
    running: usize,
    schedule: Schedule,
    schedule: Schedule,
    schedule: Schedule,
    schedule: Schedule,
    serial: Option<u64>,
    serial: u64,
    serial: u64,
    shared: &'p Arc<Shared>,
    shared: &'p Shared,
    shared: Arc<Shared>,
    shutdown: bool,
    sleeping: usize,
    st.load = Some(Load {
    st.loads += 1;
    stack: StackBudget,
    starting: usize,
    state: Mutex<State>,
    threads: usize,
    threads_started: usize,
    ticket
    ticket.caller.serial = Some(serial);
    ticket.serial = serial;
    ticket.work(st, stack)
    use antt_terms::Globals;
    use antt_terms::level::Level;
    use antt_terms::syntax::Tm;
    use crate::tests::judged;
    use super::*;
    wake: Condvar,
    while let Some(ahead) = st.load.as_ref() {
    x
    x ^= x << 13;
    x ^= x << 17;
    x ^= x >> 7;
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    });
    },
    };
#[cfg(test)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
#[derive(Clone, Debug, Default)]
#[derive(Debug)]
#[must_use = "a submitted load must be joined: its Checking comes back only through Ticket::join"]
) -> (Checking, Vec<Checked>, Stats) {
) -> (Ticket<'p>, MutexGuard<'p, State>) {
) -> Ticket<'_> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//! (the surface session is to elaborate the next declaration group during this one's admission)
//! `docs/parallelism.md`, stage two, has the numbers.)
//! `run`'s, for `run`'s reason — only who checks an item, and when, differs.
//! `Worker` (its own task arena over the session's shared arena), checks that item and every further
//! a new helper, within the pool's size, when nobody is asleep to take it and the load's checking so far pays
//! A thread that takes an item of a load takes a handle on it and makes itself a kernel
//! admitted. The kernel never waits; all waiting is here, on the pool's one mutex.
//! also hold the board's and the shared tables' headers, which every thread reads;
//! arena are per thread and per such run of consecutive items — a *stint* — not per item, by
//! borrowed data crossing threads, which is what lets the threads outlive the load. (Handle and
//! checked. [`submit`] puts a load in the pool and returns at once with a [`Ticket`]; the
//! every idle thread woken at every step.
//! for it), so a file whose items form a chain — or any file that never has two items ready at
//! from the first item: the core text front end's way, a file's items all prepared before any is
//! function from a prepared item to its verdict that publishes what it admits into
//! function runs. The outcome of the LOAD is defined as the sequential one: the first rejected
//! handed to it, one load at a time; nothing about it is global (it is a value the caller threads
//! helpers (woken for it, or one started, there and then — the calling thread being absent, the
//! helpers is the kernel's `Checking` (the tables, the shared arena, the board) behind an `Arc`.
//! item fails, no item after it is started (items before it still are — one of them may turn out
//! item in file order is the error and nothing after it counts, whatever was checked. So once an
//! item in hand or holds the lock, and when the load is over the calling thread provably holds
//! items ready at once never starts one, and one that checks many files pays for them once. The thread that calls [`run`] is always one of the workers: it
//! load has no one else) check it meanwhile, and [`Ticket::join`] later has the calling
//! lock — the moment a take finds nothing for it. So a handle is out only while its holder has an
//! measurement: taken per item their reference counts are atomic writes to cache lines that
//! of a load checked on a [`Pool`] of worker threads through the kernel's `Worker::check` — a pure
//! on which thread. A verdict is a function of the item, the arena as published and the items it can
//! once — is checked by the calling thread alone and never pays for a wake-up or a thread. What a load shares with the
//! one it can take of the same load with them, and lets go of both — still holding the pool's
//! over when nothing is running and nothing is ready. [`Schedule::Chaos`] exists to test exactly
//! read (its bound, `published.rs`), all fixed before Phase B; the schedule only decides when that
//! second half of `run` does: a driver that has something better to do while a load is checked
//! sequential checker. Helpers SLEEP until there is more ready work than busy threads: a thread
//! submits, works, joins.
//! takes the first item before any other thread has stirred, and a pool of no helpers is the
//! that makes items ready takes one itself and wakes one sleeper per item beyond that (starting
//! the calling thread, lowest ready first: the sequential checker again. The verdicts either way are
//! the load's board — under one rule: an item STARTS when every item it mentions has been
//! the one tuned constant here) — and kept, so a process whose files never have two costly
//! the only one and takes the `Checking` back out for the session to install — no `unsafe`, no
//! The parallel checker's driver (`docs/parallelism.md`, stage two, Phase B): the prepared items
//! The threads. A [`Pool`] is made once per process and serves every load of every session
//! this claim: a random ready item instead of the lowest, a random pause before each check, and
//! thread work whatever is left of it to its end and take the `Checking` back, exactly as the
//! threads to take them and has done enough checking to pay for one (`THREAD_START_MICROS`,
//! through, `Session::load_on`). Its threads are started on demand — when a load has more items ready than
//! to be the real first error), an item whose dependency failed is never ready, and the load is
//! Two ways in. [`run`] checks a load and returns when it is over, the calling thread working
//! What is decided here and why it cannot change a verdict: the ORDER items are checked in, and
//! With a pool of no helpers nothing happens until the join and the join checks every item on
/// ([`run`]); without, for all of them, making sure of one thread whatever the load has earned
/// ([`submit`]). Returns the caller's ticket and the guard the load was put in under.
/// [`submit`];
/// `ulimit -v`, a sandbox) may have: those whose stacks, [`HELPER_STACK_BYTES`] of reserved address
/// A helper thread's stack: the kernel's, reserved — and the size its stack budget is taken for.
/// A load [`submit`]ted and not yet joined. Join it: dropping it unjoined takes the load out of
/// A xorshift step: the chaos schedule's only randomness (no dependency, repeatable by seed).
/// absent caller; a pool keeps its threads, so a driver submitting load after load pays for it
/// address space there was, and the next allocation of the heap or of a task's tables fails: the
/// and about a tenth of a millisecond of process time to start and reap.
/// and the 1 GiB the memory allocator asks for at start-up.
/// another thread), waits for it to end first. `stack` is the CALLING thread's stack budget, probed
/// anything else panics. Returns `checking` (for `Globals::finish_checking`), each item's fate in
/// arena (a quarter of the limit) and the heap. Helpers are speed, not meaning: fewer of them
/// bookkeeping over item indices (file order).
/// by the items this thread checks itself; each helper probes its own.
/// calling thread and takes the `Checking` back. With a pool of no helpers the load simply waits
/// change no verdict. (Per pool: a process that holds two has twice as many.)
/// Check `items` through `checking` on `pool` and the calling thread, under `schedule`. `items`
/// current stint ([`Shared::stint`]).
/// drops its [`Ticket`] unjoined (its own unwinding, between submit and join), the load must
/// for the join. If another load is in the pool, waits until that one has LEFT it — been joined,
/// grows steeply with contention), 8 is best or near it on files of a hundred to a thousand items, and each thread costs memory
/// guessed (`docs/parallelism.md`): on a 48-core machine the checking phase
/// helpers check it meanwhile — sleepers are woken for its ready items, or, if the pool has no
/// it puts another load in the same pool — it would wait for itself; that panics instead. The
/// it unwinds out of [`run`] or [`Ticket::join`] (a panic outside any check — a bug here), or
/// it was begun on unable to finish the load — right only while unwinding.
/// it: with `caller_works`, for the ready items beyond the one the caller is about to take
/// load may start one helper per this much checking it has done (`Shared::rouse`) — the one
/// must be the items `checking` was begun with (`Globals::begin_checking`), in that order:
/// Of `asked` helper threads, how many a process under the address-space limit `limit` (bytes;
/// of realistic files is fastest at 8–16 threads and SLOWER beyond (the items' summed check time
/// on checking items nobody will install.
/// once, and the load is not charged for it) — and [`Ticket::join`] later finishes it on the
/// One item, taken: what a thread checks next, away from the lock, with the [`Worker`] of its
/// or its ticket dropped — as [`run`] waits; so a thread must join (or drop) its own ticket before
/// Phase B's numbers, for `--timings`.
/// process aborts, or an item is refused for want of memory. The rest is for the session's
/// Put a load in the pool (waiting out any other session's load first) and rouse threads for
/// Put a load in the pool WITHOUT the calling thread taking part yet, and return: the pool's
/// reap at exit on a 48-core machine, twice that on a loaded small one. A
/// refuses only lowers the pool's capacity, but by then the threads before it have taken all the
/// see the module documentation. Dropping the pool stops and joins its threads.
/// space each, fit a QUARTER of what the limit leaves beyond [`TAKEN_AT_START`]. A thread the system
/// still leave the pool, or every later load would wait for it forever and the helpers would go
/// that order, and the phase's numbers. If another load is running on `pool` (another session,
/// The address space a process of antt's holds before any work is done: the working thread's stack
/// The calling thread's stake in the pool's state while its load (`serial`) is in the pool: if
/// The lesser of the process's limits on address space (`ulimit -v`) and on data (`ulimit -d`), in bytes. A thread's stack counts whole against both.
/// The most threads [`Pool::default_parallel`] uses, calling thread included. Measured, not
/// the pool (after the checks in flight end) and loses its `Checking`, which leaves the session
/// The scheduling state of one load. Everything the kernel needs is in `checking`; the rest is
/// thread at all and may have one, ONE is started for it unconditionally (it stands in for the
/// tuned constant in this file.
/// verdicts are [`run`]'s: the schedule only decides which thread checks an item and when. So is
/// what `items` must be.
/// What became of one item in Phase B.
/// What helpers' stacks leave of a limit on data: for the working thread's stack, the term arena and the heap.
/// What starting a helper thread costs, near enough: ≈35 µs to create and ≈35 µs to wake and
/// Which ready item a free thread takes, and how eagerly sleepers are woken.
/// Worker threads for Phase B, started on demand and reused for every load handed to [`run`] or
const HELPER_STACK_BYTES: usize = antt_terms::STACK_BYTES;
const KEPT_OF_DATA: usize = 8 << 30;
const TAKEN_AT_START: usize = antt_terms::STACK_BYTES + (1 << 30);
const THREAD_START_MICROS: u128 = 100;
fn data_limit() -> Option<usize> {
fn enqueue<'p>(
fn helpers_within(limit: Option<usize>, asked: usize) -> usize {
fn xorshift(s: &mut u64) -> u64 {
impl Drop for Caller<'_> {
impl Drop for Pool {
impl Load {
impl Pool {
impl Shared {
impl std::fmt::Debug for Pool {
impl Task {
impl<'p> Ticket<'p> {
mod tests {
pub const MAX_DEFAULT_THREADS: usize = 8;
pub enum Checked {
pub enum Schedule {
pub fn limit_on_stacks() -> Option<usize> {
pub fn run(
pub fn submit(
pub struct Pool {
pub struct Stats {
pub struct Ticket<'p> {
struct Caller<'p> {
struct Load {
struct Shared {
struct State {
struct Task {
use antt_terms::globals::{Checking, ItemRef, PreparedItem, TaskCost, Worker};
use antt_terms::StackBudget;
use crate::hashed::Map;
use crate::refusal::Refusal;
use std::collections::BTreeSet;
use std::sync::{Arc, Condvar, Mutex, MutexGuard};
use std::time::{Duration, Instant};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
