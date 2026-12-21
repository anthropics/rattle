// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The parallel checker's driver (`docs/parallelism.md`, stage two, Phase B): the prepared items
//! of a load checked on a [`Pool`] of worker threads through the kernel's `Worker::check` — a pure
//! function from a prepared item to its verdict that publishes what it admits into
//! the load's board — under one rule: an item STARTS when every item it mentions has been
//! admitted. The kernel never waits; all waiting is here, on the pool's one mutex.
//!
//! What is decided here and why it cannot change a verdict: the ORDER items are checked in, and
//! on which thread. A verdict is a function of the item, the arena as published and the items it can
//! read (its bound, `published.rs`), all fixed before Phase B; the schedule only decides when that
//! function runs. The outcome of the LOAD is defined as the sequential one: the first rejected
//! item in file order is the error and nothing after it counts, whatever was checked. So once an
//! item fails, no item after it is started (items before it still are — one of them may turn out
//! to be the real first error), an item whose dependency failed is never ready, and the load is
//! over when nothing is running and nothing is ready. [`Schedule::Chaos`] exists to test exactly
//! this claim: a random ready item instead of the lowest, a random pause before each check, and
//! every idle thread woken at every step.
//!
//! The threads. A [`Pool`] is made once per process and serves every load of every session
//! handed to it, one load at a time; nothing about it is global (it is a value the caller threads
//! through, `Session::load_on`). Its threads are started on demand — when a load has more items ready than
//! threads to take them and has done enough checking to pay for one (`THREAD_START_MICROS`,
//! the one tuned constant here) — and kept, so a process whose files never have two costly
//! items ready at once never starts one, and one that checks many files pays for them once. The thread that calls [`run`] is always one of the workers: it
//! takes the first item before any other thread has stirred, and a pool of no helpers is the
//! sequential checker. Helpers SLEEP until there is more ready work than busy threads: a thread
//! that makes items ready takes one itself and wakes one sleeper per item beyond that (starting
//! a new helper, within the pool's size, when nobody is asleep to take it and the load's checking so far pays
//! for it), so a file whose items form a chain — or any file that never has two items ready at
//! once — is checked by the calling thread alone and never pays for a wake-up or a thread. What a load shares with the
//! helpers is the kernel's `Checking` (the tables, the shared arena, the board) behind an `Arc`.
//! A thread that takes an item of a load takes a handle on it and makes itself a kernel
//! `Worker` (its own task arena over the session's shared arena), checks that item and every further
//! one it can take of the same load with them, and lets go of both — still holding the pool's
//! lock — the moment a take finds nothing for it. So a handle is out only while its holder has an
//! item in hand or holds the lock, and when the load is over the calling thread provably holds
//! the only one and takes the `Checking` back out for the session to install — no `unsafe`, no
//! borrowed data crossing threads, which is what lets the threads outlive the load. (Handle and
//! arena are per thread and per such run of consecutive items — a *stint* — not per item, by
//! measurement: taken per item their reference counts are atomic writes to cache lines that
//! also hold the board's and the shared tables' headers, which every thread reads;
//! `docs/parallelism.md`, stage two, has the numbers.)
//!
//! Two ways in. [`run`] checks a load and returns when it is over, the calling thread working
//! from the first item: the core text front end's way, a file's items all prepared before any is
//! checked. [`submit`] puts a load in the pool and returns at once with a [`Ticket`]; the
//! helpers (woken for it, or one started, there and then — the calling thread being absent, the
//! load has no one else) check it meanwhile, and [`Ticket::join`] later has the calling
//! thread work whatever is left of it to its end and take the `Checking` back, exactly as the
//! second half of `run` does: a driver that has something better to do while a load is checked
//! (the surface session is to elaborate the next declaration group during this one's admission)
//! submits, works, joins.
//! With a pool of no helpers nothing happens until the join and the join checks every item on
//! the calling thread, lowest ready first: the sequential checker again. The verdicts either way are
//! `run`'s, for `run`'s reason — only who checks an item, and when, differs.

use antt_terms::StackBudget;
use antt_terms::globals::{Checking, ItemRef, PreparedItem, TaskCost, Worker};

/// A helper thread's stack: the kernel's, reserved — and the size its stack budget is taken for.
const HELPER_STACK_BYTES: usize = antt_terms::STACK_BYTES;
use crate::hashed::Map;
use crate::refusal::Refusal;
use std::collections::BTreeSet;
use std::sync::{Arc, Condvar, Mutex, MutexGuard};
use std::time::{Duration, Instant};

/// Which ready item a free thread takes, and how eagerly sleepers are woken.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub enum Schedule {
    /// The LOWEST ready item (with no helpers: exactly file order); sleepers woken only for
    /// surplus ready items. How files are checked.
    #[default]
    Fifo,
    /// A RANDOM ready item, a pause of up to `max_pause_micros` before checking it, and every sleeper
    /// woken whenever anything changes — for the determinism test; `seed` makes the choices
    /// repeatable (the interleaving, of course, is not).
    Chaos { seed: u64, max_pause_micros: u64 },
}

/// What became of one item in Phase B.
#[derive(Debug)]
pub enum Checked {
    /// Admitted (published into the board), in this many microseconds of checking, its task
    /// having taken what `cost` says (`antt_terms::globals::CheckOutcome`).
    Admitted { micros: u128, cost: TaskCost },
    Rejected {
        /// (printed on the thread that checked, before its next check)
        error: Refusal,
        /// `antt_terms::Error::is_unworded`
        unworded: bool,
        micros: u128,
        cost: TaskCost,
    },
    /// The check panicked (a kernel bug); re-raised by the caller if it decides the load.
    Panicked(Box<dyn std::any::Any + Send + 'static>),
    /// Never started: an item before it failed, or one it depends on did.
    NotChecked,
}

/// Phase B's numbers, for `--timings`.
#[derive(Clone, Debug, Default)]
pub struct Stats {
    /// Threads that checked at least one item of the load (the calling thread among them, unless
    /// a submitted load was over before its join), out of `available` (the pool's capacity and
    /// the calling thread).
    pub threads: usize,
    /// Helper threads the pool had started by the end of the load, out of `available - 1` it
    /// may start (`available` counts the calling thread too).
    pub started: usize,
    pub available: usize,
    /// From the load entering the pool (after any other session's load ahead of it) to its being
    /// taken out: the end of [`run`], or of [`Ticket::join`] — for a submitted load, its caller's
    /// time away included.
    pub wall: Duration,
    /// Summed over items: time inside the kernel's check.
    pub checking: Duration,
    /// The longest chain of checking times along dependency edges among the checked items: a
    /// lower bound on Phase B's wall however many threads there are.
    pub critical_path: Duration,
}

/// Worker threads for Phase B, started on demand and reused for every load handed to [`run`] or
/// [`submit`];
/// see the module documentation. Dropping the pool stops and joins its threads.
pub struct Pool {
    shared: Arc<Shared>,
}

struct Shared {
    state: Mutex<State>,
    /// Signaled when the current load's ready set changes, when it ends, and at shutdown:
    /// helpers, and a caller with nothing to take, sleep here (counted in `State::sleeping`).
    wake: Condvar,
    /// Signaled when a load leaves the pool: a caller of another session waiting to begin its
    /// own sleeps here (uncounted, so a wake-up meant for a helper never lands on it).
    freed: Condvar,
}

struct State {
    /// The load being checked, if any. One at a time: a second caller waits for it to end.
    load: Option<Load>,
    /// Helper threads started so far (joined when the pool is dropped), and how many there may
    /// be: they are started when a load has more items ready than threads to take them and has
    /// done the checking to pay for them (`Shared::rouse`), so a process whose files never do pays for none.
    helpers: Vec<std::thread::JoinHandle<()>>,
    capacity: usize,
    /// Helpers started that have not yet reached the lock for the first time: counted as takers
    /// on their way, so that a burst of reports does not start a thread per report.
    starting: usize,
    /// Threads blocked on `wake`: helpers between and during loads, a caller with nothing to take.
    sleeping: usize,
    /// Loads begun so far: the next load's serial.
    loads: u64,
    shutdown: bool,
}

/// The scheduling state of one load. Everything the kernel needs is in `checking`; the rest is
/// bookkeeping over item indices (file order).
struct Load {
    serial: u64,
    /// the thread that put the load in — never one to wait for it to leave (`enqueue`)
    owner: std::thread::ThreadId,
    checking: Arc<Checking>,
    schedule: Schedule,
    /// Each item until a thread takes it.
    items: Vec<Option<PreparedItem>>,
    results: Vec<Checked>,
    /// Dependency edges within the load (anything else an item mentions was admitted before the
    /// load began): per item, the earlier items it mentions / the later items mentioning it.
    deps: Vec<Vec<usize>>,
    dependents: Vec<Vec<usize>>,
    /// Dependencies not yet admitted, per item.
    pending: Vec<usize>,
    /// Items whose dependencies are all admitted, that no thread has taken, and that may still
    /// start (below the first failure so far).
    ready: BTreeSet<usize>,
    /// Items taken and not yet reported back.
    running: usize,
    /// The lowest index that failed so far (rejected or panicked): nothing at or above it starts.
    first_failed: Option<usize>,
    /// The caller left without finishing (it is unwinding): nothing more starts.
    halted: bool,
    /// Threads that have taken an item of this load.
    threads: usize,
    /// The summed check time of the items reported so far: what the load has to show for
    /// itself when it asks for a thread (`Shared::rouse`).
    checked_micros: u128,
    /// Helper threads this load has started (the pool's earlier ones cost it nothing).
    threads_started: usize,
    rng: u64,
    began: Instant,
}

/// One item, taken: what a thread checks next, away from the lock, with the [`Worker`] of its
/// current stint ([`Shared::stint`]).
struct Task {
    index: usize,
    item: PreparedItem,
    pause: Duration,
}

/// The lesser of the process's limits on address space (`ulimit -v`) and on data (`ulimit -d`), in bytes. A thread's stack counts whole against both.
pub fn limit_on_stacks() -> Option<usize> {
    let addresses = antt_terms::address_space_limit();
    addresses.into_iter().chain(data_limit()).min()
}

fn data_limit() -> Option<usize> {
    let limits = std::fs::read_to_string("/proc/self/limits").ok()?;
    let data = (limits.lines()).find_map(|it| it.strip_prefix("Max data size"))?;
    data.split_whitespace().next()?.parse().ok()
}

/// What helpers' stacks leave of a limit on data: for the working thread's stack, the term arena and the heap.
const KEPT_OF_DATA: usize = 8 << 30;

/// Of `asked` helper threads, how many a process under the address-space limit `limit` (bytes;
/// `ulimit -v`, a sandbox) may have: those whose stacks, [`HELPER_STACK_BYTES`] of reserved address
/// space each, fit a QUARTER of what the limit leaves beyond [`TAKEN_AT_START`]. A thread the system
/// refuses only lowers the pool's capacity, but by then the threads before it have taken all the
/// address space there was, and the next allocation of the heap or of a task's tables fails: the
/// process aborts, or an item is refused for want of memory. The rest is for the session's
/// arena (a quarter of the limit) and the heap. Helpers are speed, not meaning: fewer of them
/// change no verdict. (Per pool: a process that holds two has twice as many.)
fn helpers_within(limit: Option<usize>, asked: usize) -> usize {
    limit.map_or(asked, |limit| {
        asked.min(limit.saturating_sub(TAKEN_AT_START) / 4 / HELPER_STACK_BYTES)
    })
}

/// The address space a process of antt's holds before any work is done: the working thread's stack
/// and the 1 GiB the memory allocator asks for at start-up.
const TAKEN_AT_START: usize = antt_terms::STACK_BYTES + (1 << 30);

impl std::fmt::Debug for Pool {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Pool({} helpers)", self.helpers())
    }
}

impl Pool {
    /// A pool of up to `helpers` threads (each with the kernel's stack). None exists yet: they
    /// are started when a load has more items ready than threads to take them and has checked
    /// enough to pay for them (`THREAD_START_MICROS`), and kept, asleep between loads, until the pool
    /// is dropped. `Pool::new(0)` never starts one: loads
    /// run on their caller alone, in file order. Under an address-space limit the pool is no larger
    /// than [`helpers_within`] allows, and under a limit on data it leaves [`KEPT_OF_DATA`].
    pub fn new(helpers: usize) -> Pool {
        let room = |data: usize| data.saturating_sub(KEPT_OF_DATA) / HELPER_STACK_BYTES;
        let helpers = helpers.min(data_limit().map_or(usize::MAX, room));
        let helpers = helpers_within(antt_terms::address_space_limit(), helpers);
        let shared = Arc::new(Shared {
            state: Mutex::new(State {
                load: None,
                helpers: Vec::new(),
                capacity: helpers,
                starting: 0,
                sleeping: 0,
                loads: 0,
                shutdown: false,
            }),
            wake: Condvar::new(),
            freed: Condvar::new(),
        });
        Pool { shared }
    }

    /// `Pool::new` with room for one helper fewer than the parallelism available to the process
    /// (cgroup-aware), capped at `MAX_DEFAULT_THREADS` threads in all: the command line's default.
    pub fn default_parallel() -> Pool {
        let n = std::thread::available_parallelism().map_or(1, |n| n.get());
        Pool::new(n.min(MAX_DEFAULT_THREADS) - 1)
    }

    /// How many helper threads this pool may run (started on demand; fewer than asked for under an
    /// address-space limit, or if the system refused one), and how many it has started so far.
    pub fn helpers(&self) -> usize {
        self.shared.lock().capacity
    }
    pub fn started(&self) -> usize {
        self.shared.lock().helpers.len()
    }
}

/// What starting a helper thread costs, near enough: ≈35 µs to create and ≈35 µs to wake and
/// reap at exit on a 48-core machine, twice that on a loaded small one. A
/// load may start one helper per this much checking it has done (`Shared::rouse`) — the one
/// tuned constant in this file.
const THREAD_START_MICROS: u128 = 100;

/// The most threads [`Pool::default_parallel`] uses, calling thread included. Measured, not
/// guessed (`docs/parallelism.md`): on a 48-core machine the checking phase
/// of realistic files is fastest at 8–16 threads and SLOWER beyond (the items' summed check time
/// grows steeply with contention), 8 is best or near it on files of a hundred to a thousand items, and each thread costs memory
/// and about a tenth of a millisecond of process time to start and reap.
pub const MAX_DEFAULT_THREADS: usize = 8;

impl Drop for Pool {
    fn drop(&mut self) {
        // poison-tolerant: a pool dropped while its owner unwinds from a scheduling panic must
        // not panic again (that would abort, losing the first panic's report)
        let helpers = {
            let mut st = self
                .shared
                .state
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            st.shutdown = true;
            std::mem::take(&mut st.helpers)
        };
        self.shared.wake.notify_all();
        for h in helpers {
            // a helper only panics on a poisoned lock, i.e. after another thread's panic, which
            // that thread has already reported
            let _ = h.join();
        }
    }
}

/// Check `items` through `checking` on `pool` and the calling thread, under `schedule`. `items`
/// must be the items `checking` was begun with (`Globals::begin_checking`), in that order:
/// anything else panics. Returns `checking` (for `Globals::finish_checking`), each item's fate in
/// that order, and the phase's numbers. If another load is running on `pool` (another session,
/// another thread), waits for it to end first. `stack` is the CALLING thread's stack budget, probed
/// by the items this thread checks itself; each helper probes its own.
pub fn run(
    pool: &Pool,
    checking: Checking,
    items: Vec<PreparedItem>,
    schedule: Schedule,
    stack: StackBudget,
) -> (Checking, Vec<Checked>, Stats) {
    // the caller takes the first item before any other thread has stirred: the load is put in
    // and worked under ONE hold of the lock, sleepers roused only for the items beyond that one
    let (ticket, st) = enqueue(pool, checking, items, schedule, true);
    ticket.work(st, stack)
}

/// Put a load in the pool WITHOUT the calling thread taking part yet, and return: the pool's
/// helpers check it meanwhile — sleepers are woken for its ready items, or, if the pool has no
/// thread at all and may have one, ONE is started for it unconditionally (it stands in for the
/// absent caller; a pool keeps its threads, so a driver submitting load after load pays for it
/// once, and the load is not charged for it) — and [`Ticket::join`] later finishes it on the
/// calling thread and takes the `Checking` back. With a pool of no helpers the load simply waits
/// for the join. If another load is in the pool, waits until that one has LEFT it — been joined,
/// or its ticket dropped — as [`run`] waits; so a thread must join (or drop) its own ticket before
/// it puts another load in the same pool — it would wait for itself; that panics instead. The
/// verdicts are [`run`]'s: the schedule only decides which thread checks an item and when. So is
/// what `items` must be.
pub fn submit(
    pool: &Pool,
    checking: Checking,
    items: Vec<PreparedItem>,
    schedule: Schedule,
) -> Ticket<'_> {
    let (ticket, st) = enqueue(pool, checking, items, schedule, false);
    drop(st);
    ticket
}

/// A load [`submit`]ted and not yet joined. Join it: dropping it unjoined takes the load out of
/// the pool (after the checks in flight end) and loses its `Checking`, which leaves the session
/// it was begun on unable to finish the load — right only while unwinding.
#[must_use = "a submitted load must be joined: its Checking comes back only through Ticket::join"]
pub struct Ticket<'p> {
    shared: &'p Arc<Shared>,
    caller: Caller<'p>,
    serial: u64,
}

impl<'p> Ticket<'p> {
    /// Work the load to its end on the calling thread — taking items exactly as [`run`]'s
    /// caller does, so that a load nobody else has touched is checked here, lowest ready item
    /// first (file order, under [`Schedule::Fifo`]) — and
    /// take the kernel's state back, with each item's fate and the phase's numbers (`wall`
    /// runs from the submit to here). `stack` is the calling thread's stack budget.
    pub fn join(self, stack: StackBudget) -> (Checking, Vec<Checked>, Stats) {
        let st = self.caller.shared.lock();
        self.work(st, stack)
    }

    /// Whether every item of the load has met its fate (nothing running, nothing left to
    /// start): a join now would not check anything itself. For a driver deciding whether to do
    /// more of its own work first; never needed for correctness.
    pub fn is_over(&self) -> bool {
        let st = self.caller.shared.lock();
        st.load
            .as_ref()
            .filter(|l| l.serial == self.serial)
            .is_none_or(Load::over)
    }

    /// The common second half of [`run`] and [`Ticket::join`]: under `st`, work until the load is
    /// over — the same loop a helper runs, except that this thread leaves when the load ends
    /// instead of sleeping through to the next one —, take it out of the pool, total up.
    fn work(
        mut self,
        mut st: MutexGuard<'p, State>,
        stack: StackBudget,
    ) -> (Checking, Vec<Checked>, Stats) {
        let shared = self.shared;
        let serial = self.serial;
        let mut me = None; // the serial of the load this thread last took an item of
        let load = loop {
            let l = st
                .load
                .as_mut()
                .expect("the caller's load stays until the caller takes it");
            debug_assert_eq!(l.serial, serial);
            if let Some(first) = l.take(&mut me) {
                st = shared.stint(st, serial, first, stack, &mut me, &mut self.caller.in_hand);
            } else if l.over() {
                break st.load.take().expect("present");
            } else {
                st = shared.sleep(st);
            }
        };
        self.caller.serial = None; // the load is out of the pool: nothing for the guard to do
        let (started, available) = (st.helpers.len(), st.capacity + 1);
        drop(st);
        shared.freed.notify_all(); // a caller of another session may be waiting to begin its load
        load.finish(started, available)
    }
}

/// Put a load in the pool (waiting out any other session's load first) and rouse threads for
/// it: with `caller_works`, for the ready items beyond the one the caller is about to take
/// ([`run`]); without, for all of them, making sure of one thread whatever the load has earned
/// ([`submit`]). Returns the caller's ticket and the guard the load was put in under.
fn enqueue<'p>(
    pool: &'p Pool,
    checking: Checking,
    items: Vec<PreparedItem>,
    schedule: Schedule,
    caller_works: bool,
) -> (Ticket<'p>, MutexGuard<'p, State>) {
    let load = Load::new(checking, items, schedule);
    // Fates are reported in the order of `items` and installed in the board's. (Asked before the
    // lock is taken: a panic under it would poison the pool for every other session.)
    assert!(
        load.items
            .iter()
            .map(|p| p.as_ref().expect("untaken").item())
            .eq(load.checking.board().order().iter().copied()),
        "pool: the items given are not the items this `Checking` was begun with \
         (`Globals::begin_checking`), in that order"
    );
    let shared = &pool.shared;
    // made before the lock is taken so that, dropped after the guard, its `Drop` can take it
    let mut ticket = Ticket {
        shared,
        caller: Caller {
            shared,
            serial: None,
            in_hand: None,
        },
        serial: 0,
    };
    let mut st = shared.lock();
    while let Some(ahead) = st.load.as_ref() {
        assert!(
            ahead.owner != std::thread::current().id(),
            "pool: this thread is putting a load in while its own earlier load is still in the \
             pool — join (or drop) that load's ticket first"
        );
        st = shared
            .freed
            .wait(st)
            .expect("the pool's state is poisoned: a thread panicked while scheduling");
    }
    let serial = st.loads;
    st.loads += 1;
    st.load = Some(Load {
        serial,
        began: Instant::now(),
        ..load
    });
    ticket.caller.serial = Some(serial);
    ticket.serial = serial;
    if matches!(schedule, Schedule::Chaos { .. }) {
        // the determinism test wants every thread in play from the first item
        let all = st.capacity;
        shared.start_helpers(&mut st, all);
    }
    if caller_works {
        shared.rouse(&mut st, true);
    } else {
        shared.rouse_absent(&mut st);
    }
    (ticket, st)
}

/// The calling thread's stake in the pool's state while its load (`serial`) is in the pool: if
/// it unwinds out of [`run`] or [`Ticket::join`] (a panic outside any check — a bug here), or
/// drops its [`Ticket`] unjoined (its own unwinding, between submit and join), the load must
/// still leave the pool, or every later load would wait for it forever and the helpers would go
/// on checking items nobody will install.
struct Caller<'p> {
    shared: &'p Shared,
    serial: Option<u64>,
    /// The item this thread has taken and not reported, if it unwinds meanwhile: counted in
    /// `running`, and never to be reported.
    in_hand: Option<usize>,
}

impl Drop for Caller<'_> {
    fn drop(&mut self) {
        let Some(serial) = self.serial else { return };
        let (mut st, mut poisoned) = match self.shared.state.lock() {
            Ok(st) => (st, false),
            Err(p) => (p.into_inner(), true),
        };
        if let Some(l) = st.load.as_mut().filter(|l| l.serial == serial) {
            l.halted = true;
            if let Some(i) = self.in_hand {
                l.running -= 1;
                l.first_failed = Some(l.first_failed.map_or(i, |f| f.min(i)));
            }
            // let the helpers' checks in flight end (unless the lock is poisoned: then helpers
            // are dying, not reporting back, and waiting could be forever)
            while !poisoned && st.load.as_ref().is_some_and(|l| l.running > 0) {
                st = match self.shared.wake.wait(st) {
                    Ok(st) => st,
                    Err(p) => {
                        poisoned = true;
                        p.into_inner()
                    }
                };
            }
            st.load = None;
        }
        drop(st);
        self.shared.wake.notify_all();
        self.shared.freed.notify_all();
    }
}

impl Shared {
    fn lock(&self) -> MutexGuard<'_, State> {
        self.state
            .lock()
            .expect("the pool's state is poisoned: a thread panicked while scheduling")
