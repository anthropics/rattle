// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Modules walked side by side on threads. One thread keeps the graph and chooses. [`make`] takes all it needs by value and gives back all it leaves, so it can run on any thread.

use super::*;
use std::sync::{Arc, Condvar, Mutex, PoisonError};

/// The loader, while nobody loads, and the tables of the modules that walks have opened late.
pub(super) struct Rack(
    Mutex<(Option<crate::by_need::Loader>, crate::by_need::OpenedLate)>,
    Arc<Condvar>,
    /// whether it is lost: something unwound out of whoever had it, and that ends the check
    std::sync::atomic::AtomicBool,
    /// what those who wait for the loader fetch for it meanwhile
    Option<Arc<ForLoads>>,
    /// how many wait for it
    std::sync::atomic::AtomicUsize,
);

/// What unwinds out of a walk that wants a loader which is lost.
struct Lost;

/// Dropped in an unwinding, it says that the loader is lost.
pub(super) struct WhileItIsHeld<'r>(pub &'r Rack);

impl Drop for WhileItIsHeld<'_> {
    fn drop(&mut self) {
        if std::thread::panicking() {
            let _held = self.0.0.lock().unwrap_or_else(PoisonError::into_inner);
            self.0.2.store(true, SeqCst);
            self.0.1.notify_all();
        }
    }
}

impl Rack {
    /// `nothing`: no table, and the session's views.
    pub(super) fn new(nothing: crate::by_need::OpenedLate, ahead: Option<Arc<ForLoads>>) -> Rack {
        let changed = Arc::new(Condvar::new());
        ahead.iter().for_each(|it| it.wakes(changed.clone()));
        let held = Mutex::new((None, nothing));
        Rack(held, changed, false.into(), ahead, 0.into())
    }

    /// The loader, for a walk. It waits for whoever has it, and unwinds if it is lost.
    pub(super) fn take(&self) -> (crate::by_need::Loader, crate::by_need::OpenedLate) {
        (self.unless_it_is_lost()).unwrap_or_else(|| std::panic::resume_unwind(Box::new(Lost)))
    }

    /// It waits for whoever has the loader, and fetches for them meanwhile.
    pub(super) fn unless_it_is_lost(
        &self,
    ) -> Option<(crate::by_need::Loader, crate::by_need::OpenedLate)> {
        let mut held = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        self.4.fetch_add(1, SeqCst);
        loop {
            if let Some(loader) = held.0.take() {
                self.4.fetch_sub(1, SeqCst);
                // (for [`Rack::until_it_is_taken`])
                self.1.notify_all();
                let (tables, views) = (std::mem::take(&mut held.1.tables), held.1.views.clone());
                return Some((loader, crate::by_need::OpenedLate { tables, views }));
            }
            if self.2.load(SeqCst) {
                self.4.fetch_sub(1, SeqCst);
                return None;
            }
            drop(held);
            let helped = self.3.as_ref().is_some_and(|it| it.one(None));
            held = self.0.lock().unwrap_or_else(PoisonError::into_inner);
            if !helped && held.0.is_none() && !self.2.load(SeqCst) {
                held = self.1.wait(held).unwrap_or_else(PoisonError::into_inner);
            }
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        (self.0.lock().unwrap_or_else(PoisonError::into_inner).0).is_none()
    }

    pub(super) fn is_wanted(&self) -> bool {
        self.4.load(SeqCst) > 0
    }

    /// Waits until the loader is taken or nobody waits for it: whoever has just put it back would else be the first to take it again.
    pub(super) fn until_it_is_taken(&self) {
        let held = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        let lies = |held: &mut (Option<_>, _)| held.0.is_some() && self.is_wanted();
        drop(self.1.wait_while(held, lies));
    }

    pub(super) fn put(&self, loader: crate::by_need::Loader, opened: crate::by_need::OpenedLate) {
        let mut held = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        held.0 = Some(loader);
        held.1.tables.extend(opened.tables);
        // (one who waits may not want to take it)
        self.1.notify_all();
    }
}

/// How a walk has the loader.
pub(super) enum Lent {
    Alone(Box<crate::by_need::Loader>),
    /// For a text that is made apart ([`super::held`]), with the handle through which what it loads comes in for all.
    Apart(Box<(crate::by_need::Loader, Globals)>),
    InTurn {
        rack: Arc<Rack>,
        in_hand: (usize, u128),
        /// [`crate::by_need::Loader::holds_all_it_can`], or `none_to_be_had` after this walk's last load
        no_attempt_brings_more: [bool; 2],
    },
}

/// What the resolver says for a scope check of a module.
#[derive(Clone)]
pub(super) struct OfTheResolver {
    pub absent: Vec<(String, String)>,
    pub given_children: Vec<String>,
    pub not_at_hand: Vec<String>,
    pub libraries: Option<Arc<[String]>>,
    pub mounts: antt_text::show::Mounts,
}

pub(super) enum How {
    Filled(entry::ForTheHeader),
    Read {
        header: Arc<tree::Header>,
        begins: Vec<(Link, bool)>,
        unused: Vec<Span>,
        heads: Arc<tree::Heads>,
        mentioned: Vec<String>,
        mod_lines: Arc<tree::ModLines>,
        homes: Arc<Map<FileId, String>>,
        asked: OfTheResolver,
    },
}

/// All that the making of a module takes.
pub(super) struct ToMake {
    pub admit: Elaborating,
    pub scope: GlobalTable,
    pub text: ModuleText,
    pub parsed: Box<Result<(Tokens, Cst), ElabError>>,
    pub how: How,
    pub available: Arc<crate::scope::LoadedModules>,
    pub prim_exports: Arc<crate::scope::ModuleExports>,
    pub read_ahead: Option<ByNamesAlone>,
    pub printed_here: bool,
    pub places: Option<Arc<dyn Places>>,
    pub workers: Arc<Workers>,
    pub begun: Begun,
    /// if it has a pack of records: the check's options, the module's library, and where a save is noted
    pub opens_its_pack: Option<(Arc<CheckOptions>, String, crate::incr::reuse::AllSaved)>,
    /// where the walk saves its records itself
    pub saves_in: Option<Cache>,
}

/// All that it leaves.
pub(super) struct Walked {
    pub admit: Left,
    pub parsed: Box<Result<(Tokens, Cst), ElabError>>,
    pub stopped: Option<ElabError>,
    pub waits_on: Option<String>,
    pub exports: crate::scope::ModuleExports,
    pub asked: std::collections::BTreeMap<String, [crate::scope::AskedOfView; 2]>,
    pub really_read: Vec<crate::scope::PathRead>,
    pub handles: Vec<crate::span::Handle>,
    pub printed: Option<crate::print::Printed>,
    pub not_read_alike: bool,
    pub read_ahead: Option<ByNamesAlone>,
    /// `None`: something did not come that it needed, and the check starts over
    pub read: Option<ItRead>,
    pub pack_lost: Option<PackLost>,
    /// a fault that a test planted
    pub file_not_read_back: bool,
}

pub(super) type Tables = (Globals, Table, GlobalTable);

/// What it gives back.
pub(super) struct GivenBack {
    pub tables: Tables,
    pub rests_on: RestsOn,
    pub row_index: crate::incr::NameIndex,
    pub loader: Option<Lent>,
}

/// What the loop keeps of a module's turn until the module is made.
pub(super) struct Turn {
    pub k: usize,
    /// its direct imports that resolved, by name: those that its `use` lines wrote. (A module that is only mentioned in the
    /// text has a line in the checked file if it was looked at, as any other such module has: `--@ saw`)
    pub import_names: Vec<(String, usize)>,
    pub met: Set<usize>,
    pub source_hash: String,
    /// the module's library: the session's own for one of its own modules (empty in a session
    /// with no library), the dependency's for a dependency's
    pub library: String,
    /// It is made though its checked file may hold, and that file is left as it is: to be printed, or as the file that was named.
    pub printed_here: bool,
    /// the content hash of the checked file of a module that is printed, if the file holds: its importers' files are judged by it, if the fill shows the same
    pub file_kept: Option<String>,
    pub checked_file: CheckedFile,
    /// a source-only marker valid for this source and build: why (the write route keeps it)
    pub sticky_source_only: Option<String>,
    /// whether this run refused the module's written artifact (then a marker is WRITTEN)
    pub refused_text: bool,
    /// whether the module has an artifact of this build and this source that this run leaves
    /// unused only for its own options' sake (the file states another step limit, a byte budget that does not serve this run or a
    /// roomier arena, or names an extension the run lacks, taking it in went over this run's limits, or one of
    /// these is so of an import of which this run has no file): then no marker replaces it, for it serves other runs.
    /// The limits that a file in part states do not set it.
    pub for_other_limits: std::cell::Cell<bool>,
    /// whether that would be so of the file in part that lies at the module's place: if this run comes to have no file in part of its
    /// own for the module, it leaves that one, and what stands above it
    pub of_other_options: std::cell::Cell<bool>,
    pub made_with_more_room: std::cell::Cell<bool>,
    /// the limits that such a file states, when it holds for this source and these imports:
    /// the file this run writes over it goes on stating them, beside this run's own, if the two
    /// files are the same but for that (other limits can give other items, notes or reads)
    pub valid_under: std::cell::RefCell<Vec<crate::artifact::MadeUnder>>,
    pub reached: Option<crate::elab::reached::Reached>,
}

/// A text that is to be read with nothing elaborated, and parsed for its walk.
pub(super) struct ToRead {
    pub text: ModuleText,
    pub file: FileId,
    pub given: How,
    pub available: Arc<crate::scope::LoadedModules>,
    pub prim_exports: Arc<crate::scope::ModuleExports>,
    pub scope: GlobalTable,
    pub fault: TestFault,
}

pub(super) struct Reading {
    /// how often edges had moved when it began, and the first id of its rows
    pub began: (u64, u32),
    pub read: Option<ByNamesAlone>,
    pub parsed: Result<(Tokens, Cst), ElabError>,
}

/// With `ANTT_TEST_DRAWS=N` the checks of this crate's tests go by a drawn order ([`Places::draws`]). Those that pin the order of telling or dense ids fail then.
#[cfg(test)]
pub(super) fn drawn_for_all_tests() -> Option<Arc<dyn Places>> {
    let seed = std::env::var("ANTT_TEST_DRAWS").ok()?.parse().ok()?;
    Some(Arc::new(Drawn(4, seed)))
}

/// How many places there are, and the seed of the draws.
#[cfg(test)]
pub(crate) struct Drawn(pub usize, pub u64);

#[cfg(test)]
impl Places for Drawn {
    fn jobs(&self) -> usize {
        self.0
    }
    fn draws(&self) -> Option<u64> {
        Some(self.1)
    }
    fn one_is_idle(&self) -> bool {
        false
    }
    fn one_is_wanted(&self) -> bool {
        false
    }
    fn take(&self) -> Option<usize> {
        None
    }
    fn give_back(&self, _: usize) {}
}

pub(super) enum Ended {
    Walk(Box<Walked>, Box<Tables>),
    Reading(Box<Reading>),
    Written(Written),
    /// `None`: only for want of the loader, which another job has lost
    Unwound(Option<Box<dyn std::any::Any + Send>>),
}

type Job = Box<dyn FnOnce(antt_terms::StackBudget, crate::plugin::Plugins) -> Ended + Send>;

/// The most jobs under way. Each takes a run of ids for its rows, and there are 192 runs (`crate::elab::parts`).
const MOST_UNDER_WAY: usize = 128;

/// Whose a job is. A short one goes first, then the walks, the heaviest chain first.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Of {
    AReadingOrAFile,
    /// [`super::fetched`]
    AFetch,
    /// with the weight of its chain ([`super::to_come::ToCome::chain`])
    AWalk(usize),
    /// `true`: they go first
    Bodies(bool),
}

impl Of {
    fn is_a_modules(self) -> bool {
        matches!(self, Of::AReadingOrAFile | Of::AWalk(_))
    }
}

type Work = Box<dyn FnOnce(antt_terms::StackBudget) + Send>;

#[derive(Default)]
struct Queue {
    waiting: std::collections::VecDeque<(Of, Work)>,
    threads: Vec<std::thread::JoinHandle<()>>,
    /// how many of them wait for a job
    idle: usize,
    /// how many there may be
    most: usize,
    has_ended: bool,
}

/// The one queue of jobs, and the threads that take them. They are started as they are wanted.
pub(super) struct Workers {
    queue: Mutex<Queue>,
    more: Condvar,
    /// how many of the jobs that wait are a module's
    modules_wait: std::sync::atomic::AtomicUsize,
    /// [`super::to_come::ToCome::work_left`], and the heaviest chain in it
    left: [std::sync::atomic::AtomicUsize; 2],
    /// how many helpers are lent
    lent: std::sync::atomic::AtomicUsize,
    to_spare: std::sync::OnceLock<usize>,
    stack: antt_terms::StackBudget,
    places: Option<Arc<dyn Places>>,
}

/// When this is dropped the jobs that wait are dropped, and the threads end.
pub(super) struct Employed(pub Arc<Workers>);

impl Employed {
    pub(super) fn at(places: Option<Arc<dyn Places>>, stack: antt_terms::StackBudget) -> Employed {
        let most = (places.as_ref()).map_or(1, |it| it.jobs().min(MOST_UNDER_WAY / 2));
        Employed::new(most, stack, places)
    }

    pub(super) fn new(
        most: usize,
        stack: antt_terms::StackBudget,
        places: Option<Arc<dyn Places>>,
    ) -> Employed {
        let queue = Queue {
            most,
            ..Queue::default()
        };
        Employed(Arc::new(Workers {
            queue: queue.into(),
            more: Condvar::new(),
            modules_wait: 0.into(),
            left: Default::default(),
            lent: 0.into(),
            to_spare: Default::default(),
            stack,
            places,
        }))
    }
}

impl Drop for Employed {
    fn drop(&mut self) {
        let mut queue = self.0.queue();
        queue.has_ended = true;
        let (waiting, threads) = (
            std::mem::take(&mut queue.waiting),
            std::mem::take(&mut queue.threads),
        );
        drop((queue, waiting));
        self.0.more.notify_all();
        // (Joined, since a handle that is dropped detaches its thread.)
        threads.into_iter().for_each(|thread| _ = thread.join());
    }
}

impl Workers {
    fn queue(&self) -> std::sync::MutexGuard<'_, Queue> {
        self.queue.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// How many may fetch at a time: all but one, as far as there was room for them when this was first asked.
    pub(super) fn to_spare(&self) -> usize {
        let room = |n: &usize| (self.places.as_ref()).is_none_or(|it| it.have_room_beside(*n));
        let count = || (1..self.queue().most).rev().find(room).unwrap_or(0);
        *self.to_spare.get_or_init(count)
    }

    /// [`Places::room_for`]
    pub(super) fn room_for(&self, most: usize) -> usize {
        (self.places.as_ref()).map_or(most, |it| it.room_for(most))
    }

    pub(super) fn have_room_to_fetch(&self) -> bool {
        (self.places.as_ref()).is_none_or(|it| it.have_room_to_fetch())
    }

    /// [`Places::draws`]
    pub(super) fn draws(&self) -> bool {
        (self.places.as_ref()).is_some_and(|it| it.draws().is_some())
    }

    pub(super) fn a_module_waits(&self) -> bool {
        self.modules_wait.load(SeqCst) > 0
    }

    /// Whether a chain of that weight will end after what is left, were that shared among `jobs`.
    pub(super) fn all_wait_for(&self, chain: usize, jobs: usize) -> bool {
        chain.saturating_mul(jobs) >= self.left[0].load(SeqCst)
    }

    pub(super) fn is_among_the_heaviest(&self, chain: usize) -> bool {
        chain + chain / 32 >= self.left[1].load(SeqCst)
    }

    pub(super) fn lend_one_of(&self, most: usize) -> bool {
        let more = |n| (n < most).then_some(n + 1);
        self.lent.try_update(SeqCst, SeqCst, more).is_ok()
    }

    pub(super) fn one_is_back(&self) {
        self.lent.fetch_sub(1, SeqCst);
    }

    /// Puts `work` in the queue. It comes back if there is no thread to do it.
    pub(super) fn run(self: &Arc<Self>, of: Of, work: Work) -> Result<(), Work> {
        let to_spare = if of == Of::AFetch { self.to_spare() } else { 0 };
        let mut queue = self.queue();
        let threads = queue.threads.len();
        let room = |it: &Arc<dyn Places>| threads == 0 || it.have_room_beside(threads);
        let room = || match of {
            Of::Bodies(_) => true,
            Of::AFetch => threads < to_spare,
            _ => self.places.as_ref().is_none_or(room),
        };
        if !queue.has_ended && queue.idle <= queue.waiting.len() && threads < queue.most && room() {
            let (all, like) = (Arc::clone(self), self.stack);
            let bytes = Some(like).filter(|it| it.is_limited());
            let bytes = bytes.map_or(antt_terms::STACK_BYTES, |it| it.bytes());
            let thread = std::thread::Builder::new().name("antt-walk".into());
            let begun = thread.stack_size(bytes).spawn(move || {
                let stack = match like.is_limited() {
                    true => antt_terms::StackBudget::at_thread_entry(bytes),
                    false => like,
                };
                while let Some(work) = all.next() {
                    work(stack);
                }
            });
            match begun {
                Ok(thread) => queue.threads.push(thread),
                Err(why) => {
                    crate::report::say(format_args!(
                        "antt: the system started only {threads} of {} threads ({why}), so the check goes on with fewer",
                        queue.most
                    ));
                    queue.most = threads;
                }
            }
        }
        if queue.has_ended || queue.threads.is_empty() {
            return Err(work);
        }
        (self.modules_wait).fetch_add(usize::from(of.is_a_modules()), SeqCst);
        match of {
            Of::AReadingOrAFile | Of::AFetch | Of::Bodies(true) => {
                queue.waiting.push_front((of, work))
            }
            Of::AWalk(chain) => {
                let lighter = |it: &(Of, Work)| matches!(it.0, Of::AWalk(its) if its < chain);
                let at = queue.waiting.iter().position(lighter);
                let at = at.unwrap_or(queue.waiting.len());
                queue.waiting.insert(at, (of, work));
            }
            Of::Bodies(false) => queue.waiting.push_back((of, work)),
        }
        self.more.notify_one();
        Ok(())
    }

    fn next(&self) -> Option<Work> {
        let mut queue = self.queue();
        queue.idle += 1;
        let none = |it: &mut Queue| it.waiting.is_empty() && !it.has_ended;
        let mut queue = (self.more.wait_while(queue, none)).unwrap_or_else(PoisonError::into_inner);
        queue.idle -= 1;
        let (of, work) = queue.waiting.pop_front()?;
        (self.modules_wait).fetch_sub(usize::from(of.is_a_modules()), SeqCst);
        Some(work)
    }
}

#[cfg(test)]
thread_local! {
    /// how many walks the checks on this thread gave the pool, and beside how many other jobs at most
    pub(crate) static GIVEN: std::cell::Cell<[usize; 2]> = const { std::cell::Cell::new([0; 2]) };
}

/// The modules' jobs: to read, walk and write.
pub(super) struct Pool {
    ends: std::sync::mpsc::Sender<(usize, std::thread::Result<Ended>)>,
    ended: std::sync::mpsc::Receiver<(usize, std::thread::Result<Ended>)>,
    /// how many jobs have been given whose ends have not been taken
    under_way: usize,
    stack: antt_terms::StackBudget,
    pub rack: Option<Arc<Rack>>,
    places: Option<Arc<dyn Places>>,
    plugins: crate::plugin::Plugins,
    /// `Some`: the jobs are done on this thread, when it waits for one, in an order that the number draws
    draws: Option<u64>,
    put_off: Vec<Work>,
    workers: Employed,
}

impl Pool {
    pub(super) fn new(workers: Employed, plugins: crate::plugin::Plugins) -> Pool {
        let (ends, ended) = std::sync::mpsc::channel();
        let (stack, places) = (workers.0.stack, workers.0.places.clone());
        Pool {
            workers,
            draws: places.as_ref().and_then(|it| it.draws()),
            places,
            ends,
            ended,
            under_way: 0,
            stack,
            rack: None,
            plugins,
            put_off: Vec::new(),
        }
    }

    pub(super) fn draws(&self) -> bool {
        self.draws.is_some()
    }

    pub(super) fn has_room_for_two(&self) -> bool {
        (self.places.as_ref()).is_some_and(|it| it.have_room_beside(1))
    }

    /// Whether another module may begin. Some more are given out than there are threads, so that none waits for the next.
    pub(super) fn has_room(&self) -> bool {
        let (jobs, busy) = (self.workers.0.queue().most.max(1), self.under_way);
        let memory = |it: &Arc<dyn Places>| it.have_room_beside(busy.min(jobs));
        busy == 0 || (busy < jobs + jobs / 2 && self.places.as_ref().is_none_or(memory))
    }

    pub(super) fn has_left(&self, left: [usize; 2]) {
        (self.workers.0.left.iter().zip(left)).for_each(|(it, now)| it.store(now, SeqCst));
    }

    pub(super) fn is_full(&self) -> bool {
        self.under_way >= MOST_UNDER_WAY
    }

    pub(super) fn has_threads(&self) -> bool {
        self.draws.is_none()
    }

    pub(super) fn workers(&self) -> Arc<Workers> {
        Arc::clone(&self.workers.0)
    }

    pub(super) fn under_way(&self) -> usize {
        self.under_way
    }

    /// A job that has ended, with its module; if `wait`, the next that does.  `has_waited`: and has done nothing since, so that in a drawn order
    /// a second job can end before the first is closed.
    pub(super) fn ended(&mut self, wait: bool, has_waited: bool) -> Option<(usize, Ended)> {
        if let Some(seed) = &mut self.draws {
            *seed = seed
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let one_ends = wait || (has_waited && *seed >> 63 == 1);
            let waiting = Some(self.put_off.len()).filter(|n| one_ends && *n > 0)?;
            let at = (*seed >> 33) as usize % waiting;
            self.put_off.swap_remove(at)(self.stack);
        }
        let (k, ended) = match wait {
            true => self.ended.recv().ok()?,
            false => self.ended.try_recv().ok()?,
        };
        self.under_way -= 1;
        Some((k, ended_so(ended)))
    }

    fn run(&mut self, k: usize, of: Of, job: Job) {
        self.under_way += 1;
        let (ends, plugins) = (self.ends.clone(), self.plugins.clone());
        let work: Work = Box::new(move |stack| {
            let job = std::panic::AssertUnwindSafe(|| job(stack, plugins));
            _ = ends.send((k, std::panic::catch_unwind(job)));
        });
        let left = match self.draws {
            Some(_) => Err(work),
            None => self.workers.0.run(of, work),
        };
        // (also where the system gives no thread)
        if let Err(work) = left {
            self.draws.get_or_insert(0);
            self.put_off.push(work);
        }
    }

    pub(super) fn walk(&mut self, (k, chain): (usize, usize), mut it: ToMake) {
        it.admit.ahead.chain = chain;
        #[cfg(test)]
        GIVEN.set([GIVEN.get()[0] + 1, GIVEN.get()[1].max(self.under_way)]);
        let walk = move |stack, plugins| {
            let (limits, recording) = (it.admit.globals.limits(), it.begun.recording);
            it.admit.globals.set_limits(limits.with_stack(stack));
            let (walked, mut back) = make(it, plugins, stack);
            let (globals, table, scope) = &mut back.tables;
            table.ends_its_walk(globals, scope);
            if recording {
                back.row_index.catch_up(table, globals);
            }
            Ended::Walk(Box::new(walked), Box::new(back.tables))
        };
        self.run(k, Of::AWalk(chain), Box::new(walk));
    }

    /// `at`: where the file is put, if nothing else is to be asked first, and a file that it replaces elsewhere.
    pub(super) fn write(
        &mut self,
        mut closing: Box<Closing>,
        it: ToWrite,
        at: Option<(std::path::PathBuf, Option<std::path::PathBuf>)>,
    ) {
        let k = closing.turn.k;
        let job = move |stack, _| {
            let (mut globals, table, scope) = closing.its.take().expect("it was walked apart");
            globals.set_limits(globals.limits().with_stack(stack));
            let written = write(&closing, it, (&globals, &table, &scope));
            if let (Ok(written), Some((at, replaced))) = (&written, at) {
                _ = replaced.map(std::fs::remove_file);
                let dir = at.parent().map_or(Ok(()), std::fs::create_dir_all);
                let put = |()| crate::atomic_write::write_atomic(&at, &written.bytes);
                closing.put = Some(dir.and_then(put));
            }
            closing.its = Some((globals, table, scope));
            Ended::Written((closing, written))
        };
        self.run(k, Of::AReadingOrAFile, Box::new(job));
    }

    pub(super) fn read(&mut self, (k, moved): (usize, u64), mut it: ToRead) {
        let read = move |stack, plugins: crate::plugin::Plugins| {
            let How::Read {
                header,
                begins,
                heads,
                mentioned,
                mod_lines,
                homes,
                asked,
                ..
            } = it.given
            else {
                unreachable!("a text is read")
            };
            let given = Given {
                module: &it.text.name,
                keeps_its_imports: it.text.keeps_its_imports(),
                header: &header,
                begins: &begins,
                heads,
                mentioned,
                mod_lines,
                available: it.available,
                homes,
                prim_exports: &it.prim_exports,
            };
            let text = (&*it.text.src, it.file);
            let began = (moved, it.scope.len() as u32);
            let parsed = parse_module(text.0, token::Guests::new(&plugins, stack));
            let read = (parsed.as_ref().ok()).map(|parsed| {
                let (text, asked) = ((text.0, text.1, parsed), (asked, plugins));
                read_as_asked(text, &given, &mut it.scope, asked, stack, &it.fault)
            });
            Ended::Reading(Box::new(Reading {
                began,
                read,
                parsed,
            }))
        };
        self.run(k, Of::AReadingOrAFile, Box::new(read));
    }
}

fn ended_so(ended: std::thread::Result<Ended>) -> Ended {
    ended.unwrap_or_else(|unwound| Ended::Unwound(Some(unwound).filter(|it| !it.is::<Lost>())))
}

impl Drop for Pool {
    fn drop(&mut self) {
        drop(self.rack.as_deref().map(WhileItIsHeld));
    }
}

pub(super) fn make(
    it: ToMake,
    plugins: crate::plugin::Plugins,
    stack: antt_terms::StackBudget,
) -> (Walked, GivenBack) {
    let ToMake {
        mut admit,
        mut scope,
        text,
        parsed,
        how,
        available,
        prim_exports,
        mut read_ahead,
        printed_here,
        places,
        workers,
        begun,
        opens_its_pack,
        saves_in,
    } = it;
    if let Some((opts, library, saved)) = opens_its_pack
        && let Some(cache) = &opts.cache
    {
        let (mut pack, why) = pack_for(&opts, cache, &text.name, &library);
        pack.saved = Some(saved);
        if let Some(why) = why {
            admit.cache_note(format_args!("no usable records ({why})"));
        }
        admit.pack = Some(pack);
    }
    let (scope_globals, prim_exports, file) = (&mut scope, &prim_exports, admit.file);
    let rows_before = admit.table.mark();
    admit.ahead.begins(places, workers);
    // (`asked`: what the scope check asked of other modules' tables; for a module that a plug-in builds, what the plug-in asked, and
    // the scope checks of its `use` lines and of the terms that antt read for it)
    // (the dotted names that the check reads as paths, each once)
    let (mut really_read, mut all_ahead) = (Vec::<crate::scope::PathRead>::new(), true);
    // (the host's handles for the places of what it builds: [`ModuleReport::handles`])
    let mut handles: Vec<crate::span::Handle> = Vec::new();
    let (waits_on, mut printed);
    let (mut for_the_editor, mut last_listed) = (None, None);
    let (stopped, exports, asked): (Option<ElabError>, _, _) = match how {
        How::Filled(header) => {
            let filled = entry::fill(
                admit,
                scope_globals,
                &text,
                &available,
                header,
                prim_exports,
                plugins,
                stack,
                printed_here,
            );
            admit = filled.admit;
            handles = filled.handles;
            (waits_on, printed) = (filled.waits_on, filled.printed);
            admit.nothing_kept();
            (filled.stopped, filled.exports, filled.asked)
        }
        How::Read {
            header,
            begins,
            unused,
            heads,
            mentioned,
            mod_lines,
            homes,
            asked,
        } => {
            let (mtoks, mcst) = (*parsed).as_ref().expect("it has parsed");
            let it = Given {
                module: &text.name,
