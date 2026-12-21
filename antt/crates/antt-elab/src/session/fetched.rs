// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the thread that chooses is about to read, read ahead of it by jobs of the pool. A fetched value is what that thread would have read itself, held to the same sums;
//! what has not been fetched it reads as ever. What a job works out from other modules' files ([`Held`]) counts only if their files in this run have the same content hashes. So a fetched value lets nothing through that its turn would find wrong. But a visit that would have run out of stack may go on, and a file that another run has written since is not looked at again.

use super::graph::ReadAhead;
use super::walks::{Of, Workers};
use super::*;
use crate::artifact::{Header, LateFile, ReadLate, Shown};
use antt_formats::rows::Rows;
use std::sync::{Arc, Condvar, Mutex, MutexGuard, OnceLock, PoisonError};

/// [`Fetched::most`], for visits, turns and openings.
const MOST: usize = 64 << 20;

/// A value, about how many bytes it holds, and what will be wanted after it.
pub(super) type Came<K, A, V> = (V, usize, Vec<(K, A)>);

/// What a job may use of its thread's stack. `None`: it is not known, and nothing is parsed that could go deep.
type Stack = Option<antt_terms::StackBudget>;

/// A small part of it, since many jobs run at once.
const A_JOBS_STACK: usize = 4 << 20;

enum Slot<V> {
    InHand,
    /// (A panic of the fetch is raised again where the value is taken. Boxed, since nearly all slots are `Taken`.)
    Ready(Box<std::thread::Result<V>>, usize),
    Taken,
}

struct State<K, A, V> {
    todo: std::collections::VecDeque<(K, A)>,
    slots: crate::hash::TextMap<K, Slot<V>>,
    bytes: usize,
    jobs: usize,
}

/// Values by `K`, each fetched from an `A`.
pub(crate) struct Fetched<K, A, V> {
    state: Mutex<State<K, A, V>>,
    came: Condvar,
    /// where threads wait that can fetch meanwhile
    idle: OnceLock<Arc<Condvar>>,
    workers: Arc<Workers>,
    /// it stops when what lies untaken comes to about this many bytes
    most: usize,
    /// whether a job ends when a module's job waits for its thread
    gives_way: bool,
    #[allow(clippy::type_complexity)]
    fetch: Box<dyn Fn(&K, A, Stack) -> Came<K, A, V> + Send + Sync>,
}

impl<K, A, V> Fetched<K, A, V>
where
    K: Clone + Eq + std::hash::Hash + Send + 'static,
    A: Send + 'static,
    V: Send + 'static,
{
    pub(super) fn new(
        (workers, most, gives_way): (Arc<Workers>, usize, bool),
        fetch: impl Fn(&K, A, Stack) -> Came<K, A, V> + Send + Sync + 'static,
    ) -> Arc<Self> {
        let state = State {
            todo: Default::default(),
            slots: Default::default(),
            bytes: 0,
            jobs: 0,
        };
        let (state, came, fetch) = (state.into(), Condvar::new(), Box::new(fetch));
        Arc::new(Fetched {
            state,
            came,
            idle: OnceLock::new(),
            workers,
            most,
            gives_way,
            fetch,
        })
    }

    fn held(&self) -> MutexGuard<'_, State<K, A, V>> {
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// These will be wanted, in this order: `first`, or after all that is wanted so far.
    pub(crate) fn wanted(self: &Arc<Self>, all: Vec<(K, A)>, first: bool) {
        let (mut held, new) = (self.held(), all.len());
        match first {
            true => all
                .into_iter()
                .rev()
                .for_each(|it| held.todo.push_front(it)),
            false => held.todo.extend(all),
        }
        drop(held);
        self.idle.get().inspect(|it| it.notify_all());
        (0..new)
            .take_while(|_| self.goes_on(self.held()))
            .for_each(drop);
    }

    pub(super) fn wakes(&self, idle: Arc<Condvar>) {
        _ = self.idle.set(idle);
    }

    /// `None`: it has not been fetched, and will not be.
    pub(crate) fn take(self: &Arc<Self>, k: &K) -> Option<V> {
        let in_hand = |it: &mut State<K, A, V>| matches!(it.slots.get(k), Some(Slot::InHand));
        let held = self.came.wait_while(self.held(), in_hand);
        let mut held = held.unwrap_or_else(PoisonError::into_inner);
        let Some(Slot::Ready(it, bytes)) = held.slots.insert(k.clone(), Slot::Taken) else {
            return None;
        };
        held.bytes -= bytes;
        self.goes_on(held);
        Some(it.unwrap_or_else(|unwound| std::panic::resume_unwind(unwound)))
    }

    /// Lets go of all that lies fetched, and fetches nothing more.
    pub(super) fn end(&self) {
        let mut held = self.held();
        (held.todo, held.slots, held.bytes) = (Default::default(), Default::default(), usize::MAX);
    }

    /// Lets go of all that lies fetched or is wanted so far. `the_taken`: what has been taken may be fetched again.
    pub(crate) fn forgets(&self, the_taken: bool) {
        let mut held = self.held();
        let ended = held.bytes == usize::MAX;
        held.bytes = if ended { usize::MAX } else { 0 };
        held.todo = Default::default();
        match the_taken {
            true => held.slots = Default::default(),
            false => held.slots.retain(|_, it| matches!(it, Slot::Taken)),
        }
    }

    /// Gives out one more job, if there is work and room for it. It says whether the pool took it.
    fn goes_on(self: &Arc<Self>, mut held: MutexGuard<'_, State<K, A, V>>) -> bool {
        let full = held.bytes >= self.most / 2 || held.jobs >= self.workers.to_spare();
        if full || held.todo.is_empty() {
            return false;
        }
        held.jobs += 1;
        drop(held);
        let it = Arc::clone(self);
        if self.workers.draws() {
            // (a test's order: two are fetched at once, on this thread)
            (0..2).take_while(|_| self.one(None)).for_each(drop);
        } else if (self
            .workers
            .run(Of::AFetch, Box::new(move |stack| it.a_job(stack))))
        .is_ok()
        {
            return true;
        }
        self.held().jobs -= 1;
        false
    }

    fn a_job(&self, stack: antt_terms::StackBudget) {
        let roomy = !stack.is_limited() || stack.bytes() >= 4 * A_JOBS_STACK;
        let stack = roomy.then(|| antt_terms::StackBudget::at_thread_entry(A_JOBS_STACK));
        while !(self.gives_way && self.workers.a_module_waits()) && self.one(stack) {}
        self.held().jobs -= 1;
    }

    /// Fetches what is wanted first. It says whether it did.
    pub(super) fn one(&self, stack: Stack) -> bool {
        if !self.workers.have_room_to_fetch() {
            return false;
        }
        let mut held = self.held();
        let (k, from) = loop {
            match (held.bytes < self.most).then(|| held.todo.pop_front()) {
                Some(Some((k, _))) if held.slots.contains_key(&k) => {}
                Some(Some(next)) => break next,
                _ => return false,
            }
        };
        held.slots.insert(k.clone(), Slot::InHand);
        drop(held);
        let fetch = std::panic::AssertUnwindSafe(|| (self.fetch)(&k, from, stack));
        let (it, bytes, next) = match std::panic::catch_unwind(fetch) {
            Ok((it, bytes, next)) => (Ok(it), bytes, next),
            Err(unwound) => (Err(unwound), 0, Vec::new()),
        };
        let mut held = self.held();
        if let Some(slot @ Slot::InHand) = held.slots.get_mut(&k) {
            *slot = Slot::Ready(Box::new(it), bytes);
            held.bytes += bytes;
            let new = next.into_iter().rev();
            new.for_each(|it| held.todo.push_front(it));
        }
        self.came.notify_all();
        true
    }
}

/// What the plug-in said, and the look of the module if the plug-in builds it.
type Said = Option<(crate::plugin::SaidAhead, Option<Looked>)>;

/// A look, with the text and what its plug-in said, which are all that it was made of. It holds the text, so that the text's address is not used again.
type Looked = (Arc<str>, Option<crate::plugin::Supplied>, tree::Look);

/// What the visits will ask of plug-ins, of the cache and of the parts. (The texts of files go to the resolver: [`tree::ReaderAhead`].)
pub(super) struct ForVisits {
    /// by name, each with whether it is sure to be read
    all: Arc<Fetched<String, bool, (Said, Option<ReadAhead>)>>,
    /// The same for the modules that are not at hand, whose parts go to `parts`. They are not counted: a part that is visited stays till the end of the check, and another till [`ForVisits::forgets`].
    not_at_hand: Arc<Fetched<String, bool, ()>>,
    /// of the modules that have been read and not yet visited
    files: Arc<Mutex<crate::hash::TextMap<String, ReadAhead>>>,
    /// of the last module whose fetched answer was taken
    look: Arc<Mutex<Option<Looked>>>,
    plugins: crate::plugin::Plugins,
    parts: Arc<tree::Parts>,
}

impl ForVisits {
    pub(super) fn begin(
        g: &mut DepGraph,
        (cache, workers): (&Cache, &walks::Employed),
        resolve: &mut Resolve<'_>,
    ) -> ForVisits {
        let (plugins, reads) = (resolve.plugins(), tree::reader_ahead(resolve));
        let (cache, below, plain) = (cache.clone(), g.below.clone(), g.plain_below.clone());
        let (head_alone, holes, over_parts) = (g.leave_unopened, g.allow_holes, g.over_parts);
        let [spared, unread] = [(); 2].map(|_| g.front.as_ref().map(|it| it.0.may_be_unread()));
        let (asked, parts) = (plugins.clone(), g.tree.parts());
        let (carried, told) = (parts.clone(), g.tree.by_parts[0].of.clone());
        let fetch = move |name: &String, sure: bool, _| {
            if !sure && unread.as_ref().is_some_and(|it| it(name)) {
                return Default::default();
            }
            let above = name.match_indices('.').map(|it| &name[..it.0]);
            (above.filter(|it| asked.lack(it) && !told.contains(*it)))
                .for_each(|it| carried.read_marks_ahead(it));
            let part = carried.read_ahead(name);
            let lines = part.iter().flat_map(|it| &it.1.imports);
            let lines = lines.filter(|it| asked.lack(&it.module));
            ((), 0, lines.map(|it| (it.module.clone(), false)).collect())
        };
        let not_at_hand = Fetched::new((workers.0.clone(), MOST, true), fetch);
        let (asked, lacking) = (plugins.clone(), not_at_hand.clone());
        let fetch = move |name: &String, sure: bool, stack: Stack| {
            let plugin = asked.of_module(name);
            if is_builtin_module(name) || !sure && spared.as_ref().is_some_and(|it| it(name)) {
                return Default::default();
            }
            let said = plugin.map(|it| asked.said_ahead(&**it, name));
            let text = said.iter().flatten().flatten().next();
            let built = text.and_then(|it| it.plugin.as_ref()?.built.as_ref());
            let stated = built.iter().flat_map(|it| &it.imports);
            let mut next = Vec::from_iter(stated.map(|it| (it.0.to_string(), false)));
            // (a guess: most `use` lines end in an item, so the module is the path without its last name)
            let used = built.iter().flat_map(|it| &it.uses);
            let used = used.filter_map(|it| Some(it.path.rsplit_once('.')?.0));
            next.extend((used.filter(|it| asked.lack(it))).map(|it| (it.to_string(), false)));
            let look = |it: &ModuleText| {
                let look = tree::Look::of_what_is_built(it)?;
                Some((it.src.clone(), it.plugin.clone(), look))
            };
            let look = text.and_then(look);
            let (at, read) =
                read_for_the_visit(&cache, &below, name, head_alone, holes, over_parts);
            // (only a missing file is "no artifact" here: any other failure, such as too many open files, is left to the visit)
            let artifact = match read {
                Err(Err(e)) if e.kind() != std::io::ErrorKind::NotFound => None,
                read => Some(read.map_err(|why| why.unwrap_or_else(|_| NO_ARTIFACT.into()))),
            };
            let file = artifact.as_ref().and_then(|it| it.as_ref().ok());
            let library = antt_text::show::first_name;
            let afar = |it: &&crate::artifact::SeenLine| library(&it.module) != library(name);
            let lines = file.map(CachedFile::head);
            let lines = lines.filter(|it| it.kernel() == crate::artifact::kernel_id());
            let has_lines = lines.is_some();
            let lines = lines.map(|it| it.imports().iter().chain(it.saw().iter().filter(afar)));
            // (An own file may be of an older text. No plug-in is asked on its word for what the text may no longer name.)
            let sure = |it: &&str| at.lies_below() || asked.leave_to_a_file(it);
            let lines = lines.into_iter().flatten().map(|it| &*it.module);
            next.extend(lines.filter(sure).map(|it| (it.to_string(), false)));
            // (parsed, a head or a list of names takes about three times its bytes)
            let head = file.map_or(0, |it| it.bytes().len());
            let mut read = 0;
            if let Some(reads) = reads.as_ref().filter(|_| plugin.is_none()) {
                // (the `mod` lines above it are read on the way to it)
                let above = name.match_indices('.').map(|it| &name[..it.0]);
                read +=
                    (above.filter_map(|it| reads.read(it, stack))).fold(0, |all, it| all + it.0);
                let (bytes, header) = reads.read(name, stack).unwrap_or_default();
                let header = header.filter(|_| !has_lines);
                let led_to = header.map(|it| reads.led_to(name, &it));
                next.extend(led_to.into_iter().flatten().map(|it| (it, false)));
                read += bytes;
            }
            lacking.wanted(next.extract_if(.., |it| asked.lack(&it.0)).collect(), true);
            let texts = text.map_or(0, |it| it.src.len()) + read;
            let bytes = 3 * head + texts + 128 * next.len() + 1024;
            let intact = file.and_then(CachedFile::intact);
            let hashes_stated =
                (over_parts && at.is_a_steps(&plain, name)).then(|| Stated::is_there(&below, name));
            let file = artifact.map(|artifact| ReadAhead {
                at,
                artifact,
                intact,
                hashes_stated,
            });
            ((said.map(|it| (it, look)), file), bytes, next)
        };
        let all = Fetched::new((workers.0.clone(), MOST, true), fetch);
        let it = ForVisits {
            all,
            not_at_hand,
            files: Default::default(),
            look: Default::default(),
            plugins,
            parts,
        };
        let (all, files, last) = (it.all.clone(), it.files.clone(), it.look.clone());
        let asks = move |name: &str| {
            let (said, file) = all.take(&name.to_string())?;
            let mut files = files.lock().expect("nothing unwinds under it");
            files.extend(file.map(|it| (name.to_string(), it)));
