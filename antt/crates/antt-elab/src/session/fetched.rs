

















































                    (above.filter_map(|it| reads.read(it, stack))).fold(0, |all, it| all + it.0);
                    .filter(|it| it.as_ref().is_some_and(Stated::fits)),
                    _ = self.0.set(None);
                    at: at.clone(),
                    head: head.by_its_seal(kept),
                    src: None,
                && (file.source() == m.source_hash && file.refused().is_empty())
                && self.imports(k).all(soon)
                && wanted.len() < 128
                (over_parts && at.is_a_steps(&plain, name)).then(|| Stated::is_there(&below, name));
                (parsed.as_ref().map(Rows::from), 3 * line.len(), Vec::new())
                .for_each(|it| carried.read_marks_ahead(it));
                .for_each(|it| held.todo.push_front(it)),
                .into_iter()
                .rev()
                // (the `mod` lines above it are read on the way to it)
                // (what does not fit may be a read that failed: the turn reads again)
                _ => return false,
                ahead.asked[k] = true;
                artifact,
                assert!(began.elapsed().as_secs() < 60, "it does not rest");
                at,
                Err(Err(e)) if e.kind() != std::io::ErrorKind::NotFound => None,
                fn drop(&mut self) {
                hashes_stated,
                held: known.hold(&header, &bytes),
                if head.lacks_lines() || judged(&self.mods[k], head.head()) =>
                intact,
                intact: Some(header.intact(&bytes)),
                let (bytes, header) = reads.read(name, stack).unwrap_or_default();
                let above = name.match_indices('.').map(|it| &name[..it.0]);
                let file = LateFile {
                let hashed = self.over_parts && self.is_hashed(k);
                let header = header.filter(|_| !has_lines);
                let led_to = header.map(|it| reads.led_to(name, &it));
                let look = tree::Look::of_what_is_built(it)?;
                let parsed = serde_json::from_slice::<serde_json::Value>(&line).ok();
                next.extend(led_to.into_iter().flatten().map(|it| (it, false)));
                read +=
                read += bytes;
                read => Some(read.map_err(|why| why.unwrap_or_else(|_| NO_ARTIFACT.into()))),
                read_for_the_visit(&cache, &below, name, head_alone, holes, over_parts);
                return Default::default();
                return Default::default();
                return Default::default();
                shown: Some(shown),
                Some((it.src.clone(), it.plugin.clone(), look))
                Some((kept, head, at))
                Some(Some((k, _))) if held.slots.contains_key(&k) => {}
                Some(Some(next)) => break next,
                stated: (hashed.then(|| Stated::of(&below, &name, &tie())))
                std::panic::resume_unwind(Box::new(*k));
                std::thread::yield_now();
                wanted.push((k, (self.mods[k].text.name.clone(), file, hashed)));
                }
                };
            (!self.over_parts && m.unread.is_none() && !file.source_only())
            ((), 0, lines.map(|it| (it.module.clone(), false)).collect())
            ((said.map(|it| (it, look)), file), bytes, next)
            (0..2).take_while(|_| self.one(None)).for_each(drop);
            (2 * k, MOST / 4, vec![(k + 1, ())])
            (above.filter(|it| asked.lack(it) && !told.contains(*it)))
            (list, held, Vec::new())
            (None, Some(CachedFile::Head(kept, head))) => head.by_its_seal(kept),
            (self.workers.clone(), MOST, true),
            (Some((file, with)), held, Vec::new())
            (Some(CachedFile::Head(kept, head)), Some(at))
            (Some(unread), _) => unread.head.clone(),
            *last.lock().expect("nothing unwinds under it") = look;
            *slot = Slot::Ready(Box::new(it), bytes);
            .filter(|it| checking::ListAhead::is_large(it));
            .filter_map(|it| it.get()?.as_ref()?.get()?.as_ref());
            .for_each(drop);
            .iter()
            .map(|it| it.1)
            .run(Of::AFetch, Box::new(move |stack| it.a_job(stack))))
            .take_while(|_| self.goes_on(self.held()))
            .workers
            // (a guess: most `use` lines end in an item, so the module is the path without its last name)
            // (a test's order: two are fetched at once, on this thread)
            // (An own file may be of an older text. No plug-in is asked on its word for what the text may no longer name.)
            // (one thread takes all the turns, and later modules cannot begin before it has)
            // (only a missing file is "no artifact" here: any other failure, such as too many open files, is left to the visit)
            // (parsed, a head or a list of names takes about three times its bytes)
            /// Whoever waits for the list is answered, however the job ends.
            [0, 0, 1, 2].map(|k| all.take(&k)),
            [Some(0), None, Some(2), Some(4)]
            _ = (list.0).set(shown.clone().map(|it| (*k, content(), it)));
            _ => None,
            _ => return None,
            _ if m.is_part() || self.kept_whole.borrow().contains_key(&k) => return None,
            all,
            all: Fetched::new((workers, MOST, false), fetch),
            asked: Vec::new(),
            bytes: 0,
            came,
            Err(unwound) => (Err(unwound), 0, Vec::new()),
            false => held.slots.retain(|_, it| matches!(it, Slot::Taken)),
            false => held.todo.extend(all),
            fetch,
            files.extend(file.map(|it| (name.to_string(), it)));
            files: Default::default(),
            gives_way,
            held.bytes += bytes;
            idle: OnceLock::new(),
            if !sure && unread.as_ref().is_some_and(|it| it(name)) {
            if *k == 5 {
            if is_builtin_module(name) || !sure && spared.as_ref().is_some_and(|it| it(name)) {
            if let Some((kept, head, at)) = file(k).filter(|_| !taken[k] && !ahead.asked[k])
            if let Some(reads) = reads.as_ref().filter(|_| plugin.is_none()) {
            impl Drop for Answers {
            in_turn.holds(&list.2, r, place).then_some(())?;
            it.lists.put(&self.mods[k].text.name, list);
            jobs: 0,
            known.put(&name, Some(list.0.clone()));
            lacking.wanted(next.extract_if(.., |it| asked.lack(&it.0)).collect(), true);
            left: 0,
            let (at, read) =
            let (place, owner) = place.zip(r.owner)?;
            let (said, file) = all.take(&name.to_string())?;
            let (said, look) = said?;
            let above = name.match_indices('.').map(|it| &name[..it.0]);
            let afar = |it: &&crate::artifact::SeenLine| library(&it.module) != library(name);
            let artifact = match read {
            let began = std::time::Instant::now();
            let built = text.and_then(|it| it.plugin.as_ref()?.built.as_ref());
            let bytes = 3 * head + texts + 128 * next.len() + 1024;
            let cell = || (self.0.lock().expect("nothing unwinds under it").get(owner)).cloned();
            let content = || header.head().content().into();
            let file = artifact.as_ref().and_then(|it| it.as_ref().ok());
            let file = artifact.map(|artifact| ReadAhead {
            let file = CachedFile::Whole(bytes, Box::new(header));
            let has_lines = lines.is_some();
            let hashes_stated =
            let head = file.map_or(0, |it| it.bytes().len());
            let held = 3 * bytes.len();
            let held = list.as_ref().map_or(0, checking::ListAhead::bytes);
            let intact = file.and_then(CachedFile::intact);
            let is = |it: &State<_, _, _>| it.jobs == 0 && it.slots.len() == ready;
            let library = antt_text::show::first_name;
            let lines = file.map(CachedFile::head);
            let lines = lines.filter(|it| asked.lack(&it.module));
            let lines = lines.filter(|it| it.kernel() == crate::artifact::kernel_id());
            let lines = lines.into_iter().flatten().map(|it| &*it.module);
            let lines = lines.map(|it| it.imports().iter().chain(it.saw().iter().filter(afar)));
            let lines = part.iter().flat_map(|it| &it.1.imports);
            let list = Answers(Default::default());
            let list = cells[place].get_or_init(cell).as_ref()?.wait().as_ref()?;
            let list = checking::ListAhead::of(part, large);
            let look = text.and_then(look);
            let look = |it: &ModuleText| {
            let mut files = files.lock().expect("nothing unwinds under it");
            let mut next = Vec::from_iter(stated.map(|it| (it.0.to_string(), false)));
            let mut read = 0;
            let new = next.into_iter().rev();
            let Ok((bytes, header)) = file.whole() else {
            let part = carried.read_ahead(name);
            let plugin = asked.of_module(name);
            let said = plugin.map(|it| asked.said_ahead(&**it, name));
            let shown = header.shown(&bytes).ok().map(Arc::new);
            let soon = |i: usize| taken[i] || ahead.asked[i] || !stale[i] && file(i).is_none();
            let stated = built.iter().flat_map(|it| &it.imports);
            let sure = |it: &&str| at.lies_below() || asked.leave_to_a_file(it);
            let text = said.iter().flatten().flatten().next();
            let texts = text.map_or(0, |it| it.src.len()) + read;
            let tie = || Stated::tie(&header.content, header.head().rests_on());
            let used = built.iter().flat_map(|it| &it.uses);
            let used = used.filter_map(|it| Some(it.path.rsplit_once('.')?.0));
            let with = WithTheFile {
            lists,
            lists_of_parts,
            look: Default::default(),
            match (held.bytes < self.most).then(|| held.todo.pop_front()) {
            most,
            new.for_each(|it| held.todo.push_front(it));
            next.extend((used.filter(|it| asked.lack(it))).map(|it| (it.to_string(), false)));
            next.extend(lines.filter(sure).map(|it| (it.to_string(), false)));
            None => all.remove(name),
            not_at_hand,
            Ok((it, bytes, next)) => (Ok(it), bytes, next),
            openings: late_files(workers.clone(), MOST),
            parts,
            plugins,
            return false;
            return false;
            return None;
            return true;
            return;
            slots: Default::default(),
            Some(&5usize)
            Some(cell) => all.insert(name.to_string(), cell),
            Some(said)
            state,
            struct Answers(Arc<OnceLock<Option<List>>>);
            super::super::walks::Employed::new(2, antt_terms::StackBudget::UNLIMITED, None);
            todo: Default::default(),
            true => all
            true => held.slots = Default::default(),
            unwound.expect_err("it unwinds").downcast_ref(),
            while !is(&all.held()) {
            workers,
            {
            {
            |_, line: Arc<[u8]>, _| {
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
            },
            };
            };
            };
            };
        &mut self,
        (0..new)
        (Arc::ptr_eq(&src, &text.src) && said == text.plugin).then_some(look)
        (cache, workers): (&Cache, &walks::Employed),
        (held.todo, held.slots, held.bytes) = (Default::default(), Default::default(), usize::MAX);
        (it.plugins).are_asked_ahead_by(Some(Arc::new(asks)));
        (read, held, Vec::new())
        (self.shown.borrow_mut()).insert(k, (content.to_string(), list));
        (taken, stale): (&[bool], &[bool]),
        (workers, most, gives_way): (Arc<Workers>, usize, bool),
        )
        );
        );
        *self.files.lock().expect("nothing unwinds under it") = Default::default();
        .is_ok()
        // (the load reads again what failed, which may be for too many open files)
        _ = self.idle.set(idle);
        ahead.all.wanted(wanted, missed);
        ahead.asked.resize(self.mods.len(), false);
        ahead.left += wanted.len();
        ahead.left = (ahead.left).saturating_sub(usize::from(its.is_some() && !missed));
        all.end();
        all.wanted(vec![(0, ())], true);
        Arc::new(Fetched {
        Arc<Fetched<usize, (tree::Part, Arc<Vec<tree::Part>>), Option<checking::ListAhead>>>,
        assert_eq!(
        assert_eq!(
        assert_eq!(all.take(&4), None);
        drop(held);
        drop(held);
        drop(held);
        false
        fetch: impl Fn(&K, A, Stack) -> Came<K, A, V> + Send + Sync + 'static,
        Fetched::new(
        for (r, place) in reads.with_owners_places() {
        for k in list.take(if looks { 1024 } else { 0 }) {
        ForTurns {
        g: &mut DepGraph,
        held.bytes -= bytes;
        held.bytes = if ended { usize::MAX } else { 0 };
        held.jobs += 1;
        held.slots.insert(k.clone(), Slot::InHand);
        held.todo = Default::default();
        if !self.workers.have_room_to_fetch() {
        if full || held.todo.is_empty() {
        if let Some(it) = &self.for_turns {
        if let Some(slot @ Slot::InHand) = held.slots.get_mut(&k) {
        if self.workers.draws() {
        it
        kept.or_else(|| self.all.take(&name.to_string())?.1)
        let (all, files, last) = (it.all.clone(), it.files.clone(), it.look.clone());
        let (asked, lacking) = (plugins.clone(), not_at_hand.clone());
        let (asked, parts) = (plugins.clone(), g.tree.parts());
        let (cache, below, plain) = (cache.clone(), g.below.clone(), g.plain_below.clone());
        let (carried, told) = (parts.clone(), g.tree.by_parts[0].of.clone());
        let (head_alone, holes, over_parts) = (g.leave_unopened, g.allow_holes, g.over_parts);
        let (it, bytes, next) = match std::panic::catch_unwind(fetch) {
        let (k, from) = loop {
        let (mut held, new) = (self.held(), all.len());
        let (plugins, reads) = (resolve.plugins(), tree::reader_ahead(resolve));
        let (src, said, look) = (self.look.lock().expect("nothing unwinds under it")).take()?;
        let (state, came, fetch) = (state.into(), Condvar::new(), Box::new(fetch));
        let [spared, unread] = [(); 2].map(|_| g.front.as_ref().map(|it| it.0.may_be_unread()));
        let all = Fetched::new((workers.0.clone(), MOST, true), fetch);
        let all = Fetched::new((workers.0.clone(), MOST, true), |k: &usize, (), _| {
        let all = parts().map(|(k, part)| (k, (part.clone(), large.clone())));
        let asks = move |name: &str| {
        let at = m.cached_at.clone()?;
        let below = g.below.clone();
        let cells = vec![std::cell::OnceCell::new(); reads.names()];
        let ended = held.bytes == usize::MAX;
        let fetch = move |k: &usize, (name, file, hashed): ToFetch, _| {
        let fetch = move |name: &String, sure: bool, _| {
        let fetch = move |name: &String, sure: bool, stack: Stack| {
        let fetch = std::panic::AssertUnwindSafe(|| (self.fetch)(&k, from, stack));
        let file = |k: usize| match (&self.mods[k].artifact, &self.mods[k].cached_at) {
        let full = held.bytes >= self.most / 2 || held.jobs >= self.workers.to_spare();
        let head = match (&m.unread, &m.artifact) {
        let held = read.as_ref().map_or(0, |it| 3 * it.bytes());
        let held = self.came.wait_while(self.held(), in_hand);
        let in_hand = |it: &mut State<K, A, V>| matches!(it.slots.get(k), Some(Slot::InHand));
        let it = Arc::clone(&all);
        let it = Arc::clone(self);
        let it = ForVisits {
        let its = list.next().filter(|&k| file(k).is_some());
        let judged = |m: &DepModule, file: crate::artifact::Head<'_>| {
        let kept = (self.files.lock().expect("nothing unwinds under it")).remove(name);
        let known = lists.clone();
        let lacking = all.extract_if(.., |it| self.plugins.lack(&it.0));
        let large = Arc::new(Vec::from_iter(large.cloned()));
        let large = parts()
        let lists = Arc::<Lists>::default();
        let lists = cells
        let lists_of_parts = Fetched::new((workers.clone(), MOST, false), |_, (part, large), _| {
        let looks = its.is_some() && (missed || ahead.left < 128);
        let m = &self.mods[k];
        let missed = its.is_some_and(|k| !std::mem::replace(&mut ahead.asked[k], true));
        let mut all = self.0.lock().expect("nothing unwinds under it");
        let mut held = held.unwrap_or_else(PoisonError::into_inner);
        let mut held = self.held();
        let mut held = self.held();
        let mut held = self.held();
        let mut held = self.held();
        let mut in_turn = ReadsInTurn::default();
        let mut wanted = Vec::new();
        let not_at_hand = Fetched::new((workers.0.clone(), MOST, true), fetch);
        let order = std::mem::take(&mut self.order);
        let owners = lists.map(|(k, content, _)| (*k, content.clone()));
        let parts = || (g.order[g.admitted_upto..].iter()).filter_map(|&k| Some((k, g.part(k)?)));
        let read = file.read().ok();
        let reads = header.owned_reads(bytes)?;
        let rests = |ready: usize| {
        let roomy = !stack.is_limited() || stack.bytes() >= 4 * A_JOBS_STACK;
        let Some(mut ahead) = self.for_turns.take() else {
        let Some(Slot::Ready(it, bytes)) = held.slots.insert(k.clone(), Slot::Taken) else {
        let src = (!m.lacks_its_text()).then(|| m.text.src.clone());
        let stack = roomy.then(|| antt_terms::StackBudget::at_thread_entry(A_JOBS_STACK));
        let state = State {
        let told = (list.clone()).map(|it| Some((k, content.into(), it)));
        let unwound = std::thread::spawn(move || it.take(&5)).join();
        let workers =
        lists_of_parts.wanted(all.collect(), false);
        match cell {
        match first {
        match the_taken {
        mut list: impl Iterator<Item = usize>,
        resolve: &mut Resolve<'_>,
        rests(4);
        rests(6);
        self.all.end();
        self.all.forgets(false);
        self.all.wanted(all, true);
        self.came.notify_all();
        self.fetch_ahead(order[at..].iter().copied(), known);
        self.for_turns = Some(ahead);
        self.goes_on(held);
        self.held().jobs -= 1;
        self.held().jobs -= 1;
        self.idle.get().inspect(|it| it.notify_all());
        self.not_at_hand.end();
        self.not_at_hand.forgets(true);
        self.not_at_hand.wanted(lacking.collect(), true);
        self.order = order;
        self.parts.forget_what_was_read_ahead();
        self.parts.forget_what_was_read_ahead();
        self.plugins.are_asked_ahead_by(None);
        self.state.lock().unwrap_or_else(PoisonError::into_inner)
        self.tells_the_jobs(k, told.map(|it| OnceLock::from(it).into()));
        self.workers.room_for(most)
        Some((reads.len(), owners.collect()))
        Some(it.unwrap_or_else(|unwound| std::panic::resume_unwind(unwound)))
        Some(LateFile { at, head, src })
        true
        while !(self.gives_way && self.workers.a_module_waits()) && self.one(stack) {}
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
        } else if (self
        })
        });
        });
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
        };
        };
        };
    #[allow(clippy::type_complexity)]
    #[allow(clippy::type_complexity)]
    #[test]
    ) -> Arc<Self> {
    ) -> ForVisits {
    ) {
    // (what a load has not taken goes when it ends)
    /// (A panic of the fetch is raised again where the value is taken. Boxed, since nearly all slots are `Taken`.)
    /// [`tree::Look::of`] this very text, if it was made ahead for the last answer taken. The look is let go either way.
    /// [`Workers::room_for`]
    /// `None`: it has not been fetched, and will not be.
    /// by module: whether it has been wanted
    /// by name, each with whether it is sure to be read
    /// Fetches what is wanted first. It says whether it did.
    /// for [`open_unopened`]
    /// Gives out one more job, if there is work and room for it. It says whether the pool took it.
    /// how many of those have not had their turns
    /// it stops when what lies untaken comes to about this many bytes
    /// Jobs that parse interface lines, on the same threads.
    /// Lets go of all that lies fetched or is wanted so far. `the_taken`: what has been taken may be fetched again.
    /// Lets go of all that lies fetched, and fetches nothing more.
    /// Lets go of what no visit has asked for.
    /// Number `k` leads to `k + 1`, and holds a quarter of the room. Number 5 unwinds.
    /// of the last module whose fetched answer was taken
    /// of the modules that have been read and not yet visited
    /// The file of the unopened module `k`, if its rest is to be read from where it lies.
    /// The first module of `list` has its turn. The files are fetched of those after it that can have theirs soon: all that they import is `taken`, fetched, or neither `stale` nor a file to read.
    /// The same for the modules that are not at hand, whose parts go to `parts`. They are not counted: a part that is visited stays till the end of the check, and another till [`ForVisits::forgets`].
    /// These will be visited before what is wanted so far, in this order.
    /// These will be wanted, in this order: `first`, or after all that is wanted so far.
    /// What the module `k` shows under the hash `content` is kept from now on, for those who judge its readers' files.
    /// where threads wait that can fetch meanwhile
    /// whether a job ends when a module's job waits for its thread
    A: Send + 'static,
    all: Arc<Fetched<String, bool, (Said, Option<ReadAhead>)>>,
    asked: Vec<bool>,
    bytes: usize,
    came: Condvar,
    fetch: Box<dyn Fn(&K, A, Stack) -> Came<K, A, V> + Send + Sync>,
    Fetched::new((workers, most, true), |_, file: LateFile, _| {
    files: Arc<Mutex<crate::hash::TextMap<String, ReadAhead>>>,
    fn a_job(&self, stack: antt_terms::StackBudget) {
    fn drop(&mut self) {
    fn goes_on(self: &Arc<Self>, mut held: MutexGuard<'_, State<K, A, V>>) -> bool {
    fn held(&self) -> MutexGuard<'_, State<K, A, V>> {
    fn hold(&self, header: &Header, bytes: &[u8]) -> Option<Held> {
    fn put(&self, name: &str, cell: Option<Arc<OnceLock<Option<List>>>>) {
    fn what_is_fetched_is_bounded_taken_once_and_unwinds_where_it_is_taken() {
    gives_way: bool,
    idle: OnceLock<Arc<Condvar>>,
    InHand,
    jobs: usize,
    K: Clone + Eq + std::hash::Hash + Send + 'static,
    late_files(workers, 4 * MOST)
    left: usize,
    lists: Arc<Lists>,
    look: Arc<Mutex<Option<Looked>>>,
    most: usize,
    not_at_hand: Arc<Fetched<String, bool, ()>>,
    parts: Arc<tree::Parts>,
    plugins: crate::plugin::Plugins,
    pub all: Arc<Fetched<usize, ToFetch, WholeFile>>,
    pub held: Option<Held>,
    pub intact: Option<Result<(), String>>,
    pub lists_of_parts:
    pub openings: Arc<ForLoads>,
    pub shown: Option<Option<Arc<Shown>>>,
    pub stated: Option<Option<Stated>>,
    pub(crate) fn forgets(&self, the_taken: bool) {
    pub(crate) fn lines(&self) -> Arc<Fetched<usize, Arc<[u8]>, Option<Rows>>> {
    pub(crate) fn room_for(&self, most: usize) -> usize {
    pub(crate) fn take(self: &Arc<Self>, k: &K) -> Option<V> {
    pub(crate) fn wanted(self: &Arc<Self>, all: Vec<(K, A)>, first: bool) {
    pub(super) fn begin(
    pub(super) fn begin(g: &DepGraph, workers: Arc<Workers>) -> ForTurns {
    pub(super) fn end(&self) {
    pub(super) fn fetch_ahead(
    pub(super) fn fetch_in_order(&mut self, at: usize, known: (&[bool], &[bool])) {
    pub(super) fn file(&self, name: &str) -> Option<ReadAhead> {
    pub(super) fn file_to_open(&self, k: usize) -> Option<LateFile> {
    pub(super) fn forgets(&self) {
    pub(super) fn keeps_the_list(&self, k: usize, content: &str, list: Option<Arc<Shown>>) {
    pub(super) fn look(&self, text: &ModuleText) -> Option<tree::Look> {
    pub(super) fn new(
    pub(super) fn one(&self, stack: Stack) -> bool {
    pub(super) fn tells_the_jobs(&self, k: usize, list: Option<Arc<OnceLock<Option<List>>>>) {
    pub(super) fn wakes(&self, idle: Arc<Condvar>) {
    pub(super) fn wanted(&self, mut all: Vec<(String, bool)>) {
    Ready(Box<std::thread::Result<V>>, usize),
    slots: crate::hash::TextMap<K, Slot<V>>,
    state: Mutex<State<K, A, V>>,
    Taken,
    todo: std::collections::VecDeque<(K, A)>,
    use super::*;
    V: Send + 'static,
    workers: Arc<Workers>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[cfg(test)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! what has not been fetched it reads as ever. What a job works out from other modules' files ([`Held`]) counts only if their files in this run have the same content hashes. So a fetched value lets nothing through that its turn would find wrong. But a visit that would have run out of stack may go on, and a file that another run has written since is not looked at again.
//! What the thread that chooses is about to read, read ahead of it by jobs of the pool. A fetched value is what that thread would have read itself, held to the same sums;
/// [`Fetched::most`], for visits, turns and openings.
/// A look, with the text and what its plug-in said, which are all that it was made of. It holds the text, so that the text's address is not used again.
/// A module's name, its file with the head that was read, and whether hashes are stated for it.
/// A module's place in the graph, a content hash, and what a file with that hash shows.
/// A small part of it, since many jobs run at once.
/// A value, about how many bytes it holds, and what will be wanted after it.
/// All the reads of a file that have an owner hold against the lists under these content hashes: how many they are, and each owner's place in the graph with its hash.
/// By module. A job makes the cell of its file as it begins, and fills it before it waits for another.
/// Files, read whole for their modules' turns.
/// The files of the modules that a load is about to open.
/// Values by `K`, each fetched from an `A`.
/// What a job may use of its thread's stack. `None`: it is not known, and nothing is parsed that could go deep.
/// What a turn works out from a file with nothing of the session.
/// What the plug-in said, and the look of the module if the plug-in builds it.
/// What the visits will ask of plug-ins, of the cache and of the parts. (The texts of files go to the resolver: [`tree::ReaderAhead`].)
const A_JOBS_STACK: usize = 4 << 20;
const MOST: usize = 64 << 20;
enum Slot<V> {
fn late_files(workers: Arc<Workers>, most: usize) -> Arc<ForLoads> {
impl DepGraph {
impl Drop for ForVisits {
impl ForLoads {
impl ForTurns {
impl ForVisits {
impl Lists {
impl<K, A, V> Fetched<K, A, V>
mod tests {
pub(crate) struct Fetched<K, A, V> {
pub(crate) type ForLoads = Fetched<usize, LateFile, Option<ReadLate>>;
pub(super) fn for_loads(workers: Arc<Workers>) -> Arc<ForLoads> {
pub(super) struct ForTurns {
pub(super) struct ForVisits {
pub(super) struct WithTheFile {
pub(super) type Came<K, A, V> = (V, usize, Vec<(K, A)>);
struct Lists(Mutex<crate::hash::TextMap<String, Arc<OnceLock<Option<List>>>>>);
struct State<K, A, V> {
type Held = (usize, Vec<(usize, Arc<str>)>);
type List = (usize, Arc<str>, Arc<Shown>);
type Looked = (Arc<str>, Option<crate::plugin::Supplied>, tree::Look);
type Said = Option<(crate::plugin::SaidAhead, Option<Looked>)>;
type Stack = Option<antt_terms::StackBudget>;
type ToFetch = (String, LateFile, bool);
type WholeFile = Option<(CachedFile, WithTheFile)>;
use antt_formats::rows::Rows;
use crate::artifact::{Header, LateFile, ReadLate, Shown};
use std::sync::{Arc, Condvar, Mutex, MutexGuard, OnceLock, PoisonError};
use super::*;
use super::graph::ReadAhead;
use super::walks::{Of, Workers};
where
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
