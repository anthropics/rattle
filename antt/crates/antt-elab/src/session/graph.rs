// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The import graph.

use super::*;

/// That no `use` line of a module can bring a definition in from the module that declares it ([`DepGraph::no_use_line_brings`]).
struct NoUseLine {
    /// that, and why: a sentence but for its full stop
    why: String,
    /// the module that declares the definition
    module: String,
    /// the name that it was declared by
    declared: String,
    /// the definition, if its row there is `pub`, so that it is the module alone that is out of reach: then another module
    /// can pass it on
    public: Option<crate::ast::GlobalId>,
}

impl Way {
    fn place(&self, name: &str) -> Option<usize> {
        self.places.get(name).copied()
    }

    fn push(&mut self, name: &str) {
        self.places.insert(name.to_string(), self.names.len());
        self.names.push(name.to_string());
    }

    fn pop(&mut self) {
        if let Some(name) = self.names.pop() {
            self.places.remove(&name);
        }
    }
}

/// The first words of a [`WhyNot::Cycle`] ([`DepGraph::take_in_order`], [`DepGraph::visit_named`]).
pub(crate) const A_CYCLE: &str = "import cycle: ";

/// What a report gives as the reason where a checked file's paths were set aside ([`DepGraph::settle_the_mentions`]) and the module was then made from its text.
const ON_A_CYCLE: &str = "a module path that the checked file lists would have closed an import cycle, so the module was checked from its text";

/// A module that a text's dotted name begins with ([`DepGraph::mentioned_in`]), on its way to being an edge.
pub(super) struct Mention<T> {
    /// the module that the name stands in; `None`: the entry
    from: Option<usize>,
    /// the module that it names
    written: Link,
    /// where the first such name stands
    at: Span,
    /// `Err`: why the module may not be named from there, or could not be loaded. `Ok`: nothing yet, or the module once it is loaded
    to: Result<T, WhyNot>,
}

impl DepGraph {
    /// [`LibraryChecked::cached_with_natives`] among `modules`. `standing`: those that the record of what was judged says so of.
    pub(super) fn cached_with_natives(
        &self,
        modules: &[ModuleReport],
        standing: &crate::hash::TextSet<String>,
    ) -> Vec<String> {
        // (of a module that was taken from the cache, the file that the graph read is the file that was taken)
        let names_an_extension = |m: &&ModuleReport| {
            let of_it = self.index.get(&m.name).map(|&k| &self.mods[k]);
            let file = of_it.and_then(|it| it.artifact.as_ref());
            m.origin.taken_from_its_file().is_some()
                && (file.is_some_and(|file| file.head().natives().is_some_and(|n| !n.is_empty()))
                    || of_it.is_some_and(|it| !it.natives_beneath.is_empty())
                    || standing.contains(&m.name))
        };
        (modules.iter().filter(names_an_extension))
            .map(|m| m.name.clone())
            .collect()
    }

    pub(super) fn asks_anew_what_is_passed_on(
        &mut self,
        resolve: &mut Resolve<'_>,
        opts: &CheckOptions,
    ) {
        let texts = resolve.kept().map(|kept| kept.lent());
        let project = (resolve.project()).map(|(project, _)| (project, resolve.plugins()));
        self.passes = crate::passes::Tables::new(&opts.passes, project)
            .over(texts.unwrap_or_default())
            .into();
    }

    /// The module `k`, which nothing imports, is visited again, for the text `src` that `resolve` gives now. `false`: that has other `mod` lines, or cannot be visited.
    pub(super) fn takes_another_text(
        &mut self,
        k: usize,
        src: std::sync::Arc<str>,
        resolve: &mut Resolve<'_>,
        cache: Option<&Cache>,
    ) -> bool {
        let text = ModuleText {
            src,
            ..self.mods[k].text.clone()
        };
        let name = &*text.name;
        if let (Some(kept), Some(path)) = (resolve.kept(), &text.path) {
            kept.forget_the_text(name);
            kept.keep_text(name, path, &text.src);
        }
        let look = tree::Look::of(&text, self.budget, resolve);
        let was = self.mods[k].facts.header.clone();
        match look.ok().and_then(|it| it.header.ok()) {
            Some(now) if now == was => {}
            Some(now) if now.mods == was.mods => self.tree.keep_no_rows(),
            _ => return false,
        }
        self.nodes.forget(name);
        self.stopped_by_its_text.remove(&k);
        self.over_a_part.get_mut().remove(&k);
        self.dropped.extend(Vec::from_iter(self.imports(k)));
        let mut index = std::mem::take(&mut self.index);
        index.remove(name);
        self.again = Some(k);
        let visited = self.visit_named(name, &mut index, &mut Way::default(), resolve, cache);
        (self.index, self.again) = (index, None);
        self.settle_the_mentions_late(self.admitted_upto, resolve, cache);
        self.put_in_order();
        visited.is_ok()
    }

    /// By module: its place in the order of a graph that has the root `k` alone.
    pub(super) fn places_below(&self, k: usize) -> Vec<usize> {
        let mut places = vec![usize::MAX; self.mods.len()];
        let order = self.dependencies_first([k], 0).0.into_iter().enumerate();
        order.for_each(|(at, j)| places[j] = at);
        places
    }

    /// Frees what nothing reads after the checking loop and [`standing::Front::close`]. [`DepGraph::imports`] still answers: each module's imports move to `looked_at`.
    pub(super) fn the_loop_is_over(&mut self) {
        self.outside.take();
        self.sets_to_come.take();
        self.reach_pieces.take();
        self.shown.take();
        self.heads_written.take();
        self.sums.take();
        self.export_hash = Default::default();
        (self.views, self.links, self.passes, self.by_number) = Default::default();
        self.stated = Default::default();
        self.tree.keep_the_lines_alone();
        let no_facts = SourceFacts::default();
        for k in 0..self.mods.len() {
            let mut imports = self.imports(k).collect();
            crate::hash::fit(&mut imports);
            let m = &mut self.mods[k];
            (m.edges, m.written, m.looked_at) = (Vec::new(), 0, imports);
            (m.idle, m.heads, m.source_hash, m.cached_at) = Default::default();
            m.facts = no_facts.clone();
        }
    }
}

/// What the visits found for the imports that plug-ins state. The keys are addresses, so what they point to is held: names and lists here, links in [`DepGraph::links`].
/// To be emptied whenever those links or the tree's `reached` are.
#[derive(Default)]
pub(super) struct OfStatedImports {
    links: Map<usize, (std::sync::Arc<str>, Link)>,
    /// each list that [`Modules::may_begin_with`] gave: its address stands for a library
    libraries: Map<usize, std::sync::Arc<[String]>>,
    /// by library and link: the module it led to, and the length of the name of the module to which that is private (0: none)
    led: Map<(usize, usize), (usize, usize)>,
}

impl ByName {
    pub(super) fn new() -> ByName {
        ByName::default()
    }

    fn remove(&mut self, name: &str) {
        self.sorted.remove(name);
        self.hashed.remove(name);
    }

    fn insert(&mut self, name: String, k: usize) {
        self.sorted.insert(name.clone(), k);
        self.hashed.insert(name, k);
    }
}

impl std::ops::Deref for ByName {
    type Target = crate::hash::TextMap<String, usize>;
    fn deref(&self) -> &Self::Target {
        &self.hashed
    }
}

/// For each module whose list was removed from [`DepGraph::shown`]: the answers of [`crate::artifact::Shown::a_row_for_a_module`] for the view from outside and for the whole table.
#[derive(Default)]
pub(super) struct ListsGone(Map<usize, [bool; 2]>);

impl ListsGone {
    pub(super) fn a_row_for_a_module(&self, k: usize, seen: crate::artifact::Seen) -> Option<bool> {
        Some(self.0.get(&k)?[usize::from(seen == crate::artifact::Seen::Whole)])
    }
}

/// A list of fewer bytes is not worth a second read. (In this crate's tests every list counts as long, so that they all take that road.)
const A_LONG_LIST: usize = if cfg!(test) { 1 } else { 8 << 10 };

impl Told {
    pub(super) fn a_whole_load(&self, items: usize, nodes: usize) {
        let (m, i, n) = self.whole.get();
        self.whole.set((m + 1, i + items, n + nodes));
    }
}

impl TimeSpent {
    pub(super) fn new() -> TimeSpent {
        TimeSpent {
            since: std::time::Instant::now(),
            on: SpentOn::Choosing,
            all: Default::default(),
        }
    }

    pub(super) fn now_on(&mut self, next: SpentOn) {
        let now = std::time::Instant::now();
        self.all[self.on as usize].0 += now - self.since;
        self.all[next as usize].1 += 1;
        (self.since, self.on) = (now, next);
    }

    pub(super) fn said(mut self) -> String {
        self.now_on(SpentOn::Choosing);
        let of = |on: SpentOn| {
            let (time, times) = self.all[on as usize];
            format!("{:.1} s ({times})", time.as_secs_f64())
        };
        format!(
            "choosing what is next {}, waiting for threads {}, judging and loading files {}, beginning modules {}, closing them {}, their files' lines {}, filing and reporting {}",
            of(SpentOn::Choosing),
            of(SpentOn::Waiting),
            of(SpentOn::Judging),
            of(SpentOn::Beginning),
            of(SpentOn::Closing),
            of(SpentOn::Lines),
            of(SpentOn::Filing),
        )
    }
}

impl ByNeedTold {
    pub(super) fn of(loader: &crate::by_need::Loader) -> ByNeedTold {
        ByNeedTold {
            opened: loader.opened(),
            held: loader.held,
            entered: (loader.brought, loader.nodes),
            at_openings: loader.at_openings,
            bodies: (loader.bodies_withheld(), loader.given),
        }
    }
}

pub(super) type Waits = (usize, std::sync::Arc<crate::scope::SetToCome>);

/// A module's cached file as the graph holds it.
pub(crate) enum CachedFile {
    /// Its head alone, bytes and parsed. A graph that may leave modules unopened reads no more of a file until more is
    /// wanted ([`DepGraph::read_whole`]), which is at its module's own turn. And a file whose module has been left unopened or
    /// loaded from it is cut down to this, or to the last line of the bytes ([`DepGraph::let_go_of_the_rest`]); so is a file below until then ([`DepGraph::let_go_till_its_turn`]).
    Head(Vec<u8>, Box<crate::artifact::HeadAlone>),
    /// the whole file, and its header parsed
    Whole(Vec<u8>, Box<crate::artifact::Header>),
    /// a part, which the graph shares with its tree
    Part(tree::Part),
}

impl CachedFile {
    /// The file's bytes, as far as they are held.
    pub(super) fn bytes(&self) -> &[u8] {
        match self {
            CachedFile::Head(bytes, _) | CachedFile::Whole(bytes, _) => bytes,
            CachedFile::Part(part) => &part.0,
        }
    }

    /// The file at `place`, or its head alone; or why there is no usable artifact there. `Err(Err(_))`: it could
    /// not be read.
    pub(crate) fn read(
        place: &ReadFrom,
        head_alone: bool,
        allow_holes: bool,
    ) -> Result<CachedFile, Result<String, std::io::Error>> {
        let bytes = match head_alone {
            true => place.head(),
            false => place.bytes(),
        };
        let bytes = bytes.map_err(Err)?;
        if !allow_holes && crate::artifact::Header::states_holes(&bytes) {
            return Err(Ok(crate::artifact::HOLED_FILE.to_string()));
        }
        match head_alone {
            true => crate::artifact::HeadAlone::parse(&bytes)
                .map(|h| CachedFile::Head(bytes, Box::new(h))),
            false => crate::artifact::Header::parse(&bytes)
                .map(|h| CachedFile::Whole(bytes, Box::new(h))),
        }
        .map_err(Ok)
    }

    pub(crate) fn head(&self) -> crate::artifact::Head<'_> {
        match self {
            CachedFile::Head(_, alone) => alone.head(),
            CachedFile::Whole(_, header) => header.head(),
            CachedFile::Part(part) => part.1.head(),
        }
    }

    /// Whether it is of this build, and of the text with this hash.
    pub(super) fn is_of(&self, source: &str) -> bool {
        let head = self.head();
        head.kernel() == crate::artifact::kernel_id() && head.source() == source
    }

    /// The whole file and its header, if the graph holds them. A part may lack its clusters ([`Self::to_load`]).
    pub(crate) fn whole(&self) -> Option<(&[u8], &crate::artifact::Header)> {
        match self {
            CachedFile::Head(..) => None,
            CachedFile::Whole(bytes, header) => Some((bytes, header)),
            CachedFile::Part(part) => Some((&part.0, &part.1)),
        }
    }

    /// [`Self::whole`], with the clusters of a part that were left in its archive.
    pub(super) fn to_load(&self) -> Result<(&[u8], &crate::artifact::Header), String> {
        if let CachedFile::Part(part) = self
            && let Some(afar) = &part.0.2
        {
            return afar.whole(&part.1.content).map(|it| (&it.0[..], &it.1));
        }
        Ok(self.whole().expect("not left unopened, so read whole"))
    }

    /// The checksum's verdict on what is held: the head's on a head, the file's on a file. `None` for a source-only
    /// marker, which has neither. To be asked when the file has just been read.
    pub(super) fn intact(&self) -> Option<Result<(), String>> {
        match self {
            _ if self.head().source_only() => None,
            CachedFile::Head(bytes, alone) => Some(alone.head().head_intact(bytes)),
            CachedFile::Whole(bytes, header) => Some(header.intact(bytes)),
            CachedFile::Part(part) => Some(part.1.intact(&part.0)),
        }
    }

    /// The file at `place` whole, which must begin with the head that is held: `Err` if it cannot be read, begins with
    /// another head, or does not parse.
    pub(crate) fn rest_read(
        &self,
        place: &ReadFrom,
    ) -> Result<(Vec<u8>, crate::artifact::Header), String> {
        let CachedFile::Head(head, alone) = self else {
            unreachable!("asked of a head alone")
        };
        let bytes = (place.bytes()).map_err(|e| format!("it can no longer be read: {e}"))?;
        if !alone.begins(head, &bytes) {
            return Err("it was written anew since this run read its head".into());
        }
        crate::artifact::Header::parse(&bytes).map(|header| (bytes, header))
    }

    /// [`CachedFile::rest_read`] for whoever gives the head up for the whole: what was parsed of the head is kept, and its lines are not parsed again.
    fn with_the_rest(self, place: &ReadFrom) -> Result<CachedFile, String> {
        let CachedFile::Head(head, alone) = self else {
            unreachable!("asked of a head alone")
        };
        let bytes = (place.bytes()).map_err(|e| format!("it can no longer be read: {e}"))?;
        if !alone.begins(&head, &bytes) {
            return Err("it was written anew since this run read its head".into());
        }
        let header = alone.with_the_rest(&bytes)?;
        Ok(CachedFile::Whole(bytes, Box::new(header)))
    }
}

/// A line or a path of a module's, where it stands, and the module to which it leads. (A large check holds millions, so the reason is boxed.)
pub(super) type Edge = (Link, Span, Result<usize, Box<WhyNot>>);

/// One module's artifact as [`fetched::ForVisits`] found it: exactly what [`DepGraph::visit`]
/// would have read, parsed and digested itself.
pub(super) struct ReadAhead {
    /// where it was met, or looked for in vain ([`below::read_first`])
    pub at: ReadFrom,
    /// the file, or why the cache holds no usable artifact
    pub artifact: Result<CachedFile, String>,
    /// the digest's verdict on the bytes (`None` for a source-only marker or no artifact)
    pub intact: Option<Result<(), String>>,
    /// [`DepModule::hashes_stated`], if it will be asked
    pub hashes_stated: Option<bool>,
}

/// [`DepModule::artifact_unusable`] where no file could be read.
pub(super) const NO_ARTIFACT: &str = "no artifact";
/// The same, where the file that was read is a part ([`crate::carried`]).
const A_PART_LIES_THERE: &str =
    "a part of the module lies where the module's own checked file belongs";

impl DepModule {
    /// Notes that `stopped` stopped this module, and gives what stands for the module from now on: what its importers are
    /// told ([`not_importable`]).
    pub(super) fn stopped_by<T>(&self, stopped: &ElabError) -> Result<T, WhyNot> {
        self.stopped_for.set(NotTheTexts::of(stopped));
        Err(not_importable(&self.text.name, stopped, None))
    }

    /// [`DepModule::stopped_by`] where `stopped` says in words that an import cannot be had. `below`: of that import, if its own check had stopped.
    pub(super) fn stopped_for_want_of<T>(
        &self,
        stopped: &ElabError,
        below: Option<StoppedBelow>,
    ) -> Result<T, WhyNot> {
        self.stopped_for.set(NotTheTexts::of(stopped));
        Err(not_importable(&self.text.name, stopped, below))
    }

    /// Its cached file; of a module that is not read, the head, which is read now.
    pub(super) fn file(&self) -> Option<&CachedFile> {
        match &self.unread {
            Some(unread) => unread.file(&self.text.name),
            None => self.artifact.as_ref(),
        }
    }

    /// What the file that this run wrote, or else its cached file, shows its readers, if its content hash is `content`. (Where the graph does not hold the file whole, the list is read from what lies at its place.)
    pub(super) fn shown_by_file(&self, content: &str) -> Option<crate::artifact::Shown> {
        if let Some(at) = self.written_at.get() {
            return at.shown(content);
        }
        let held = self.artifact.as_ref().and_then(CachedFile::whole);
        if let (None, Some(at)) = (held, &self.cached_at) {
            return at.shown(content);
        }
        let (bytes, header) = self.file()?.whole()?;
        (header.shown(bytes).ok()).filter(|_| header.content == content)
    }

    pub(super) fn fetched<T>(
        &self,
        what: impl FnOnce(&mut fetched::WithTheFile) -> Option<T>,
    ) -> Option<T> {
        what(self.for_its_turn.borrow_mut().as_mut()?)
    }

    /// The `n`th of the steps from this module to those that the order puts before it. The inner `None`: the edge failed, or is taken later; the outer: there are no more.
    pub(super) fn comes_after(&self, n: usize) -> Option<Option<usize>> {
        let not_late = |d: &usize| n < self.written || !self.came_late.contains(d);
        match self.edges.get(n) {
            Some((_, _, to)) => Some(to.as_ref().ok().copied().filter(not_late)),
            None => (self.looked_at.iter().chain(&self.came_late))
                .nth(n - self.edges.len())
                .map(|&d| Some(d)),
        }
    }

    /// It stays after what the paths that were read ahead lead to, whichever of those edges go.
    pub(super) fn keeps_its_place(&mut self) {
        let paths = self.edges[self.written..].iter();
        let paths = paths.filter_map(|(_, _, to)| to.as_ref().ok().copied());
        let early = Vec::from_iter(paths.filter(|d| !self.came_late.contains(d)));
        self.came_late.splice(..0, early);
    }

    pub(super) fn lacks_its_text(&self) -> bool {
        self.unread.as_ref().is_some_and(|it| it.filled)
    }

    fn view_opened(&self, tree: &tree::Tree) -> crate::artifact::Seen {
        match tree.has_no_child(&self.text.name) {
            true => crate::artifact::Seen::FromOutside,
            false => crate::artifact::Seen::Whole,
        }
    }

    /// Which view of its table is opened, if the module can be opened late ([`DepGraph::to_open_late`]). `a_row_for_a_module`: whether that view has a row for a module whose table the loader cannot have; `None` if
    /// the list of what its file shows cannot be read.
    pub(super) fn may_wait(
        &self,
        tree: &tree::Tree,
        a_row_for_a_module: impl FnOnce(crate::artifact::Seen) -> Option<bool>,
    ) -> Option<crate::artifact::Seen> {
        let seen = self.view_opened(tree);
        let may = (self.text.plugin.as_ref())
            .is_none_or(|said| said.built.is_some() || said.syntax.is_empty());
        (may && !a_row_for_a_module(seen)?).then_some(seen)
    }

    /// For the checked file: the links of [`SourceFacts::imports_written`] to modules that could be `had`, or that a path led to and that could not.
    pub(super) fn links_written(&self, had: bool) -> Vec<String> {
        let failed = self.edges[self.written..].iter().filter(|it| it.2.is_err());
        let failed = Vec::from_iter(failed.map(|it| &it.0));
        let links = self.facts.imports_written.iter().map(|(link, _)| link);
        (links
            .filter(|it| failed.contains(it) != had)
            .map(Link::to_string))
        .collect()
    }

    pub(super) fn has_tactics(&self) -> bool {
        (self.text.plugin.as_ref()).is_some_and(|said| !said.tactics.is_empty())
    }

    /// Whether a file for it was read from the cache directory, even one that does not parse.
    pub(super) fn artifact_found(&self) -> bool {
        self.artifact.is_some()
            || (self.artifact_unusable.as_deref()).is_some_and(|why| why != NO_ARTIFACT)
    }

    pub(super) fn has_no_file_to_judge(&self) -> bool {
        self.unread.is_none() && (self.artifact.as_ref()).is_none_or(|it| it.head().source_only())
    }

    /// Whether its cached file states a declaration that was refused, whose words are not kept: such a file serves the module's readers alone, and the module is made from source at its turn
    /// ([`crate::artifact::Stated::refused`]).
    pub(super) fn file_states_a_refusal(&self) -> bool {
        self.kept.is_none()
            && (self.artifact.as_ref()).is_some_and(|file| !file.head().refused().is_empty())
    }

    fn has_a_path_that_failed_as_a_cycle(&self) -> bool {
        (self.edges[self.written..].iter())
            .filter_map(|(_, _, to)| to.as_ref().err())
            .any(|why| matches!(**why, WhyNot::Cycle { .. }))
    }

    /// What the file states that this run writes for it. A check that writes an interface hands on parts and no cached files, so there a file says `alone` only if the module's own check met the budget: an inherited mark would outlast its cause.
    pub(super) fn filed_under(&self, opts: &CheckOptions) -> crate::artifact::MadeUnder {
        let mut it = self.made_under(opts);
        it.bytes_alone &= self.met_the_budget.get() || !opts.writes_an_interface();
        it
    }

    /// What its part states.
    pub(super) fn made_under(&self, opts: &CheckOptions) -> crate::artifact::MadeUnder {
        crate::artifact::MadeUnder {
            bytes_alone: self.bytes_alone.get(),
            ..crate::artifact::made_under(&opts.limits)
        }
    }

    /// Whether its cached file is passed over at this turn with no look at its reads.
    pub(super) fn file_is_not_judged(&self) -> bool {
        self.file_states_a_refusal()
            || self.paths_set_aside().is_some()
            || self.file_is_of_another_text()
    }

    /// Whether its cached file was written for another text of the module, or by another build. [`crate::artifact::Header::valid_for`] refuses such a file without looking at any other module's file.
    pub(super) fn file_is_of_another_text(&self) -> bool {
        !self.is_part() && (self.artifact.iter()).any(|file| !file.is_of(&self.source_hash))
    }

    /// Why the paths of its checked file were set aside, if they were.
    pub(super) fn paths_set_aside(&self) -> Option<&str> {
        match &self.facts.paths_from {
            PathsFrom::Nobody(why) => Some(why),
            _ => None,
        }
    }

    /// Whether its cached file was read in a directory below the cache.
    pub(super) fn lies_below(&self) -> bool {
        self.artifact_found() && self.cached_at.as_ref().is_some_and(ReadFrom::lies_below)
    }

    /// Where in the cache's own directory this run writes its file or a marker.
    pub(super) fn place(&self, cache: &Cache) -> std::path::PathBuf {
        match self.at_its_second_place.get() {
            true => cache.second_place_of(&self.text.name),
            false => cache.path_of(&self.text.name),
        }
    }

    /// [`ModuleReport::checked_file_at`].
    pub(super) fn found_at(&self) -> Option<std::path::PathBuf> {
        (self.cached_at.as_ref().filter(|_| self.artifact_found())).map(ReadFrom::told)
    }

    /// Whether all that the session has of it is a part ([`crate::carried`]): some of its items and rows, and no text.
    pub(super) fn is_part(&self) -> bool {
        (self.unread.as_ref()).is_some_and(|it| it.at.is_none())
            || (self.artifact.as_ref()).is_some_and(|file| file.head().part().is_some())
    }

    /// Whether its plug-in fills it with groups ([`crate::plugin::PluginModule::built`]).
    pub(super) fn is_built(&self) -> bool {
        self.text.is_built()
    }
}

/// What the import graph needs of a module's source: what its header says ([`tree::Header`]), and, worked out from
/// that and the tree when the graph is built, the modules that its `use` paths begin with. Both are read off the
/// text and the tree in every run, so no run believes the cache about the project's structure: not which modules
/// there are, nor who may name them.
#[derive(Clone, Debug, Default)]
pub(super) struct SourceFacts {
    pub(super) header: std::sync::Arc<tree::Header>,
    /// the modules that the header's paths begin with, as written and in source order, each once, the built-in
    /// modules left out ([`DepGraph::begun_with`]); then the modules that `paths` leads to, in the order of those names. (Also recorded in the
    /// module's checked artifact, `--@ imports-written` and `--@ not-had`. There
    /// [`DepGraph::lost_mention`] reads them to know where the names led.)
    pub(super) imports_written: Vec<(Link, Span)>,
    /// the same with the built-in modules among them, each with whether its `mod` line is marked `pub`
    /// ([`tree::Found::public`])
    pub(super) begins: Vec<(Link, bool)>,
    /// of a module that is filled: those of them to which the header's paths lead, be they stated as imports too or not
    led_to_by_lines: crate::hash::TextSet<Link>,
    /// how many of `imports_written`, and of `begins`, from the first, the header's lines gave. The rest are what `paths` leads to
    /// ([`DepGraph::mentioned_in`])
    by_lines: (usize, usize),
    /// the leaves of the header's `use` lines that nothing uses, by their places: as the module's checked file states
    /// them, if it is of this build and for this very text, and then as the reading ahead finds them ([`ByNamesAlone::unused`])
    pub(super) unused: Vec<Span>,
    /// the dotted names of the text that were read as paths ([`crate::scope::Asked::paths`]), each spelling once, in the order in which they
    /// were first read: as the module's checked file states them, if it has one of this build for this very text; then, once the module is read with
    /// nothing elaborated, as that reading gave them ([`DepGraph::go_by_the_paths_read`])
    pub(super) paths: Vec<crate::scope::PathRead>,
    paths_from: PathsFrom,
    /// a `pub use` line passes on a module whose `mod` line is not `pub`
    pub(super) passes_on_a_private_module: bool,
}

/// Who says which names of a module's text are paths ([`SourceFacts::paths`]).
#[derive(Clone, Debug, Default, PartialEq)]
enum PathsFrom {
    /// A reading of the text in this run; or a part, a lower step's file, or a file whose refusals are kept; or nothing has been said yet.
    #[default]
    TheText,
    /// The module's checked file, which is of this very text. Whether the names are still read so is known at the module's turn: a table that the text takes names from may cover one by now,
    /// or the header may stop. Until then the edges for them fetch modules and give the order. No cycle is refused over them alone.
    ItsFile,
    /// The file's word has been set aside, with its edges ([`DepGraph::without_the_paths_of_its_file`]). The file is not judged until the text has been read.
    /// The string is the reason that the report gives if the module is then made from its text.
    Nobody(String),
}

impl SourceFacts {
    /// From the text's header alone, as it was scanned ([`tree::Look`]): what [`tree::Header::of_cst`] gives for a text
    /// that parses. ([`DepGraph::ensure_parsed`] holds the two to each other.) A text whose header can be read has its
    /// `use` lines followed even if the rest does not parse; one whose header cannot be read has none.
    fn of(look: &tree::Look) -> SourceFacts {
        SourceFacts {
            header: look.header.clone().unwrap_or_default(),
            ..SourceFacts::default()
        }
    }
}

/// For tests: the header of `src` as [`SourceFacts::scanned`] reads it, and as the parsed text has it if it parses.
#[cfg(test)]
pub(crate) fn header_scanned_and_parsed(
    src: &str,
    stack: antt_terms::StackBudget,
) -> (tree::Header, Option<tree::Header>) {
    (
        match tree::Header::scanned(src, stack) {
            Err(tree::Unread::NoStack) => panic!("stack enough"),
            scanned => scanned.unwrap_or_default(),
        },
        // (no plug-in is at hand here: the uses end by the counted pair)
        parse_module(src, token::Guests::NONE)
            .ok()
            .map(|(t, c)| tree::Header::of_cst(src, &t, &c)),
    )
}

impl DepGraph {
    /// Whether module `k` reaches other libraries than its file says, and the reads that go by that hold under `named`, so that the file can be judged apart all the same. Only of a file in the cache's own
    /// directory, in a check that holds no part.
    pub(super) fn only_its_reach_has_moved(
        &mut self,
        k: usize,
        reaches: &[String],
        named: impl Fn(&str) -> bool,
    ) -> bool {
        let m = &self.mods[k];
        let moved = |it: &CachedFile| !it.head().source_only() && it.head().reaches() != reaches;
        if self.over_parts
            || m.lies_below()
            || m.file_is_not_judged()
            || !m.artifact.iter().any(moved)
        {
            return false;
        }
        _ = self.read_whole(k);
        let whole = self.mods[k].artifact.as_ref().and_then(CachedFile::whole);
        whole.is_some_and(|(bytes, header)| header.names_modules_as(bytes, named))
    }

    /// [`refresh_reaches`] for the file of module `k`, which is left unopened: the graph goes on with the file that lies at `path`. Says whether it was written.
    pub(super) fn renews_its_reach(
        &mut self,
        k: usize,
        path: &std::path::Path,
        reaches: &[String],
        tells: bool,
    ) -> bool {
        let m = &mut self.mods[k];
        let file = m.artifact.as_ref().expect("it has just been judged");
        let (written, outcome) = refresh_reaches(file.bytes(), path, reaches);
        if tells {
            crate::report::say(format_args!("antt: cache: {}: {outcome}", m.text.name));
        }
        let Some(bytes) = written else { return false };
        let header = crate::artifact::Header::parse(&bytes).expect("it differs in one line");
        m.artifact = Some(CachedFile::Whole(bytes, header.into()));
        true
    }

    /// Whether an edge has failed as a cycle, or leads to the named module, from which all were reached.
    pub(super) fn has_met_a_cycle(&self) -> bool {
        let named = self.named.as_ref().and_then(|it| self.index.get(it));
        (self.mods.iter().flat_map(|m| &m.edges)).any(|(_, _, to)| match to {
            Ok(j) => named == Some(j),
            Err(why) => matches!(**why, WhyNot::Cycle { .. }),
        })
    }

    /// Has the whole of module `k`'s cached file read, if the graph holds its head alone. `Err` ([`CachedFile::rest_read`]'s):
    /// from then on the graph holds no file for the module, and keeps the reason, as for a file that it could not parse.
    pub(super) fn read_whole(&mut self, k: usize) -> Result<(), String> {
        let m = &mut self.mods[k];
        let (Some(CachedFile::Head(kept, head)), Some(path)) = (&m.artifact, &m.cached_at) else {
            return Ok(());
        };
        let fetched = (self.for_turns.as_ref()).and_then(|it| it.all.take(&k)?);
        if let Some((whole, with)) = fetched.filter(|it| head.begins(kept, it.0.bytes())) {
            (m.artifact, *m.for_its_turn.get_mut()) = (Some(whole), Some(with.into()));
            return Ok(());
        }
        let head = m.artifact.take().expect("just seen");
        match head.with_the_rest(path) {
            Ok(whole) => {
                m.artifact = Some(whole);
                Ok(())
            }
            Err(why) => {
                if self.over_parts && path.is_a_steps(&self.plain_below, &m.text.name) {
                    self.lost_files.push(k);
                }
                (m.artifact, m.artifact_intact) = (None, None);
                m.artifact_unusable = Some(why.clone());
                Err(why)
            }
        }
    }

    /// Lets go of most of the head of module `k`'s file, if that lies below, where no run writes. The heads are most of what a large graph holds before the loop, and at its turn the file is read whole.
    fn let_go_till_its_turn(&mut self, k: usize) {
        let below = self.mods[k].lies_below();
        if let Some(CachedFile::Head(head, alone)) = &mut self.mods[k].artifact
            && below
            && !alone.head().source_only()
            && let Some(seal) = crate::artifact::seal_of(head)
        {
            *head = seal.to_vec();
            alone.its_turn_is_over();
        }
    }

    /// Puts the bytes of module `k`'s file aside for whoever opens the module. To be followed by [`DepGraph::let_go_of_the_rest`].
    pub(super) fn keep_whole(&mut self, k: usize) {
        if let Some(file) = &self.mods[k].artifact {
            self.note_the_sum(k, file.bytes());
        }
        if let Some(CachedFile::Whole(bytes, header)) = &mut self.mods[k].artifact {
            let head = bytes[..header.head().ends_at(bytes)].to_vec();
            let whole = std::mem::replace(bytes, head);
            self.kept_whole.borrow_mut().insert(k, whole);
        }
    }

    /// Lets go of all of module `k`'s cached file but its head, once the module has been loaded from it or left unopened. What is asked of
    /// such a module's file from then on goes by its head, but for the list of what it shows: that of an unopened module is kept
    /// (`shown`) until [`DepGraph::let_go_of_the_list`] lets it go, and for a loaded one [`DepModule::shown_by_file`] reads
    /// the list again. A graph holds thousands of files, and the rest is nearly all of a file.
    pub(super) fn let_go_of_the_rest(&mut self, k: usize) {
        // (the head of a file below is read again for the record: no run writes there)
        let for_the_record = self.goes_by_the_record && !self.mods[k].lies_below();
        // (a part lies nowhere by itself, so its rest could not be read again)
        if self.mods[k].is_part() {
            return;
        }
        if let Some(file) = &self.mods[k].artifact
            && !self.heads_written.borrow().contains_key(&k)
        {
            self.note_the_sum(k, file.bytes());
        }
        let held = &mut self.mods[k].artifact;
        *held = match held.take() {
            Some(CachedFile::Whole(bytes, header)) if !header.head().source_only() => {
                let (mut head, alone) = header.cut_to_head(bytes);
                // (only the record of what was judged still reads the other lines)
                if let Some(seal) = crate::artifact::seal_of(&head).filter(|_| !for_the_record) {
                    head = seal.to_vec();
                }
                Some(CachedFile::Head(head, Box::new(alone)))
            }
            other => other,
        };
    }

    /// Lets go of the lines by which the file of module `k` was judged. If every module on its `saw` lines is in the graph, those are kept as places in the graph.
    pub(super) fn is_left_unopened(&mut self, k: usize) {
        let m = &mut self.mods[k];
        if let Some(CachedFile::Head(_, head)) = &mut m.artifact {
            head.its_turn_is_over();
            let place = |module| self.index.get(module).map(|&j| j as u32);
            if let Some(all) = head.head().saw_modules().map(place).collect() {
                m.saw = all;
                head.forgets_what_it_saw();
            }
        }
    }

    /// Lets go of the list of what the module `k` shows, if it is long and the file lies below or is this run's. For whoever asks later it is read again ([`SoFar::shows`]), and then it stays.
    pub(super) fn let_go_of_the_list(&self, k: usize) {
        use crate::artifact::Seen;
        let (mut shown, gone) = (self.shown.borrow_mut(), &mut self.lists_gone.borrow_mut().0);
        let m = &self.mods[k];
        let below = matches!(&m.artifact, Some(CachedFile::Head(..))) && m.lies_below();
        if let Some((_, Some(list))) = shown.get(&k)
            && (below || m.written_at.get().is_some())
            && (list.bytes() >= A_LONG_LIST && !gone.contains_key(&k))
        {
            let rows = [Seen::FromOutside, Seen::Whole].map(|seen| list.a_row_for_a_module(seen));
            gone.insert(k, rows);
            shown.remove(&k);
            self.tells_the_jobs(k, None);
        }
    }

    /// [`DepModule::heads`], by name.
    pub(super) fn libraries_reached_by(&self, k: usize) -> Option<Vec<String>> {
        let (heads, its) = (
            std::sync::Arc::clone(&self.heads),
            self.mods[k].heads.clone()?,
        );
        Some(crate::elab::reached::Reached::new(heads, its).sorted())
    }

    /// Modules enter when the loop has come to the end of the order ([`standing::Front::settle`]), as [`DepGraph::load_roots`] takes them in.
    pub(super) fn take_in_late(
        &mut self,
        [roots, also, fetched]: &[Vec<String>; 3],
        resolve: &mut Resolve<'_>,
        cache: Option<&Cache>,
    ) {
        self.laid_out_from = None;
        let (end, mut index) = (self.order.len(), std::mem::take(&mut self.index));
        let mut stack = Way::default();
        if let Some(ahead) = &self.for_visits {
            ahead.wanted(roots.iter().map(|it| (it.clone(), true)).collect());
        }
        for name in roots {
            let loaded = (self.listed(name, false, resolve).map_err(WhyNot::whole))
                .and_then(|()| self.visit_named(name, &mut index, &mut stack, resolve, cache));
            (self.refused_late).extend(loaded.err().map(|why| (name.clone(), why)));
        }
        self.take_in_lower([also, fetched], &mut index, &mut stack, resolve, cache);
        self.index = index;
        self.settle_the_mentions_late(end, resolve, cache);
    }

    /// Modules that are no roots, by their whole names: those that roots outside the graph reach, and those that are fetched for roots that wait, which count only if a root turns out to reach them.
    fn take_in_lower(
        &mut self,
        [also, fetched]: [&Vec<String>; 2],
        index: &mut ByName,
        stack: &mut Way,
        resolve: &mut Resolve<'_>,
        cache: Option<&Cache>,
    ) {
        for (at, name) in also.iter().chain(fetched).enumerate() {
            let whole = resolve.named_whole(name).ok();
            let k = whole.and_then(|it| self.visit_named(&it, index, stack, resolve, cache).ok());
            match at < also.len() {
                true => self.lost_beneath.extend(k.is_none().then(|| name.clone())),
                false => self.dropped.extend(k),
            }
        }
    }

    /// A module with a line that has failed as a cycle, in a check whose roots were not all taken in at first. Which line of a cycle fails goes by the order of the roots.
    pub(super) fn a_cycle_beside_roots_that_waited(&self) -> Option<usize> {
        (self.front.as_ref()).filter(|(front, _)| front.may_enter() > 0)?;
        let a_cycle =
            |(_, _, to): &Edge| matches!(to, Err(why) if matches!(**why, WhyNot::Cycle { .. }));
        (self.mods.iter()).position(|m| m.edges[..m.written].iter().any(a_cycle))
    }

    /// Module `k`'s direct imports that resolved, and [`DepModule::looked_at`].
    pub(super) fn imports(&self, k: usize) -> impl Iterator<Item = usize> + '_ {
        let m = &self.mods[k];
        (m.edges.iter().filter_map(|(_, _, r)| r.as_ref().ok()))
            .chain(&m.looked_at)
            .copied()
    }

    /// The modules that module `k`'s edges for paths name, as written: their whole names ([`crate::scope::Scoper::with_mentioned`]). And the
    /// native extensions' modules that it begins with ([`natives_among`]). All its edges, if lines in named blocks made some: such a line's path is read as a term's is.
    pub(super) fn mentioned_by(&self, k: usize) -> Vec<String> {
        let m = &self.mods[k];
        let in_blocks = m.facts.header.paths.iter().any(|it| it.block.is_some());
        (m.edges[if in_blocks { 0 } else { m.written }..].iter())
            .map(|(link, ..)| link.written.clone())
            .chain(natives_among(&m.facts.begins))
            .collect()
    }

    /// The same for the entry file.
    pub(super) fn mentioned_by_the_entry(&self, header: &tree::Header) -> Vec<String> {
        let in_blocks = header.paths.iter().any(|it| it.block.is_some());
        (self.entry_edges[if in_blocks { 0 } else { self.entry_written }..].iter())
            .map(|(link, ..)| link.written.clone())
            .chain(natives_among(&self.entry_begins))
            .collect()
    }

    /// For a checked file of this build for the very text of module `k`, of the head `head`: in words, a module on which the paths of the text, asked of the
    /// tree of `mod` lines as it stands now ([`SourceFacts::paths`]), and the file disagree. Its `imports-written` line has the modules
    /// that could be had when the file was written, and its `not-had` line those that could not. No read sees the edits that make the two differ: for a `use` line they show as another set
    /// of imports.
    /// - `imports-written` has the module, and the edge for the path fails now. `pub` was taken off a `mod` line on the way, say; or the edge would close
    ///   a cycle.
    /// - `imports-written` has it, and no name leads to it any more. Its library was taken off the dependencies that the file's library declares, say, and
    ///   is still reached through another.
    /// - A name leads to it now, and `imports-written` lacks it. A library was added, say, and a path that a plug-in saw refused is now read.
    /// - A name leads to it and fails there, now or then, and at the other time did not lead to it. A private child `d` came beside a definition, or went: `M.d.x` was, or is now, a field.
    /// - A `use` line leads to it now and fails there, while other leaves keep the set of imports as it was. A private child came on its way, say.
    ///
    /// Of a file that is `hashed` ([`DepGraph::stated`]) this is not asked for a module that is not at hand and of which the file has no `import` or `saw` line. The file's step took nothing from
    /// that module (it was stopped there, say), so it need not have carried a part of it.
    ///
    /// The file also has what its check asked of the mounts. A question that `mounts` answers otherwise is told first.
    pub(super) fn lost_mention(
        &self,
        k: usize,
        head: crate::artifact::Head<'_>,
        hashed: bool,
        mounts: Option<&antt_text::show::Mounts>,
    ) -> Option<String> {
        let m = &self.mods[k];
        if head.kernel() != crate::artifact::kernel_id() || head.source() != m.source_hash {
            return None;
        }
        let asked = |(_, module): &(&str, &str)| {
            let mut lines = head.imports().iter().chain(head.saw());
            !hashed || !self.is_not_at_hand(module) || lines.any(|line| line.module == *module)
        };
        let means_another = head.asked().iter().find_map(|it| match it {
            AskedOutside::Means(path, meant) => (mounts?.meant(path) != *meant).then_some(path),
            AskedOutside::Mounted(child, library) => {
                (mounts?.child(child).is_none_or(|it| it.1 != *library)).then_some(child)
            }
            AskedOutside::Written(whole, path) => {
                (mounts?.written(whole) != *path).then_some(whole)
            }
            AskedOutside::Below(whole, below) => {
                (mounts?.below_as_written(whole).map(|it| it.0) != *below).then_some(whole)
            }
            AskedOutside::Covered(whole, is) => (mounts?.cover(whole) != *is).then_some(whole),
            _ => None,
        });
        if let Some(path) = means_another {
            return Some(format!("the mounts on the way to {path} have changed"));
        }
        let stated = || (head.imports_written().into_iter().flatten()).map(|it| Link::read(it));
        let written = || m.facts.imports_written.iter().map(|(link, _)| link.lent());
        let not_had = || head.not_had().iter().map(|it| Link::read(it));
        // (mostly the line is as it would be written now, and nothing failed: that needs no sets)
        let by_paths = m.edges[m.written..].iter().map(|(link, ..)| link.lent());
        let last_written = written().rev().take(by_paths.len());
        if m.edges.iter().all(|(_, _, to)| to.is_ok())
            && not_had().next().is_none()
            && stated().eq(written())
            && by_paths.rev().eq(last_written)
        {
            return None;
        }
        let then: crate::hash::TextSet<(&str, &str)> = stated().collect();
        let now: crate::hash::TextSet<(&str, &str)> = written().collect();
        let failed_then: crate::hash::TextSet<(&str, &str)> = not_had().collect();
        let moved = (m.edges[m.written..].iter())
            .map(|(link, _, to)| (link.lent(), to.as_ref().map_or(&failed_then, |_| &then)))
            .find(|(link, then)| !then.contains(link) && asked(link));
        let gone = || (stated().chain(not_had())).find(|link| !now.contains(link) && asked(link));
        let barred = || {
            let failed = m.edges[..m.written].iter().filter(|(_, _, to)| to.is_err());
            (failed.map(|(link, ..)| link.lent())).find(|link| !then.contains(link) && asked(link))
        };
        let lost = (moved.map(|(link, _)| link)).or_else(gone).or_else(barred);
        lost.map(|(_, it)| format!("module {it}, which the text names by a path, has come or gone"))
    }

    /// The modules that `k` imports that count for its place in the unfolding order ([`UnfoldRanks`]): all but those that only `use` lines which
    /// nothing uses name ([`DepModule::idle`]).
    pub(super) fn imports_used(&self, k: usize) -> impl Iterator<Item = usize> + '_ {
        let m = &self.mods[k];
        (m.edges.iter().enumerate())
            .filter(|(at, (link, ..))| *at >= m.written || !m.idle.contains(&link.written))
            .filter_map(|(_, (_, _, r))| r.as_ref().ok().copied())
            .chain(m.looked_at.iter().copied())
    }

    /// The modules, as written, that paths of `header`, the header of the module `from`, begin with and that nothing uses: each leaf whose path
    /// begins with the module is among `unused`, the places of the leaves that nothing uses, in the order of the text.
    fn named_by_idle_lines_alone(
        &mut self,
        header: &tree::Header,
        from: &str,
        unused: &[Span],
        resolve: &mut Resolve<'_>,
    ) -> crate::hash::TextSet<String> {
        if unused.is_empty() {
            return Default::default();
        }
        let found = self.tree.find_all(header, from, resolve);
        Self::idle_among(header, &found, unused)
    }

    /// [`DepGraph::named_by_idle_lines_alone`], given what [`tree::Tree::find_all`] found for `header`, path by path.
    fn idle_among(
        header: &tree::Header,
        found: &[tree::Found],
        unused: &[Span],
    ) -> crate::hash::TextSet<String> {
        let mut idle: crate::hash::TextSet<String> = Default::default();
        if unused.is_empty() {
            return idle;
        }
        // (a leaf's place runs from the last piece of its path through its `as` name: so the path's end lies in it)
        let is_unused = |path: &tree::UsePath| {
            path.places.last().is_some_and(|ends| {
                let leaf = unused.get(unused.partition_point(|leaf| leaf.end < ends.end));
                leaf.is_some_and(|leaf| leaf.start < ends.end)
            })
        };
        let (unused, used): (Vec<_>, Vec<_>) =
            (header.paths.iter().zip(found)).partition(|(path, _)| is_unused(path));
        idle.extend((unused.iter().flat_map(|(_, found)| found.links())).map(|l| l.0.clone()));
        for (written, ..) in used.into_iter().flat_map(|(_, found)| found.links()) {
            idle.remove(written);
        }
        idle
    }

    /// Makes [`DepModule::idle`] of the module `k` anew, by its [`SourceFacts::unused`]. It answers whether that moved.
    pub(super) fn settle_the_idle_lines(&mut self, k: usize, resolve: &mut Resolve<'_>) -> bool {
        let m = &self.mods[k];
        let (header, from, unused) = (
            m.facts.header.clone(),
            m.text.name.clone(),
            m.facts.unused.clone(),
        );
        let idle = self.named_by_idle_lines_alone(&header, &from, &unused, resolve);
        let moved = self.mods[k].idle != idle;
        self.mods[k].idle = idle;
        moved
    }

    /// Those of them that its `use` lines wrote.
    pub(super) fn written_imports(&self, k: usize) -> impl Iterator<Item = usize> + '_ {
        let m = &self.mods[k];
        (m.edges[..m.written].iter()).filter_map(|(_, _, r)| r.as_ref().ok().copied())
    }

    /// The checking loop stands at place `oi` of the order, at the module `k`, whose text has just been read with nothing elaborated
    /// ([`read_by_names_alone`]). `read`: the dotted names that were read as paths. From here on the module's edges past its `use` lines are those that
    /// these names lead to, by the tree of `mod` lines ([`DepGraph::mentioned_in`]):
    /// - An edge that no name leads to is dropped. It came from a checked file that has not held, or from an earlier reading in the same turn.
    /// - A module that a name leads to and no edge is loaded now, with all that its own lines reach, and what has not had its turn is put in
    ///   order again, dependencies first ([`DepGraph::settle_the_mentions`]). So `k` may no longer stand at `oi`: it waits.
    /// - A native extension's module is no file: it goes with what the header begins with ([`built_in_taken_out`]).
    ///
    /// What the checked file will state is laid out as a load from that file lays it out: in the order of the names, and the edges by
    /// name. It answers whether an edge or a native extension's module came or went: then the module's turn is to begin again.
    pub(super) fn go_by_the_paths_read(
        &mut self,
        k: usize,
        oi: usize,
        read: Vec<crate::scope::PathRead>,
        resolve: &mut Resolve<'_>,
        cache: Option<&Cache>,
    ) -> bool {
        let m = &self.mods[k];
        let (header, from, src) = (
            m.facts.header.clone(),
            m.text.name.clone(),
            m.text.src.clone(),
        );
        let (lines, begins_by_lines) = m.facts.by_lines;
        let mut lead_to = |g: &mut DepGraph, read: &[crate::scope::PathRead]| {
            let named = tree::UsePath::all_read_as_paths(&src, read);
            match named.is_empty() {
                true => Vec::new(),
                false => g.mentioned_in(&header, &named, &from, resolve),
            }
        };
        // A name that a plug-in had read only after it was told of a refusal is taken last: if that refusal was for want of a module that another name
        // of this list brings, the next reading may not come to it, and its edge could meanwhile close a cycle that is not there. So
        // while some other name leads to a module that is not known yet, the round goes by those others alone.
        let mut read = read;
        if read.iter().any(|path| path.after_a_refusal) {
            let others: Vec<_> =
                (read.iter().filter(|path| !path.after_a_refusal).cloned()).collect();
            let led_to = lead_to(self, &others);
            let m = &self.mods[k];
            let known: crate::hash::TextSet<&Link> =
                (m.edges[m.written..].iter().map(|(name, ..)| name))
                    .chain(m.facts.begins.iter().map(|(name, _)| name))
                    .collect();
            if led_to.iter().any(|(module, ..)| !known.contains(module)) {
                read = others;
            }
        }
        let mut led_to = lead_to(self, &read);
        let natives = built_in_taken_out(&mut led_to);
        let m = &mut self.mods[k];
        let there: crate::hash::TextSet<Link> =
            led_to.iter().map(|(module, ..)| module.clone()).collect();
        let had: crate::hash::TextSet<Link> =
            (m.edges[m.written..].iter().map(|(name, ..)| name.clone())).collect();
        let changed = m.facts.begins[begins_by_lines..] != natives[..] || there != had;
        m.facts.begins.truncate(begins_by_lines);
        m.facts.begins.extend(natives);
        m.facts.imports_written.truncate(lines);
        (m.facts.imports_written)
            .extend(led_to.iter().map(|(written, at, _)| (written.clone(), *at)));
        (m.facts.paths, m.facts.paths_from) = (read, PathsFrom::TheText);
        let (written, mut at) = (m.written, 0);
        m.edges.retain(|(name, _, to)| {
            at += 1;
            let stays = at <= written || there.contains(name);
            if !stays {
                self.dropped.extend(to.as_ref().ok());
            }
            stays
        });
        led_to.retain(|(module, ..)| !had.contains(module));
        if led_to.is_empty() {
            return changed;
        }
        (self.mentions).extend(led_to.into_iter().map(|(written, at, to)| Mention {
            from: Some(k),
            written,
            at,
            to,
        }));
        self.asker = Some(k);
        self.settle_the_mentions_late(oi, resolve, cache);
        self.asker = None;
        true
    }

    /// The order stands as no schedule can have moved it. From here on it is this order, with each module after what it turns out to need.
    pub(super) fn is_laid_out(&mut self) {
        self.laid_out_from = Some(self.admitted_upto);
        for (at, &k) in self.order.iter().enumerate().skip(self.admitted_upto) {
            self.mods[k].laid_out_at = at as u32;
        }
        self.in_order = (self.mods.len(), self.dropped.len());
    }

    /// All have had their turns. If some module got an edge late, or entered late, their order is made once more from where it was laid out, since what had passed by then went by the schedule.
    pub(super) fn is_put_in_its_last_order(&mut self) -> bool {
        let from = self.laid_out_from.expect("the loop has begun");
        let late = |m: &DepModule| !m.came_late.is_empty() || m.laid_out_at == u32::MAX;
        let moves = self.order[from..].iter().any(|&k| late(&self.mods[k]));
        if moves {
            self.admitted_upto = from;
            self.put_in_order();
        }
        self.admitted_upto = self.order.len();
        moves
    }

    /// Whether an edge of `k` is parked, or has failed as a cycle and may be settled anew.
    pub(super) fn stands_on_a_cycle(&self, k: usize) -> bool {
        self.mods[k].has_a_path_that_failed_as_a_cycle()
            || self.parked.iter().any(|it| it.from == Some(k))
    }

    /// Nothing else can be done: the parked mentions are settled. An edge that fails may have moved the order, so that is made anew. It gives the place of the first module that is not `taken`.
    pub(super) fn cut_the_cycles(
        &mut self,
        taken: &[bool],
        resolve: &mut Resolve<'_>,
        cache: Option<&Cache>,
    ) -> usize {
        let from = self.laid_out_from.expect("the loop has begun");
        self.settle_the_mentions_late(from, resolve, cache);
        self.put_in_order();
        let is_taken = |k: &&usize| taken.get(**k) == Some(&true);
        self.admitted_upto += self.order[from..].iter().take_while(is_taken).count();
        for &k in &self.order[self.admitted_upto..] {
            self.mods[k].turn_over = false;
        }
        self.admitted_upto
    }

    /// Sets aside what the checked file of module `k` says of the text's paths, if nothing else has said it ([`PathsFrom::ItsFile`]): the module has the edges of its `use` lines, as in a check
    /// from nothing before the text is read. `why`: what is told of the file if the module is then made from its text. The answer is that of
    /// [`DepGraph::go_by_the_paths_read`].
    pub(super) fn without_the_paths_of_its_file(&mut self, k: usize, why: &str) -> bool {
        let m = &mut self.mods[k];
        if m.facts.paths_from != PathsFrom::ItsFile {
            return false;
        }
        let (lines, begins_by_lines) = m.facts.by_lines;
        let changed = m.edges.len() > m.written || m.facts.begins.len() > begins_by_lines;
        m.facts.begins.truncate(begins_by_lines);
        m.facts.imports_written.truncate(lines);
        (m.facts.paths, m.facts.paths_from) = (Vec::new(), PathsFrom::Nobody(why.to_string()));
        m.came_late.clear();
        (self.dropped).extend(m.edges.drain(m.written..).filter_map(|(_, _, to)| to.ok()));
        changed
    }

    /// [`DepGraph::go_by_the_paths_read`] for the entry file, the module `entry`, whose text is `src` and whose header is `header`. The loop has come
    /// to the end of the order.
    pub(super) fn go_by_the_entrys_paths(
        &mut self,
        (src, entry, header): (&str, &str, &tree::Header),
        read: &[crate::scope::PathRead],
        resolve: &mut Resolve<'_>,
        cache: Option<&Cache>,
    ) -> bool {
        let named = tree::UsePath::all_read_as_paths(src, read);
        let mut led_to = match named.is_empty() {
            true => Vec::new(),
            false => self.mentioned_in(header, &named, entry, resolve),
        };
        let natives = built_in_taken_out(&mut led_to);
        let mut changed = self.entry_begins[self.entry_begins_by_lines..] != natives[..];
        self.entry_begins.truncate(self.entry_begins_by_lines);
        self.entry_begins.extend(natives);
        let (written, mut at) = (self.entry_written, 0);
        self.entry_edges.retain(|(name, _, to)| {
            at += 1;
            let stays = at <= written || led_to.iter().any(|(module, ..)| module == name);
            if !stays {
                self.dropped.extend(to.as_ref().ok());
                changed = true;
            }
            stays
        });
        let known = &self.entry_edges[written..];
        led_to.retain(|(module, ..)| !known.iter().any(|(name, ..)| name == module));
        if led_to.is_empty() {
            return changed;
        }
        (self.mentions).extend(led_to.into_iter().map(|(written, at, to)| Mention {
            from: None,
            written,
            at,
            to,
        }));
        self.laid_out_from = None;
        self.settle_the_mentions_late(self.order.len(), resolve, cache);
        true
    }

    /// [`DepGraph::settle_the_mentions`] while the checking loop runs: it stands at place `oi` of the order, and what stands before that has had its turn.
    fn settle_the_mentions_late(
        &mut self,
        oi: usize,
        resolve: &mut Resolve<'_>,
        cache: Option<&Cache>,
    ) {
        self.admitted_upto = oi;
        let mut index = std::mem::take(&mut self.index);
        // (the entry file is on the way throughout, as at load: an edge back to it is a cycle)
        let (mut stack, entry) = (Way::default(), self.entry.clone());
        if let Some(entry) = &entry {
            stack.push(entry);
        }
        let had = self.mods.len();
        self.settle_the_mentions(entry.as_deref(), &mut index, &mut stack, resolve, cache);
        if self.asker.is_none() || self.mods.len() > had || !self.with_markers.is_empty() {
            self.bring_the_lists_together(&mut index, &mut stack, resolve, cache);
        }
        self.index = index;
        self.tree.forget_texts();
    }

    /// Lower steps list the hashes of what their modules rest on, and the lists are compared at the modules' turns. A module that stands has no turn. So those
    /// that have a list are visited all the same, unless one earlier run has compared their lists with each other and with those of all that the graph holds.
    fn bring_the_lists_together(
        &mut self,
        index: &mut ByName,
        stack: &mut Way,
        resolve: &mut Resolve<'_>,
        cache: Option<&Cache>,
    ) {
        let Some((mut front, unread)) = self.front.take_if(|_| self.over_parts) else {
            return;
        };
        // (a marker may yet give way to the file below: [`Self::take_lower_files_from_below`])
        let retires = |file: &CachedFile| retires_a_file_that_failed_to_load(file.head());
        let here = (self.mods.iter().enumerate()).filter(|(k, m)| {
            m.is_part() || self.of_a_step(*k) || m.artifact.as_ref().is_some_and(retires)
        });
        let held = front.were_held_together(here.map(|(_, m)| &*m.text.name), resolve);
        let outside = (front.of_the_steps()).filter(|it| !held && !index.contains_key(*it));
        let outside: Vec<String> = outside.map(str::to_string).collect();
        (self.front, self.lists_were_held) = (Some((front, unread)), held);
        if outside.is_empty() {
            return;
        }
        for name in outside {
            let visited = self.visit_named(&name, index, stack, resolve, cache);
            self.lost_beneath.extend(visited.err().map(|_| name));
        }
        self.settle_the_mentions(None, index, stack, resolve, cache);
    }

    /// The entry file's direct imports that resolved.
    pub(super) fn entry_imports(&self) -> Vec<usize> {
        (self.entry_edges.iter())
            .filter_map(|(_, _, r)| r.as_ref().ok().copied())
            .collect()
    }

    /// For each module, whether it is in the session for nothing: a dropped edge ([`DepGraph::dropped`]) leads to it, and
    /// none of `roots` is it or reaches it over the edges that are left. It was loaded for a path that a checked file stated or an earlier reading took, or that closes a cycle. Nothing
    /// rests on it, so its report counts for no verdict, and is listed apart ([`LibraryChecked::opened_for_nothing`]).
    pub(super) fn here_for_nothing(&self, roots: Vec<usize>) -> Vec<bool> {
        let reached_from = |mut todo: Vec<usize>| {
            let mut met = vec![false; self.mods.len()];
            while let Some(k) = todo.pop() {
                if !std::mem::replace(&mut met[k], true) {
                    todo.extend(self.imports(k));
                }
            }
            met
        };
        let (idle, wanted) = (reached_from(self.dropped.clone()), reached_from(roots));
        (idle.into_iter().zip(wanted))
            .map(|(idle, wanted)| idle && !wanted)
            .collect()
    }

    /// `Err` if two modules have one number ([`UnfoldRanks`]): then the schedule has ordered their definitions. And if one has the greatest height: it may stand below its import.
    pub(super) fn no_two_tie(&self) -> Result<(), SessionRefused> {
        let mut all = Vec::from_iter(self.ranks.iter().flatten().zip(&self.mods));
        all.sort_unstable_by_key(|(rank, m)| (**rank, &m.text.name));
        if let Some((_, m)) = all
            .iter()
            .find(|it| *it.0 >> HEIGHT_AT & HIGHEST == HIGHEST)
        {
            let module = crate::names::written(&m.text.name);
            return Err(SessionRefused::NotApart(format!(
                "shorten the chain of imports below module `{module}`, because antt can't order the definitions of a chain of {HIGHEST} modules or more"
            )));
        }
        let tie = all.windows(2).find(|it| *it[0].0 > 0 && it[0].0 == it[1].0);
        tie.map_or(Ok(()), |it| {
            let [a, b] = [it[0].1, it[1].1].map(|m| crate::names::written(&m.text.name));
            Err(SessionRefused::NotApart(format!("rename module `{a}` or `{b}` because their names give the same number when hashed, and antt uses that number to choose whose definitions to unfold first")))
        })
    }

    /// The texts of the modules that are not `idle`. And of their libraries, and of those in which these are mounted: the root, and each text whose header was read.
    pub(super) fn texts_read(
        &self,
        idle: &[bool],
        resolve: &mut Resolve<'_>,
    ) -> crate::interface::Texts {
        use antt_text::show::first_name;
        let count = || (self.mods.iter().zip(idle)).filter_map(|(m, idle)| (!idle).then_some(m));
        let met = count().map(|m| first_name(&m.text.name));
        let mut met = std::collections::BTreeSet::from_iter(met);
        let (mounts, plugins) = (resolve.mounts("").children, resolve.plugins());
        while (mounts.iter()).any(|it| met.contains(&*it.1) && met.insert(first_name(&it.0))) {}
        let headers = (self.tree.read().iter())
            .filter(|it| met.contains(first_name(&it.name)) && !plugins.lack(&it.name))
            .map(|it| (&*it.name, Some(it.hash.clone())));
        let texts = count().filter(|m| !m.is_part());
        let texts = texts.map(|m| (&*m.text.name, Some(m.text.source_hash())));
        let mut all = std::collections::BTreeMap::from_iter(met.iter().map(|it| (*it, None)));
        all.extend(headers.chain(texts));
        let listed = |(it, hash): (&str, Option<_>)| {
            let hash = hash.or_else(|| Some(resolve.read(it).ok()?.source_hash()));
            Some((it.into(), tree::as_listed(it, hash, resolve)?))
        };
        all.into_iter().filter_map(listed).collect()
    }

    /// The modules whose names begin with `prefix`, which ends in a dot: those under a module's name.
    fn under<'g>(&'g self, prefix: &'g str) -> impl Iterator<Item = usize> + 'g {
        use std::ops::Bound::{Included, Unbounded};
        let sorted = &self.index.sorted;
        (sorted.range::<str, _>((Included(prefix), Unbounded)))
            .take_while(move |(name, _)| name.starts_with(prefix))
            .map(|(_, &k)| k)
    }

    /// The home of the module `name`. `from`: the modules of the graph that it imports, or, if it is itself one of
    /// the graph's, itself alone. Beneath it are the modules under its name that are reached from those through imports. That follows from the texts alone. Which
    /// modules a session holds does not: it goes by the order, and the process, in which a library is checked.
    pub(super) fn home_of(&self, name: &str, from: impl IntoIterator<Item = usize>) -> Home {
        let prefix = format!("{name}.");
        // A module that the loop has not come to is reached from none of `from`: the loop comes to a module after all that
        // it reaches, and nothing but a held-back module reaches a held-back one. The walk, nearest first, stops once
        // every module under the name that the loop has come to is found: mostly there is none, and nothing is walked.
        let mut sought: Set<usize> = (self.under(&prefix))
            .filter(|&i| self.mods[i].heads.is_some())
            .collect();
        let mut beneath: Vec<std::sync::Arc<str>> = Vec::new();
        let (mut seen, mut todo) = (Set::new(), std::collections::VecDeque::new());
        let mut met: Vec<usize> = from.into_iter().collect();
        while !sought.is_empty() {
            for i in met.drain(..).filter(|&i| seen.insert(i)) {
                if sought.remove(&i) {
                    beneath.push(format!("{}.", self.mods[i].text.name).into());
                }
                todo.push_back(i);
            }
            let Some(i) = todo.pop_front() else { break };
            met.extend(self.imports(i));
        }
        beneath.sort();
        Home {
            prefix: prefix.into(),
            beneath,
            ..Default::default()
        }
    }

    /// Records that the checking loop has come to the module `k`, and returns what the display takes for a module's name
    /// while `k` is checked ([`crate::elab::Shared::reach`]). That is built from the sets stored on `k`'s imports when the loop came to
    /// them: so it is called for a module at its turn, in the loop's order, when `brought_items` is set on all that `k` reaches. (Once more
    /// where the module's turn begins again, [`DepGraph::go_by_the_paths_read`]: the later answer stands.)
    pub(super) fn come_to(&mut self, k: usize) -> crate::elab::reached::Reached {
        use crate::elab::reached::{Gathering, Reached};
        fn head(name: &str) -> &str {
            name.split('.').next().unwrap_or(name)
        }
        // (The first segments are numbered when the loop comes to its first module, in the order of the names. Those of the modules that
        // enter the graph after that, [`DepGraph::go_by_the_paths_read`], are numbered here, after the old.)
        if self.heads_of != self.mods.len() {
            let entered = &self.mods[self.heads_of..];
            let mut names: Vec<&str> = entered.iter().map(|m| head(&m.text.name)).collect();
            names.push("Prim");
            names.sort_unstable();
            names.dedup();
            let heads = std::sync::Arc::make_mut(&mut self.heads);
            names.into_iter().for_each(|name| heads.add(name));
            self.heads_of = self.mods.len();
        }
        let number = |name: &str| self.heads.number(name).expect("numbered above");
        let mut reached = Gathering::over(&self.heads);
        reached.one(number("Prim"));
        for i in self.imports(k) {
            let import = &self.mods[i];
            if let Some(theirs) = &import.heads {
                reached.all(theirs);
            }
            if import.brought_items {
                reached.one(number(head(&import.text.name)));
            }
        }
        let numbers = reached.done();
        self.mods[k].heads = Some(numbers.clone());
        Reached::new(std::sync::Arc::clone(&self.heads), numbers)
    }

    /// Gives `reports`, which the checking loop has just made, what goes by the call and not by the module: whether each was asked for, and
    /// which of its axioms are not accepted. And [`name_the_refused`].
    pub(super) fn complete(
        &self,
        reports: &mut [ModuleReport],
        refused: &mut crate::hash::TextSet<String>,
        opts: &CheckOptions,
    ) {
        for m in reports {
            name_the_refused(refused, &format!("{}.", m.name), &mut m.decls);
            m.asked_for = self.asked_for.contains(&m.name);
            m.hold_to(&opts.axioms);
        }
    }

    /// Whose `item` is.
    pub(super) fn owner_of(
        (table, globals): (&Table, &Globals),
        item: antt_terms::globals::ItemRef,
    ) -> Whose {
        match table.whose(item) {
            None => Whose::TheBuilds,
            Some(Some(module)) => Whose::Module(module),
            Some(None) => Self::by_its_directory(table, crate::artifact::item_name(globals, item)),
        }
    }

    /// A definition of a cached module that has not entered the kernel, or is entering, is that module's all the same.
    fn by_its_directory(table: &Table, name: &str) -> Whose {
        let found = table.by_need().named(name);
        found.map_or(Whose::Nobodys, |it| Whose::Module(it.0))
    }

    /// The kernel items that the module `k` has brought since that mark.
    pub(super) fn own_items(
        (table, since): (&Table, usize),
        k: usize,
        g: &Globals,
    ) -> crate::artifact::Own {
        let came = table.came_since(g, since).into_iter();
        crate::artifact::Own::of(came.filter(|it| table.whose(*it) == Some(Some(k))))
    }

    /// Whether the module `k` has brought an item since that mark. (What enters
    /// at a module's turn may be another's: `crate::by_need`.)
    pub(super) fn has_brought(since: (&Table, usize), k: usize, globals: &Globals) -> bool {
        let own = Self::own_items(since, k, globals);
        own.defs(globals).next().is_some()
            || own.datas(globals).next().is_some()
            || own.records(globals).next().is_some()
    }

    /// For each of `reads` the module that owns what it names, if one does; and whether some read was found to be
    /// nobody's: it names a row or an
    /// item that the session does not hold, or one that no module brought and the build does not have. (A bare
    /// name found free, which no module's item can take, and what counts as a module's name, which goes by what
    /// the reader reaches, have no owner and need none.)
    pub(super) fn owners(
        reads: &[crate::records::Read],
        rows: &crate::incr::NameIndex,
        table: &Table,
        globals: &Globals,
        natives: antt_terms::native::NativeSet,
    ) -> (Vec<Option<usize>>, bool) {
        use crate::records::ReadKind;
        let looked_up = |name| match item_named(globals, name) {
            Some(it) => Self::owner_of((table, globals), it),
            None => Self::by_its_directory(table, name),
        };
        // (the reads of one name stand together)
        let mut last: Option<(&str, Whose)> = None;
        let mut item = |name| match last {
            Some((it, whose)) if it == name => whose,
            _ => last.insert((name, looked_up(name))).1,
        };
        let natives = native_modules(natives);
        let row = |g: GlobalId| {
            let file = table.file_of(g);
            let the_builds = [PRIM_FILE, AXIOM_FILE, DERIVE_LIB_FILE].contains(&file)
                || natives.iter().any(|(its, _)| *its == file);
            match (file.0 as usize).checked_sub(1) {
                _ if the_builds => Whose::TheBuilds,
                Some(module) if module < 1 << 31 => Whose::Module(module),
                _ => Whose::Nobodys,
            }
        };
        let (mut owners, mut unowned) = (Vec::with_capacity(reads.len()), false);
        for r in reads {
            owners.push(
                match match r.kind {
                    ReadKind::Scope => rows.get(&r.name).map_or(Whose::Nobodys, row),
                    ReadKind::Iface | ReadKind::Body | ReadKind::RestsOn => item(&r.name),
                    // ("<first sort> <constructor>")
                    ReadKind::ConShared => item(r.name.split(' ').next().unwrap_or(&r.name)),
                    // (the kept clauses of a function come and go with an edit of its module)
                    ReadKind::NameTaken
                        if let Some(of) = antt_text::names::Made::Clauses.above(&r.name) =>
                    {
                        item(of)
                    }
                    // (a whole name of another module: nothing would ask it again)
                    ReadKind::NameTaken if r.name.contains('.') => Whose::Nobodys,
                    // (no owner, and none needed)
                    ReadKind::NameTaken | ReadKind::ModuleNamed => Whose::TheBuilds,
                    ReadKind::Brought
                    | ReadKind::HeaderBrings
                    | ReadKind::Instances
                    | ReadKind::BeginsAPath
                    | ReadKind::Entails => unreachable!(
                        "only a group's record holds one: left out where a module's reads are gathered"
                    ),
                    ReadKind::Named => unreachable!(
                        "it is made with its owner, after the owners of the groups' reads are found"
                    ),
                    // (in a module's file: definitions of one module)
                    ReadKind::Standing => item(r.name.split(' ').next().unwrap_or(&r.name)),
                } {
                    Whose::Module(module) => Some(module),
                    Whose::TheBuilds => None,
                    Whose::Nobodys => {
                        unowned = true;
                        None
                    }
                },
            );
        }
        (owners, unowned)
    }

    /// What lies around the module `from`, for how an item is written to whose module no path leads from there
    /// ([`crate::elab::around::Around`]). `edges`: its edges. The loop is done with each module that they lead to. It takes time by the number of the
    /// edges.
    pub(super) fn around(
        &self,
        from: &str,
        edges: &[Edge],
        resolve: &mut Resolve<'_>,
    ) -> crate::elab::around::Around {
        let parts = (&self.nodes, &self.mods[..], &self.tree);
        Self::reached_around(parts, from, edges, resolve).with_afar(self.passes.clone())
    }

    /// [`Self::around`] without the tables: it knows the modules that `from` reaches.
    pub(super) fn reached_around(
        (nodes, mods, tree): (
            &std::sync::Arc<crate::elab::around::Nodes>,
            &[DepModule],
            &tree::Tree,
        ),
        from: &str,
        edges: &[Edge],
        resolve: &mut Resolve<'_>,
    ) -> crate::elab::around::Around {
        use crate::elab::around::Around;
        let first = (edges.iter())
            .filter_map(|(_, _, to)| nodes.of(&mods[*to.as_ref().ok()?].text.name))
            .collect();
        let nodes = std::sync::Arc::clone(nodes);
        let mounts = resolve.mounts(from);
        if mounts.children.is_empty() {
            let around = Around::new(from, resolve.may_begin_with(from), first, nodes);
            return around.with_mounts(mounts);
        }
        let own = mounts.own_libraries();
        // (the quick answer)
        let plain = |it: &str| !own.contains(it) && antt_text::atoms::canonical(it) == it;
        // (to a library that is only a child in this one's tree no path leads from the top)
        let at_the_top =
            |it: &&String| plain(it) || !mounts.hide(it) || mounts.top.of(it).next().is_some();
        let libraries = resolve.may_begin_with(from);
        let libraries = libraries.map(|all| match all.iter().all(|it| at_the_top(&it)) {
            true => all,
            false => all.iter().filter(at_the_top).cloned().collect(),
        });
        let declared = (mounts.children.iter()).filter(|(child, _)| tree.is_declared(child));
        let children = declared.map(|(child, library)| {
            let private_to = tree.private_to(child).map(str::to_string);
            (child.clone(), library.clone(), private_to)
        });
        let around = Around::new(from, libraries, first, nodes).with_mounted(children.collect());
        around.with_mounts(mounts)
    }

    /// The loop is done with the module `k`, whose table is `exports`: keeps what the display may ask of it when a module that reaches it is checked
    /// ([`crate::elab::around::Node`]). It is called for a module after all that it imports.
    fn keep_a_node(
        &self,
        k: usize,
        exports: &crate::scope::ModuleExports,
        covered: Covered,
        session: (&Table, &Globals),
    ) {
        self.keep_a_node_with(k, Self::passed_on(exports, covered, session));
    }

    /// Of the table `exports`: [`Self::rows_passed_on`], the texts that are `covered`, and the rows of its named blocks.
    #[expect(clippy::disallowed_fields, reason = "as below")]
    pub(super) fn passed_on(
        exports: &crate::scope::ModuleExports,
        covered: Covered,
        session: (&Table, &Globals),
    ) -> Vec<crate::elab::around::Row> {
        use crate::elab::around::of_a_block;
        let blocks = exports.blocks().map(|it| (&*it.0.module, &**it.0));
        let blocks: Map<_, _> = blocks.collect();
        let own = Self::rows_passed_on(exports, (!blocks.is_empty(), false), session);
        let mut all = covered.beside(own);
        for (whole, block) in blocks.sorted() {
            let (above, name) = whole.rsplit_once('.').expect("a block has a file");
            let above = blocks.get(above).copied().unwrap_or(exports);
            let shows = |it: &crate::scope::ModuleRow| {
                it.public && it.table.module == *whole && it.spelling.characters() == name
            };
            let (public, shared) = (above.modules.iter().any(shows), above.names.named(name));
            let (path, shared) = (block.block_path().expect("a block"), !shared.is_empty());
            let rows = Self::rows_passed_on(block, (true, shared), session);
            all.extend(of_a_block((whole, path), (public, shared), rows));
        }
        all
    }

    /// The rows under each spelling that has a row for an item of another module or, where the file has `blocks`, of another place in it, or `all`; and the rows that denote modules.
    fn rows_passed_on(
        exports: &crate::scope::ModuleExports,
        (blocks, all): (bool, bool),
        (table, globals): (&Table, &Globals),
    ) -> Vec<crate::elab::around::Row> {
        use antt_text::show::Gives;
        let elsewhere = |row: &crate::scope::Import| {
            let declared = || Some(format!("{}.{}", exports.module, row.spelling));
            all || table.file_of(row.global) != exports.file
                || blocks && whole_name(table, globals, row.global) != declared()
        };
        #[expect(
            clippy::disallowed_fields,
            reason = "what is made of the rows is asked through Around, which says what each answer rests on: the loop makes reads of that"
        )]
        let passes_on = (exports.names.not_on_a_shelf())
            .chunk_by(|a, b| a.spelling == b.spelling)
            .filter(|rows| rows.iter().any(elsewhere))
            .flatten()
            .filter(|row| !crate::scope::is_made(row))
            .filter_map(|row| {
                let denotes = whole_name(table, globals, row.global)?;
                let passes = [exports.passes(row), row.passes.clone()];
                Some((row.spelling.clone(), denotes, row.public, false, passes))
            })
            .chain((&exports.modules).into_iter().map(|row| {
                let (spelling, module) = (row.spelling.to_string(), row.table.module.clone());
                let passes = [exports.takes_the_module_at(row), row.table.taken_at.clone()];
                (spelling, module, row.public, true, passes)
            }))
            .flat_map(
                |(spelling, denotes, public, module, [as_it_is, at_its_own])| {
                    let gives = Gives::of(exports.takes_in_all().0, &at_its_own).to_string();
                    let plain = as_it_is.is_empty().then_some(None);
                    let none = at_its_own.is_empty();
                    let gives = (!none).then_some(Some(gives));
                    let denotes = std::sync::Arc::<str>::from(denotes);
                    let row = crate::elab::around::Row::new(spelling, denotes, public, module);
                    (plain.into_iter().chain(gives)).map(move |it| row.clone().giving(it))
                },
            )
            .collect();
        passes_on
    }

    /// [`Self::keep_a_node`] of the module `k`, with the rows given: those of its table, or, of a module that is left unopened, those that its
    /// checked file keeps ([`crate::artifact::Stated::passes`]).
    ///
    /// A row that is not `pub` is seen at and below the module alone. So where the module's text has no `mod` line, only the spellings that have a `pub` row
    /// are kept, each with all its rows: most modules have no such line, and nearly all of their rows are those of their own `use` lines, which would fill
    /// the heads of their files. It goes by the text alone, as a checked file's bytes must. A plug-in can give a module a child with no such line, and with
    /// the text as it was. For that child nothing is written through a spelling of the module's that has no `pub` row.
    pub(super) fn keep_a_node_with(&self, k: usize, mut passes_on: Vec<crate::elab::around::Row>) {
        if self.mods[k].facts.header.mods.is_empty() {
            passes_on = crate::elab::around::of_the_spellings_with_a_pub_row(passes_on);
        }
        let (m, module) = (&self.mods[k], &self.mods[k].text.name);
        let content = (m.unread.as_ref().map(|it| &*it.content))
            .or_else(|| Some(m.artifact.as_ref()?.head().content()));
        let shut = m.is_part() && content.is_some_and(crate::carried::shows_nothing);
        let private_to = (self.tree.private_to(module)).or(shut.then_some(&**module));
        let named = |j: usize| self.mods[j].node.get().ok_or(&*self.mods[j].text.name);
        m.node.set(Some(self.nodes.keep_by_numbers(
            module,
            (private_to.map(str::to_string), shut),
            passes_on,
            self.imports(k).map(named),
        )));
    }

    /// [`Self::home_of`] the entry file, the module `name`.
    pub(super) fn entry_home(&self, name: &str) -> Home {
        let imported = (self.entry_edges.iter()).filter_map(|(_, _, r)| r.as_ref().ok().copied());
        self.home_of(name, imported)
    }

    /// The modules of the graph on the `saw` lines of `k`'s cached file.
    pub(super) fn saw(&self, k: usize) -> impl Iterator<Item = usize> + '_ {
        (self.mods[k].artifact.iter())
            .flat_map(|file| file.head().saw_modules())
            .filter_map(|module| self.index.get(module).copied())
            .chain(self.mods[k].saw.iter().map(|&j| j as usize))
    }

    /// Whether `k`'s cached file has a `saw` line for a module that `k` does not reach.
    pub(super) fn looked_beyond_its_reach(&self, k: usize) -> bool {
        // (most of them lie near, so the walk usually ends early)
        let mut left: Set<usize> = self.saw(k).filter(|&i| i != k).collect();
        let (mut near, mut met, mut at) = (vec![k], Set::new(), 0);
        while let Some(&j) = near.get(at).filter(|_| !left.is_empty()) {
            for i in self.imports(j).filter(|&i| met.insert(i)) {
                left.remove(&i);
                near.push(i);
            }
            at += 1;
        }
        !left.is_empty()
    }

    /// The first module of `k`'s own library on the `saw` lines of its cached file that `k` no longer reaches through imports. A step above finds modules of this library through
    /// imports alone ([`DepModule::looked_at`]), so it could not use such a file. A file in a directory below the cache is not asked about.
    pub(super) fn lost_from_its_reach(&self, k: usize) -> Option<&str> {
        let m = &self.mods[k];
        let library = antt_text::show::first_name(&m.text.name);
        let own = |module: &str| antt_text::show::first_name(module) == library;
        let file = m.artifact.as_ref().filter(|_| !m.lies_below())?;
        let seen = || {
            (file.head().saw().iter().filter(|line| own(&line.module)))
                .filter_map(|line| self.index.get(&line.module).copied())
        };
        // (Most of them lie near, so a walk within the library usually ends early. The rest are looked for in all that `k` reaches.)
        let mut left: Set<usize> = seen().collect();
        let (mut near, mut met, mut at) = (vec![k], Set::new(), 0);
        while let Some(&j) = near.get(at).filter(|_| !left.is_empty()) {
            for i in self.imports(j) {
                if own(&self.mods[i].text.name) && met.insert(i) {
                    left.remove(&i);
                    near.push(i);
                }
            }
            at += 1;
        }
        let reached = (!left.is_empty()).then(|| self.reaches(k))?;
        let lost = seen().find(|&i| !reached[i])?;
        Some(&self.mods[lost].text.name)
    }

    /// What is opened before the module `k` is elaborated, in the order in which the loop came to it. Of the unopened modules that `k` reaches and that no earlier call met, those that can be
    /// opened late are handed to `loader`, and the others are opened now. So are the late ones whose tables are wanted at once: what `k` imports, and what that
    /// imports if it lends syntax ([`crate::scope::Reach`]).
    /// `its_imports`: whether `k` itself wants tables.
    pub(super) fn to_open_for(
        &self,
        (k, its_imports): (usize, bool),
        (cache, ranks): (&Cache, &[u64]),
        (done, builtins): (&[Option<crate::scope::Loaded>], &Builtins),
        loader: &mut crate::by_need::Loader,
        table: &mut Table,
    ) -> Vec<usize> {
        let mut met = self.met_for_opening.borrow_mut();
        met.resize(self.mods.len(), false);
        let mut wanted = Vec::new();
        let mut todo: Vec<usize> = self.imports(k).collect();
        while let Some(j) = todo.pop() {
            if std::mem::replace(&mut met[j], true) {
                continue;
            }
            todo.extend(self.imports(j));
            if done[j].is_none()
                && loader.place(j).is_some()
                && !self.leave_for_late(j, (cache, ranks[j]), (done, builtins), loader, table)
            {
                wanted.push(j);
            }
        }
        let at_once = its_imports.then(|| self.wanted_at_once(k));
        wanted.extend(at_once.into_iter().flatten().filter(|i| loader.is_late(*i)));
        wanted.sort_unstable_by_key(|j| loader.place(*j));
        wanted.dedup();
        wanted
    }

    /// The modules whose tables are wanted before the module `k` is elaborated.
    pub(super) fn wanted_at_once(&self, k: usize) -> Vec<usize> {
        let edges = |j: usize| (self.mods[j].edges.iter()).filter_map(|it| it.2.as_ref().ok());
        let lends_syntax =
            |j: usize| (self.mods[j].text.plugin.as_ref()).is_some_and(|it| !it.syntax.is_empty());
        let later = self.opened_when_asked_for(k);
        (edges(k).filter(|i| !later.contains(*i)))
            .flat_map(|i| std::iter::once(i).chain(edges(*i).filter(|_| lends_syntax(*i))))
            .copied()
            .collect()
    }

    /// Of a module that its plug-in fills: the texts among its imports to which no `use` line and no leaf for its terms leads. Their tables are wanted when the plug-in asks for them
    /// ([`entry::Entry::open_what_is_shut`]).
    fn opened_when_asked_for(&self, k: usize) -> Set<usize> {
        let m = &self.mods[k];
        let to = |by_a_line: bool| {
            (m.edges.iter())
                .filter(move |it| m.facts.led_to_by_lines.contains(&it.0) == by_a_line)
                .filter_map(|it| it.2.as_ref().ok().copied())
        };
        let is_a_text = |i: &usize| m.is_built() && self.mods[*i].text.plugin.is_none();
        let mut all: Set<usize> = to(false).filter(is_a_text).collect();
        to(true).for_each(|i| _ = all.remove(&i));
        all
    }

    /// Nobody sees the rows that are not `pub` of a module with no child.
    pub(super) fn view_wanted(&self, j: usize) -> crate::artifact::Seen {
        self.mods[j].view_opened(&self.tree)
    }

    /// The modules that a table's rows denote, and what those of a plug-in import.
    pub(super) fn led_to<'n>(&self, denoted: impl Iterator<Item = &'n str>) -> Vec<usize> {
        (denoted.filter_map(|of| self.index.get(of)))
            .flat_map(|&j| {
                let a_plugins = self.mods[j].text.plugin.is_some();
                std::iter::once(j).chain(self.imports(j).filter(move |_| a_plugins))
            })
            .collect()
    }

    /// Hands the unopened module `j` to `loader`, to be opened when it is needed, if it can be opened so.
    pub(super) fn leave_for_late(
        &self,
        j: usize,
        (cache, rank): (&Cache, u64),
        (done, builtins): (&[Option<crate::scope::Loaded>], &Builtins),
        loader: &mut crate::by_need::Loader,
        table: &mut Table,
    ) -> bool {
        let m = &self.mods[j];
        if m.is_part() {
            let waits = match (&m.unread, m.artifact.as_ref().and_then(CachedFile::whole)) {
                (Some(unread), _) => unread.waits,
                (None, part) => !part.is_none_or(|it| crate::carried::shows_a_module(it.1)),
            };
            if waits {
                loader.open_a_part_late(table, j, self.part_to_open(j, cache, rank, false));
            }
            return waits;
        }
        let denoted = self.texts_denoted_by(j);
        let Some(late) = self.to_open_late(j, cache, rank, denoted.is_some()) else {
            return false;
        };
        for of in denoted.into_iter().flatten() {
            let view = self.outside_view(&of, done, builtins);
            self.views.held().outside.entry(of).or_insert(view);
        }
        loader.open_late(table, j, late);
        true
    }

    /// Of a text under no plug-in's root: the modules that its rows denote, if all are such texts, or built in. Their tables are what their files give, so the loader can have them.
    fn texts_denoted_by(&self, j: usize) -> Option<Vec<String>> {
        let is_a_text = |j: usize| self.mods[j].text.plugin.is_none();
        let node = self
            .nodes
            .of(&self.mods[j].text.name)
            .filter(|_| is_a_text(j))?;
        // (of a named block, its file)
        let home = |of: &'_ std::sync::Arc<str>| {
            let above = of.rmatch_indices('.').map(|(dot, _)| &of[..dot]);
            let mut names = std::iter::once(&**of).chain(above);
            let known = |it: &&str| is_builtin_module(it) || self.index.contains_key(*it);
            names.find(known).map(str::to_string)
        };
        let may = |of: &String| self.index.get(of).is_none_or(|&i| is_a_text(i));
        let denoted = node.rows().filter_map(|row| row.module()).map(home);
        let others = denoted.filter(|of| of.as_ref() != Some(&self.mods[j].text.name));
        others.map(|of| of.filter(may)).collect()
    }

    /// `None`: the unopened module `j` is not opened late. It is a text that lends syntax; or its table leads to other modules' tables, unless those are
    /// `texts` ([`DepGraph::texts_denoted_by`]).
    fn to_open_late(
        &self,
        j: usize,
        cache: &Cache,
        rank: u64,
        texts: bool,
    ) -> Option<crate::by_need::Late> {
        let m = &self.mods[j];
        let (seen, head, src) = match (&m.unread, &m.artifact) {
            (Some(unread), _) if unread.waits || texts => {
                let src = (!unread.filled).then(|| std::sync::Arc::clone(&m.text.src));
                (m.view_opened(&self.tree), unread.head.clone(), src)
            }
            (None, Some(CachedFile::Head(head, parsed))) => {
                let seen = m.may_wait(&self.tree, |seen| {
                    let shown = self.shown.borrow();
                    (self.lists_gone.borrow().a_row_for_a_module(j, seen))
                        .or_else(|| Some(shown.get(&j)?.1.as_ref()?.a_row_for_a_module(seen)))
                        .map(|so| so && !texts)
                })?;
                let src = std::sync::Arc::clone(&m.text.src);
                (seen, parsed.by_its_seal(head), Some(src))
            }
            _ => return None,
        };
        Some(crate::by_need::Late {
            name: m.text.name.clone(),
            rank,
            seen,
            head,
            at: m.cached_at.clone()?,
            with_tactics: m.has_tactics().then(|| Box::new(m.text.clone())),
            src,
            loading: Loading::of(self, j, cache),
        })
    }

    pub(super) fn part_to_open(
        &self,
        j: usize,
        cache: &Cache,
        rank: u64,
        rows_wait: bool,
    ) -> crate::by_need::LatePart {
        let name = self.mods[j].text.name.clone();
        crate::by_need::LatePart {
            from: self.tree.parts_found().expect("it came as a part"),
            name,
            rank,
            rows_wait,
            loading: Loading::of(self, j, cache),
            content: (self.mods[j].unread.as_ref()).map(|it| it.content.clone()),
        }
    }

    pub(super) fn part(&self, k: usize) -> Option<&tree::Part> {
        match Some(&self.mods[k]).filter(|m| m.is_part())?.file()? {
            CachedFile::Part(part) => Some(part),
            _ => None,
        }
    }

    /// Whether the axiom's module is in the graph; and, if it came as another part than `k`, was taken; and states the axiom.
    pub(super) fn may_have(&self, axiom: &RestedOn, k: usize, taken: &[Option<String>]) -> bool {
        self.index.get(&axiom.module).is_some_and(|&j| {
            // (a part that is not read states no axiom)
            let part = (self.mods[j].artifact.as_ref()).filter(|_| self.mods[j].is_part());
            !(self.mods[j].is_part() && part.is_none())
                && part.is_none_or(|part| {
                    let stated = part.head().without_bodies("").unwrap_or_default();
                    (j == k || taken[j].is_some()) && stated.iter().any(|it| it.name == axiom.name)
                })
        })
    }

    /// Whether the cached file of module `k` was read in a lower step's output ([`Below::is_a_steps`]).
    pub(super) fn of_a_step(&self, k: usize) -> bool {
        let m = &self.mods[k];
        let at = (m.cached_at.as_ref()).filter(|_| m.artifact_found() || m.unread.is_some());
        at.is_some_and(|at| at.is_a_steps(&self.plain_below, &m.text.name))
    }

    /// Whether some step states hashes for the file of module `k`. Of a module that is not read, its line says so: what the steps state is in the record's key.
    pub(super) fn is_hashed(&self, k: usize) -> bool {
        let m = &self.mods[k];
        self.of_a_step(k)
            && match &m.unread {
                Some(unread) => !unread.by_its_head,
                None => {
                    *(m.hashes_stated).get_or_init(|| Stated::is_there(&self.below, &m.text.name))
                }
            }
    }

    /// By module: whether it is no part and no hashed file ([`Self::stated`]), and none of those imports it or looked at it, through whatever modules.
    pub(super) fn reached_by_nothing_stated(&self) -> Vec<bool> {
        let mut free = vec![true; self.mods.len()];
        let steps = (0..free.len()).filter(|&k| self.mods[k].is_part() || self.is_hashed(k));
        let mut todo: Vec<usize> = steps.collect();
        // (what stands outside the graph may yet enter it)
        let beneath = (self.front.as_ref()).map(|it| it.0.beneath_the_steps());
        let beneath = |k: usize| beneath.as_ref().map_or([false; 2], |it| it(&self.mods[k]));
        todo.extend((0..free.len()).filter(|&k| beneath(k)[0]));
        while let Some(k) = todo.pop() {
            if std::mem::replace(&mut free[k], false) && !beneath(k)[1] {
                todo.extend(self.imports(k).chain(self.saw(k)));
                let saw = self.mods[k].unread.iter().flat_map(|it| &it.saw);
                todo.extend(saw.filter_map(|module| self.index.get(module)));
            }
        }
        free
    }

    /// Whether the module `name` is of a library that is not at hand ([`crate::plugin::Plugin::at_hand`]).
    fn is_not_at_hand(&self, name: &str) -> bool {
        (self.not_at_hand.iter())
            .any(|root| crate::scope::ModuleExports::seen_whole_from(root, name))
    }

    /// `stopped`, which ended the check of the module `k` from its source. If the module is a lower step's, and a line of it was refused for what it names in a library that is not at hand, the
    /// line may be sound, and the error says what the check lacks.
    pub(super) fn told_of_a_lower_module(
        &self,
        k: usize,
        own: Option<&Own>,
        stopped: ElabError,
    ) -> ElabError {
        use crate::message::{Part, StoppedBy};
        let name = &self.mods[k].text.name;
        if self.asked_for.contains(name) || own.is_some_and(|own| own.holds(name)) {
            return stopped;
        }
        let lower = |b: &Below| b.may_hold(name) && !self.plain_below.contains(&b.dir);
        let wanted = (stopped.message.found().iter()).find_map(|part| match part {
            Part::ImportRefused(it) if StoppedBelow::of(&it.why).is_none() => it.why.module(),
            _ => None,
        });
        match wanted.filter(|module| self.is_not_at_hand(module)) {
            Some(wanted)
                if StoppedBy::of(&stopped) == StoppedBy::Errors && self.below.iter().any(lower) =>
            {
                let library = wanted.split('.').next().unwrap_or_default();
                stopped.told_anew(|refusal| {
                    crate::matter::scope::Finding::ModuleOfALowerStepCheckedAgain {
                        module: found::module(name),
                        library: found::library(library),
                        refusal,
                    }
                })
            }
            _ => stopped,
        }
    }

    /// Why an earlier attempt of this check gave up on the file of the module `k`. After a few such, it is said of every lower step's file: each costs an attempt.
    pub(super) fn why_passed_over(&self, k: usize) -> Option<&crate::artifact::Refused> {
        let m = &self.mods[k];
        let lower = m.is_part() || self.of_a_step(k);
        let all = self.passed_over.len() > 4 && lower && self.reaches_a_part(k);
        let mut of_this_one = (self.passed_over.iter()).filter(|(of, _)| all || *of == m.text.name);
        of_this_one.next().map(|(_, why)| why)
    }

    /// The module `k`, which was left unopened, has been opened, and its file gave the table `exports`.
    pub(super) fn was_opened(
        &self,
        k: usize,
        exports: crate::scope::ModuleExports,
        done: &mut [Option<crate::scope::Loaded>],
        session: (&Table, &Globals),
    ) {
        self.kept_whole.borrow_mut().remove(&k);
        self.views.set_down(k, &exports);
        let file = self.mods[k].file();
        let covered = Covered::among(file.map_or(&[][..], |file| file.head().passes()));
        let mut exports = std::sync::Arc::new(self.supplied(k, exports, covered, done, session));
        // (one table for the view from outside, whoever made it: the scope checker compares tables by address)
        match self.views.held().outside.get_mut(&self.mods[k].text.name) {
            Some(Some(view)) if exports.whole => {
                _ = self
                    .outside
                    .borrow_mut()
                    .insert(k, std::sync::Arc::clone(view))
            }
            Some(Some(view)) => exports = std::sync::Arc::clone(view),
            Some(wanted) => *wanted = Some(self.view(k, &exports, "")),
            None => {}
        }
        let waited = self.sets_to_come.borrow_mut().remove(&k);
        for (importer, late) in waited.into_iter().flatten() {
            let set = self.view(k, &exports, &self.mods[importer].text.name);
            assert!(late.set.set(set).is_ok(), "a module is opened once");
        }
        done[k] = Some(Ok(exports));
    }

    pub(super) fn with_its_imports(&self, mut all: Imports) -> Imports {
        let numbers: Vec<u32> = (self.mods.iter().map(|m| all.number(&m.text.name))).collect();
        // (by module: the last that was seen to import it)
        let mut met = vec![usize::MAX; self.mods.len()];
        for (k, m) in self.mods.iter().enumerate() {
            let new = (self.imports(k)).filter(|&i| std::mem::replace(&mut met[i], k) != k);
            all.set(&m.text.name, new.map(|i| numbers[i]).collect());
        }
        all
    }

    /// Per module, whether `k` reaches it through imports; `k` itself is reached.
    pub(super) fn reaches(&self, k: usize) -> Vec<bool> {
        let mut reached = vec![false; self.mods.len()];
        let mut todo = vec![k];
        while let Some(i) = todo.pop() {
            if !std::mem::replace(&mut reached[i], true) {
                todo.extend(self.imports(i));
            }
        }
        reached
    }

    pub(super) fn load(
        src: &str,
        cst: &Cst,
        toks: &Tokens,
        entry: &str,
        resolve: &mut Resolve<'_>,
        cache: Option<&Cache>,
        below: &Lower,
        opts: &CheckOptions,
    ) -> DepGraph {
        let mut g = DepGraph::empty(opts);
        g.lies_over((below, false), cache, resolve);
        g.add_entry(src, cst, toks, entry, resolve, cache);
        g
    }

    /// In a check that holds a part: what the lower steps state that the items of module `k` rest on, if its checked file lies in a lower
    /// step's directory and some step states it. A file for which this is `Some` is HASHED, and that is THE ONE SWITCH of
    /// [`crate::carried`]'s rule. It is asked ONCE in the turn of a module that is read, by the loop. With the value in hand the judge skips what the file read of
    /// a module that came as a part ([`SoFar::not_asked`]); the same value goes to the loader, which makes the hash again and refuses the
    /// file unless it is among those stated ([`load_on_trust`], or item by item: [`below::Stated::holds`]).
    pub(super) fn stated(&self, k: usize) -> Option<below::Stated> {
        match self.over_parts && self.is_hashed(k) {
            true => {
                let m = &self.mods[k];
                let of = |tie: &str| Stated::of(&self.below, &m.text.name, tie);
                let tie = |it: crate::artifact::Head<'_>| Stated::tie(it.content(), it.rests_on());
                match &m.unread {
                    Some(unread) => Some(of(&unread.tie)?.held_to(unread.list)),
                    None => (m.fetched(|it| it.stated.take()))
                        .unwrap_or_else(|| of(&tie(m.artifact.as_ref()?.head()))),
                }
            }
            false => None,
        }
    }

    /// The head of the file below that [`DepGraph::take_lower_files_from_below`] may later take for the module `name`, whose file at its visit is
    /// `read`. `None` unless the check could hold a part, `read` is a marker that retires a file which failed to load, and a lower step states a
    /// hash for the module. The visit reads from it the paths of the text and the `use` leaves that nothing uses. Whether the file replaces the
    /// marker waits for the whole graph.
    fn file_that_may_come_late(&self, name: &str, read: Option<&CachedFile>) -> Option<CachedFile> {
        if !self.over_parts
            || !read.is_some_and(|file| retires_a_file_that_failed_to_load(file.head()))
            || !a_lower_step_answers_for(&self.below, name)
        {
            return None;
        }
        let (_, lower) = below::read_below(&self.below, name, true, self.allow_holes)?;
        lower.ok().filter(|file| file.head().part().is_none())
    }

    /// Takes the file below for the one case that a module's visit leaves ([`read_for_the_visit`]): a marker in the own directory that retires a
    /// file which failed to load, where the module reaches a part. Only the whole graph can tell that. To be called
    /// once the graph is whole, before the loop comes to the modules that are still to be admitted. (What the file states of the text, its paths
    /// and the leaves that nothing uses, the visit has taken already: [`DepGraph::file_that_may_come_late`].)
    pub(super) fn take_lower_files_from_below(&mut self) {
        if !self.over_parts {
            return;
        }
        for k in self.with_markers.clone() {
            let m = &self.mods[k];
            if self.place[k] < self.admitted_upto || m.is_part() || m.lies_below() {
                continue;
            }
            // (A marker that took the place of a file which failed to LOAD is there to keep that file out of this run, so that the module is
            // made from its text: [`retire_artifact`]. It stays in force where that can be done. Where the module reaches a part it cannot,
            // since nothing can be named through a part: there the file below is tried again, as in a check from nothing.)
            if !(m.artifact.as_ref()).is_some_and(|f| retires_a_file_that_failed_to_load(f.head()))
                || !self.reaches_a_part(k)
            {
                continue;
            }
            let name = &m.text.name;
            if !a_lower_step_answers_for(&self.below, name) {
                continue;
            }
            // (the whole file, not its head alone)
            let Some((at, read)) = below::read_below(&self.below, name, false, self.allow_holes)
            else {
                continue;
            };
            // (as [`DepGraph::visit_named`] settles what it read)
            let (artifact, unusable) = match read {
