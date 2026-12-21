// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The checking loop. It keeps the import graph and the order, chooses the module whose turn comes, and does those steps of a module's task ([`super::task`]) that need the graph or the cache.

use super::*;

/// Elaborate every module of `graph` ONCE — or load it from its checked artifact when
/// [`CheckOptions::cache`] holds a valid one (`crate::artifact`) — dependencies before
/// dependents, into the one session (`globals`/`table`, which already hold the prelude): the
/// shared middle of [`check_with`] (one file and what it imports) and [`check_library`] (every
/// module of a library). Each module is scope-checked by its own [`Scoper`] whose importable
/// modules are exactly the ones ITS `import`s name (`DepGraph::available`) plus the prelude — so
/// what else the session holds, a sibling no import of it reaches, is invisible to it by the same
/// mechanism that hides an import's own imports; its kernel names carry its module name as
/// prefix; a module that stopped is not importable and its importers are told at their import,
/// one with rejected declarations is.
#[allow(clippy::too_many_arguments)]
pub(super) fn elaborate_graph(
    graph: &mut DepGraph,
    scope_globals: &mut GlobalTable,
    globals: Globals,
    mut table: Table,
    prim: Prim,
    builtins: &Builtins,
    resolve: &mut Resolve<'_>,
    opts: &CheckOptions,
    road: Road<'_>,
    entry: Option<EntryText<'_>>,
    fault: &TestFault,
) -> Elaborated {
    graph.asks_anew_what_is_passed_on(resolve, opts);
    let threads = road.places(opts);
    let walks = threads.is_some();
    let named = road.named().filter(|_| opts.record_info);
    let the_entrys = (entry.map(|it| it.module).or(named)).map_or_else(Default::default, |it| {
        graph.tree.mod_lines().mounts_for(it, resolve)
    });
    let modules: Vec<ModuleReport> = Vec::with_capacity(graph.order.len() - graph.admitted_upto);
    let homes: std::sync::Arc<Map<FileId, String>> = std::sync::Arc::new(
        (graph.mods.iter().enumerate())
            .map(|(k, m)| (FileId(k as u32 + 1), m.text.name.clone()))
            .collect(),
    );
    let rests_on_holes = std::mem::take(&mut graph.rests_on_holes);
    let reach_a_hole = std::mem::take(&mut graph.reach_a_hole);
    let may_rest_on_a_hole = std::mem::take(&mut graph.may_rest_on_a_hole);
    let left_for_other_limits = std::mem::take(&mut graph.left_for_other_limits);
    let mut done = std::mem::take(&mut graph.done);
    let mut artifact_hash = std::mem::take(&mut graph.artifact_hash);
    let unopened = std::mem::take(&mut graph.unopened);
    let export_hash: Vec<ViewHashes> = std::mem::take(&mut graph.export_hash)
        .into_iter()
        .map(|views| {
            views.map(|h| {
                let c = std::cell::OnceCell::new();
                if let Some(h) = h {
                    let _ = c.set(h);
                }
                c
            })
        })
        .chain(std::iter::repeat_with(ViewHashes::default))
        .take(graph.mods.len())
        .collect();
    done.resize(graph.mods.len(), None);
    artifact_hash.resize(graph.mods.len(), None);
    let taken = vec![false; graph.mods.len()];
    let in_turn = vec![None; graph.mods.len()];
    let mut stale = vec![false; graph.mods.len()];
    let mut no_file = vec![false; graph.mods.len()];
    let mut again = vec![false; graph.mods.len()];
    graph.take_lower_files_from_below();
    if walks {
        for &k in &graph.order[graph.admitted_upto..] {
            (stale[k], no_file[k]) = to_be_elaborated((graph, &opts.limits), k, &stale, &mut again);
        }
    }
    let home = own_library(resolve).map(str::to_string);
    let runs_before = table.items_so_far(&globals);
    let by_need_over_parts = graph.over_parts && graph.leave_unopened;
    let all_enters = by_need_over_parts && road.opens_all(opts);
    let opens_late = graph.leave_unopened && opts.by_statement && !all_enters;
    let of_another_text = |m: &DepModule| {
        m.unread.is_none()
            && !m.is_part()
            && (m.artifact.as_ref()).is_none_or(|file| file.head().source() != m.source_hash)
    };
    let room_for_files: usize = match graph.mods.iter().any(of_another_text) {
        true => 128 << 20,
        false => 0,
    };
    let made = (0..graph.mods.len()).filter(|&k| of_another_text(&graph.mods[k]));
    let opened_at_once = opens_late.then(|| made.flat_map(|k| graph.wanted_at_once(k)).collect());
    let mut importers_to_come = vec![0u32; graph.mods.len()];
    for &k in &graph.order[graph.admitted_upto..] {
        graph.imports(k).for_each(|i| importers_to_come[i] += 1);
    }
    let views = graph.views.clone();
    let opened_late = late_so_far(&views);
    let cache_debug = std::env::var_os("ANTT_CACHE_DEBUG").is_some();
    let ranks = UnfoldRanks::new(graph, resolve);
    graph.ranks = Some(ranks.rank.clone());
    let mut loader: Option<crate::by_need::Loader> =
        (graph.loader.take()).or_else(|| graph.leave_unopened.then(Default::default));
    if let Some(loader) = &mut loader {
        loader.by_statement = opts.by_statement;
        loader.hashes = graph.over_parts || opts.carry.is_some();
        loader.below = graph.below.clone();
        loader.holds_all_it_can = all_enters;
        loader.looks_up_late = opens_late && graph.looks_up_late;
        loader.sets_wait = opens_late && graph.sets_wait;
    }
    let only_holds = by_need_over_parts && opts.carry.is_none() && opens_late;
    if let Some(loader) = loader.as_mut().filter(|_| only_holds) {
        loader.set_under_no_hash(&mut table, graph.reached_by_nothing_stated());
    }
    let is_made = vec![false; graph.mods.len()];
    let fetches = walks || graph.workers.is_some();
    let workers = || walks::Employed::at(threads.clone(), opts.limits.stack);
    let workers = graph.workers.take().unwrap_or_else(workers);
    let pool = walks::Pool::new(workers, resolve.plugins());
    graph.for_turns = fetches.then(|| fetched::ForTurns::begin(graph, pool.workers()));
    if let Some(loader) = &mut loader {
        loader.ahead = fetches.then(|| fetched::for_loads(pool.workers()));
        let prints = matches!(road, Road::Named(_, told) if told.wanted.is_some());
        let is_read = prints || entry.is_some() || graph.session_wanted || opts.session_wanted;
        loader.has_hands = walks && !is_read;
    }
    let there_before = crate::carried::mark(&globals);
    table.the_build_has(there_before);
    let next = graph.admitted_upto;
    graph.is_laid_out();
    let mut it = Checking {
        scope_globals,
        globals: Lent(Some(globals)),
        table: Lent(Some(table)),
        prim,
        builtins,
        resolve,
        opts,
        all_opts: [opts; 2],
        for_all: None,
        road,
        entry,
        fault,
        threads,
        walks,
        recording: import_recorder_for(opts).is_enabled(),
        row_index: std::cell::RefCell::new(crate::incr::NameIndex::default()),
        prim_exports: &builtins.prim,
        the_entrys,
        modules,
        homes,
        rests_on_holes,
        reach_a_hole,
        may_rest_on_a_hole,
        turn_before: None,
        turn_began: Default::default(),
        looked_at_for_holes: 0,
        unwritten: Map::default(),
        put_at_its_place: Default::default(),
        left_as_it_lay: Default::default(),
        looked_at_when_written: Default::default(),
        left_for_other_limits,
        packs_unwritten: None,
        pack_saver: PackSaver::new(),
        packs_saved: Default::default(),
        signatures: Map::default(),
        loaded_texts: Vec::new(),
        done,
        artifact_hash,
        unopened,
        export_hash,
        taken,
        in_turn,
        stale,
        no_file,
        again,
        to_come: Default::default(),
        dropped: 0,
        for_walks: std::sync::Arc::new(opts.clone()),
        artifacts: opts.cache.as_ref(),
        home,
        runs_before,
        by_need_over_parts,
        meant: Default::default(),
        all_enters,
        opens_late,
        room_for_files,
        opened_at_once,
        importers_to_come,
        left_with_items: false,
        reports_of_unopened: Map::default(),
        views,
        opened_late,
        unfolded_above: Vec::new(),
        cache_debug,
        start_over: None,
        came_upon: None,
        ranks,
        loader,
        only_holds,
        rack: None,
        tasks: Map::default(),
        to_resume: std::collections::VecDeque::new(),
        wait_for_files: Vec::new(),
        begins: None,
        put_untold: Set::default(),
        is_made,
        pool: Lent(Some(pool)),
        edges_moved: 0u64,
        unwound: Default::default(),
        hands: Vec::new(),
        had_in_hand: (None, 0),
        keeps_the_loader_till: None,
        left_meanwhile: Vec::new(),
        held_to: Map::default(),
        some_are_held_late: false,
        all_is_opened: false,
        out_of_order: false,
        unforeseen: 0,
        put_off: Set::default(),
        there_before,
        next,
        in_hand: None,
        out_of_sight: Vec::new(),
        amiss: Vec::new(),
        amiss_upto: 0,
        readings: Map::default(),
        entry_paths: None,
        entry_limit: None,
        lists_owed: Vec::new(),
        entry_unused: Vec::new(),
        told: 0,
        told_begun: Set::default(),
        spent: (cache_debug && walks).then(TimeSpent::new),
        texts: crate::hash::Texts::default(),
    };
    if it.walks {
        it.lay_out_what_is_to_come(graph);
    }
    loop {
        while it.a_turn(graph) != Err(Stop::TheLoop) {}
        if !it.hands_over(graph) {
            return it.ends(graph);
        }
    }
}

/// What the checking loop keeps from turn to turn. The graph is handed to each step beside it, so that a step can hold a module of the graph while it calls another.
struct Checking<'a, 'r> {
    /// (first, so that in an unwinding its threads end before the rest is dropped)
    pool: Lent<walks::Pool>,
    scope_globals: &'a mut GlobalTable,
    globals: Lent<Globals>,
    table: Lent<Table>,
    prim: Prim,
    builtins: &'a Builtins,
    resolve: &'a mut Resolve<'r>,
    /// those of the module in hand
    opts: &'a CheckOptions,
    /// the session's, and the named text's ([`held::of_the_text`])
    all_opts: [&'a CheckOptions; 2],
    /// the session's own handle, table and [`Table::refused_bodies`], while those of a text that is made apart are in their place
    for_all: Option<Box<(Globals, Table, crate::hash::TextSet<String>)>>,
    road: Road<'a>,
    entry: Option<EntryText<'a>>,
    fault: &'a TestFault,
    threads: Option<std::sync::Arc<dyn Places>>,
    walks: bool,
    /// whether the modules' groups record what they read (crate::incr)
    recording: bool,
    /// the index of the table's rows by stable name, carried across the modules of the session like
    /// the table itself (in a cell: an artifact's validity test, a plain `Fn`, brings it up to
    /// date when it judges the artifact by its reads)
    row_index: std::cell::RefCell<crate::incr::NameIndex>,
    prim_exports: &'a std::sync::Arc<crate::scope::ModuleExports>,
    /// the mounts by which a hover in the entry file names a module
    the_entrys: antt_text::show::Mounts,
    modules: Vec<ModuleReport>,
    /// which module each file is ([`Scoper::with_homes`]; module `k`'s file is numbered `k + 1`)
    homes: std::sync::Arc<Map<FileId, String>>,
    /// This and the next two are carried across the modules of the session, like the table.
    rests_on_holes: RestsOn,
    reach_a_hole: Set<usize>,
    may_rest_on_a_hole: std::collections::BTreeMap<usize, MayRest>,
    /// the module whose turn was last
    turn_before: Option<usize>,
    /// of each module that has had a turn: how many items had come as its FIRST turn began
    turn_began: std::collections::BTreeMap<usize, usize>,
    /// how many of `modules` have been looked at for holes
    looked_at_for_holes: usize,
    /// per module: why its artifact could not be PUT in the cache directory, when
    /// that — and not anything about the module — kept it from being cached
    unwritten: Map<usize, String>,
    /// the modules at whose places in the cache's own directory this run has changed what lies there, in a way that their reports' origins do not tell of ([`ModuleReport::file_written`])
    put_at_its_place: Set<usize>,
    /// the modules whose files in part this run made and found lying at their places, byte for byte; and those that get no file
    left_as_it_lay: Set<usize>,
    /// of a module whose checked file this run wrote: the modules that its check looked at
    looked_at_when_written: Map<usize, Vec<usize>>,
    left_for_other_limits: Set<usize>,
    packs_unwritten: Option<String>,
    pack_saver: PackSaver,
    packs_saved: crate::incr::reuse::AllSaved,
    signatures: Map<Site, String>,
    loaded_texts: Vec<usize>,
    /// This and the next three are the graph's progress: taken out of it for the loop, and put back at its end.
    done: Vec<Option<crate::scope::Loaded>>,
    artifact_hash: Vec<Option<String>>,
    unopened: Vec<usize>,
    /// the tables' hashes are computed LAZILY (`SoFar::table_hash`): not every file states one
    export_hash: Vec<ViewHashes>,
    /// the modules that the loop is done with
    taken: Vec<bool>,
    /// once asked, whether a module is not to be taken ahead of its turn
    in_turn: Vec<Option<bool>>,
    /// and the modules that, as far as can be told before their imports are in, are to be elaborated:
    /// the cache has no artifact for their source that this run can use, or they import such a module
    stale: Vec<bool>,
    /// (of those, the ones with no such artifact)
    no_file: Vec<bool>,
    /// and those that are made again only for the words of a refusal which their files state: they will show their readers what those files show
    again: Vec<bool>,
    to_come: to_come::ToCome,
    /// how many of [`DepGraph::dropped`] `to_come` has been told of
    dropped: usize,
    /// a copy of `opts` that a walk on another thread can hold
    for_walks: std::sync::Arc<CheckOptions>,
    artifacts: Option<&'a Cache>,
    home: Option<String>,
    /// how many items had come when the loop came to the module in hand
    runs_before: usize,
    /// (a check over parts that is to hold all it can: what a module reaches enters by its statements)
    by_need_over_parts: bool,
    /// What each name means, by its hash ([`below::summed`]), as the parts and the lists that were taken say. A name of a module that is in the graph and is no part is asked of this map
    /// and not put in it: what its step states, or its item, answers for it.
    meant: Meant,
    all_enters: bool,
    opens_late: bool,
    /// how many bytes of files that were left unopened may still be kept whole
    room_for_files: usize,
    /// `Some`: only these modules' files are kept whole; the others are read again when they are opened
    opened_at_once: Option<Set<usize>>,
    /// by module: how many importers still have a turn to end (one that is not read is never counted down)
    importers_to_come: Vec<u32>,
    /// whether the module before this one was left unopened and its file holds an item
    left_with_items: bool,
    /// the modules that this call has left unopened and not opened since, each with where in `modules` its report stands
    reports_of_unopened: Map<usize, usize>,
    views: crate::by_need::SharedViews,
    opened_late: crate::by_need::OpenedLate,
    unfolded_above: Vec<GlobalId>,
    cache_debug: bool,
    /// why the check is to start over, and on which module's account
    start_over: Option<(String, crate::artifact::Refused)>,
    came_upon: Option<String>,
    ranks: UnfoldRanks,
    /// BY NEED (`crate::by_need`): a module that was left unopened and is opened after all is not loaded whole. `None`: nothing is left
    /// unopened.
    loader: Option<crate::by_need::Loader>,
    /// (A check that writes no parts compares items only with what lower steps state, so a module that nothing stated reaches is never hashed.)
    only_holds: bool,
    /// with walks on threads: where the loader lies while this thread does not hold it
    rack: Option<std::sync::Arc<walks::Rack>>,
    /// of the modules that have been come to and are not done
    tasks: Map<usize, task::Task>,
    /// those whose jobs have ended, the short steps that free others first
    to_resume: std::collections::VecDeque<usize>,
    /// those that wait for their imports' files
    wait_for_files: Vec<usize>,
    /// the answer that is owed to the task whose turn has begun
    begins: Option<task::Reply<task::Begun>>,
    put_untold: Set<usize>,
    is_made: Vec<bool>,
    edges_moved: u64,
    /// (what has unwound out of a module's job: it goes on at the module's turn, as on one thread)
    unwound: std::collections::BTreeMap<usize, Option<Box<dyn std::any::Any + Send>>>,
    /// (the kernel's hands of walks that are over, for the next ones)
    hands: Vec<Globals>,
    had_in_hand: (Option<usize>, u128),
    /// After a wait for the loader, it is not handed over between turns for three times that wait: the modules above wait for those turns. A turn whose file is expected to hold takes no loader.
    keeps_the_loader_till: Option<std::time::Instant>,
    /// Modules left unopened of which the loader has not been told, each with whether it enters with its bodies. No load wants one before the loop has had the loader again.
    left_meanwhile: Vec<(usize, bool)>,
    /// a copy of what [`crate::by_need::Loader::hold_to`] is told, for turns without the loader
    held_to: Map<usize, std::sync::Arc<Stated>>,
    /// whether [`crate::by_need::Loader::hold_late`] was called
    some_are_held_late: bool,
    /// (at the end of a check over parts whose session is wanted, every module counts)
    all_is_opened: bool,
    /// whether a module has been taken ahead of its turn
    out_of_order: bool,
    /// how many modules were elaborated whose files were expected to hold
    unforeseen: usize,
    put_off: Set<usize>,
    /// where the kernel's tables stood as the loop began
    there_before: [usize; 3],
    /// The place in the order of the module whose turn comes next. A module whose text names, by a path, a module that has not had its turn waits:
    /// the order from its place on is made anew, and the loop goes on at that place.
    next: usize,
    /// (the module whose turn it is, until the loop is done with it; `None` if it waits)
    in_hand: Option<usize>,
    /// (modules that are kept from sight for one turn, with their hashes)
    out_of_sight: Vec<(usize, String)>,
    /// by module, as far into the order as `amiss_upto`: whether its file is in part or over one; whether it or one beneath it has a refusal at the step limit
    amiss: Vec<[bool; 2]>,
    amiss_upto: usize,
    /// (how often a module's text has been read since it last waited for another; the entry file's under `usize::MAX`)
    readings: Map<usize, usize>,
    entry_paths: Option<Vec<crate::scope::PathRead>>,
    entry_limit: Option<ElabError>,
    /// (the modules whose lists have been spared, each with the axioms on which it rests)
    lists_owed: Vec<(usize, Vec<RestedOn>)>,
    entry_unused: Vec<Span>,
    /// how many of `modules` whoever listens has been told of ([`Event::Done`])
    told: usize,
    /// the modules that it has been told have begun ([`Event::Begun`]: once each)
    told_begun: Set<usize>,
    spent: Option<TimeSpent>,
    texts: crate::hash::Texts,
}

/// What ends early.
#[derive(Clone, Copy, PartialEq)]
enum Stop {
    TheTurn,
    TheLoop,
}

type Goes<T> = Result<T, Stop>;

/// What the names in the lists that were held stand for ([`Checking::what_moved_beneath`]).
#[derive(Default)]
struct Meant {
    /// by [`below::summed`] of the name
    names: Map<[u64; 2], antt_text::hash::Digest>,
    /// each of those names lies at or under one of these
    under: crate::hash::TextSet<String>,
    /// parts with many items, whose names are looked up where they lie
    large: Vec<tree::Part>,
}

impl Meant {
    /// A part with more names than this goes among `large`. (The unit tests' parts are small.)
    const LARGE: usize = if cfg!(test) { 6 } else { 512 };

    fn absorb(&mut self, more: Meant) {
        self.names.absorb(more.names);
        self.under.extend(more.under.into_sorted());
        self.large.extend(more.large);
    }
}

/// For each of `items`, which come by module, those of `parts` that have it, by their places, with what they state of it.
fn stated_in<'a, T>(
    parts: &'a [&crate::carried::shelf::Index<'_>],
    items: &'a [(&str, &str)],
    of_those: impl Fn(&mut dyn Iterator<Item = (usize, antt_text::hash::Digest)>) -> T + Copy + 'a,
) -> impl Iterator<Item = T> + 'a {
    items.chunk_by(|a, b| a.0 == b.0).flat_map(move |items| {
        let of = items[0].0;
        // (a name under two modules begins with both and a dot)
        let lie_under =
            (items.iter()).all(|it| crate::scope::ModuleExports::seen_whole_from(of, it.1));
        let may_have = (parts.iter().enumerate())
            .filter(|(_, it)| !lie_under || one_holds_the_other(it.module, of));
        let mut near = Vec::from_iter(may_have.map(|(at, it)| (at, it, 0)));
        (items.iter()).map(move |it| {
            let state =
                |(at, part, near): &mut (usize, &&crate::carried::shelf::Index<'_>, usize)| {
                    Some((*at, part.states(it.1, near)?))
                };
            of_those(&mut near.iter_mut().filter_map(state))
        })
    })
}

fn first_to_state(
    parts: &[&crate::carried::shelf::Index<'_>],
    items: &[(&str, &str)],
) -> Vec<Option<antt_text::hash::Digest>> {
    stated_in(parts, items, |those| Some(those.next()?.1)).collect()
}

/// A part's list, looked up in `large` ahead of its turn.
pub(crate) struct ListAhead {
    part: tree::Part,
    large: std::sync::Arc<Vec<tree::Part>>,
    /// its own items, unless it is large itself, and then the list's
    all: Vec<LookedUp>,
    /// their names, one after the other
    names: String,
}

enum LookedUp {
    /// Entries of the list, of one module, that the large part of this number states as the list does.
    Alike(std::ops::Range<usize>, usize),
    One {
        /// `None`: an item of its own
        listed: Option<usize>,
        name: std::ops::Range<usize>,
        whole: antt_text::hash::Digest,
        sum: [u64; 2],
        found: Option<(usize, antt_text::hash::Digest)>,
    },
}

/// An entry: where its module is (`None`: it is the part's own), the module, name and hash, what a large part states of it, and the name's sum if that is made.
pub(crate) type Asked<'a> = (
    Option<Option<usize>>,
    (&'a str, std::borrow::Cow<'a, str>, antt_text::hash::Digest),
    Option<antt_text::hash::Digest>,
    Option<[u64; 2]>,
);

impl ListAhead {
    /// `None`: two of `large` have one of the names, so their order counts.
    pub(crate) fn of(
        part: tree::Part,
        large: std::sync::Arc<Vec<tree::Part>>,
    ) -> Option<ListAhead> {
        use crate::carried::shelf::Index;
        let index = Index::of(&part.0, &part.1);
        let own = (index.items("")).take_while(|_| index.names() <= Meant::LARGE);
        let own = own.map(|(name, whole)| (None, index.module, name, whole));
        let list = (index.list().enumerate())
            .map(|(at, (of, rest, whole))| (Some(at), of, [of, rest].concat(), whole));
        let list = Vec::from_iter(own.chain(list));
        let items = Vec::from_iter(list.iter().map(|it| (it.1, &*it.2)));
        let parts = Vec::from_iter(large.iter().map(|it| Index::of(&it.0, &it.1)));
        let alone = |those: &mut dyn Iterator<Item = _>| {
            let first = those.next();
            those.next().is_none().then_some(first)
        };
        let found: Vec<Option<(usize, _)>> =
            stated_in(&Vec::from_iter(&parts), &items, alone).collect::<Option<_>>()?;
        drop((items, parts));
        let (mut all, mut names, mut last) = (Vec::new(), String::new(), "");
        for ((listed, of, name, whole), found) in list.into_iter().zip(found) {
            let alike = listed.zip(found.filter(|it| it.1 == whole));
            match (alike, all.last_mut()) {
                (Some((_, it)), Some(LookedUp::Alike(run, by))) if *by == it.0 && last == of => {
                    run.end += 1;
                }
                (Some((at, it)), _) => all.push(LookedUp::Alike(at..at + 1, it.0)),
                (None, _) => {
                    all.push(LookedUp::One {
                        listed,
                        name: names.len()..names.len() + name.len(),
                        whole,
                        sum: below::summed(&name),
                        found,
                    });
                    names += &name;
                }
            }
            last = of;
        }
        Some(ListAhead {
            part,
            large,
            all,
            names,
        })
    }

    /// The entries that the turn is to hold, in order. `counts`: of each large part, whether it has had its turn. `here`: the module of that name, if it is no part.
    /// Left out: what a part that counts states alike, of a module that is not here.
    pub(crate) fn asked<'a>(
        &'a self,
        counts: &[bool],
        mut here: impl FnMut(&'a str) -> Option<usize>,
        mut hold: impl FnMut(Asked<'a>),
    ) {
        let index = crate::carried::shelf::Index::of(&self.part.0, &self.part.1);
        for it in &self.all {
            match it {
                LookedUp::Alike(run, by) => {
                    let j = here(index.module_listed(run.start));
                    let asked = run.clone().take_while(|_| j.is_some() || !counts[*by]);
                    for (of, rest, whole) in asked.map(|at| index.listed(at)) {
                        let it = (of, [of, rest].concat().into(), whole);
                        hold((Some(j), it, counts[*by].then_some(whole), None));
                    }
                }
                LookedUp::One {
                    listed,
                    name,
                    whole,
                    sum,
                    found,
                } => {
                    let of = listed.map(|at| index.module_listed(at));
                    let lies = found.filter(|it| counts[it.0]).map(|it| it.1);
                    let name = self.names[name.clone()].into();
                    let it = (of.unwrap_or(index.module), name, *whole);
                    hold((of.map(&mut here), it, lies, Some(*sum)));
                }
            }
        }
    }

    pub(super) fn bytes(&self) -> usize {
        size_of_val(&self.all[..]) + self.names.len()
    }

    pub(super) fn is_large(part: &tree::Part) -> bool {
        crate::carried::shelf::Index::of(&part.0, &part.1).names() > Meant::LARGE
    }
}

/// [`CheckOptions::keeps_files`]
fn in_name_only(opts: &CheckOptions, graph: &DepGraph, k: usize) -> bool {
    let name = &graph.mods[k].text.name;
    let is_own = (opts.carry.as_ref()).is_some_and(|own| own.holds(name));
    !((opts.keeps_files)(name) || is_own || graph.below.holders(name).next().is_some())
}

/// Whether a name under the one module can be a name under the other.
fn one_holds_the_other(a: &str, b: &str) -> bool {
    let holds = crate::scope::ModuleExports::seen_whole_from;
    holds(a, b) || holds(b, a)
}

/// A value that a step hands on whole and gets back.
struct Lent<T>(Option<T>);

impl<T> Lent<T> {
    fn take(&mut self) -> T {
        self.0.take().expect("not lent out")
    }

    fn put(&mut self, it: T) {
        self.0 = Some(it);
    }

    fn exchange(&mut self, it: T) -> T {
        self.0.replace(it).expect("not lent out")
    }
}

impl<T> std::ops::Deref for Lent<T> {
    type Target = T;
    fn deref(&self) -> &T {
        self.0.as_ref().expect("not lent out")
    }
}

impl<T> std::ops::DerefMut for Lent<T> {
    fn deref_mut(&mut self) -> &mut T {
        self.0.as_mut().expect("not lent out")
    }
}

/// [`Checking::open_what_it_reaches`]
#[derive(Clone, Copy)]
struct Opens {
    all: bool,
    itself: bool,
    its_imports: bool,
}

impl Opens {
    const BY_NEED: Opens = Opens::all(false);
    const NOT_ITS_IMPORTS: Opens = Opens {
        its_imports: false,
        ..Opens::BY_NEED
    };
    const ITSELF_ALONE: Opens = Opens {
        itself: true,
        ..Opens::NOT_ITS_IMPORTS
    };

    const fn all(all: bool) -> Opens {
        Opens {
            all,
            itself: false,
            its_imports: true,
        }
    }
}

/// (A macro, so that it borrows these fields alone.)
macro_rules! so_far {
    ($it:expr, $graph:expr) => {
        SoFar {
            graph: &*$graph,
            done: &$it.done,
            content: &$it.artifact_hash,
            cells: &$it.export_hash,
            table: &$it.table,
            globals: &$it.globals,
        }
    };
}

/// What becomes of a module goes by what it reaches, so it may be taken early. But for one kind: a cached file is judged by all that it
/// looked at, and its module may reach one of those no longer. Whether that one has a file by then goes by the order. So such a module waits for its turn, unless the file is of another text.
/// (Asked when the module could begin; forgotten when the graph changes.)
fn in_turn(graph: &DepGraph, k: usize, asked: &mut [Option<bool>], put_off: &Set<usize>) -> bool {
    *asked[k].get_or_insert_with(|| {
        put_off.contains(&k)
            || !graph.mods[k].file_is_of_another_text() && graph.looked_beyond_its_reach(k)
    })
}

fn late_so_far(views: &crate::by_need::SharedViews) -> crate::by_need::OpenedLate {
    crate::by_need::OpenedLate {
        tables: Vec::new(),
        views: views.clone(),
    }
}

fn give_what_is_due(
    loader: &mut crate::by_need::Loader,
    globals: &mut Globals,
    table: &mut Table,
    scope: &mut GlobalTable,
) -> Result<(), crate::by_need::NotEntered> {
    if loader.is_shared {
        table.set_aside(globals, scope);
        table.this_load_is_whole();
    }
    loader.give_what_is_due(globals, table)
}

/// A module whose turn has begun.
struct Come {
    k: usize,
    /// its place in the order, and whether that lies ahead of the next one
    oi: usize,
    ahead: bool,
    reached: Option<crate::elab::reached::Reached>,
    written_out: std::cell::OnceCell<Vec<String>>,
    states_holes: bool,
    reaches_a_hole: bool,
    over_in_part: bool,
    over_a_second_place: bool,
}

impl Come {
    /// (The names are written out when a checked file is judged or written: a run of one job without a cache wants none.)
    fn reaches(&self) -> &[String] {
        (self.written_out).get_or_init(|| self.reached.iter().flat_map(|r| r.sorted()).collect())
    }
}

/// What its cached file is judged with.
struct Asking<'a> {
    cache: &'a Cache,
    path: std::path::PathBuf,
    /// the reports of its declarations that stand in by their signatures (`--allow-holes`)
    holed: std::cell::RefCell<Vec<DeclReport>>,
    /// (and those of its skipped line)
    skipped: std::cell::RefCell<Vec<DeclReport>>,
    below: bool,
    stated: Option<Stated>,
    apart: bool,
    not_apart: Option<String>,
    its_reach_alone: bool,
    read_at_its_second_place: bool,
    held_over_the_parts: bool,
    moved_beneath: Option<String>,
    names: Meant,
    /// [`given_children`]
    children: Vec<String>,
}

/// Why its cached file was not taken, beside what [`walks::Turn`] keeps of that.
#[derive(Default)]
struct NotTaken {
    /// whether what a lower step wrote of the module, a part or a checked file that reaches one, met one of this run's limits as it
    /// was taken in; and which limit, where that is known
    part_met_a_limit: Option<Option<Limit>>,
    /// whether its cached file was refused part-way: some of its rows are in, so its turn cannot begin again
    refused_part_way: bool,
    /// where the module's file was made under limits that do not serve this run: the limit that is the reason
    made_for_more: std::cell::Cell<Option<Limit>>,
    /// of a lower step's module that reaches a part: why its checked file cannot be used
    disagree: std::cell::RefCell<Option<String>>,
}

type Parsed = Result<(Tokens, Cst), ElabError>;

type Begins = (crate::elab::RowMark, [u32; 3]);

impl walks::Turn {
    /// (The two lists are mostly in one order, and then need no set.)
    fn imports_the_same(&self, h: crate::artifact::Head<'_>) -> bool {
        let now = || self.import_names.iter().map(|(name, _)| name);
        let then = || h.imports().iter().map(|line| &line.module);
        let as_sets = || now().collect::<std::collections::BTreeSet<_>>() == then().collect();
        now().len() == then().len() && (now().eq(then()) || as_sets())
    }
}

impl<'a> Checking<'a, '_> {
    /// A module's task goes on as far as it can without waiting.
    fn a_turn(&mut self, graph: &mut DepGraph) -> Goes<()> {
        use task::Ask;
        self.has_lost_none(graph)?;
        self.ends_the_last_turn(graph)?;
        if self.next >= graph.order.len() {
            return self.at_the_end_of_the_order(graph);
        }
        let (oi, mut step) = self.chooses(graph)?;
        if step.is_none() {
            step = self.goes_on(graph, graph.order[oi]);
        }
        while let Some(asked) = step {
            step = match asked {
                Ask::Begin(reading, reply) => self.begins(graph, oi, reading, reply)?,
                Ask::Close(turn, walked, its, reply) => {
                    self.closes(graph, turn, walked, its, reply)?
                }
                Ask::Lines(closing, reply) => self.makes_its_lines(graph, closing, reply)?,
                Ask::File(closing, written, reply) => {
                    self.files(graph, closing, written, reply);
                    if self.for_all.is_some() {
                        return Err(Stop::TheLoop);
                    }
                    None
                }
                _ => unreachable!("the other steps are the pool's"),
            };
        }
        Ok(())
    }

    /// [`DepGraph::lost_beneath`]
    fn has_lost_none(&mut self, graph: &mut DepGraph) -> Goes<()> {
        let Some(lost) = graph.lost_beneath.pop() else {
            return Ok(());
        };
        let why = crate::artifact::Refused::NothingAdmitted("it cannot be had now".into());
        self.start_over = Some((lost, why));
        Err(Stop::TheLoop)
    }

    fn tells_of_the_new_reports(&mut self, graph: &DepGraph) {
        let turns = (graph.order.len()).saturating_sub(self.modules.len());
        let wait = (graph.front.as_ref()).map_or(0, |(front, _)| front.how_many_wait());
        self.opts.tell_of(&self.modules[self.told..], turns + wait);
        self.told = self.modules.len();
    }

    /// The module of the last turn is told of, held to its id, and let go.
    fn ends_the_last_turn(&mut self, graph: &mut DepGraph) -> Goes<()> {
        self.now_on(SpentOn::Filing);
        // (A module's report is pushed as its turn ends, and then the loop comes here. So it is told here, in one place, whichever
        // of the roads below pushed it.)
        // (a report made from a line of the record shares its names already)
        let read = |m: &&mut ModuleReport| graph.mods[m.file.0 as usize - 1].unread.is_none();
        for m in self.modules[self.told..].iter_mut().filter(read) {
            (m.walked.iter_mut()).for_each(|it| self.texts.share(&mut it.module));
        }
        graph.complete(
            &mut self.modules[self.told..],
            &mut self.table.refused_bodies_mut(),
            self.opts,
        );
        self.tells_of_the_new_reports(graph);
        for (i, hash) in self.out_of_sight.drain(..) {
            self.artifact_hash[i] = Some(hash);
        }
        // (the loop is done with the module before this one, however it left it)
        if let Some(before) = self.in_hand.take() {
            (self.begins.take().iter()).for_each(|it| it.set(Some(task::Begun::Over)));
            let left = self.tasks.remove(&before).and_then(|mut it| it.goes_on());
            assert!(left.is_none(), "its task has ended");
            self.taken[before] = true;
            self.to_come.is_taken(before);
            let read = graph.mods[before].unread.is_none();
            if let Some((front, _)) = graph.front.as_mut().filter(|_| read)
                && let name = &graph.mods[before].text.name
                && !front.had_its_turn(name, self.artifact_hash[before].as_deref())
            {
                if self.cache_debug {
                    crate::report::say(format_args!(
                        "antt: cache: {name}: its file is not the one that the record states: the check starts over"
                    ));
                }
                self.take_the_loader(graph);
                return Err(self.give_up(graph, before, came_out_otherwise()));
            }
            for i in graph.imports(before).chain([before]).filter(|_| read) {
                if let Some(left) = self.importers_to_come.get_mut(i) {
                    *left = left.saturating_sub(u32::from(i != before));
                    if *left == 0 {
                        graph.let_go_of_the_list(i);
                    }
                }
            }
            graph.mods[before].is_begun = true;
            // (its task has ended, and on this road nothing reads these afterward)
            if matches!(self.road, Road::Alone | Road::Named(..)) {
                let facts = &mut graph.mods[before].facts;
                (facts.begins, facts.imports_written) = Default::default();
            }
            self.lets_go_of_its_tree(graph, before);
            graph.mods[before].for_its_turn.take();
            graph.mods[before].brought_items |=
                DepGraph::has_brought((&self.table, self.runs_before), before, &self.globals)
                    || std::mem::take(&mut self.left_with_items);
            // (a check that carries writes out what the tables denote that it hands on)
            if let Some(own) =
                (self.opts.carry.as_ref()).filter(|_| self.loader.is_some() || self.rack.is_some())
                && let shown =
                    (graph.shown_above.as_ref().ok()).and_then(|it| it.get(&before).cloned())
                && (shown.is_some() || own.holds(&graph.mods[before].text.name))
            {
                self.take_the_loader(graph);
                if self.done[before].is_none() && self.reports_of_unopened.contains_key(&before) {
                    // (as for one of its items, where it can be opened so: then the tables of what it imports are not wanted)
                    self.open_what_it_reaches(graph, before, Opens::NOT_ITS_IMPORTS)?;
                    let loaded = self.loader.as_mut().expect("just seen");
                    if let Some(cache) = self
                        .artifacts
                        .filter(|_| self.opens_late && !loaded.is_late(before))
                    {
                        graph.leave_for_late(
                            before,
                            (cache, self.ranks.rank[before]),
                            (&self.done, self.builtins),
                            loaded,
                            &mut self.table,
                        );
                    }
                    self.enter_by_need(graph, before, Vec::new(), std::iter::once(before))?;
                }
                if self.done[before].is_none() && self.reports_of_unopened.contains_key(&before) {
                    self.open_what_it_reaches(graph, before, Opens::ITSELF_ALONE)?;
                }
                // (a module on the lines of an own file gets a part, whose imports go by the module's table)
                let made = self.looked_at_when_written.get(&before).cloned();
                let saw = made.unwrap_or_else(|| graph.saw(before).collect());
                let lines = graph.imports(before).chain(saw);
                let gets_a_part = |&j: &usize| {
                    let text = &graph.mods[j].text;
                    shown.is_none() && own.may_carry(&text.name, text.plugin.is_some())
                };
                self.enter_by_need(graph, before, Vec::new(), lines.filter(gets_a_part))?;
                if let Some(Ok(handed)) = self.done[before].clone() {
                    use crate::carried::{rows_handed_on, unfoldable_above};
                    self.hands_on(graph, before, rows_handed_on(&handed, shown.as_ref()))?;
                    self.unfolded_above
                        .extend(unfoldable_above(&handed, shown.as_ref()));
                }
            }
        }
        while let Some(&over) = graph.order.get(self.next).filter(|&&k| self.taken[k]) {
            graph.mods[over].turn_over = true;
            self.next += 1;
        }
        if self.start_over.is_some() {
            return Err(Stop::TheLoop);
        }
        self.has_missed_no_row(graph)?;
        if self.next == graph.order.len() {
            self.take_the_loader(graph);
            // (and what its own sets list: one that is not `pub` in a named block is in no table)
            if let (Some(own), Some(&last)) = (&self.opts.carry, graph.order.last()) {
                let of = |file: FileId| graph.mods.get((file.0 as usize).checked_sub(1)?);
                let is_own = |file| of(file).is_some_and(|m| own.holds(&m.text.name));
                #[expect(clippy::disallowed_methods, reason = "it finds what is to be carried")]
                let sets = self.table.all_entered().filter(|g| {
                    let row = self.table.whether_it_waits_or_not(*g);
                    row.kind == crate::scope::GlobalKind::Set && is_own(row.site.file)
                });
                self.hands_on(graph, last, sets.collect())?;
            }
        }
        // (and, once all else is in, the bodies that can be unfolded through those tables)
        if let Some(loader) = self
            .loader
            .as_mut()
            .filter(|_| self.next == graph.order.len())
        {
            let sealed: Vec<_> = (self.unfolded_above.drain(..))
                .filter_map(|row| self.table.whether_it_waits_or_not(row).opens_by())
                .collect();
            let index = self.row_index.get_mut();
            let rows = Some((&mut *self.scope_globals, index, &mut self.opened_late));
            loader.for_those_above = self.opts.carry.is_some();
            let came = loader.open_under(&mut self.globals, &mut self.table, (&sealed, &[]), rows);
            loader.for_those_above = false;
            let came = came.and_then(|()| {
                give_what_is_due(
                    loader,
                    &mut self.globals,
                    &mut self.table,
                    self.scope_globals,
                )
            });
            self.take_what_was_opened_late(graph);
            if let Err((module, why)) = came {
                return Err(self.refused_by_need(graph, module, why));
            }
        }
        if self.all_enters
            && graph.session_wanted
            && self.next >= graph.order.len()
            && self.start_over.is_none()
            && let Some(&last) = graph.order.last()
        {
            self.all_is_opened = true;
            self.open_what_it_reaches(graph, last, Opens::all(true))?;
        }
        Ok(())
    }

    /// The roots that wait are settled, and the entry file's text is read. Either may bring more modules.
    fn at_the_end_of_the_order(&mut self, graph: &mut DepGraph) -> Goes<()> {
        _ = self.nothing_else_can_be_done(graph)?;
        self.out_of_order |= graph.is_put_in_its_last_order();
        // ---- the end of the order: the roots that wait are settled
        if let Some(k) = graph.a_cycle_beside_roots_that_waited() {
            let why = A_CYCLE_MET_LATE.into();
            return Err(self.give_up(graph, k, crate::artifact::Refused::NothingAdmitted(why)));
        }
        if let Some((mut front, unread)) = graph.front.take_if(|_| self.start_over.is_none()) {
            self.note_what_rests_on_a_hole();
            self.note_what_lies_over_a_file_in_part(graph);
            let end = standing::AtTheEnd {
                so_far: so_far!(self, graph),
                ranks: &self.ranks,
                may_rest: &self.may_rest_on_a_hole,
                amiss: &self.amiss,
            };
            let late = front.settle(Some(&end), self.table.is_in_parts(), self.resolve);
            let raced = front.was_raced().map(str::to_string);
            graph.front = Some((front, unread));
            // (not `give_up`: the root may have no place in the graph)
            if let Some(root) = raced {
                self.start_over = Some((root, came_out_otherwise()));
                return Err(Stop::TheLoop);
            }
            // (what now stands outside the graph may have to come in for its list: [`DepGraph::bring_the_lists_together`])
            graph.take_in_late(&late, self.resolve, self.artifacts);
            if late[0].is_empty() && late[2].is_empty() && self.next == graph.order.len() {
                self.has_lost_none(graph)?;
                return Err(Stop::TheLoop);
            }
            self.stale.resize(graph.mods.len(), false);
            for name in late[0].iter().filter(|_| self.walks) {
                (graph.index.get(name).into_iter()).for_each(|&k| self.stale[k] = true);
            }
            graph.is_laid_out();
            self.make_room_for_late_modules(graph, None)?;
            return Err(Stop::TheTurn);
        }
        // ---- and the entry file's text is read with nothing elaborated ([`EntryText`])
        let Some(entry) = self.entry.filter(|_| self.start_over.is_none()) else {
            return Err(Stop::TheLoop);
        };
        let times = self.readings.get(&usize::MAX).map_or(1, |times| times + 1);
        self.readings.insert(usize::MAX, times);
        let it = Given {
            module: entry.module,
            keeps_its_imports: false,
            header: entry.header,
            begins: &graph.entry_begins,
            heads: graph.tree.heads(entry.module),
            mentioned: graph.mentioned_by_the_entry(entry.header),
            mod_lines: graph.tree.mod_lines(),
            available: std::sync::Arc::new(graph.entry_available(
                entry.module,
                &self.done,
                self.builtins,
            )),
            homes: std::sync::Arc::clone(&self.homes),
            prim_exports: self.prim_exports,
        };
        let (text, stack) = ((entry.src, FileId(0)), self.opts.limits.stack);
        let (read, _) = read_by_names_alone(
            text,
            &it,
            self.scope_globals,
            self.resolve,
            stack,
            self.fault,
        );
        drop(it);
        // (a reading that was cut short is not gone by, nor is the list of an earlier one)
        let read = match read {
            Some(read) if read.cut_short.is_none() => read,
            cut_short => {
                self.entry_paths = None;
                self.entry_unused = Vec::new();
                self.entry_limit = cut_short.and_then(|read| read.cut_short.flatten());
                return Err(Stop::TheLoop);
            }
        };
        if times > read.paths.len() + 2 {
            self.entry_paths = None;
            self.entry_unused = Vec::new();
            self.entry_limit = Some(readings_do_not_settle(times));
            return Err(Stop::TheLoop);
        }
        let it = (entry.src, entry.module, entry.header);
        let moved = graph.go_by_the_entrys_paths(it, &read.paths, self.resolve, self.artifacts);
        self.entry_paths = Some(read.paths);
        self.entry_unused = read.unused;
        if !moved {
            return Err(Stop::TheLoop);
        }
        if self.next < graph.order.len() {
            self.readings.remove(&usize::MAX);
        }
        graph.is_laid_out();
        self.make_room_for_late_modules(graph, None)?;
        Err(Stop::TheTurn)
    }

    /// The place in the order of the module that comes now. Once modules are walked on threads, what has ended is closed first. Then a module begins whose imports are
    /// made, under the longest chains first. One that stands on a cycle waits until nothing else can be done.
    fn chooses(&mut self, graph: &mut DepGraph) -> Goes<(usize, Option<task::Ask>)> {
        let (mut oi, mut step) = (self.next, None);
        self.now_on(SpentOn::Choosing);
        if self.walks && self.table.is_in_parts() {
            loop {
                self.take_what_has_ended(false);
                if self.unwound.contains_key(&graph.order[self.next]) {
                    // (walks that are under way may want the loader)
                    if let (Some(rack), Some(lent)) = (&self.rack, self.loader.take()) {
                        self.table.set_aside(&self.globals, self.scope_globals);
                        self.table.all_is_published(&lent);
                        rack.put(lent, late_so_far(&self.views));
                    }
                    self.end_by_what_unwound(graph);
                }
                // (else a long row of cached modules keeps the walks waiting, and with them all the threads)
                let is_due = |it: &std::time::Instant| *it <= std::time::Instant::now();
                if let Some(rack) = self.rack.clone().filter(|it| it.is_wanted())
                    && self.keeps_the_loader_till.iter().all(is_due)
                {
                    self.lend_the_loader();
                    self.now_on(SpentOn::Waiting);
                    rack.until_it_is_taken();
                    self.now_on(SpentOn::Choosing);
                }
                (self.pool).has_left([self.to_come.work_left(), self.to_come.heaviest_chain()]);
                let room = self.pool.has_room();
                let last = self.unwound.keys().map(|&k| graph.place[k]).min();
                let goes_on = self.to_resume.pop_front().or_else(|| {
                    let filed = |&k: &usize| graph.imports(k).all(|i| self.taken[i]);
                    Some(
                        self.wait_for_files
                            .remove(self.wait_for_files.iter().position(filed)?),
                    )
                });
                if let Some(k) = goes_on {
                    step = self.goes_on(graph, k);
                    match step {
                        Some(_) => break,
                        None => continue,
                    }
                }
                let told = std::mem::replace(&mut self.dropped, graph.dropped.len());
                (graph.dropped[told..].iter()).for_each(|&i| self.to_come.wakes_those_over(i));
                // (once a file has not held that was expected to, the next may not either, and there is no room to elaborate its module)
                let list = (room || self.unforeseen == 0).then(|| self.to_come.awake(!room));
                // (while a walk has the loader, cached modules go first: they may need none)
                let is_away = self.loader.is_none() && self.rack.iter().any(|it| it.is_empty());
                let first = (room && is_away).then(|| self.to_come.awake(true));
                let list = first
                    .into_iter()
                    .flatten()
                    .chain(list.into_iter().flatten());
                let mut sleep = Vec::new();
                let ready = { list }.find(|&j| {
                    let filed = match self.tasks.get(&j).map(task::Task::waits_until) {
                        None => false,
                        Some(Some(task::Until::Imports { filed })) => filed,
                        Some(_) => return false,
                    };
                    let not_yet = |&i: &usize| !(self.taken[i] || self.is_made[i]);
                    if let Some(i) = graph.imports(j).find(not_yet) {
                        sleep.push((j, i));
                        return false;
                    }
                    // (a module with no file to judge asks nothing of its imports' files before it is written)
                    let made = |i: usize| {
                        self.is_made[i] && !filed && graph.mods[j].has_no_file_to_judge()
                    };
                    last.is_none_or(|last| graph.place[j] < last)
                        && graph.imports(j).all(|i| self.taken[i] || made(i))
                        && (graph.place[j] == self.next
                            || !in_turn(graph, j, &mut self.in_turn, &self.put_off))
                        && !graph.stands_on_a_cycle(j)
                });
                (sleep.into_iter()).for_each(|(j, i)| self.to_come.sleeps(j, i));
                match ready.filter(|_| !self.pool.is_full()) {
                    Some(j) => oi = graph.place[j],
                    None if self.pool.under_way() == 0 => {
                        match self.nothing_else_can_be_done(graph) {
                            Ok(at) => oi = at,
                            // (the turn that begins now ends the loop)
                            Err(Stop::TheLoop) => {}
                            Err(stop) => return Err(stop),
                        }
                    }
                    None => {
                        self.now_on(SpentOn::Waiting);
                        self.lend_the_loader();
                        self.take_what_has_ended(true);
                        continue;
                    }
                }
                break;
            }
        } else if graph.stands_on_a_cycle(graph.order[self.next]) {
            self.out_of_order = true;
            let ready = graph.order[self.next..].iter().position(|&j| {
                !(self.taken[j] || graph.stands_on_a_cycle(j))
                    && graph.imports(j).all(|i| self.taken[i])
                    && !in_turn(graph, j, &mut self.in_turn, &self.put_off)
            });
            match ready {
                Some(at) => oi += at,
                None => oi = self.nothing_else_can_be_done(graph)?,
            }
        }
        Ok((oi, step))
    }

    /// The turn of the module at place `oi` begins: its cached file is judged and taken, or else its text is read and walked.
    fn begins(
        &mut self,
        graph: &mut DepGraph,
        oi: usize,
        reading: Option<Box<walks::Reading>>,
        reply: task::Reply<task::Begun>,
    ) -> Goes<Option<task::Ask>> {
        self.opts = self.all_opts[0];
        let come = self.comes_to(graph, oi, reply)?;
        self.takes_it_unread(graph, &come)?;
        let (mut turn, mut not_taken) = (self.its_turn(graph, come.k), NotTaken::default());
        if let Some(asking) = self.looks_for_its_file(graph, &come, &mut turn)? {
            self.judges_its_file(graph, &come, asking, &mut turn, &mut not_taken)?;
        }
        self.wants_the_loader(graph)?;
        if turn.printed_here {
            self.opts = self.all_opts[1];
            self.table.implicits_shown = self.opts.implicits_shown;
        }
        let is_not_read = come.ahead && not_taken.refused_part_way;
        let (read, parsed) =
            self.goes_by_its_names(graph, come.k, is_not_read, &turn.checked_file, reading)?;
        let (turn, begins) = self.parses_it(graph, turn, not_taken, parsed)?;
        self.walks_it(graph, turn, read, begins)
    }

    /// Module `k`'s tokens and tree are dropped, or go to the editor.
    fn lets_go_of_its_tree(&self, graph: &mut DepGraph, k: usize) {
        let parsed = graph.mods[k].parsed.take().and_then(|it| it.ok());
        if let (Road::Named(module, told), Some(parsed)) = (self.road, parsed)
            && module == graph.mods[k].text.name
            && let Some(seen) = &mut *told.for_the_editor.borrow_mut()
        {
            (seen.toks, seen.cst) = parsed;
        }
    }

    fn its_turn(&self, graph: &DepGraph, k: usize) -> walks::Turn {
        let (m, mut met) = (&graph.mods[k], Set::default());
        let library = m.text.library.as_deref().or(self.home.as_deref());
        walks::Turn {
            k,
            import_names: (graph.written_imports(k))
                .filter(|&j| met.insert(j))
                .map(|j| (graph.mods[j].text.name.clone(), j))
                .collect(),
            met,
            source_hash: m.source_hash.clone(),
            library: library.unwrap_or("").to_string(),
            printed_here: match self.road {
                Road::Printing { modules, .. } => m.is_built() && modules.contains(&m.text.name),
                Road::Named(module, _) => module == m.text.name,
                Road::Alone | Road::Gathering(_) => false,
            },
            file_kept: None,
            checked_file: CheckedFile::NotFound,
            sticky_source_only: None,
            refused_text: false,
            for_other_limits: Default::default(),
            of_other_options: Default::default(),
            made_with_more_room: Default::default(),
            valid_under: Default::default(),
            reached: None,
        }
    }

    /// What is set and noted as the loop comes to the module at place `oi`.
    fn comes_to(
        &mut self,
        graph: &mut DepGraph,
        oi: usize,
        reply: task::Reply<task::Begun>,
    ) -> Goes<Come> {
        self.begins = Some(reply);
        // (a file that is expected to hold may be judged without the loader)
        let is_read = graph.mods[graph.order[oi]].unread.is_none() && self.lists_owed.is_empty();
        let is_wanted = self.rack.as_ref().is_some_and(|it| it.is_wanted());
        match is_read && !self.stale[graph.order[oi]] && (is_wanted || self.loader.is_none()) {
            true => self.lend_the_loader(),
            false => self.wants_the_loader(graph)?,
        }
        self.now_on(SpentOn::Judging);
        let ahead = oi != self.next;
        self.runs_before = self.table.items_so_far(&self.globals);
        let k = graph.order[oi];
        let known = (&self.taken[..], &self.stale[..]);
        match self.walks && self.table.is_in_parts() {
            true => {
                let cached_alone = !self.pool.has_room();
                graph.fetch_ahead(self.to_come.beginning_with(k, cached_alone), known)
            }
            false => graph.fetch_in_order(oi, known),
        }
        self.in_hand = Some(k);
        let rank = self.ranks.come_to(graph, k);
        (graph.ranks.as_mut().expect("set above"))[k] = rank;
        self.table.number_definitions(&mut self.globals, None);
        self.globals.set_unfold_rank(numbered(rank).after);
        // (What its file looked at and stands after it in the order has no file yet on one thread. Here it may be in already: it is kept from sight for this turn.)
        if self.out_of_order && (!ahead || in_turn(graph, k, &mut self.in_turn, &self.put_off)) {
            let later = graph.saw(k).filter(|&i| graph.place[i] > oi);
            self.out_of_sight
                .extend(later.filter_map(|i| Some((i, self.artifact_hash[i].take()?))));
        }
        // what the display takes for a module's name while this module is checked
        #[expect(
            clippy::disallowed_fields,
            reason = "it sets what the display takes for a module's name while this module is checked: nothing is read"
        )]
        let reach = &mut self.table.reach;
        *reach = Some(graph.come_to(k));
        #[expect(
            clippy::disallowed_fields,
            reason = "it clears what lay around the module before: nothing is read"
        )]
        let around = &mut self.table.around;
        *around = None;
        #[expect(
            clippy::disallowed_fields,
            reason = "the cache's own code: it goes on the checked file's `reaches` line, to which the file is held"
        )]
        let reached = self.table.reach.clone();
        let m = &graph.mods[k];
        // (Where the process grows: a line at each module's turn before which it has grown by 256 MB or more since the last such line.
        // Where there is no /proc, none.)
        if self.cache_debug {
            let resident = std::fs::read_to_string("/proc/self/statm")
                .ok()
                .and_then(|s| s.split_whitespace().nth(1)?.parse::<usize>().ok())
                .map_or(0, |pages| pages * 4096 / (1 << 20));
            if resident >= graph.told.grown_to.get() + 256 {
                graph.told.grown_to.set(resident);
                let by_need = (self.loader.as_ref()).map_or_else(Default::default, ByNeedTold::of);
                crate::report::say(format_args!(
                    "antt: cache: GROWN to {resident} MB resident, the arena at {} nodes, {} kernel items entered by need so far, before the turn of {} (turn {} of {})",
                    self.globals.terms().final_lengths()[0],
                    by_need.entered.0,
                    m.text.name,
                    oi + 1,
                    graph.order.len(),
                ));
            }
        }
        // whether the module's cached file can be judged with nothing asked of the session: if it then holds, the module is
        // left unopened, and what was left before it stays so
        // (A file that states holes, which only a run that allows them takes, is judged so too, and is then loaded: what each of
        // its holes rests on is worked out from the kernel's items in every run, and the kernel's list of what is assumed is to have every hole. So is the file of a module
        // that reaches a hole, unless none of its items can rest on the hole: further down.)
        let states_holes = (m.artifact.as_ref()).is_some_and(|file| file.head().states_holes());
        // (only a run under the flag has a declaration that stands in)
        let since = std::mem::replace(&mut self.looked_at_for_holes, self.modules.len());
        self.reach_a_hole.extend(with_holes_among(
            &self.modules[since..],
            self.opts.allow_holes,
        ));
        let reaches_a_hole = !self.reach_a_hole.is_empty()
            && graph.imports(k).any(|i| self.reach_a_hole.contains(&i));
        if reaches_a_hole {
            self.reach_a_hole.insert(k);
        }
        if self.turn_before != Some(k) {
            self.note_what_rests_on_a_hole();
            self.turn_before = Some(k);
            (self.turn_began.entry(k)).or_insert_with(|| self.table.items_so_far(&self.globals));
        }
        graph.note_whether_it_reaches_a_part(k);
        let [over_in_part, over_a_second_place] =
            graph.note_what_files_it_reaches(k, &self.artifact_hash);
        Ok(Come {
            k,
            oi,
            ahead,
            reached,
            written_out: Default::default(),
            states_holes,
            reaches_a_hole,
            over_in_part,
            over_a_second_place,
        })
    }

    /// A module that is not read is taken as its line in the record says, and its turn is over.
    fn takes_it_unread(&mut self, graph: &mut DepGraph, come: &Come) -> Goes<()> {
        let &Come {
            k, reaches_a_hole, ..
        } = come;
        // (its line holds only over all the modules on it)
        let m = &graph.mods[k];
        if m.unread.is_some() && m.edges.iter().any(|it| it.2.is_err()) {
            let why = "a module that it rests on cannot be had now".into();
            let why = crate::artifact::Refused::NothingAdmitted(why);
            return Err(self.refused_by_need(graph, k, why));
        }
        // (The list of a part or a hashed file that stands is spared if one earlier run has compared all lists over the same ids. If a module comes that was not among them, the spared lists are compared at the next turn.)
        let listed = (graph.mods[k].unread.as_deref())
            .filter(|it| it.at.is_none() || graph.over_parts && graph.is_hashed(k));
        if let Some(unread) = listed {
            let rests_on = &unread.report.as_ref().expect("one turn").rests_on;
            self.lists_owed.push((k, rests_on.clone()));
            if unread.at.is_some() {
                let loader = self.loader.as_mut().expect("it opens late");
                loader.hold_late(k, &unread.tie, unread.list);
                self.some_are_held_late = true;
            }
        }
        let owed = match graph.lists_were_held {
            true => Vec::new(),
            false => std::mem::take(&mut self.lists_owed),
        };
        for (j, rests_on) in owed {
            let stated = graph.stated(j);
            let (moved, names) = self.what_moved_beneath(graph, j, &stated, &rests_on)?;
            let there = match graph.mods[j].is_part() {
                true => graph.mods[j].file().is_some(),
                false => stated.as_ref().is_some_and(|it| it.fits),
            };
            if !there || moved.is_some() {
                let why = "its list of hashes is gone, or disagrees with another module".into();
                return Err(self.give_up(graph, j, crate::artifact::Refused::NothingAdmitted(why)));
            }
            self.meant.absorb(names);
            let loader = self.loader.as_mut().expect("it opens late");
            if let Some(it) = stated.map(|it| std::sync::Arc::new(it.of_its_items())) {
                self.held_to.insert(j, it.clone());
                loader.hold_to(j, it);
            }
        }
        if self.start_over.is_some() {
            return Err(Stop::TheLoop);
        }
        if let Some(unread) = &mut graph.mods[k].unread {
            let mut report = unread.report.take().expect("one turn");
            report.file = FileId(k as u32 + 1);
            if self.cache_debug {
                let why = match unread.held {
                    true => "nothing that it read has changed",
                    false => "it and all that it reaches are unchanged",
                };
                crate::report::say(format_args!(
                    "antt: cache: {}: stands as judged; {why}; not read",
                    report.name
                ));
            }
            let has = report.origin.taken_from_its_file();
            self.left_with_items = has.is_some_and(|(items, ..)| items > 0);
            self.artifact_hash[k] = Some(unread.content.clone());
            let passes = std::mem::take(&mut unread.passes);
            graph.keep_a_node_with(k, passes);
            let loader = self.loader.as_mut().expect("it opens late");
            if reaches_a_hole {
                // (all beneath it is as it was when its line was made)
                let line = graph.rests_as_said.get(&report.name);
                let rests = line.and_then(|line| Some(MayRest::as_said(line)?.0));
                loader.with_bodies.extend(rests.as_ref().map(|_| k));
                self.may_rest_on_a_hole.insert(k, rests.unwrap_or_default());
            }
            self.unopened.push(k);
            self.reports_of_unopened.insert(k, self.modules.len());
            self.modules.push(*report);
            loader.was_left(k);
            return Err(Stop::TheTurn);
        }
        Ok(())
    }

    /// What has to be known, and opened, before its cached file is judged. `None`: no file is judged.
    fn looks_for_its_file(
        &mut self,
        graph: &mut DepGraph,
        come: &Come,
        turn: &mut walks::Turn,
    ) -> Goes<Option<Asking<'a>>> {
        let &Come {
            k, reaches_a_hole, ..
        } = come;
        let m = &graph.mods[k];
        // what is printed while this module is checked is printed for a reader of it
        self.table.home = graph.home_of(&m.text.name, [k]);
        self.table.implicits_shown = self.opts.implicits_shown && turn.printed_here;
        self.table.home.mounts = graph
            .tree
            .mod_lines()
            .mounts_for(&m.text.name, self.resolve);
        let may_be_left = graph.leave_unopened && self.artifacts.is_some();
        // (a file that has gone by now, or has another head, is as good as none)
        if matches!(&m.artifact, Some(CachedFile::Head(_, head)) if head.lacks_lines()) {
            let _ = graph.read_whole(k);
        }
        let its_reach_alone = may_be_left
            && (come.reached.as_ref()).is_some_and(|reach| {
                graph.only_its_reach_has_moved(k, come.reaches(), |name| reach.contains(name))
            });
        let stated = graph.stated(k);
        graph.mods[k].natives_beneath = stated.iter().flat_map(|it| it.natives.clone()).collect();
        let m = &graph.mods[k];
        let mut not_apart = None;
        let apart = match m.artifact.as_ref().map(CachedFile::head) {
            // (APART from the session: by what the files of the modules that it looked at show of what it read of them)
            Some(h) if may_be_left && !h.source_only() && !m.file_is_not_judged() => {
                let so_far = so_far!(self, graph);
                // (a lower step's file that was written over a part states what it reached there, which is less than the module reaches
                // where all is whole: that line is let stand)
                let as_it_says = (h.over_parts() || graph.over_parts) && graph.of_a_step(k);
                let reached = match as_it_says || its_reach_alone {
                    true => h.reaches(),
                    false => come.reaches(),
                };
                let hashed = stated.is_some();
                let more = h.asks_more(&|dep: &str| so_far.has_file(dep), reached, hashed);
                if self.cache_debug
                    && let Some(why) = &more
                {
                    crate::report::say(format_args!(
                        "antt: cache: {}: cannot be judged apart from the session ({why}): what it reaches and was left unopened is opened first",
                        m.text.name
                    ));
                }
                not_apart = more;
                not_apart.is_none()
            }
            _ => false,
        };
        if !apart {
            // (Not for a file that serves the module's readers alone: it is not judged, and the module is made from source.)
            // (Nor in a check over parts, which has not the bodies for that: there such a file is passed over.)
            let judged = |h: crate::artifact::Head<'_>| {
                !h.source_only() && !m.file_is_not_judged() && !self.by_need_over_parts
            };
            let all = (m.artifact.as_ref()).is_some_and(|file| judged(file.head()));
            self.open_what_it_reaches(graph, k, Opens::all(all))?;
            // (A file that is judged in the session is asked about items by their names, and is then loaded whole. So all that the module reaches enters.)
            if all {
                let reached = graph.reaches(k);
                if let Some(loader) = &mut self.loader {
                    loader.in_hand(Some(k), numbered(self.ranks.rank[k]).after);
                    let came =
                        loader.enter_whole(&mut self.globals, &mut self.table, |j| reached[j]);
                    let came = came.and_then(|()| {
                        give_what_is_due(
                            loader,
                            &mut self.globals,
                            &mut self.table,
                            self.scope_globals,
                        )
                    });
                    if let Err((module, why)) = came {
                        return Err(self.refused_by_need(graph, module, why));
                    }
                }
            }
        }
        self.table.reaches_a_hole = Some(reaches_a_hole);
        // what a module's verdict rests on beside its source, its imports, the tree above them and the binary:
        // whether the children that its `mod` lines declare are there. A module with such a line and no file for it
        // is not loaded
        let m = &graph.mods[k];
        let unparsable = matches!(m.parsed.as_deref(), Some(Err(_)));
        // (and whether a module that a `pub use` line of it passes on is still `pub` in its own parent)
        let passes_on = m.facts.passes_on_a_private_module;
        // (and, where its children are given and not declared by its `mod` lines, which they are: one that has come since may
        // have the name of one of the module's rows. The cached file says what those are)
        let children = given_children(&m.text.name, self.resolve);
        // From here on more than the head of its cached file is read: its reads; its interface line, for the tests just
        // below and further down; the file's own checksum.
        // (A file that has gone by now, or has another head, is as good as none: no verdict has gone by it yet.)
        let _ = graph.read_whole(k);
        let m = &graph.mods[k];
        let read_at_its_second_place =
            (m.cached_at.as_ref()).is_some_and(ReadFrom::is_a_second_place);
        m.at_its_second_place.set(read_at_its_second_place);
        // (not met, since the rest was read just above or the file let go: of a head alone the answer would be the careful one)
        let given = !children.is_empty()
            && (m.artifact.as_ref()).is_some_and(|file| {
                file.whole().is_none_or(|(bytes, header)| {
                    // (as the check that would refuse the two together)
                    // ([`crate::scope::takes_the_name`], of any child)
                    let names = children.iter().map(|c| Unmarked::of(c));
                    let names = std::collections::BTreeSet::from_iter(names);
                    header.has_a_row(bytes, |row| names.contains(&Unmarked::of(row)))
                })
            });
        let reserved_now = unparsable
            || passes_on
            || given
            || !absent_children(&m.text.name, &m.facts.header, self.resolve).is_empty();
        if self.artifacts.is_some() && reserved_now {
            let why = if unparsable {
                "it does not parse"
            } else if passes_on {
                "a `pub use` line of it passes on a module that is private to its parent"
            } else if given {
                "a child module of it now has the same name as one of its rows"
            } else {
                "a `mod` line of it declares a child that cannot be had"
            };
            if self.cache_debug {
                crate::report::say(format_args!(
                    "antt: cache: {}: elaborating ({why})",
                    m.text.name
                ));
            }
            if m.artifact_found() {
                turn.checked_file = CheckedFile::PassedOver(why.to_string());
            }
        }
        if apart && reserved_now {
            self.open_what_it_reaches(graph, k, Opens::BY_NEED)?;
        }
        // (A part shows nothing. What a file that is held to no hash has read of one is asked of the session, unless it has held over these very parts.)
        let parts_read: Vec<usize> = (m.artifact.iter())
            .filter(|_| apart && self.by_need_over_parts && !m.is_part() && stated.is_none())
            .flat_map(|file| file.head().imports().iter().chain(file.head().saw()))
            .filter_map(|line| graph.index.get(&line.module).copied())
            .filter(|j| graph.mods[*j].is_part())
            .collect();
        if !parts_read.is_empty() {
            self.wants_the_loader(graph)?;
        }
        let held_over_the_parts = graph.held_over(k, &parts_read, self.resolve);
        let m = &graph.mods[k];
        if !parts_read.is_empty() && !held_over_the_parts {
            self.open_what_it_reaches(graph, k, Opens::NOT_ITS_IMPORTS)?;
            self.enter_by_need(graph, k, Vec::new(), parts_read.iter().copied())?;
            // (Only what reads of these kinds name. A row's hash and a table's answer need no item, and the loader says whether a name is taken.)
            use crate::records::ReadKind::{Body, Iface, RestsOn, Standing};
            let by_need = self.table.by_need();
            let file = (graph.mods[k].artifact.as_ref()).and_then(CachedFile::whole);
            let reads = file.and_then(|(bytes, header)| header.owned_reads(bytes));
            let is_a_part = |of| (graph.index.get(of)).is_some_and(|j| graph.mods[*j].is_part());
            let named = (reads.iter().flat_map(|reads| reads.iter()))
                .filter(|r| r.owner.is_some_and(is_a_part))
                .flat_map(|r| match r.kind {
                    Iface | Body | RestsOn => vec![r.name],
                    Standing => r.name.split(' ').collect(),
                    _ => Vec::new(),
                })
                .filter_map(|name| by_need.named(name));
            let named = named.filter(|it| !by_need.has_entered(*it)).collect();
            drop(by_need);
            self.enter_by_need(graph, k, named, std::iter::empty())?;
        }
        // (The list of a file that will not be taken is not held: it can name a module to which nothing leads any more, and which came without its bodies.)
        let may_be_taken = |file: &CachedFile| {
            (m.is_part() || file.head().source() == turn.source_hash)
                && turn.imports_the_same(file.head())
        };
        let holds_a_list = apart && self.by_need_over_parts;
        let (moved_beneath, names) = match holds_a_list && m.artifact.iter().all(may_be_taken) {
            true => {
                let rests_on = (m.artifact.as_ref()).map_or(&[][..], |file| file.head().rests_on());
                self.what_moved_beneath(graph, k, &stated, rests_on)?
            }
            false => Default::default(),
        };
        let Some(cache) = self.artifacts.filter(|_| !reserved_now) else {
            return Ok(None);
        };
        Ok(Some(Asking {
            cache,
            path: m.place(cache),
            holed: Default::default(),
            skipped: Default::default(),
            below: graph.of_a_step(k),
            stated,
            apart,
            not_apart,
            its_reach_alone,
            read_at_its_second_place,
            held_over_the_parts,
            moved_beneath,
            names,
            children,
        }))
    }

    /// A module whose checked file holds for its source is left unopened, or loaded: its kernel items are admitted as recorded, and its turn is over.
    fn judges_its_file(
        &mut self,
        graph: &mut DepGraph,
        come: &Come,
        mut asking: Asking<'a>,
        turn: &mut walks::Turn,
        not_taken: &mut NotTaken,
    ) -> Goes<()> {
        let &Come {
            k,
            oi,
            ahead,
            states_holes,
            reaches_a_hole,
            over_a_second_place,
            ..
        } = come;
        let held = self.its_file_holds(graph, come, &asking, turn, not_taken);
        let m = &graph.mods[k];
        let usable = held.map(|held| (m.artifact.as_ref().expect("it holds"), held));
        if usable.is_ok() {
            self.meant.absorb(std::mem::take(&mut asking.names));
            m.list.set(asking.stated.as_ref().map_or(0, |it| it.sum));
        }
        // (an artifact of this build and source, over a module that the text imports or that stands on a `saw` line, whose file this
        // run left for other limits and did not write anew: it serves the runs that load that module)
        let over_one_that_was_left = usable.is_err()
            && (m.artifact.as_ref())
                .is_some_and(|file| !file.head().source_only() && file.is_of(&turn.source_hash))
            && (turn.import_names.iter().map(|(_, j)| *j))
                .chain(graph.saw(k).filter(|&j| graph.place[j] < oi))
                .any(|j| {
                    self.left_for_other_limits.contains(&j) && self.artifact_hash[j].is_none()
                });
        if over_one_that_was_left {
            turn.for_other_limits.set(true);
        }
        // THE SECOND PLACE. What lies at the module's place may be a file of this text that only runs under `--allow-holes` can take: it states holes, or was made over them. A run without the
        // flag leaves it, and has its own at the second place. Whatever lies there is judged as any file is.
        if let Ok((file, _)) = &usable {
            m.filed_in_part.set(file.head().in_part());
            // (also over an unmarked file: a lower step that carried nothing marks none)
            m.bytes_alone.set(
                file.head().serves_these_bytes_alone(&self.opts.limits)
                    || graph.carries_over_bytes_alone(k, self.opts),
            );
            m.writes_names.set(file.head().asks_how_items_are_written());
        } else if !self.opts.allow_holes && !asking.read_at_its_second_place {
            let leaves_it = match &m.artifact {
                Some(file) => {
                    (over_a_second_place && !turn.for_other_limits.get() && !m.lies_below())
                        && (!file.head().source_only() && file.is_of(&turn.source_hash))
                }
                None => {
                    m.artifact_unusable.as_deref() == Some(crate::artifact::HOLED_FILE)
                        && a_file_was_written_since(&asking.path, &turn.source_hash, None, false)
                }
            };
            match graph.has_second_places {
                true => m.at_its_second_place.set(leaves_it),
                // (a check that carries removes it, since the steps above look at the module's place alone)
                false if leaves_it && std::fs::remove_file(&asking.path).is_ok() => {
                    self.put_at_its_place.insert(k);
                }
                false => turn
                    .for_other_limits
                    .set(turn.for_other_limits.get() || leaves_it),
            }
            // (the visit has looked there where it could not take the file at the first place)
            if (m.artifact.is_some() && !m.is_part() && !m.lies_below())
                && !over_one_that_was_left
                && let Some(second) =
                    graph.file_at_its_second_place((&m.text.name, &turn.source_hash), asking.cache)
                && let h = second.1.head()
                && (h.source_only() || !h.refused().is_empty() || h.paths() == m.facts.paths)
            {
                graph.goes_by_another_file(k, second, self.resolve);
                // (whether such a file holds can depend on the order of one thread)
                if ahead && graph.looked_beyond_its_reach(k) {
                    return Err(self.put_off(graph, k));
                }
                self.in_hand = None;
                self.has_begun(graph, k, task::Begun::Again);
                return Err(Stop::TheTurn);
            }
        }
        if let Err(why) = &usable {
            if self.cache_debug {
                crate::report::say(format_args!(
                    "antt: cache: {}: elaborating ({why})",
                    m.text.name
                ));
            }
            if m.artifact_found() {
                turn.checked_file = CheckedFile::PassedOver(why.clone());
            }
            // (a lower step's module that reaches a part cannot be checked again: it is stopped further down, with this reason)
            if asking.below && graph.reaches_a_part(k) {
                not_taken.disagree.replace(Some(why.clone()));
            }
        }
        if turn.printed_here
            && let Ok((cached, _)) = &usable
        {
            turn.file_kept = Some(cached.head().content().to_string());
            turn.checked_file =
                CheckedFile::PassedOver("it holds; the module is filled to be printed".into());
        }
        // In a run that allows holes, of a module that states a hole or reaches one: what rests on which hole is worked out from the kernel's items, and is said of it as of a
        // module that is elaborated. So it is loaded, with what its items need, UNLESS it states no hole and its file's directory shows that none of its items can rest on
        // one: then there is nothing to say of it, and it is left like any other.
        // (And an own module of a check that carries is loaded so: what it rests on is to be stated.)
        let carries = (self.opts.carry.as_ref()).is_some_and(|own| own.holds(&m.text.name));
        let asked_of_holes = asking.apart
            && (states_holes || reaches_a_hole || carries)
            && !turn.printed_here
            && usable.is_ok();
        // (a directory that cannot be had says nothing)
        let directory = (usable.as_ref().ok().filter(|_| asked_of_holes))
            .and_then(|(cached, _)| cached.whole())
            .and_then(|(bytes, header)| {
                crate::by_need::Directory::decode(header.directory_bytes(bytes)).ok()
            });
        let loaded_for_holes = asked_of_holes
            && (states_holes
                || carries
                || directory.as_ref().is_none_or(|directory| {
                    let marked = |module: &str, name: &str| {
                        (graph.index.get(module))
                            .and_then(|j| self.may_rest_on_a_hole.get(j))
                            .is_some_and(|r| r.items.contains_key(name))
                    };
                    directory.may_rest(&marked).contains(&true)
                }));
        // (NOR is it loaded if its line in the record says what rests on which hole, of this very file and over the same holes beneath.)
        let as_said = (directory.as_ref().zip(usable.as_ref().ok()))
            .filter(|_| loaded_for_holes && !carries && !graph.of_a_step(k))
            .and_then(|(directory, (cached, _))| {
                let line = graph.rests_as_said.get(&m.text.name)?;
                let beneath = |of: &str| self.may_rest_on_a_hole.get(graph.index.get(of)?);
                let mark = MayRest::mark(cached.head(), directory, &beneath);
                let (rests, rows) =
                    MayRest::as_said(line).filter(|(it, _)| it.said == Some(mark))?;
                let tickets = cached.head().handles().len();
                let mut rows = crate::incr::reuse::decode_resting(rows, &m.text.src, tickets)?;
                // (the modules beneath may have other numbers by now)
                let rank = |name: &String| {
                    let of = antt_text::show::may_be_its_module(name)
                        .find_map(|module| graph.index.get(module));
                    of.and_then(|&j| self.ranks.of(j)).unwrap_or(u64::MAX)
                };
                rows.iter_mut().for_each(|it| it.on_holes.sort_by_key(rank));
                Some((rests, rows))
            });
        let loaded_for_holes = loaded_for_holes && as_said.is_none();
        // (The declaration sites of its interface line are held to the text before anything of the file enters. The judge left that to whoever opens the file.)
        let usable = usable.and_then(|(cached, held)| match cached.whole() {
            Some((_, header)) if loaded_for_holes => {
                header.sites_fit(&m.text.src).map(|()| (cached, held))
            }
            _ => Ok((cached, held)),
        });
        let loaded_for_holes = loaded_for_holes && usable.is_ok();
        if asked_of_holes && let Err(why) = &usable {
            if self.cache_debug {
                crate::report::say(format_args!(
                    "antt: cache: {}: elaborating ({why})",
                    m.text.name
                ));
            }
            turn.checked_file = CheckedFile::PassedOver(why.clone());
        }
        if asking.apart
            && !turn.printed_here
            && !loaded_for_holes
            && let Ok((_, held)) = usable
        {
            return Err(self.leaves_it_unopened(graph, come, asking, held, as_said));
        }
        self.wants_the_loader(graph)?;
        if asking.apart {
            self.open_what_it_reaches(
                graph,
                k,
                Opens::all(loaded_for_holes && directory.is_none()),
            )?;
        }
        // (It is loaded whole. What its items need of the modules below enters first, and nothing else of them.)
        if loaded_for_holes {
            let named = directory.iter().flat_map(|directory| &directory.modules);
            self.enter_by_need(
                graph,
                k,
                Vec::new(),
                named.filter_map(|of| graph.index.get(of)).copied(),
            )?;
            let wanted = match &directory {
                Some(directory) => self.table.by_need().needed_by_a_whole_file(directory),
                None => {
                    let reached = graph.reaches(k);
                    self.table.by_need().all_that_is_left(|j| reached[j])
                }
            };
            self.enter_by_need(graph, k, wanted, std::iter::empty())?;
        }
        if !turn.printed_here
            && let Ok((_, held)) = usable
        {
            // (its rows are all looked up, also what an import only passes on)
            let file = (graph.mods[k].artifact.as_ref()).and_then(CachedFile::whole);
            let homes = file.and_then(|it| it.1.interface()).map(|rows| {
                let all = (crate::artifact::Seen::Whole, false, None);
                crate::artifact::late_modules_named(&rows.into(), all, &self.table)
            });
            self.enter_by_need(graph, k, Vec::new(), homes.into_iter().flatten())?;
            self.loads_it(graph, come, &asking, held, turn, not_taken)?;
        }
        Ok(())
    }

    /// How many reads of other modules were asked, if the file holds; else why it does not.
    fn its_file_holds(
        &mut self,
        graph: &DepGraph,
        come: &Come,
        asking: &Asking<'a>,
        turn: &mut walks::Turn,
        not_taken: &mut NotTaken,
    ) -> Result<usize, String> {
        let &Come {
            k, over_in_part, ..
        } = come;
        let m = &graph.mods[k];
        // the two tests of a file: the hash of a table that this module's scope check
        // consumed; and whether this module's recorded reads of other modules still read the same
        let so_far = so_far!(self, graph);
        let table_of = |dep: &str, whole: bool| so_far.table_of(dep, whole);
        let hashed = asking.stated.as_ref();
        // whether the file was written over a part of the module `dep` ([`SoFar::line`])
        let lines = || {
            (m.artifact.iter())
                .flat_map(|file| file.head().imports().iter().chain(file.head().saw()))
        };
        let parts_then = std::cell::OnceCell::new();
        let then_a_part = |dep: &str| {
            let parts = || lines().filter(|line| written_over_a_part([*line]));
            let parts = || parts().map(|line| &*line.module).collect();
            crate::hash::TextSet::contains(parts_then.get_or_init(parts), dep)
        };
        let to_be_held = |dep: &str| {
            let now = (graph.index.get(dep)).is_some_and(|&j| graph.mods[j].is_part());
            !((hashed.is_some() && now) || (asking.below && then_a_part(dep)))
        };
        let over_some_part_then =
            (m.artifact.as_ref()).is_some_and(|file| file.head().over_parts());
        // (over parts the modules' numbers, and the ways to write a name, go by what was carried; no item's typing hangs on them)
        let forgiven = hashed.is_some() || (asking.below && over_some_part_then);
        let rests_now = std::cell::RefCell::new(&mut self.rests_on_holes);
        let stale_read = |reads: &crate::artifact::ReadsIn<'_>| {
            // (of a read of an order, which can name many definitions, the first and the last)
            let said = |kind: crate::records::ReadKind, name: &str| match kind {
                crate::records::ReadKind::Standing => {
                    let (first, last) = (name.split(' ').next(), name.split(' ').next_back());
                    let (first, last) = (first.unwrap_or_default(), last.unwrap_or_default());
                    format!("the order of the definitions from {first} to {last}")
                }
                kind => format!("{} {name}", kind.word()),
            };
            // (a read of a table says whose table)
            let opts = self.opts;
            let has_none =
                |of: &str| (graph.index.get(of)).is_some_and(|j| in_name_only(opts, graph, *j));
            let said_of =
                |r: crate::artifact::ReadRef<'_>| match (r.kind, r.name.split_once(' '), r.owner) {
                    (.., Some(owner)) if has_none(owner) => {
                        format!("module {owner}, which is to get no file in this check,")
                    }
                    (crate::records::ReadKind::Named, Some((view, spelling)), Some(owner)) => {
                        let rows = if view == "all" { "rows" } else { "`pub` rows" };
                        match spelling {
                            // ([`crate::artifact::Spelled::passed_on`])
                            "" => format!("which of module {owner}'s {rows} stand for modules"),
                            _ => {
                                let spelling = spelling.replace(' ', ".");
                                format!("what module {owner}'s {rows} say of `{spelling}`")
                            }
                        }
                    }
                    _ => said(r.kind, r.name),
                };
            // (on both roads)
            let asked_as_ever = |r: crate::artifact::ReadRef<'_>| {
                !so_far.not_asked(r, hashed, &|dep| {
                    asking.below && (then_a_part(dep) || (dep.is_empty() && over_some_part_then))
                })
            };
            #[cfg(test)]
            if crate::incr::NO_READ_IS_ASKED.get() {
                return None;
            }
            // (it is passed over below)
            if self.by_need_over_parts && !asking.apart {
                return None;
            }
            let mut parts = vec![None; reads.names()];
            let mut of_a_part = |r: crate::artifact::ReadRef<'_>, owner: Option<usize>| {
                owner.is_some_and(|at| *parts[at].get_or_insert_with(|| so_far.of_a_part(r)))
            };
            let mut reads_a_part = !asking.apart;
            if asking.apart {
                // (What an owner's file shows is looked for once for this file, and kept by the owner's place among the file's names: a file has
                // many reads of one owner.)
                let lists = vec![std::cell::OnceCell::new(); reads.names()];
                let mut in_turn = ReadsInTurn::default();
                let mut holds = |r: crate::artifact::ReadRef<'_>, owner: Option<usize>| {
                    (owner.zip(r.owner)).is_some_and(|(place, owner)| {
                        let shows = lists[place].get_or_init(|| so_far.shows_of(owner));
                        (shows.as_ref()).is_some_and(|it| in_turn.holds(it, r, place))
                    })
                };
                let stale = (reads.with_owners_places())
                    .filter(|(r, owner)| {
                        let part = of_a_part(*r, *owner);
                        reads_a_part |= part;
                        !part
                    })
                    // (one that holds need not be asked whether it is asked)
                    .find(|(r, owner)| !holds(*r, *owner) && asked_as_ever(*r));
                let no_part_to_ask = !self.by_need_over_parts || hashed.is_some();
                if stale.is_some() || no_part_to_ask || asking.held_over_the_parts {
                    return stale.map(|(r, _)| said_of(r));
                }
            }
            if !reads_a_part {
                return None;
            }
            // (What a table says of a spelling is asked of the table, which the rule for a group's reads does not hold. Such reads
            // are judged last, as they stand last in the file: so both roads name the same read as the first that is stale.)
            let named =
                |r: &&crate::artifact::OwnedRead| r.read.kind == crate::records::ReadKind::Named;
            let mut rows = self.row_index.borrow_mut();
            rows.catch_up(&self.table, &self.globals);
            let find = |n: &str| rows.get(n);
            let reads = reads
                .owned_if(|r, owner| (!asking.apart || of_a_part(r, owner)) && asked_as_ever(r));
            let (of_items, then): (Vec<_>, Vec<_>) = (reads.iter().filter(|r| !named(r)))
                .map(|r| (r.read.clone(), r.owner.as_deref()))
                .unzip();
            let natives = self.opts.natives;
            let (now, _) = DepGraph::owners(&of_items, &rows, &self.table, &self.globals, natives);
            let now = now.into_iter().map(|j| Some(&*graph.mods[j?].text.name));
            let moved = (now.zip(then)).map(|(now, then)| then.is_some() && now != then);
            let stale = of_items.iter().zip(moved).find(|&(r, moved)| match r.kind {
                _ if moved => true,
                crate::records::ReadKind::RestsOn => {
                    item_named(&self.globals, &r.name).is_none_or(|item| {
                        rests_now
                            .borrow_mut()
                            .as_read((&self.globals, &self.table), item)
                            != r.hash
                    })
                }
                _ => {
                    let one = std::slice::from_ref(r);
                    crate::incr::first_stale_read(one, &find, &self.table, &self.globals).is_some()
                }
            });
            stale.map(|(r, _)| said(r.kind, &r.name)).or_else(|| {
                let stale = reads
                    .iter()
                    .filter(named)
                    .find(|r| !so_far.says_as_read(r, asking.below));
                stale.map(|r| said_of(r.by_ref()))
            })
        };
        // (read and parsed before or while the import graph was built, `DepGraph::visit`; the rest of it in `looks_for_its_file`)
        match m.artifact.as_ref().map(|file| (file, file.head())) {
                None => Err(m
                    .artifact_unusable
                    .clone()
                    .unwrap_or_else(|| NO_ARTIFACT.to_string())),
                // recorded source-only: elaborated. A marker left because a LOAD refused this
                // source's written artifact (RoundTrip) is left alone below, so the same bytes are
                // not written and refused again; every other reason is re-evaluated by this run's
                // write route: a rejected or holed declaration or an import without an artifact can
                // change, and a writer that refused its own bytes (NotReadBack) says so again
                Some((_, h)) if h.source_only() => {
                    let current =
                        h.kernel() == crate::artifact::kernel_id() && h.source() == turn.source_hash;
                    if current && h.why().starts_with("RoundTrip") {
                        turn.sticky_source_only = Some(h.why().to_string());
                    }
                    Err(if current {
                        format!("recorded source-only ({})", h.why())
                    } else {
                        format!("stale source-only marker ({})", h.why())
                    })
                }
                // A file of a module that was not admitted whole is taken from the cache's own directory alone, or under the hash that a lower step states.
                // And while it states a declaration that was refused on its own account, it serves what reads the module: the module itself is checked anew, and told anew.
                Some((_, h)) if h.in_part() && m.lies_below() && hashed.is_none() => Err(
                    "its checked file is of a module that was not admitted whole, and lies in a directory below the cache's own, from where no such file is taken".to_string(),
                ),
                // (whoever gathers whole files that rest on no file in part goes by the modules' first places)
                Some((_, h)) if asking.read_at_its_second_place && !h.in_part() && !over_in_part => Err(
                    "its checked file is whole, rests on no file in part, and lies in the folder without-holes, from where no such file is taken".to_string(),
                ),
                Some((_, h)) if m.file_states_a_refusal() => {
                    // (whether it is a file of this build and source that this run would leave unused for its own options' sake, were it to judge it: see where the mark is written)
                    let current =
                        h.kernel() == crate::artifact::kernel_id() && h.source() == turn.source_hash;
                    turn.made_with_more_room.set(current && h.not_for(&self.opts.limits).is_some());
                    turn.of_other_options.set(
                        current
                            && (turn.made_with_more_room.get()
                                || h.not_without(self.opts.natives).is_some()
                                // (a run without the flag may have written it, of a hole that this run lets stand in and cannot file)
                                || self.opts.allow_holes),
                    );
                    Err(format!(
                        "its checked file states {} declaration(s) that were refused: it is kept for the modules that import this one, and this module is checked again",
                        h.refused().len()
                    ))
                }
                Some(_) if graph.why_passed_over(k).is_some() => {
                    use crate::artifact::Refused::{AtLimit, NothingAdmitted, PartWay};
                    let why = graph.why_passed_over(k).expect("just seen");
                    if let AtLimit(_, limit) = why {
                        not_taken.part_met_a_limit = Some(*limit);
                    }
                    let (NothingAdmitted(why) | PartWay(why) | AtLimit(why, _)) = why;
                    if asking.below && why.starts_with(crate::carried::DISAGREE) {
                        not_taken.disagree.replace(Some(why.clone()));
                    }
                    Err(why.clone())
                }
                Some(_)
                    if (asking.below && !m.is_part())
                        && (self.table.interfaces().iter().flat_map(|it| &it.by_texts))
                            .any(|it| crate::interface::is_reached(&m.text.name, it))
                        && (over_some_part_then || graph.note_whether_it_reaches_a_part(k)) =>
                {
                    Err("its checked file rests on parts, and an axiom may depend on this module".into())
                }
                Some(_) if m.paths_set_aside().is_some() => {
                    Err(m.paths_set_aside().expect("just seen").to_string())
                }
                // a file that no longer matches its digest line was damaged after it was written:
                // treated as no artifact (elaborated, and a fresh one written below), so — unlike
                // a text this build wrote and cannot read back — nothing is recorded; then the
                // cheap structural tests; then validity proper, which may walk the reads
                Some((file, h)) => m
                    .artifact_intact
                    .clone()
                    .unwrap_or(Ok(()))
                    // (so far the head alone, where modules may be left unopened. Of this one the rest was read, since more
                    // than its head is gone by: its reads, or its interface line, for the tests above and below)
                    .and_then(|()| match file.whole() {
                        Some((text, header)) if graph.leave_unopened && !m.is_part() => {
                            (m.fetched(|it| it.intact.take())).unwrap_or_else(|| header.intact(text))
                        }
                        _ => Ok(()),
                    })
                    // (a file with holes is not for a run that did not ask to take them, and gets no
                    // marker over it: such a run does not come this far, `parse_artifact`)
                    .and_then(|()| match h.not_without_holes(self.opts.allow_holes) {
                        Some(why) => {
                            turn.for_other_limits.set(true);
                            Err(why)
                        }
                        None => Ok(()),
                    })
                    .and_then(|()| {
                        // (a file that lies below is not this check's to make again)
                        if h.counts_goals() && !m.lies_below() && (self.opts.shows_goals)(&m.text.name, graph.asked_for.contains(&m.text.name)) {
                            Err("its goals were only counted, and this check shows them".into())
                        } else if h.tactic_calls().is_none() && !(m.lies_below() || m.is_part()) && (self.opts.lists_tactics)(&m.text.name) {
                            Err("it does not list the calls of tactics, and this check asks for them".into())
                        } else if !turn.imports_the_same(h) {
                            Err("import set changed".into())
                        } else if let Some(lost) = graph.lost_mention(k, h, hashed.is_some(), Some(&self.table.home.mounts)) {
                            Err(format!("{lost} since this file was written"))
                        } else if let Some(moved) = asked_otherwise(h, &asking.children, m.text.plugin.is_some()) {
                            Err(format!("{moved} since this file was written"))
                        } else if h.module() != m.text.name || h.library() != turn.library {
                            Err(format!(
                                "written as module {} of library `{}`, expected {} of `{}`",
                                h.module(), h.library(), m.text.name, turn.library
                            ))
                        } else {
                            Ok(())
                        }
                    })
                    .and_then(|()| match file.whole() {
                        // (A job has held each read to a list, and each owner's file in this run has the content hash of that list.)
                        Some((_, header))
                            if asking.apart
                                && let Some((held, owners)) = m.fetched(|it| it.held.take())
                                && (owners.iter()).all(|(j, content)| {
                                    !graph.mods[*j].is_part() && so_far.content[*j].as_deref() == Some(&**content)
                                }) =>
                        {
                            (header.valid_but_for_reads(&turn.source_hash, |dep| so_far.has_file(dep), to_be_held, table_of))
                                .map(|()| held)
                        }
                        Some((text, header)) => header.valid_for(
                            text,
                            &turn.source_hash,
                            |dep| so_far.has_file(dep),
                            asking.apart,
                            to_be_held,
                            table_of,
                            stale_read,
                        ),
                        None => Err("a fault in antt: its head alone was read".into()),
                    })
                    .and_then(|v| asking.not_apart.clone().filter(|_| self.by_need_over_parts).map_or(Ok(v), Err))
                    // (and the modules whose numbers its elaboration went by stand as they stood)
                    .and_then(|v| {
                        let rank_of = |dep: &str| graph.index.get(dep).and_then(|&j| self.ranks.of(j));
                        match forgiven || h.order_holds(&rank_of) {
                            true => Ok(v),
                            false => Err("an import added or removed beneath it, or a library's dependencies in the project file, changed which of two modules whose definitions it compared stands higher".to_string()),
                        }
                    })
                    // (and what its notes show of items to whose modules no path may lead is written as it was, and so are the fields of variables)
                    .and_then(|v| match (h.asks_how_items_are_written() || h.asks_the_project()) && !forgiven {
                        true => {
                            let around = graph.around(&m.text.name, &m.edges, self.resolve);
                            h.written_as_before(&|whole| around.way_to(whole))
                                .and_then(|()| h.begins_as_before(&|word| around.begins_a_path(word)))
                                .map(|()| v)
                        }
                        false => Ok(v),
                    })
                    // (valid for this source: then its notes' positions must be positions in
                    // it — one is turned into a line and a column by slicing the source there,
                    // which for an offset inside a character or past the end names a place that
                    // is not the note's)
                    .and_then(|v| h.notes_fit(&m.text.src).map(|()| v))
                    // (and so must the declaration sites of its interface line: where the editor's
                    // tables and go-to-definition point)
                    .and_then(|v| match asking.apart {
                        // (held when the file is opened, if it is: [`open_unopened`])
                        true => Ok(v),
                        false => match file.whole() {
                            Some((_, header)) => header.sites_fit(&m.text.src).map(|()| v),
                            None => Err("a fault in antt: its head alone was read".into()),
                        },
                    })
                    // (and the positions of the reports of its holes line and its axioms line)
                    .and_then(|v| {
                        let mut without = h.without_bodies(&m.text.src)?;
                        let mut amiss = match &m.kept {
                            Some(kept) => kept.rows.clone(),
                            None => h.skipped_rows(&m.text.src)?,
                        };
                        if !crate::incr::reuse::with_their_refusals(&mut without, &mut amiss) {
                            return Err("it states a refused body, and the refusal is not kept".to_string());
                        }
                        asking.holed.replace(without);
                        asking.skipped.replace(amiss);
                        Ok(v)
                    })
                    .and_then(|v| match hashed.is_none_or(|stated| stated.fits) {
                        true => Ok(v),
                        false => {
                            let why = format!("{}: what is stated of this module's items is of another file", crate::carried::DISAGREE);
                            not_taken.disagree.replace(Some(why.clone()));
                            Err(why)
                        }
                    })
                    .and_then(|v| match &asking.moved_beneath {
                        Some(name) => {
                            let why = format!(
                                "{}. What {name} rests on is not here what it was in the step that checked this module: what this check was handed was not made from one state of the sources",
                                crate::carried::DISAGREE
                            );
                            not_taken.disagree.replace(asking.below.then(|| why.clone()));
                            Err(why)
                        }
                        None => Ok(v),
                    })
                    // (last, what the run must have. A file that holds in every other way and names an
                    // extension this run lacks gets no marker over it)
                    .and_then(|v| match h.not_without(self.opts.natives).or_else(|| {
                        let x = (m.natives_beneath.iter()).find(|x| !self.opts.natives.contains(x))?;
                        Some(format!("its step had the native extension `{x}` beneath it, which this run has not enabled"))
                    }) {
                        Some(why) => {
                            turn.for_other_limits.set(true);
                            Err(why)
                        }
                        None => Ok(v),
                    })
                    // (nor does one that states other limits than this run's, and what it states is
                    // carried on. At a second place it gives way, or the module would have no file under these limits.)
                    .and_then(|v| match h.not_for(&self.opts.limits) {
                        Some(why) => {
                            // (a file in part gives way to this run's file in part)
                            turn.for_other_limits.set(!(asking.read_at_its_second_place || h.in_part()));
                            turn.of_other_options.set(h.in_part() && !asking.read_at_its_second_place);
                            turn.made_with_more_room.set(turn.of_other_options.get());
                            turn.valid_under.replace(h.made_under().to_vec());
                            not_taken.made_for_more.set(h.wants_more_of(&self.opts.limits));
                            Err(why)
                        }
                        None => Ok(v),
                    })
                    .and_then(|v| {
                        let says_so = asking.below || m.is_part() || self.opts.writes_an_interface() || h.serves_these_bytes_alone(&self.opts.limits);
                        match says_so || !graph.carries_over_bytes_alone(k, self.opts) {
                            true => Ok(v),
                            false => Err("a module that it imports holds for this memory limit alone, and this file was written without that mark".to_string()),
                        }
                    })
                    .and_then(|v| match graph.lost_from_its_reach(k) {
                        Some(lost) => Err(format!("module {lost}, which this file looked at, is no longer reached through its imports")),
                        None => Ok(v),
                    }),
}
    }

    /// The run says of it what its file's head says.
    fn leaves_it_unopened(
        &mut self,
        graph: &mut DepGraph,
        come: &Come,
        asking: Asking<'a>,
        held: usize,
        as_said: Option<(MayRest, Vec<crate::incr::reuse::Resting>)>,
    ) -> Stop {
        let &Come {
            k,
            oi,
            reaches_a_hole,
            ..
        } = come;
        let (m, file) = (&graph.mods[k], FileId(k as u32 + 1));
        let cached = m.artifact.as_ref().expect("it holds");
        let (rests, resting) = as_said.unwrap_or_default();
        self.left_meanwhile.push((k, rests.said.is_some()));
        if reaches_a_hole || rests.said.is_some() {
            self.may_rest_on_a_hole.insert(k, rests);
        }
        let header = cached.head();
        let how = crate::artifact::Validity::Unopened { reads: held };
        if self.cache_debug {
            crate::report::say(format_args!(
                "antt: cache: {}: {held} reads of other modules asked: valid, left unopened",
                m.text.name
            ));
        }
        self.held_after_all(graph, oi);
        self.unopened.push(k);
        self.reports_of_unopened.insert(k, self.modules.len());
        self.left_with_items = header.items() > 0;
        self.artifact_hash[k] = Some(header.content().to_string());
        self.modules.push(ModuleReport {
            file,
            name: m.text.name.clone(),
            path: m.text.path.clone(),
            library: m.text.library.clone(),
            plugin: m.text.plugin.clone(),
            src: m.text.src.clone(),
            // (its axioms and holes, what was skipped in it, and what rests on a hole)
            decls: {
                let mut rows = asking.holed.take();
                rows.extend(asking.skipped.take());
                crate::incr::reuse::with_what_they_rest_on(&mut rows, resting);
                rows
            },
            group_records: Vec::new(),
            stopped: None,
            origin: taken_from(
                header.in_part(),
                header.items(),
                header.declarations(),
                header.notes().unwrap_or_default().to_vec(),
            ),
            checked_file: CheckedFile::Held(how),
            checked_file_at: m.found_at(),
            file_written: false,
            over_a_file_in_part: false,
            limit_felt: None,
            caught: Vec::new(),
            walked: header.walked().to_vec(),
            unused: graph.mods[k].facts.unused.clone(),
            header_warnings: header.warnings().to_vec(),
            tactic_calls: header.tactic_calls().map(<[_]>::to_vec),
            handles: header.handles().to_vec(),
            rests_on: header.rests_on().to_vec(),
            asked_for: false,
            not_accepted: Vec::new(),
        });
        // (what it shows is kept for its readers' reads, and the rest of the file let go: a graph holds thousands)
        let read = || {
            Some(
                cached
                    .whole()
                    .and_then(|(bytes, it)| it.shown(bytes).ok())?
                    .into(),
            )
        };
        let shows = graph.mods[k].fetched(|it| it.shown.take());
        let shows = shows.unwrap_or_else(read);
        let stated = (asking.stated).filter(|_| self.loader.is_some() || self.rack.is_some());
        (self.held_to).extend(stated.map(|it| (k, it.of_its_items().into())));
        self.tells_what_was_left();
        graph.keeps_the_list(k, header.content(), shows);
        graph.keep_a_node_with(k, header.passes().to_vec());
        // (A text's file is opened for the first module above it that is elaborated. Where a module whose text has changed wants its table at once, a file from below is kept till then, as far as the room goes.)
        let length = cached.bytes().len();
        if m.text.plugin.is_none()
            && m.lies_below()
            && length <= self.room_for_files
            && (self.opened_at_once.as_ref()).is_none_or(|all| all.contains(&k))
        {
            self.room_for_files -= length;
            graph.keep_whole(k);
        }
        if asking.its_reach_alone
            && graph.renews_its_reach(k, &asking.path, come.reaches(), self.cache_debug)
        {
            self.put_at_its_place.insert(k);
        }
        graph.let_go_of_the_rest(k);
        graph.is_left_unopened(k);
        Stop::TheTurn
    }

    /// If it is refused, `turn` and `not_taken` say why, and the turn goes on.
    fn loads_it(
        &mut self,
        graph: &mut DepGraph,
        come: &Come,
        asking: &Asking<'a>,
        held: usize,
        turn: &mut walks::Turn,
        not_taken: &mut NotTaken,
    ) -> Goes<()> {
        let &Come {
            k,
            oi,
            ahead,
            states_holes,
            reaches_a_hole,
            ..
        } = come;
        let (m, file) = (&graph.mods[k], FileId(k as u32 + 1));
        let cached = m.artifact.as_ref().expect("it holds");
        let hashed = asking.stated.as_ref();
        let holed_names: Option<Vec<String>> =
            (self.opts.allow_holes || !asking.holed.borrow().is_empty()).then(|| {
                asking
                    .holed
                    .borrow()
                    .iter()
                    .map(|d| d.name.clone())
                    .collect()
            });
        // (the module goes into the kernel whole or not at all)
        let (mark, came_from) = (self.table.mark(), self.table.items_so_far(&self.globals));
        let nodes_before = self.globals.terms().nodes_written();
        self.globals.begin_group();
        let (g2, loaded) = match cached.to_load() {
            Ok(whole) => load_on_trust(
                graph,
                k,
                whole,
                self.globals.take(),
                &mut self.table,
                self.scope_globals,
                holed_names.as_deref(),
                &self.row_index,
                &self.done,
                self.builtins,
                asking.cache,
                hashed,
            ),
            Err(why) => (
                self.globals.take(),
                Err(crate::artifact::Refused::NothingAdmitted(why)),
            ),
        };
        self.globals.put(g2);
        self.table
            .end_group(&mut self.globals, loaded.is_ok(), true);
        if let Ok(l) = &loaded {
            let nodes = self.globals.terms().nodes_written() - nodes_before;
            graph.told.a_whole_load(l.items, nodes);
        }
        if loaded.is_err() {
            let home = Some(format!("{}.", m.text.name).into());
            self.table.unadmit_since(mark, &home, &self.globals);
        }
        not_taken.refused_part_way = matches!(loaded, Err(crate::artifact::Refused::PartWay(_)));
        if ahead && loaded.is_err() && !not_taken.refused_part_way {
            return Err(self.put_off(graph, k));
        }
        if self.cache_debug {
            match &loaded {
                Ok(l) => crate::report::say(format_args!(
                    "antt: cache: {}: loaded ({} kernel items, admitted on trust)",
                    m.text.name, l.items
                )),
                Err(e) => crate::report::say(format_args!(
                    "antt: cache: {}: artifact refused: {e:?}",
                    m.text.name
                )),
            }
        }
        let at_a_limit = match &loaded {
            Err(crate::artifact::Refused::AtLimit(_, limit)) => Some(*limit),
            _ => None,
        };
        match loaded {
            Ok(l) => {
                // where it reaches other libraries than its file says, that line is rewritten (and the digest), so
                // that the file is what re-elaborating would have written and the next run can judge it apart
                // (Not for a module that reaches a part: the graph lacks some of a part's imports, so what is reached
                // through it comes out short, and the file's own line is the better one. Rewriting would also put a
                // copy of a lower step's file into this step's output. Nor for a lower step's file that was written over
                // a part: the copy would lie in the check's own directory, where nothing is forgiven it. Nor for any lower
                // step's file in a check that holds a part: the copy would stand by its reads in the next run, where the file
                // below is held to its hash; and nothing is judged apart in such a check.)
                let head = cached.head();
                let rewritten = head.reaches() != come.reaches()
                    && !graph.reaches_a_part(k)
                    && !(asking.below && (head.over_parts() || graph.over_parts));
                if rewritten {
                    let whole = m.artifact.as_ref().and_then(CachedFile::whole);
                    let (bytes, _) = whole.expect("it was loaded from them");
                    let (written, outcome) = refresh_reaches(bytes, &asking.path, come.reaches());
                    if written.is_some() {
                        self.put_at_its_place.insert(k);
                    }
                    if self.cache_debug {
                        crate::report::say(format_args!("antt: cache: {}: {outcome}", m.text.name));
                    }
                }
                self.held_after_all(graph, oi);
                self.artifact_hash[k] = Some(l.hash);
                let (covered, session) = (
                    Covered::among(head.passes()),
                    (&*self.table, &*self.globals),
                );
                let exports = graph.supplied(k, l.exports, covered, &self.done, session);
                self.done[k] = Some(Ok(std::sync::Arc::new(exports)));
                // (An editor's session hovers an imported name's signature as it is written. That takes a parse, which is put off
                // until it is known which modules the file's names lead into: few of those that it reaches. A module that its
                // plug-in fills has no text of antt's to read.)
                if self.opts.record_info && !m.is_built() {
                    self.loaded_texts.push(k);
                }
                for (site, shown) in
                    given_tactics_shown(m, file, &self.the_entrys).filter(|_| self.opts.record_info)
                {
                    self.signatures.insert(site, shown);
                }
                let mut decls = asking.holed.take();
                let stated = decls.len();
                let own_prefix = format!("{}.", m.text.name);
                // where each declaration stands among the module's, for the order of the reports
                let mut nth: Map<(String, Span), usize> = Map::default();
                // (Of a module that has a hole or reaches one: a row for each of its other declarations, to be asked what it rests on.)
                if reaches_a_hole || states_holes {
                    #[expect(
                        clippy::disallowed_methods,
                        reason = "asked after a module is loaded, for the report's depends_on_holes, which is settled anew in every run and never stored"
                    )]
                    let declared = self.table.items_declared_since(file, mark);
                    // (A report counts its declaration's helpers too: a lifted `where` function, a compiled case. The kernel names them behind the declaration.)
                    let mut helpers = helpers_by_declaration(
                        (&*self.globals, &*self.table),
                        came_from,
                        &own_prefix,
                        &(declared.iter().map(|(name, ..)| &**name).collect()),
                    );
                    let told: crate::hash::Set<(String, Span)> =
                        (decls.iter().map(|d| (d.name.clone(), d.span))).collect();
                    for (n, (name, kind, at)) in declared.into_iter().enumerate() {
                        nth.insert((name.clone(), at), n);
                        if !told.contains(&(name.clone(), at)) {
                            decls.push(DeclReport {
                                signature: crate::report::Signature::Admitted,
                                reused: true,
                                auxiliary: helpers.remove(&*name).unwrap_or_default(),
                                ..DeclReport::new(name, kind, at, Status::Admitted)
                            });
                        }
                    }
                }
                settle_depends_on_holes(
                    &self.table,
                    &self.globals,
                    file,
                    &own_prefix,
                    &mut self.rests_on_holes,
                    &mut decls,
                    Some(mark),
                );
                // (Those under which a hole stands are told. So in a run that allows holes, no row of a loaded module's declaration means that it rests on none. The
                // helpers were listed to be counted: what a run that elaborates says of each is not at hand.)
                let mut place = 0;
                decls.retain_mut(|d| {
                    place += 1;
                    if place > stated {
                        d.auxiliary.clear();
                    }
                    place <= stated || !d.depends_on_holes.is_empty()
                });
                // (a host may declare two at one place)
                decls.sort_by_key(|d| (d.span.start, nth.get(&(d.name.clone(), d.span)).copied()));
                // (a part states no list: it is put together from what several steps carried, and all of that is in the kernel now)
                let rests_on = match m.artifact.as_ref().map(CachedFile::head) {
                    Some(head) if head.part().is_none() => head.rests_on().to_vec(),
                    _ => {
                        let session = (&*self.globals, &*self.table);
                        let own = own_since(session, came_from, &|of| of == m.text.name);
                        self.rests_on_holes.axioms(session, own, false)
                    }
                };
                // (and what was skipped in it)
                let in_part = (m.artifact.as_ref()).is_some_and(|file| file.head().in_part());
                decls.extend(asking.skipped.take());
                decls.sort_by_key(|d| d.span.start);
                self.modules.push(ModuleReport {
                    file,
                    name: m.text.name.clone(),
                    path: m.text.path.clone(),
                    library: m.text.library.clone(),
                    plugin: m.text.plugin.clone(),
                    src: m.text.src.clone(),
                    decls,
                    group_records: Vec::new(),
                    stopped: None,
                    origin: taken_from(in_part, l.items, l.declarations, l.notes),
                    checked_file: CheckedFile::Held(crate::artifact::Validity::Loaded {
                        reads: held,
                    }),
                    checked_file_at: m.found_at(),
                    file_written: false,
                    over_a_file_in_part: false,
                    limit_felt: None,
                    caught: Vec::new(),
                    walked: (m.artifact.as_ref())
                        .map_or_else(Vec::new, |file| file.head().walked().to_vec()),
                    unused: m.facts.unused.clone(),
                    header_warnings: (m.artifact.as_ref())
                        .map_or_else(Vec::new, |file| file.head().warnings().to_vec()),
                    tactic_calls: (m.artifact.as_ref())
                        .and_then(|file| file.head().tactic_calls().map(<[_]>::to_vec)),
                    handles: (m.artifact.as_ref())
                        .map_or_else(Vec::new, |file| file.head().handles().to_vec()),
                    rests_on,
                    asked_for: false,
                    not_accepted: Vec::new(),
                });
                // (not where a line was just written anew: the file no longer begins with the head that is held, so
                // the rest could not be read again)
                if !rewritten {
                    graph.let_go_of_the_rest(k);
                }
                return Err(Stop::TheTurn);
            }
            // (A part: nothing of it lies in the cache's own directory, so nothing there is removed or marked, and there is no
            // text to check. What came in has been withdrawn, and the module is stopped further down.)
            Err(
                crate::artifact::Refused::NothingAdmitted(why)
                | crate::artifact::Refused::AtLimit(why, _)
                | crate::artifact::Refused::PartWay(why),
            ) if asking.below
                && (graph.reaches_a_part(k) || why.starts_with(crate::carried::DISAGREE)) =>
            {
                not_taken.part_met_a_limit = at_a_limit;
                not_taken.disagree.replace(Some(why.clone()));
                turn.checked_file = CheckedFile::PassedOver(why);
            }
            Err(crate::artifact::Refused::AtLimit(why, _)) if m.is_part() => {
                not_taken.part_met_a_limit = at_a_limit;
                turn.checked_file = CheckedFile::PassedOver(why);
            }
            Err(
                crate::artifact::Refused::NothingAdmitted(why)
                | crate::artifact::Refused::PartWay(why),
            ) if m.is_part() => turn.checked_file = CheckedFile::PassedOver(why),
            Err(crate::artifact::Refused::NothingAdmitted(e)) => {
                // refused before anything entered the kernel: elaborate from source, and
                // record the module source-only below rather than re-write the same bytes
                // every run
                let _ = std::fs::remove_file(&asking.path);
                turn.checked_file = CheckedFile::PassedOver(e.clone());
                turn.sticky_source_only = Some(e);
                turn.refused_text = true;
            }
            Err(crate::artifact::Refused::AtLimit(why, _)) => {
                // this run's limit, not the file's fault: elaborated from source, and the
                // file neither removed nor marked
                let why = format!(
                    "taking in an item of its artifact went over one of this run's limits: {why}"
                );
                if self.cache_debug {
                    crate::report::say(format_args!(
                        "antt: cache: {}: elaborating ({why})",
                        m.text.name
                    ));
                }
                turn.checked_file = CheckedFile::PassedOver(why);
                turn.for_other_limits.set(true);
            }
            Err(crate::artifact::Refused::PartWay(e)) => {
                // refused part-way: its items are withdrawn, but some of its rows are in, and its
                // source is not elaborated over those — the module is in error THIS
                // run; a source-only marker replaces the artifact so the next run
                // elaborates it (and does not write the same bytes back)
                let part_way = format!("{LOAD_REFUSED}: {e}");
                let why = format!("RoundTrip({part_way:?})");
                let retired =
                    retire_artifact(&asking.path, &turn.source_hash, &why, m.lies_below());
                if matches!(retired, Retired::Marked | Retired::Removed) {
                    self.put_at_its_place.insert(k);
                }
                // (nothing is wrong with the module's text, and antt wrote the file: the kind is `Internal`,
                // so the verdict blames antt and not the user)
                let finding =
                    crate::matter::internal::Finding::CheckedArtifactFailedToLoadPartWay {
                        module: found::module(&m.text.name),
                        artifact: match &m.cached_at {
                            Some(read_from) => read_from.in_a_message(),
                            None => found::file(&asking.path),
                        },
                        lies_below: m.lies_below(),
                        why: found::said_by_the_loader(&e),
                        retired: found::retired(&retired),
                    };
                let err = ElabError::of(Span { start: 0, end: 0 }, finding);
                self.done[k] = Some(m.stopped_by(&err));
                self.modules.push(ModuleReport {
                    file,
                    name: m.text.name.clone(),
                    path: m.text.path.clone(),
                    library: m.text.library.clone(),
                    plugin: m.text.plugin.clone(),
                    src: m.text.src.clone(),
                    decls: Vec::new(),
                    group_records: Vec::new(),
                    stopped: Some(err),
                    origin: ModuleOrigin::Source,
                    checked_file: CheckedFile::PassedOver(part_way),
                    checked_file_at: m.found_at(),
                    file_written: false,
                    over_a_file_in_part: false,
                    limit_felt: None,
                    caught: Vec::new(),
                    walked: Vec::new(),
                    header_warnings: Vec::new(),
                    tactic_calls: None,
                    unused: Vec::new(),
                    handles: Vec::new(),
                    rests_on: Vec::new(),
                    asked_for: false,
                    not_accepted: Vec::new(),
                });
                return Err(Stop::TheTurn);
            }
        }
        Ok(())
    }

    /// The module is elaborated from source. Which modules its text names by a path, with no `use` line, is known only once the text is
    /// read. So first the scope checker runs over it with nothing elaborated ([`read_by_names_alone`]), and the module's edges go by the names
    /// that were read as paths ([`DepGraph::go_by_the_paths_read`]). If an edge came or went, the turn begins again: after the turns
    /// of the modules that were fetched, if they have not had theirs. Nothing of this module has been entered yet, and all that the turn has
    /// made of the edges is made again. The reading after which no edge moves had the tables that the check below has.
    /// (A module that its plug-in fills has no text to read.)
    /// (What comes here ahead of its turn and refused part-way is a lower step's, and is stopped below: its text is not read.)
    fn goes_by_its_names(
        &mut self,
        graph: &mut DepGraph,
        k: usize,
        is_not_read: bool,
        found: &CheckedFile,
        reading: Option<Box<walks::Reading>>,
    ) -> Goes<(Option<ByNamesAlone>, Option<Parsed>)> {
        let file = FileId(k as u32 + 1);
        let mut read_ahead: Option<ByNamesAlone> = None;
        let mut parsed_ahead = None;
        if !(graph.mods[k].is_built() || is_not_read) {
            self.open_what_it_reaches(graph, k, Opens::BY_NEED)?;
            if reading.is_none() {
                self.looks_up_what_it_spells(graph, k)?;
            }
            self.lend_the_loader();
            self.now_on(SpentOn::Beginning);
            let reading = reading.filter(|it| it.began.0 == self.edges_moved);
            if reading.is_none() && self.walks && self.table.is_in_parts() {
                let m = &graph.mods[k];
                let to_read = walks::ToRead {
                    text: m.text.clone(),
                    file,
                    given: self.what_a_text_is_given(graph, k),
                    available: std::sync::Arc::new(graph.available(k, &self.done, self.builtins)),
                    prim_exports: std::sync::Arc::clone(self.prim_exports),
                    scope: self.table.for_a_reading(&self.globals, self.scope_globals),
                    fault: self.fault.clone(),
                };
                self.has_begun(graph, k, task::Begun::ToRead(Box::new(to_read)));
                (self.in_hand, self.turn_before) = (None, None);
                return Err(Stop::TheTurn);
