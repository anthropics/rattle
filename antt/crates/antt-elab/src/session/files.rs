// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cached files: their keys and markers, what they are judged by, and loading them.

use super::*;

impl Elaborating {
    /// The state an ENTRY's declaration groups are admitted into: the file a check names
    /// ([`check_entry_file`]) or a module another front end submits group by group
    /// (session/entry.rs). `module`: its name, the prefix of its kernel names.
    pub(super) fn for_entry(
        t: EntryTables,
        module: &str,
        fault: TestFault,
        opts: &CheckOptions,
    ) -> Elaborating {
        Elaborating {
            file: FileId(0),
            globals: t.globals,
            table: t.table,
            recorder: recorder_for(opts, Gather::Nothing),
            kept: Default::default(),
            door: Default::default(),
            next_rebinds: Vec::new(),
            next_binds: Default::default(),
            next_walked: None,
            next_patterns_read: Vec::new(),
            next_blocks_bind: Vec::new(),
            sealed_as: None,
            free_names: Vec::new(),
            row_index: crate::incr::NameIndex::default(),
            group_reads: Vec::new(),
            looked_at: Default::default(),
            asked_outside: Default::default(),
            walked: Vec::new(),
            header_warnings: Vec::new(),
            tactic_calls: None,
            covered: Vec::new(),
            brought_as_path: Vec::new(),
            names_pass: Default::default(),
            instances_pass: Vec::new(),
            instances: Vec::new(),
            instances_read: Default::default(),
            instances_brought: 0,
            unscoped_instances: Vec::new(),
            qualifiers_like_modules: Default::default(),
            reads_missing: None,
            skipped_on_reads_unknown: Default::default(),
            key_prefix: key_prefix(opts),
            units: Vec::new(),
            pack: None,
            encode: opts.item_encoder,
            lists: Default::default(),
            groups: Vec::new(),
            loader: None,
            not_entered: None,
            opened_late: Default::default(),
            came_upon: None,
            not_read_back: 0,
            limit_felt: None,
            felt_as_stated: None,
            decls: Vec::new(),
            info: Vec::new(),
            open_refused: false,
            question_met: None,
            fields_opened: None,
            group_is_built: false,
            note_types: opts.record_info,
            counts_goals: false,
            no_advice: false,
            for_a_print: false,
            whole_types: opts.whole_types.map(crate::elab::HoverRoom::new),
            filled: Vec::new(),
            gather: Gather::Nothing,
            reported: Set::default(),
            kernel_prefix: format!("{module}."),
            rests_on: RestsOn::default(),
            prim: Some(t.prim),
            signatures: t.signatures,
            allow_holes: opts.allow_holes,
            fault,
            caught: Default::default(),
            block_uses: opts.for_a_report.then(Default::default),
            in_a_trial: None,
            most_levels: 0,
            opened_here: std::sync::Arc::new([]),
            stands_here: Default::default(),
            judging_a_probe: None,
            shares: Default::default(),
            ahead: Default::default(),
            checks: None,
            may_cite: None,
            privacy: None,
        }
    }
}

/// The read recorder for the file being checked: recording when a cache directory is in use
/// (a file's records are only ever looked up in one; a run without the cache keys and records nothing).
pub(super) fn recorder_for(opts: &CheckOptions, gather: Gather) -> crate::incr::Recorder {
    // (a session that records all hover types — the editor's, `antt info`'s — keeps no records of
    // the file: a record would carry no hover entries to reproduce; nor does one whose
    // [`EntryFile::gather`] is not `Nothing`)
    if opts.cache.is_some() && opts.has_records() && gather == Gather::Nothing {
        crate::incr::Recorder::enabled()
    } else {
        crate::incr::Recorder::default()
    }
}

/// The read recorder for the modules of the import graph: recording whenever a cache directory
/// is in use, an editor's session included. An import is elaborated without hover types in
/// every session, so it reads the same and its artifact lists every read whichever session wrote
/// it; an editor's session that records all types leaves its record pack alone ([`uses_record_packs`]).
pub(super) fn import_recorder_for(opts: &CheckOptions) -> crate::incr::Recorder {
    if opts.cache.is_some() {
        crate::incr::Recorder::enabled()
    } else {
        crate::incr::Recorder::default()
    }
}

/// Whether this session opens an import's record pack, to install groups from it and write it
/// back: not an editor's that records all types, nor one that gathers ([`Road::Gathering`]), nor one whose host wants none.
/// A named text that gathers reads its own, and does not write it.
pub(super) fn uses_record_packs(opts: &CheckOptions, road: Road<'_>, m: &DepModule) -> bool {
    let named = road.named() == Some(&m.text.name);
    (opts.keeps_records)(&m.text.name, named || m.artifact_found())
        && !(named && opts.no_advice)
        && match road {
            Road::Gathering(_) => false,
            Road::Named(_, told) if told.gather.get() != Gather::Nothing => named,
            _ => opts.has_records(),
        }
}

/// What a session's options fix for every group key (crate::incr): the kernel build (`artifact::kernel_id`), the
/// native extensions enabled, `allow_holes`, and the resource limits (budget
/// verdicts are functions of them; a group refused at a limit is never written as a record —
/// its `GroupRecord` says `admitted: false`). And the room of the session's term arena, which is no
/// task's limit: so that a run takes no work from one whose arena had other room.
///
/// The options, the limits and the arena's room are each taken apart with every field named and no `..`: whoever adds a field must say here (and, of an option, in `standing::key`)
/// whether it goes into the key, and ask whether a checked file must state it too (`Header::not_for`, `not_without`, `not_without_holes`: nothing but
/// this sentence ties a field to those), or why neither.
pub(super) fn key_prefix(opts: &CheckOptions) -> Vec<u8> {
    key_prefix_under(opts, opts.allow_holes)
}

/// [`key_prefix`] for a session under `opts` with `--allow-holes` (`allow_holes`) or without it, whatever `opts` says of that.
pub(super) fn key_prefix_under(opts: &CheckOptions, allow_holes: bool) -> Vec<u8> {
    let CheckOptions {
        // (`key_context`'s `types=` holds `note_types`, and a group whose types are recorded saves no record)
        record_info: _,
        // nothing of it goes into the cache
        for_a_report: _,
        // in `key_context`, of the modules in which it acts
        implicits_shown: _,
        // the file in which it acts has no records
        no_advice: _,
        // a record holds goals and notes as they were shown. (A checked file holds notes alone, which are true in either form, and no count goes by it.)
        folds,
        // a refusal that is kept holds what these ask for
        heads,
        parts_of_the_goal,
        // it acts only in such a group
        whole_types: _,
        // a group of which types are recorded has no record
        types_within: _,
        computed_types: _,
        normal_form_of: _,
        limits,
        // the parameter of that name stands for it
        allow_holes: _,
        // it decides what is taken from below, which counts as what lies below does
        interfaces: _,
        natives,
        // These five say where saved results lie and which are read or written. They should change how a result is reached and never the result. Tests hold
        // that; no type does
        cache: _,
        cache_below: _,
        carry: _,
        keeps_records: _,
        keeps_files: _,
        // antt-text's, unless a test puts a wrong one in its place
        item_encoder: _,
        // It says which modules are opened. It should not change what a group elaborates to, though a run that leaves modules unopened gives its items other numbers
        session_wanted: _,
        by_statement: _,
        // in the key of a group with a hole (`Elaborating::key_of`); a file's goals say whether they were only counted
        shows_goals: _,
        // the list is made of the text, and is in no group's record; a file says whether it has one
        lists_tactics: _,
        // What they answer is in the reads
        passes: _,
        // It is told what has happened, between two modules, and gives nothing back
        progress: _,
        // who does the work shows in nothing that is kept
        places: _,
        // (a checked file has it in the hash of its source: `DepGraph::kernel`)
        kernel,
        // It is read only where a module's report is complete ([`ModuleReport::not_accepted`])
        axioms: _,
    } = opts;
    let antt_terms::store::Limits {
        max_bytes,
        // An address of this thread, no plain setting. A run with less stack can take a record that it could not have made: a known fault
        stack: _,
        max_steps,
        arena,
    } = limits;
    let antt_terms::syntax::ArenaCapacity {
        nodes,
        runs,
        interned,
    } = crate::artifact::arena_asked_for(*arena);
    let build = crate::artifact::kernel_id();
    let folds = folds.map_or("", |_| " folds");
    let heads = heads.map_or("", |_| " heads");
    let by = kernel.map_or(String::new(), |it| format!(" by={:?}", it.name));
    let added_natives = added_natives(*natives);
    let parts = match parts_of_the_goal.is_empty() {
        true => String::new(),
        false => format!(" parts={parts_of_the_goal:?}"),
    };
    format!(
        "kernel={build} natives={natives:?} holes={allow_holes} max_bytes={max_bytes} max_steps={max_steps} arena_nodes={nodes} arena_runs={runs} arena_interned={interned}{folds}{heads}{parts}{by}{added_natives}"
    )
    .into_bytes()
}

/// A hash of what the native extensions state that the host has added to antt's own, enabled or not; empty if it added none.
/// A cached file's reads of their modules may not be asked again, so a file must not pass between registries that state different ones.
pub(super) fn added_natives(natives: antt_terms::native::NativeSet) -> String {
    // (in the list's order, by which their modules are checked)
    let (all, names) = (natives.registry(), natives.registry().names());
    let said = |(_, it): (_, antt_terms::native::ExtensionRef)| {
        let computes = it.scalar().map(|it| (it.sort(), it.ops()));
        let ships = (it.module(), it.children());
        format!("{:?}", (it.name(), it.requires(), computes, ships))
    };
    let all = names.iter().filter_map(|name| all.get(name));
    let added = Vec::from_iter(all.filter(|it| !it.1.comes_with_antt()).map(said));
    match added.is_empty() {
        true => String::new(),
        false => crate::artifact::sha256(format!("{names:?} {added:?}").as_bytes()),
    }
}

/// The record pack of the module `name` of `library`, for a check under `opts` over `cache`; and why there is no usable one, if there is none.
///
/// Under `--allow-holes` a record that a run WITHOUT the flag made may be installed too, held to its reads like any other: so the pack is told what such a record's key
/// begins with; and where the cache's own directory has no usable pack of the module, the module's pack in a directory below lends its records. (Where it has one, none below is read: an empty
/// pack hides a bad one below it, as a mark hides a checked file.) A run without the flag looks under its own key alone.
pub(super) fn pack_for(
    opts: &CheckOptions,
    cache: &Cache,
    name: &str,
    library: &str,
) -> (crate::incr::reuse::PackFile, Option<String>) {
    let (mut pf, mut why) =
        crate::incr::reuse::PackFile::open(cache.records_path_of(name), name, library);
    if opts.allow_holes {
        pf.prefix_without_the_flag = Some(key_prefix_under(opts, false));
        if why.is_some()
            && let Some((lent, by)) = below::pack_below(&opts.cache_below, name, library)
        {
            pf.pack.borrow_from(lent);
            pf.lent_by = Some(by);
            why = None;
        }
    }
    (pf, why)
}

/// Adds to `signatures` those of the modules loaded from the cache (`loaded`, by graph index) that a name of the checked file
/// leads into, each marked with its module's name, and those of their plug-ins' tactics: what hover shows of an imported name. A hover looks a signature up by the site of
/// a row of the resolution table and by nothing else. The rows are the scope checker's, and those that an editor makes of the
/// projections and labels that the elaborator recorded. So a module that no such row leads into is not parsed: a file's imports reach
/// many modules, and its names lead into few. A text that this thread's stack cannot parse, though the stack of the check that wrote
/// its cache file could, shows none.
pub(super) fn signatures_led_into(
    (resolutions, info, table): (&[Resolution], &[Info], &Table),
    signatures: &mut Map<Site, String>,
    graph: &DepGraph,
    loaded: &[usize],
    resolve: &mut Resolve<'_>,
    stack: antt_terms::StackBudget,
) {
    if loaded.is_empty() {
        return;
    }
    let mut led_into: crate::hash::Set<FileId> =
        (resolutions.iter().map(|r| r.site.file)).collect();
    let fields: crate::hash::Set<KernelRef> = (info.iter())
        .filter(|i| {
            use crate::elab::InfoKind::{Label, Projection};
            matches!(i.kind, Projection | Label)
        })
        .filter_map(|i| match i.names.first()?.of {
            crate::elab::Named::Item(field) => Some(field),
            crate::elab::Named::Variable(_) => None,
        })
        .collect();
    if !fields.is_empty() {
        #[expect(
            clippy::disallowed_methods,
            reason = "read when the check is over, for the editor's answers, which no cache record keeps"
        )]
        let rows = table.rows();
        led_into.extend(
            rows.filter(|(_, g)| fields.contains(&g.kernel))
                .map(|(_, g)| g.site.file),
        );
    }
    let plugins = resolve.plugins();
    for &k in loaded {
        let (m, file) = (&graph.mods[k], FileId(k as u32 + 1));
        if !led_into.contains(&file) {
            continue;
        }
        for (site, shown) in given_tactics_shown(m, file, &table.home.mounts) {
            signatures.insert(site, shown);
        }
        if m.is_built() {
            continue;
        }
        let Ok((toks, cst)) = parse_module(&m.text.src, token::Guests::new(&plugins, stack)) else {
            continue;
        };
        let mname = table.home.mounts.in_a_mark(&m.text.name);
        let declared = declared_signatures(&m.text.src, &toks, &cst, file, false);
        signatures.absorb(declared.map_values(|_, s| format!("({mname}) {s}")));
    }
}

/// The signatures that the text of `m` writes; none if a plug-in built it or it doesn't parse.
pub(crate) fn signatures_of(m: &ModuleReport, guests: token::Guests<'_>) -> Map<Site, String> {
    let is_a_text = (m.plugin.as_ref()).is_none_or(|it| it.built.is_none());
    let raw = is_a_text
        .then(|| token::lex_with(&m.src, guests).ok())
        .flatten();
    let toks = raw.and_then(|raw| layout::layout(&m.src, raw).ok());
    let parsed =
        toks.and_then(|toks| Some((parse::parse(&m.src, &toks, guests.stack).ok()?, toks)));
    parsed.map_or_else(Map::default, |(cst, toks)| {
        declared_signatures(&m.src, &toks, &cst, m.file, false)
    })
}

/// Put a source-only marker for this source and build at `path`, in place of whatever artifact
/// is there, whole or not at all ([`crate::atomic_write::write_atomic`]): a marker that cannot be
/// written leaves the old file as it was.
pub(crate) fn write_marker(
    path: &std::path::Path,
    source_hash: &str,
    why: &str,
) -> std::io::Result<()> {
    crate::atomic_write::write_atomic(path, marker_text(source_hash, why).as_bytes())
}

/// [`write_marker`] for a run that elaborated a module and could write no checked file for it. Such a marker only records that, so it
/// gives way to a whole file. Other processes write into the directory too, and one of them may have put a checked file of this build
/// and this source at `path` since this run read what lay there: for a run under other limits, or over another state of the
/// module's imports, there may be nothing against writing one. So the place is looked at again, right before the write, and such a
/// file is left. Whoever reads it judges it for itself. `judged`: the content hash of the whole file that this run read at the
/// place and found unusable, if there was one: over that file the marker goes.
///
/// It says whether the marker was written.
#[must_use]
pub(super) fn record_source_only(
    path: &std::path::Path,
    source_hash: &str,
    why: &str,
    judged: Option<&str>,
) -> bool {
    !a_file_was_written_since(path, source_hash, judged, false)
        && write_marker(path, source_hash, why).is_ok()
}

/// Whether a checked file of this build for this source lies at `path` that is not the one which this run judged there (`judged`: that file's content hash, if there was one): another process
/// has written it since the run read the place. `whole`: only a file of a module that was admitted whole counts.
pub(super) fn a_file_was_written_since(
    path: &std::path::Path,
    source_hash: &str,
    judged: Option<&str>,
    whole: bool,
) -> bool {
    let lies_there = std::fs::read(path)
        .ok()
        .and_then(|bytes| crate::artifact::Header::parse(&bytes).ok());
    lies_there.is_some_and(|header| {
        let now = header.head();
        !now.source_only()
            && (!whole || !now.in_part())
            && now.kernel() == crate::artifact::kernel_id()
            && now.source() == source_hash
            && Some(now.content()) != judged
    })
}

/// A source-only marker's text for this build.
fn marker_text(source_hash: &str, why: &str) -> String {
    format!(
        "{} {}\n--@ kernel {}\n--@ source {}\n--@ why {}\n",
        crate::artifact::SOURCE_ONLY_MARK,
        crate::artifact::FORMAT,
        crate::artifact::kernel_id(),
        source_hash,
        why
    )
}

/// What became of an artifact that failed to load and must not be met again.
#[derive(Debug)]
pub(crate) enum Retired {
    /// a source-only marker stands in its place
    Marked,
    /// no marker could be written, but the file is gone: the next run elaborates from source
    Removed,
    /// neither: the next run will meet the same file (the first error, the marker's)
    Stuck(std::io::Error),
    /// the file lies below the cache, where it stays, and no marker could be written in the cache's own directory to hide
    /// it (the marker's error): the next run will meet the same file
    StaysBelow(std::io::Error),
}

/// Get a known-bad artifact out of the next run's way: a source-only marker in its place, whole
/// ([`write_marker`]); failing that (a full disk, a name too long for a temporary beside it) the file
/// removed.
///
/// `lies_below`: the file that failed was read below the cache's own directory ([`CheckOptions::cache_below`]), where it
/// stays. Then nothing is removed at `path`, its module's place in the cache's own directory, and only a marker
/// there hides the file from the next run. (Where the module reaches a part, not even that: [`DepGraph::take_lower_files_from_below`].)
///
/// Neither opens the file that is there. A rename puts another file under the name, and a removal takes the name away.
/// So where `path` is a symbolic link, the link goes and the file behind it is left as it is.
pub(crate) fn retire_artifact(
    path: &std::path::Path,
    source_hash: &str,
    why: &str,
    lies_below: bool,
) -> Retired {
    // (a cache's own directory into which nothing has been saved yet need not be there)
    let folder = path.parent().map_or(Ok(()), std::fs::create_dir_all);
    let Err(first) = folder.and_then(|()| write_marker(path, source_hash, why)) else {
        return Retired::Marked;
    };
    if lies_below {
        return Retired::StaysBelow(first);
    }
    match std::fs::remove_file(path) {
        Ok(()) => Retired::Removed,
        // (a file another process removed meanwhile is as good as removed)
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Retired::Removed,
        Err(_) => Retired::Stuck(first),
    }
}

/// The words that begin a marker's reason, inside its `RoundTrip("…")`, where the file that it replaced failed part-way through loading.
pub(super) const LOAD_REFUSED: &str = "load refused part-way";
/// The same, where that file made the loader panic.
const LOADER_PANICKED: &str = "the loader panicked";

/// The checked file of the module `name`, for the module's visit: [`below::read_first`], with one exception. In a check that could hold a part
/// (`over_parts`) the check's own directory serves no module for which a lower step states a hash: if a directory below has a file, that file is
/// taken, as a check from nothing takes it. So what the graph takes from a module's file at its visit, the text's paths
/// and the `use` lines that nothing uses, is what the file that will be judged states. (The own directory can hold a file or a marker of such a
/// module from an earlier run, in which the file below was stale and the check made the module itself.) One thing of the own directory's
/// stays until the graph is whole: a marker that retires a file which failed to load ([`DepGraph::take_lower_files_from_below`]). For such a
/// marker [`DepGraph::visit_named`] still reads the text's paths and unused leaves from the file below ([`DepGraph::file_that_may_come_late`]).
pub(super) fn read_for_the_visit(
    cache: &Cache,
    below: &Lower,
    name: &str,
    head_alone: bool,
    allow_holes: bool,
    over_parts: bool,
) -> (ReadFrom, Result<CachedFile, Result<String, std::io::Error>>) {
    let (at, read) = below::read_first(cache, below, name, head_alone, allow_holes);
    let retires = matches!(&read, Ok(file) if retires_a_file_that_failed_to_load(file.head()));
    if over_parts
        && !at.lies_below()
        && !retires
        && a_lower_step_answers_for(below, name)
        && let Some(lower) = below::read_below(below, name, head_alone, allow_holes)
    {
        return lower;
    }
    (at, read)
}

/// Whether some directory of `below` may hold the module `name`, and a lower step states a hash for it: in a check that could hold a part, the
/// modules whose files are taken from below. (The check's own modules, which no listed directory may hold, cost no look.)
pub(super) fn a_lower_step_answers_for(below: &Lower, name: &str) -> bool {
    below.holders(name).next().is_some() && below::Stated::of(below, name, "").is_some()
}

/// Whether the file with this head is a marker that took the place of a file which failed part-way through loading, or made the loader panic.
pub(super) fn retires_a_file_that_failed_to_load(h: crate::artifact::Head<'_>) -> bool {
    let why = h.why();
    h.source_only()
        && (why.strip_prefix("RoundTrip(\""))
            .is_some_and(|w| w.starts_with(LOAD_REFUSED) || w.starts_with(LOADER_PANICKED))
}

/// What a message about an artifact that failed to load says next ([`retire_artifact`]).
pub(crate) fn retired_words(retired: &Retired) -> String {
    match retired {
        Retired::Marked => "it is now recorded source-only — re-run".to_string(),
        Retired::Removed => "it has been removed from the cache — re-run".to_string(),
        Retired::Stuck(e) => format!(
            "it could NOT be recorded source-only or removed ({e}), so every run that uses the cache will stop here the same way until the cache directory can be written — run without the cache meanwhile"
        ),
        Retired::StaysBelow(e) => format!(
            "it lies in a directory that this check only reads, and it could NOT be recorded source-only in the cache directory ({e}), so every run over these directories will stop here the same way until the cache directory can be written or that file is made anew — run without the cache meanwhile"
        ),
    }
}

/// What a message about a cache file that had to be deleted says next: that it was, or, when it
/// could not be (`removed`: what `std::fs::remove_file` said; a file already gone is as good),
/// what to do instead.
pub(crate) fn removal_words(path: &std::path::Path, removed: &std::io::Result<()>) -> String {
    match removed {
        Ok(()) => "it has been deleted, re-run".to_string(),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            "it has been deleted, re-run".to_string()
        }
        Err(e) => format!(
            "it could NOT be deleted ({e}): delete {} yourself, or run without the cache",
            path.display()
        ),
    }
}

/// Whether the read `r` reads now as it did, by `shows`, which is what its owner's file shows.
pub(super) fn held_by(shows: &crate::artifact::Shown, r: crate::artifact::ReadRef<'_>) -> bool {
    held_under(shows, || shows.under(r.name), r)
}

/// [`held_by`]. `its`: what `shows` has under the read's name.
pub(super) fn held_under<'s>(
    shows: &'s crate::artifact::Shown,
    its: impl FnOnce() -> crate::artifact::ShownUnder<'s>,
    r: crate::artifact::ReadRef<'_>,
) -> bool {
    use crate::records::{NAME_FREE, NAME_TAKEN, ReadKind};
    match r.kind {
        ReadKind::Standing => shows.stand(r.name),
        // (what was looked for and not found is shown by no entry)
        ReadKind::Named => its().hash(r.kind).unwrap_or(NAME_FREE) == r.hash,
        // (a row or an item of that name in the owner's file means that the name is taken)
        ReadKind::NameTaken => {
            let its = its();
            let taken = (its.hash(ReadKind::Scope)).or(its.hash(ReadKind::Iface));
            taken.is_some() == (r.hash == NAME_TAKEN)
        }
        // (an item that rests on no axiom has no entry of this kind)
        ReadKind::RestsOn => {
            let its = its();
            its.hash(ReadKind::Iface).is_some() && its.hash(r.kind).unwrap_or(NAME_FREE) == r.hash
        }
        kind => its().hash(kind) == Some(r.hash),
    }
}

/// [`held_by`] for the reads of one file, in their order. The reads of one name stand together, so what is shown under it is looked for once.
#[derive(Default)]
pub(super) struct ReadsInTurn<'s>(
    Option<((*const u8, usize, usize), crate::artifact::ShownUnder<'s>)>,
);

impl<'s> ReadsInTurn<'s> {
    /// `shows`: the list of the owner at `place` among the file's names.
    pub(super) fn holds(
        &mut self,
        shows: &'s crate::artifact::Shown,
        r: crate::artifact::ReadRef<'_>,
        place: usize,
    ) -> bool {
        let of = (r.name.as_ptr(), r.name.len(), place);
        self.0 = self.0.filter(|(was, _)| *was == of);
        let its = || self.0.get_or_insert_with(|| (of, shows.under(r.name))).1;
        held_under(shows, its, r)
    }
}

impl SoFar<'_> {
    /// Whether the module named `module` has a file that this run wrote or found valid.
    pub(super) fn has_file(&self, module: &str) -> bool {
        (self.graph.index.get(module)).is_some_and(|&j| self.content[j].is_some())
    }

    /// What module `j` shows its readers ([`crate::artifact::shows`]), if it has a file that this run wrote or found
    /// valid: as the run wrote it, as it was kept when the module was left unopened, or read from the file when
    /// first asked for, of a loaded module or of one whose list was let go.
    fn shows(&self, j: usize) -> Option<std::sync::Arc<crate::artifact::Shown>> {
        let content = self.content[j].as_ref()?;
        if let Some((of, list)) = self.graph.shown.borrow().get(&j)
            && of == content
        {
            return list.clone();
        }
        let list = self.graph.mods[j]
            .shown_by_file(content)
            .map(std::sync::Arc::new);
        self.graph.keeps_the_list(j, content, list.clone());
        list
    }

    /// Whether the read `r`, which a checked file lists, is not asked. There are three cases.
    /// OVER A PART: the file is `hashed` ([`DepGraph::stated`]), and the read is of a module that came as a part. The hash of what
    /// the file's items rest on stands in its place ([`crate::carried`], THE RULE).
    /// WRITTEN OVER A PART: the read is of a module that was a part where the file, a lower step's, was written (`then_a_part`: the file's
    /// line for it says so), whatever it is now, and it is no read of a row, a type, a body, a member, the axioms under an item, or a name that the part showed. No item's typing hangs on
    /// such a read: it goes by the whole of the module (that its table lacks a name, the order of its definitions, who shares a constructor's
    /// name), which a step that saw a part and one that sees the whole answer differently, both honestly.
    /// WHAT COUNTS AS A MODULE'S NAME, which only the display asks, for a lower step's file whose module reached a part where it was written
    /// (`then_a_part("")`: the file's mark, [`crate::artifact::Stated::over_parts`]).
    /// So a read on which an item's typing hangs is skipped only where its owner is a part in this run. Then the check holds a part,
    /// so the hash is made again of all that enters.
    pub(super) fn not_asked(
        &self,
        r: crate::artifact::ReadRef<'_>,
        hashed: Option<&below::Stated>,
        then_a_part: &dyn Fn(&str) -> bool,
    ) -> bool {
        use crate::records::ReadKind::{Body, Iface, NameTaken, Named, RestsOn, Scope};
        use crate::records::{NAME_FREE, NAME_NOT_CARRIED};
        let a_row_was_found = r.kind == Named && ![NAME_FREE, NAME_NOT_CARRIED].contains(&r.hash);
        // (a part leaves them out with the body)
        let of_clauses =
            r.kind == NameTaken && antt_text::names::Made::Clauses.above(r.name).is_some();
        assert!(
            hashed.is_none() || self.graph.over_parts,
            "a file is held to a hash only in a check that holds a part"
        );
        (hashed.is_some() && self.of_a_part(r))
            || ((of_clauses || !matches!(r.kind, Scope | Iface | Body | NameTaken | RestsOn))
                && !a_row_was_found
                && r.owner.is_some_and(then_a_part))
            // (what counts as a module's name has no owner: "" asks whether the file was written over any part)
            || (r.kind == crate::records::ReadKind::ModuleNamed && then_a_part(""))
    }

    /// Whether the read `r` is of a module of which the session has a part alone; or, in a session that holds a part, asks what counts as
    /// a module's name.
    pub(super) fn of_a_part(&self, r: crate::artifact::ReadRef<'_>) -> bool {
        // (What counts as a module's name, which only the display asks, goes by the modules that the session holds and the items that they
        // brought. A session over parts holds fewer than the step that wrote the file: of what that step reached, only what is carried.)
        if r.kind == crate::records::ReadKind::ModuleNamed {
            return self.graph.mods.iter().any(DepModule::is_part);
        }
        (r.owner.and_then(|owner| self.graph.index.get(owner)))
            .is_some_and(|&j| self.graph.mods[j].is_part())
    }

    /// [`SoFar::shows`] of the module named `owner`.
    pub(super) fn shows_of(&self, owner: &str) -> Option<std::sync::Arc<crate::artifact::Shown>> {
        self.shows(*self.graph.index.get(owner)?)
    }

    /// Whether the read `r` reads now as it did, by what its owner's file shows.
    pub(super) fn holds_by_its_owners_file(&self, r: crate::artifact::ReadRef<'_>) -> bool {
        (r.owner.and_then(|owner| self.shows_of(owner))).is_some_and(|shows| held_by(&shows, r))
    }

    /// Whether what `owner` shows cannot be had because another run has written its file anew since this one loaded or wrote it, or since its line was made.
    pub(super) fn lost_the_file_of(&self, owner: &str) -> bool {
        let j = self.graph.index.get(owner);
        let m = j.map(|&j| &self.graph.mods[j]);
        let lost = |m: &DepModule| match m.file().zip(m.cached_at.as_ref()) {
            _ if m.written_at.get().is_some() => true,
            Some((file, at)) => file.whole().is_none() && file.rest_read(at).is_err(),
            None => m.unread.is_some(),
        };
        self.has_file(owner) && self.shows_of(owner).is_none() && m.is_some_and(lost)
    }

    /// Whether the [`crate::records::ReadKind::Named`] read `r` reads now as it did: by its owner's table if the session holds it, else by
    /// what the owner's file shows. `a_steps`: it is of a lower step's file, and that step answers for a name that it did not find where this run has a part that lacks rows.
    pub(super) fn says_as_read(&self, r: &crate::artifact::OwnedRead, a_steps: bool) -> bool {
        use crate::records::{NAME_FREE, NAME_NOT_CARRIED};
        let held = (r.owner.as_deref())
            .and_then(|owner| self.graph.index.get(owner))
            .and_then(|&j| Some((j, self.done.get(j)?.as_ref()?.as_ref().ok()?)));
        match (held, r.read.name.split_once(' ')) {
            (Some((j, exports)), Some((view, spelling)))
                if (exports.whole || view != "all")
                    && !crate::artifact::is_not_looked_up(exports, spelling) =>
            {
                let t = match view {
                    "all" => std::sync::Arc::clone(exports),
                    _ => self.graph.view(j, exports, ""),
                };
                let now = crate::artifact::spelled(self.table, self.globals, &t, spelling).hash();
                now == r.read.hash || a_steps && (r.read.hash, now) == (NAME_FREE, NAME_NOT_CARRIED)
            }
            _ => self.holds_by_its_owners_file(r.by_ref()),
        }
    }

    /// The hash of module `j`'s table ([`crate::artifact::shallow_exports_hash`]), of all its rows (`whole`) or of the
    /// `pub` ones. If the session holds the module: computed on first use from its table in `done`, and remembered in
    /// `cells`. If the loop left it unopened: what the head of its file states. `None` for a module with no table
    /// (the loop has not come to it, or it was stopped).
    fn table_hash(&self, j: usize, whole: bool) -> Option<String> {
        // (a part states no hash of its module's table: a word stands there, which a file of a module above the part states in its turn)
        let unread = self.graph.mods[j].unread.as_deref();
        if let Some(word) = unread.and_then(standing::Unread::table_of_a_part) {
            return Some(word.to_string());
        }
        if let Some(file) =
            (self.graph.mods[j].artifact.as_ref()).filter(|f| f.head().part().is_some())
        {
            return Some(file.head().tables()[usize::from(whole)].clone());
        }
        let at_hand = |held: &&crate::scope::Loaded| {
            (held.as_ref()).is_ok_and(|t| (!whole || t.whole) && t.waits().is_none())
        };
        let Some(held) = (self.done.get(j)?.as_ref()).filter(|held| held.is_err() || at_hand(held))
        else {
            let file = (self.graph.mods[j].file()).filter(|_| self.content[j].is_some())?;
            return Some(file.head().tables()[usize::from(whole)].clone());
        };
        let exports = held.as_ref().ok()?;
        let hash = |t: &crate::scope::ModuleExports| {
            crate::artifact::shallow_exports_hash(self.table, self.globals, t)
