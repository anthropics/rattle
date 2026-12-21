// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The calls that check a file, a library, a project or a list of modules.

use super::*;

/// [`check_with`] for the file at `path` (its text `src`, which may be newer than the disk's), as the module that
/// [`resolver_for`] says it is. A file that is no module of a library is told so at its top, and nothing of it is
/// elaborated ([`Verdict::NoModule`]). Without [`CheckOptions::session_wanted`] the session may hold only what the file asked for.
///
/// # Panics
/// As [`check_with`]; [`try_check_path`] hands a refused session back instead.
pub fn check_path(path: &std::path::Path, src: &str, opts: CheckOptions) -> Checked {
    try_check_path(path, src, opts).unwrap_or_else(|r| r.panic())
}

/// [`check_path`], handing back a refused session ([`SessionRefused`]: nothing was checked)
/// instead of panicking.
pub fn try_check_path(
    path: &std::path::Path,
    src: &str,
    opts: CheckOptions,
) -> Result<Checked, SessionRefused> {
    check_path_for(path, src, opts, None)
}

fn check_path_for(
    path: &std::path::Path,
    src: &str,
    opts: CheckOptions,
    wanted: Option<Wanted>,
) -> Result<Checked, SessionRefused> {
    let located = crate::project::Project::locate(path);
    if opts.session_wanted || opts.record_info || opts.carry.is_some() || opts.cache.is_none() {
        return try_check_path_on(path, located, src, opts, Road::Alone);
    }
    let how = (opts.limits.stack, &opts.interfaces);
    match resolver_under(path, located, how, Default::default()) {
        Ok((module, mut it)) => {
            let asked = (opts, (wanted, false), Gather::Nothing);
            check_by_need((path, src), &module, &mut *it, asked)
        }
        Err(no) => not_checked(src, no, &opts),
    }
}

/// What is asked of a name after a check by need ([`check_path_for_a_name`]).
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Wanted {
    /// [`Checked::type_of`] and [`Checked::axioms_under`]
    Type,
    /// and the bodies that are named after it
    Terms,
    /// and every body to which it leads: [`Checked::normal_form_up_to`] and [`Checked::normal_form_keeping_proofs`]. Drop the answer if [`Checked::has_missed`],
    /// or if it is a `ResourceLimit` that a withheld body may have raised.
    Value,
}

/// As [`check_path_naming`], by one check that loads only what the file needs and what is `wanted` of `name`. `None`: a session that
/// holds everything could answer otherwise, so ask that one.
#[expect(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "read when the check is over, for an answer that is shown: nothing that is saved goes by it"
)]
pub fn check_path_for_a_name(
    (path, src): (&std::path::Path, &str),
    (name, wanted): (&str, Wanted),
    opts: CheckOptions,
) -> Result<Option<(Checked, Option<ElabError>)>, SessionRefused> {
    let Some(written) = as_a_name(name) else {
        return Ok(None);
    };
    let stack = opts.limits.stack;
    let opts = CheckOptions {
        session_wanted: false,
        ..opts
    };
    let (mut checked, refused) = naming((path, src), (name, &written), opts, Some(wanted))?;
    let its_terms = wanted == Wanted::Terms;
    let meant = checked.meant.take();
    checked.table.begin_a_run();
    // (whole names go before what the scope checker reads: one that was not loaded may be the answer)
    let readings = checked.table.home.mounts.readings(name);
    let readings = std::iter::once(checked.kernel_name(name)).chain(readings);
    let readings = Vec::from_iter(readings.map(|it| crate::names::spelled(&it).into_owned()));
    (readings.iter())
        .filter(|it| checked.globals.lookup(it).is_none())
        .filter(|it| checked.globals.lookup_data(it).is_none())
        .for_each(|it| checked.table.was_not_found(it));
    // (and of two that differ, the name's own path may have brought one in)
    let mut held = (readings.iter().chain(meant.iter().map(|it| &it.1)))
        .map(|it| antt_text::session::items_named(&checked.globals, it))
        .filter(|it| !it.is_empty());
    if held.next().is_some_and(|one| held.any(|it| it != one)) {
        return Ok(None);
    }
    if checked.items_written(name).is_empty() {
        checked.meant = meant;
    }
    let told = match checked.items_written(name)[..] {
        // (constructors of one name may be more than have come; and the print may want a body that has not)
        [it] if its_terms => {
            use antt_terms::globals::{DefBody, ItemRef};
            let g = &checked.globals;
            let prints = |it| match it {
                ItemRef::Def(d) if let Some(DefBody::Symbol(_)) = g.def(d).map(|it| it.body) => {
                    true
                }
                ItemRef::Def(d) if g.def(d).is_some_and(|it| it.body == DefBody::Withheld) => false,
                _ => crate::long::shortened(g, it, stack).is_some(),
            };
            let all = antt_text::session::with_what_is_named_after_it(g, it, &|_| None);
            let held = |whole: &str| !antt_text::session::items_named(g, whole).is_empty();
            let a_type = |whole: &str| held(whole).then(|| g.lookup_data(whole).is_some());
            (checked.meant.is_some()
                || checked.lookup_written(name).is_some()
                || checked.found_as_written(name, a_type) == Some(true))
                && all.into_iter().all(prints)
        }
        [_, ..] if its_terms => false,
        [it @ antt_terms::globals::ItemRef::Def(_)] if wanted == Wanted::Value => {
            let (from, met) = ([it].into_iter(), &mut Default::default());
            let shut = crate::by_need::withheld_under(&checked.globals, from, met);
            shut.is_empty() && checked.lookup_written(name).is_some()
        }
        [antt_terms::globals::ItemRef::Def(_)] => checked.type_of(name, stack).is_ok(),
        // (a path may have brought in a module that is refused, for which the file does not answer)
        [] => {
            checked.meant.is_none()
                && (!name.contains('.') || checked.verdict_were_its_axioms_accepted().builds())
        }
        _ => checked.lookup_written(name).is_none(),
    };
    let all_was_there = !checked.has_missed() && checked.stopped.is_none();
    Ok((told && all_was_there).then_some((checked, refused)))
}

/// `name` as a text writes it, if it is a name. (A reserved word may be given without its escape.)
fn as_a_name(name: &str) -> Option<String> {
    let is_a_name = |text: &&str| {
        let all_of_it = |it: &token::Token| {
            matches!(it.kind, token::TokKind::Name | token::TokKind::QName)
                && it.span == Span::new(0, text.len())
        };
        token::lex(text).is_ok_and(|it| matches!(&it.toks[..], [one, _] if all_of_it(one)))
    };
    let escaped = crate::names::written(name);
    let written = [name, &escaped].into_iter().find(is_a_name);
    written.map(str::to_string)
}

/// [`try_check_path`] of `src` with a `ruleset` appended that lists `name`. What is asked of the answer under `name` is the item that the scope checker read there, unless a `use` line
/// passes it arguments. The ruleset's report and record are left out; with the answer comes the scope checker's refusal of the name, if it made one.
/// `first`, a check of `src` itself, is dropped to make room, or handed back if `name` is no name.
pub fn check_path_naming(
    first: Checked,
    (path, src): (&std::path::Path, &str),
    name: &str,
    opts: CheckOptions,
) -> Result<(Checked, Option<ElabError>), SessionRefused> {
    let Some(written) = as_a_name(name) else {
        return Ok((first, None));
    };
    drop(first);
    naming((path, src), (name, &written), opts, None)
}

fn naming(
    (path, src): (&std::path::Path, &str),
    (name, written): (&str, &str),
    opts: CheckOptions,
    wanted: Option<Wanted>,
) -> Result<(Checked, Option<ElabError>), SessionRefused> {
    use crate::ast::Head;
    let text = format!("{src}\nruleset «the-name-asked-for» = {written}\n");
    let mut checked = check_path_for(path, &text, opts, wanted)?;
    (checked.group_records).pop_if(|it| it.name == "the-name-asked-for");
    let its = (checked.decls).extract_if(.., |d| d.span.start as usize > src.len());
    let at = (text.len() - written.len() - 1) as u32;
    let of_the_name = |e: &ElabError| e.kind == ElabErrorKind::Scope && e.span.start >= at;
    let refused = Vec::from_iter(its.flat_map(|d| d.errors).filter(of_the_name)).pop();
    let whole = |g| whole_name(&checked.table, &checked.globals, g);
    let whole = match checked.last_listed.take().filter(|it| it.0.start == at) {
        Some((_, Head::Global(g, passes))) if passes.is_empty() => whole(g),
        Some((_, Head::Con(sharing))) => whole(sharing[0]).filter(|_| sharing.len() == 1),
        Some((_, Head::Derived(it))) if it.passes.is_empty() => (whole(it.sort))
            .zip(name.rsplit('.').next())
            .map(|(sort, its)| format!("{sort}.{}", crate::names::spelled(its))),
        _ => None,
    };
    checked.meant = whole.map(|whole| (name.to_string(), whole));
    Ok((checked, refused))
}

/// [`try_check_path`] for a caller that wants the reports alone, and [`try_check_with`]: the file is the one root of a check of modules, so what it imports is opened by need. A file gets fuller messages than a module where it
/// does not parse, and where imports go round in a cycle. Then it is checked as for any other caller: in the second case, a second time. So is a text under a name for which the resolver has none, and an editor's text that the loop did not come to read. One of which something is `wanted`, and which was walked on another thread, is checked by need again, on this one, if its imports have their files.
fn check_by_need(
    text: (&std::path::Path, &str),
    module: &str,
    resolve: &mut Resolve<'_>,
    asked: (CheckOptions, (Option<Wanted>, bool), Gather),
) -> Result<Checked, SessionRefused> {
    check_and_hold(text, module, resolve, asked, None).map(|it| it.expect("nothing is held"))
}

/// [`check_by_need`]. `None`: the answer went to `more`.
pub(super) fn check_and_hold(
    (path, src): (&std::path::Path, &str),
    module: &str,
    resolve: &mut Resolve<'_>,
    (opts, (wanted, kept), gather): (CheckOptions, (Option<Wanted>, bool), Gather),
    more: Option<held::More>,
) -> Result<Option<Checked>, SessionRefused> {
    let whole = |resolve: &mut Resolve<'_>, opts| {
        let road = match gather {
            Gather::Nothing => Road::Alone,
            _ => Road::Gathering(gather),
        };
        check_faulted(src, module, resolve, opts, TestFault::default(), road)
    };
    let plugins = resolve.plugins();
    if parse_module(src, token::Guests::new(&plugins, opts.limits.stack)).is_err() {
        return whole(resolve, opts).map(Some);
    }
    let told = OfTheNamed {
        wanted,
        kept: kept.into(),
        gather: gather.into(),
        text: std::sync::Arc::<str>::from(src).into(),
        more,
        ..Default::default()
    };
    let mut in_hand = texts::InHand::new(resolve, module, &told.text);
    if let Some(kept) = in_hand.kept() {
        kept.keeps_texts(true);
        kept.forget_the_text(module);
        kept.keep_text(module, path, &told.text.borrow());
    }
    if !in_hand.read(module).is_ok_and(|it| !it.is_built()) {
        drop(in_hand);
        return whole(resolve, opts).map(Some);
    }
    let road = Road::Named(module, &told);
    let of_its_imports = opts.telling_nothing_of(module);
    let mut all = check_modules_on(&[module.to_string()], &mut in_hand, of_its_imports, road)?;
    drop(in_hand);
    if told.has_handed_over() {
        return Ok(None);
    }
    let first = all.first_attempt.take().map(|it| it.modules);
    let mut given_up = first.unwrap_or_default();
    let seen = told.for_the_editor.into_inner();
    let listed = told.listed.into_inner();
    let unseen = opts.record_info && seen.is_none() || wanted.is_some() && listed.is_none();
    let again = told.a_cycle.get() || unseen;
    let mut checked = match (again, seen) {
        (true, _) => {
            given_up.append(&mut { all }.modules);
            opts.tell(Event::StartsOver);
            use ModuleOrigin::{SourceOnly, SourceUnwritten};
            let mut below = given_up.iter().filter(|m| m.name != module);
            let no_file = below.any(|m| matches!(m.origin, SourceOnly(_) | SourceUnwritten(_)));
            match wanted.is_some() && opts.places.is_some() && !told.a_cycle.get() && !no_file {
                true => {
                    let places = None;
                    let asked = (CheckOptions { places, ..opts }, (wanted, kept), gather);
                    check_by_need((path, src), module, resolve, asked)?
                }
                false => whole(resolve, opts)?,
            }
        }
        (false, Some(seen)) => of_the_root(all, module).for_the_editor(src, seen),
        (false, None) => Checked {
            sealed_as: listed.as_ref().and_then(|it| it.2.clone()),
            last_listed: listed.and_then(|it| it.1),
            ..of_the_root(all, module)
        },
    };
    // (what was elaborated and cached before may be loaded now, and has nothing to tell of)
    for before in given_up.into_iter().rev() {
        let its = checked.modules.iter_mut().find(|m| m.name == before.name);
        let caught = its.map_or(&mut checked.caught, |m| &mut m.caught);
        caught.splice(..0, before.caught);
    }
    Ok(Some(checked))
}

impl Checked {
    /// After [`check_path_for_a_name`]: whether something has been looked for that was not loaded.
    pub fn has_missed(&self) -> bool {
        self.table.has_missed()
    }

    /// With what an editor reads of its text `src`. The text's own places are renumbered to file 0.
    pub(super) fn for_the_editor(self, src: &str, seen: ForTheEditor) -> Checked {
        let (toks, cst) = (seen.toks, seen.cst);
        let (mut resolutions, mut signatures) = (seen.resolutions, seen.signatures);
        let own = resolutions.iter_mut().filter(|r| r.site.file == self.file);
        own.for_each(|r| r.site.file = FileId(0));
        signatures.absorb(declared_signatures(src, &toks, &cst, FileId(0), true));
        let mut info = seen.info;
        info.sort_by_key(|i| (i.span.start, i.span.end));
        let mut filled = seen.filled;
        filled.sort_by_key(|f| (f.site.start, f.site.end));
        Checked {
            info,
            filled,
            resolutions,
            signatures,
            globs: seen.globs,
            names_of_the_header: seen.names_of_the_header,
            headers: seen.headers,
            comments: comments(&toks),
            toks: Some(toks),
            cst: Some(cst),
            ..self
        }
    }
}

/// What `all` says, as of a check of the file of its root `module`.
pub(super) fn of_the_root(mut all: LibraryChecked, module: &str) -> Checked {
    let at = all.modules.iter().position(|m| m.name == module);
    let own = (all.modules).remove(at.expect("a root has its report"));
    Checked {
        info: Vec::new(),
        filled: Vec::new(),
        group_records: own.group_records,
        decls: own.decls,
        rests_on: own.rests_on,
        not_accepted: own.not_accepted,
        stopped: own.stopped,
        globals: all.globals,
        table: all.table,
        prim: all.prim,
        modules: all.modules,
        opened_for_nothing: all.opened_for_nothing,
        headers: Vec::new(),
        module: Some(own.name),
        file: own.file,
        toks: None,
        cst: None,
        resolutions: Vec::new(),
        globs: Vec::new(),
        names_of_the_header: Vec::new(),
        signatures: Map::default(),
        comments: Vec::new(),
        cache_unwritten: all.packs_unwritten,
        caught: own.caught,
        walked: own.walked,
        unused: own.unused,
        header_warnings: own.header_warnings,
        own_from: [u32::MAX; 3],
        cached_with_natives: all.cached_with_natives,
        last_listed: None,
        meant: None,
        sealed_as: None,
    }
}

/// [`check_with`] for the text `src`, of which `found` says which module it is, handing back a refused session as
/// [`try_check_path`] does. A text that is no module of a library is told so at its top, and nothing of it is elaborated
/// ([`Verdict::NoModule`]).
pub(crate) fn try_check_found(
    src: &str,
    found: Found,
    opts: CheckOptions,
) -> Result<Checked, SessionRefused> {
    try_check_found_on(src, found, opts, Road::Alone)
}

/// [`try_check_path`], gathering `what`, for [`crate::fillings`] alone ([`Road::Gathering`]).
pub(crate) fn try_check_path_gathering(
    path: &std::path::Path,
    src: &str,
    opts: CheckOptions,
    what: Gather,
) -> Result<Checked, SessionRefused> {
    let located = crate::project::Project::locate(path);
    try_check_path_on(path, located, src, opts, Road::Gathering(what))
}

/// The same as an editor's analysis: over a cache, what the text imports is opened by need. `kept`: as for [`try_check_with`].
pub(crate) fn try_check_gathering_by_need(
    text: (&std::path::Path, &str),
    module: &str,
    resolve: &mut Resolve<'_>,
    (opts, what, kept): (CheckOptions, Gather, bool),
) -> Result<Checked, SessionRefused> {
    if opts.cache.is_none() {
        let (fault, road) = (TestFault::default(), Road::Gathering(what));
        return check_faulted(text.1, module, resolve, opts, fault, road);
    }
    check_by_need(text, module, resolve, (opts, (None, kept), what))
}

fn try_check_path_on(
    path: &std::path::Path,
    located: Located,
    src: &str,
    opts: CheckOptions,
    road: Road<'_>,
) -> Result<Checked, SessionRefused> {
    let how = (opts.limits.stack, &opts.interfaces);
    let found = resolver_under(path, located, how, Default::default());
    try_check_found_on(src, found, opts, road)
}

fn try_check_found_on(
    src: &str,
    found: Found,
    opts: CheckOptions,
    road: Road<'_>,
) -> Result<Checked, SessionRefused> {
    match found {
        Ok((module, mut r)) => {
            check_faulted(src, &module, &mut *r, opts, TestFault::default(), road)
        }
        Err(no) => not_checked(src, no, &opts),
    }
}

/// What is handed back for a file that is no module of a library. Nothing of it is checked:
/// that is its one error, at its top, whatever its text holds. Only an editor's session reads the text at all, as far
/// as it can be read, to color it.
fn not_checked(src: &str, no: NoModule, opts: &CheckOptions) -> Result<Checked, SessionRefused> {
    let stopped = no.refusal();
    let (mut toks, mut cst, mut comment_spans) = (None, None, Vec::new());
    // (no plug-in is at hand: a use of imported syntax is colored as far as its counted pair)
    let guests = token::Guests::none_on(opts.limits.stack);
    if let (true, Ok(raw)) = (opts.record_info, token::lex_with(src, guests)) {
        comment_spans = comments(&raw);
        match layout::layout(src, raw) {
            Ok(laid_out) => {
                cst = parse::parse(src, &laid_out, opts.limits.stack).ok();
                toks = Some(laid_out);
            }
            // (layout consumed the raw tokens)
            Err(_) => toks = token::lex_with(src, guests).ok(),
        }
    }
    let headers = no.headers;
    stopped_early(stopped, None, toks, cst, comment_spans, opts.limits.stack)
        .map(|checked| Checked { headers, ..checked })
}

/// A file that stopped before anything of it was elaborated.
fn stopped_early(
    stopped: ElabError,
    module: Option<&str>,
    toks: Option<Tokens>,
    cst: Option<Cst>,
    comments: Vec<Span>,
    stack: antt_terms::StackBudget,
) -> Result<Checked, SessionRefused> {
    Ok(Checked {
        info: Vec::new(),
        filled: Vec::new(),
        group_records: Vec::new(),
        decls: Vec::new(),
        rests_on: Vec::new(),
        not_accepted: Vec::new(),
        stopped: Some(stopped),
        globals: placeholder_globals(stack)?,
        table: Table::default(),
        prim: None,
        modules: Vec::new(),
        opened_for_nothing: Vec::new(),
        headers: Vec::new(),
        module: module.map(str::to_string),
        file: FileId(0),
        toks,
        cst,
        resolutions: Vec::new(),
        globs: Vec::new(),
        names_of_the_header: Vec::new(),
        signatures: Map::default(),
        comments,
        cache_unwritten: None,
        caught: Vec::new(),
        walked: Vec::new(),
        header_warnings: Vec::new(),
        unused: Vec::new(),
        own_from: [u32::MAX; 3],
        cached_with_natives: Vec::new(),
        last_listed: None,
        meant: None,
        sealed_as: None,
    })
}

/// A whole library checked in ONE session ([`check_library`]): every module elaborated — or loaded
/// from its checked artifact — once, in dependency order, and the session that holds them all.
pub struct LibraryChecked {
    /// one report per module the library holds (and per module an import named that could not be
    /// loaded as one, and per module of a declared DEPENDENCY some import reached — marked by
    /// [`ModuleReport::library`]), dependencies before dependents; a module's verdict on its own is its
    /// report's [`ModuleReport::verdict`], and among the others [`verdicts_among`]'s. Over a cache it has each module
    /// that a check over an empty cache has here, visited or not.
    pub modules: Vec<ModuleReport>,
    /// The reports of the modules that this run loaded and then did not need: a path brought each one in, the edge for that path was dropped, and nothing that was
    /// asked for reaches the module. The usual cause is a refusal in front of the path, so that the check never read it. They count for no verdict. Those that were
    /// opened stay in the kernel's tables, and [`antt_terms::globals::TrustReport::on_trust`] lists the items of those that came from the cache. So whoever compares
    /// that list with the run's modules must look here too. In the order of `modules`.
    pub opened_for_nothing: Vec<ModuleReport>,
    /// files under the library's `src/` that are no module — a name no `import` could write
    /// (`Prim.antt`, a segment with a `.` in it): path and why; the gates refuse them
    pub unusable: Vec<(std::path::PathBuf, String)>,
    pub globals: Globals,
    pub table: Table,
    pub prim: Option<Prim>,
    /// how many modules' source TEXT this run lexed and parsed: every module it elaborated, and any
    /// the library has a sub-module of ([`SourceFacts`]); a warm check that loads everything parses
    /// only the last
    pub sources_parsed: usize,
    /// why some module's record pack could not be put in the cache directory although its check
    /// made or dropped records (the directory and the operating system's error): the first such
    /// failure; a module's ARTIFACT failing likewise is its report's
    /// [`ModuleOrigin::SourceUnwritten`]
    pub packs_unwritten: Option<String>,
    /// by module: the modules that its `use` paths begin with, and those that the paths of its text lead to; those that could be loaded, each once
    pub imports: Imports,
    /// The modules that this run took from the cache, loaded or left unopened, and whose source names a native
    /// extension's module, by a `use` line or a path (the `--@ natives` line of their files, which goes by a module's OWN text; over parts, also each part and lower step's module that reaches one). The run that cached
    /// such a module, or one that rests on it, checked it with native code enabled, and this run has no check of it:
    /// [`antt_terms::globals::TrustReport::native_answers`] says nothing of it.
    pub cached_with_natives: Vec<String>,
    /// `Some` if the check started over, for a reason that [`FirstAttempt::module`] lists (`docs/packaging.md` §4.3a, "Unopened"). Every other field is then the last attempt's.
    pub first_attempt: Option<Box<FirstAttempt>>,
    /// Of a check that was asked to carry ([`CheckOptions::carry`]): the modules of which it wrote a part, by name; or why it
    /// wrote none. `None`: it was not asked, or it stopped before it came to any module.
    pub carried: Option<Result<Vec<String>, String>>,
    /// under [`Own::hands_back`], if `carried` is `Ok`; else empty
    pub handed_back: HandedBack,
    /// for this crate's tests: the way in for what a check that loads by need has left out of the kernel (`crate::by_need`)
    #[cfg(test)]
    pub(crate) loader: Option<crate::by_need::Loader>,
    /// for this crate's tests: how many modules stood in the graph unread
    #[cfg(test)]
    pub(crate) unread: usize,
    /// (those are no parts) and how many parts did
    #[cfg(test)]
    pub(crate) unread_parts: usize,
    /// for this crate's tests: the modules that stood, and did not enter the graph
    #[cfg(test)]
    pub(crate) stood: Vec<String>,
}

/// What is kept of the first attempt of a check that started over ([`LibraryChecked::first_attempt`]). (A check may give up more than one: the later ones' reports and lists follow.)
///
/// The checked files and the records that the first attempt made are removed, so the second makes them again.
/// But where the first took a file from one of [`CheckOptions::cache_below`]'s directories and wrote a
/// refreshed copy, the second reads that copy ([`ModuleReport::checked_file_at`]). By what is kept here a caller can
/// tell such a file, which this call made, from one that lay there before the call.
#[derive(Debug)]
pub struct FirstAttempt {
    /// Its reports, in the order in which it made them: one for each module that it had reported on when it gave up.
    /// (A module that the failed opening itself had loaded still reads as unopened; its items are in `trust`.)
    pub modules: Vec<ModuleReport>,
    /// What its session had admitted by then with no check in this run (`Globals::trust_report`).
    pub trust: antt_terms::globals::TrustReport,
    /// The module on whose account it gave up, by its whole name: its checked file had been left unopened, and could not be loaded when it was wanted; or a
    /// declaration came upon an item of it that had not been loaded; or it closes a cycle that was met late; or it has another file than at an earlier check, or none, though its text is unchanged; or it is the first root, and a lower build step ran during the check.
    pub module: String,
    /// Which of these, in words. [`crate::artifact::Refused::AtLimit`]: the load went over one of this run's limits, which is no fault of the file.
    pub why: crate::artifact::Refused,
    /// `Some`: no file failed to load, and none is at fault. A declaration came upon this kernel item of `module`, by the kernel's name for it, before it had been loaded.
    /// `why` says so in words.
    pub came_upon: Option<String>,
}

impl LibraryChecked {
    /// Of a check that found no module to check.
    pub(super) fn of_nothing(
        stack: antt_terms::StackBudget,
    ) -> Result<LibraryChecked, SessionRefused> {
        let globals = placeholder_globals(stack)?;
        Ok(LibraryChecked::over(globals, Table::default()))
    }

    pub(super) fn over(globals: Globals, table: Table) -> LibraryChecked {
        LibraryChecked {
            modules: Vec::new(),
            opened_for_nothing: Vec::new(),
            unusable: Vec::new(),
            globals,
            table,
            prim: None,
            sources_parsed: 0,
            packs_unwritten: None,
            imports: Imports::default(),
            cached_with_natives: Vec::new(),
            first_attempt: None,
            carried: None,
            handed_back: Default::default(),
            #[cfg(test)]
            loader: None,
            #[cfg(test)]
            unread: 0,
            #[cfg(test)]
            unread_parts: 0,
            #[cfg(test)]
            stood: Vec::new(),
        }
    }

    /// [`Checked::plugins`].
    pub fn plugins(&self) -> Vec<crate::plugin::Behind> {
        crate::plugin::behind(&self.modules)
    }

    /// Every panic that this call caught while it elaborated, and went on from, each with the name of its module, in the order in
    /// which the modules were elaborated ([`ModuleReport::caught`]; [`Checked::all_caught`] says what else is here). Where the
    /// check started over, the first attempt's come first. (A module that it elaborated is elaborated again, so what was caught in it can stand here
    /// twice.) A test that runs antt over texts can fail on it if it is not empty.
    pub fn all_caught(&self) -> Vec<(&str, &crate::report::Caught)> {
        let first = self
            .first_attempt
            .iter()
            .flat_map(|first| first.modules.iter());
        (first.chain(&self.modules))
            .flat_map(|m| m.caught.iter().map(|c| (m.name.as_str(), c)))
            .collect()
    }

    /// Why this check could not write everything it made to its cache directory, if so: the first
    /// module's artifact that could not be written, else the first record pack's.
    pub fn cache_write_failure(&self) -> Option<&str> {
        self.modules
            .iter()
            .find_map(|m| match &m.origin {
                ModuleOrigin::SourceUnwritten(why) => Some(why.as_str()),
                _ => None,
            })
            .or(self.packs_unwritten.as_deref())
    }

    /// As [`Checked::elaboration_from_cache`], over every module that this session read, dependencies' included, in the
    /// order in which it read them. One that was loaded from its checked artifact is listed whether or not it holds a
    /// kernel item.
    pub fn elaboration_from_cache(&self) -> Vec<&str> {
        modules_from_cache(&self.table.built_in_from_cache, &self.modules).collect()
    }
}

impl LibraryChecked {
    /// True exactly where `unusable` is empty, nothing in `modules` is refused or has a hole, and the modules that the check was asked for
    /// declare no axiom and rest on none. A dependency's module that the library's imports reach counts like one of its own, whether or not
    /// anything here uses what is rejected in it ([`Checked::verdict`]). A library has no `verdict()`: for "does it build",
    /// ask `unusable.is_empty() && Verdict::of_file(&[], None, &modules).builds()`.
    pub fn accepted(&self) -> bool {
        self.unusable.is_empty() && Verdict::of_file(&[], None, &self.modules) == Verdict::Accepted
    }

    /// Every axiom of every module that the check reports, its dependencies' too ([`axioms_of`]), whether or not anything rests on it.
    /// It needs no session, and is the same where the check opened nothing.
    pub fn axioms(&self) -> Vec<ListedAxiom> {
        axioms_of(&self.modules)
    }

    /// The axioms that the verdict rests on: [`axioms_rested_on`] of the modules that the check was asked for.
    pub fn axioms_rested_on(&self) -> Vec<RestedOn> {
        axioms_rested_on(self.modules.iter().filter(|m| m.asked_for))
    }

    /// The modules whose [`ModuleReport::library`] is `library` no longer count as asked for: their axioms count only where a module that was asked for
    /// rests on them. What is refused in them still counts.
    pub fn count_by_use(&mut self, library: &str) {
        let of_it = |m: &&mut ModuleReport| m.library.as_deref() == Some(library);
        for m in self.modules.iter_mut().filter(of_it) {
            m.asked_for = false;
            m.not_accepted.clear();
        }
    }

    /// The reports of the library's own modules (not its dependencies').
    pub fn own_modules(&self) -> impl Iterator<Item = &ModuleReport> {
        self.modules.iter().filter(|m| m.library.is_none())
    }

    /// The module named `name` (dotted, its library's name first), if the session holds it.
    pub fn module(&self, name: &str) -> Option<&ModuleReport> {
        self.modules.iter().find(|m| m.name == name)
    }
}

/// Check every module of library `library` of `project` in ONE session (docs/tooling.md "Checking a
/// library"): the modules under its `src/` are the roots of one import graph, each is read, parsed
/// and elaborated exactly once — an import shared by forty modules once, not forty times; a module
/// whose checked artifact is valid is loaded instead ([`CheckOptions::cache`]) — in dependency
/// order, through the same per-module scoping as [`check_with`] (a module sees the
/// prelude and what ITS imports name; a sibling it does not import is in the session and out of
/// its scope). Short of a limit, verdicts are the per-file ones: the same declarations reach the same kernel in an
/// order that respects every module's imports. What may differ from checking each file alone is
/// the kernel's admission order between two modules neither of which imports the other — the
/// conversion checker reads that order only to choose which of two definitions to unfold first,
/// which changes no verdict of the theory. That choice
/// can change a step count by a large factor, so a declaration admitted when its file is checked alone
/// can be refused here with `ResourceLimit`, or the reverse (docs/tooling.md, admission order). Under `record_info` no per-node hover
/// types are gathered (as for a file's imports in [`check_with`]). `Err` only when nothing of the library could be checked.
pub fn check_library(
    project: &crate::project::Project,
    library: usize,
    opts: CheckOptions,
) -> Result<LibraryChecked, LibraryNotChecked> {
    check_library_on(project, library, opts, Road::Alone)
}

/// What [`check_project`] says of one library.
pub struct LibraryPart {
    /// its index in the project
    pub library: usize,
    /// [`LibraryChecked::unusable`]
    pub unusable: Vec<(std::path::PathBuf, String)>,
    /// where in [`ProjectChecked::session`]'s `modules` the reports stand of its own modules and of the modules of other
    /// libraries that those reach through imports, in the session's order: what a check of the library by itself reports
    pub modules: Vec<usize>,
}

/// [`check_project`]'s answer.
pub struct ProjectChecked {
    /// the one session. Every report states its module's library ([`ModuleReport::library`]): none is the session's own.
    /// Its `unusable` is empty: the files that are no modules stand with their libraries ([`LibraryPart::unusable`])
    pub session: LibraryChecked,
    /// the libraries that were checked, in the order given
    pub libraries: Vec<LibraryPart>,
    /// the first library whose files could not be listed, and why. It and those after it were not checked
    pub unlisted: Option<(usize, String)>,
}

/// The libraries `libraries` of `project`, dependencies first, checked in ONE session: one import graph, in which each
/// module is visited, judged, loaded or elaborated once, however many of the libraries reach it. What a module may name
/// goes by its own library's declared dependencies, as in [`check_library`].
pub fn check_project(
    project: &crate::project::Project,
    libraries: &[usize],
    opts: CheckOptions,
) -> Result<ProjectChecked, SessionRefused> {
    check_project_below(project, libraries, None, opts)
}

/// [`check_project`] of the modules in `folder` alone, a real path, with what they reach. The file after which the folder is named counts as in it, as a `Lib.antt` there does.
pub fn check_project_below(
    project: &crate::project::Project,
    libraries: &[usize],
    folder: Option<&std::path::Path>,
    opts: CheckOptions,
) -> Result<ProjectChecked, SessionRefused> {
    let mut resolve = ProjectModules::of_all(project.clone());
    let (mut parts, mut roots, mut unlisted) = (Vec::new(), Vec::new(), None);
    for &library in libraries {
        match library_roots(project, (library, folder), &mut resolve, opts.limits.stack) {
            Ok((own, unusable)) => {
                // (named in full, and made known to the resolver as the modules that they are)
                let mut unusable = unusable;
                for m in own {
                    match resolve.named(m.clone()) {
                        Ok(name) => roots.push(name),
                        // (it is a file's module: `library_roots` listed a folder)
                        Err(why) => {
                            unusable.extend(project.path_of(&m).map(|path| (path, why.words())));
                        }
                    }
                }
                parts.push(LibraryPart {
                    library,
                    unusable,
                    modules: Vec::new(),
                });
            }
            Err(why) => {
                unlisted = Some((library, why));
                break;
            }
        }
    }
    let mut session = match roots.is_empty() {
        true => LibraryChecked::of_nothing(opts.limits.stack)?,
        false => resolve.check(&roots, opts, Road::Alone)?,
    };
    // a root that never became a report has its file's path and its library all the same
    for m in &mut session.modules {
        let of = resolve.module(&m.name);
        m.library
            .get_or_insert_with(|| project.libraries[of.library].name.clone());
        m.path = m.path.take().or_else(|| project.path_of(&of));
    }
    // what each library's own modules reach
    let place: Map<&str, usize> = (session.modules.iter().enumerate())
        .map(|(at, m)| (&m.name[..], at))
        .collect();
    // (Each library's own modules are found in one pass over the reports. One table of marks serves every library: a
    // mark is the turn of the library that reached the module last. So a library costs what it reaches, and no more.)
    let mut own: Map<&str, Vec<usize>> = Map::default();
    for (at, m) in session.modules.iter().enumerate() {
        if let Some(library) = &m.library {
            own.entry(&library[..]).or_default().push(at);
        }
    }
    let mut reached_at = vec![usize::MAX; session.modules.len()];
    for (turn, part) in parts.iter_mut().enumerate() {
        let name = &project.libraries[part.library].name;
        let mut todo: Vec<usize> = own.get(&name[..]).cloned().unwrap_or_default();
        let mut reached = Vec::new();
        while let Some(at) = todo.pop() {
            if std::mem::replace(&mut reached_at[at], turn) != turn {
                reached.push(at);
                let imports = session.imports.get(&session.modules[at].name);
                todo.extend(
                    imports
                        .into_iter()
                        .flatten()
                        .filter_map(|i| place.get(&i[..])),
                );
            }
        }
        reached.sort_unstable();
        part.modules = reached;
    }
    Ok(ProjectChecked {
        session,
        libraries: parts,
        unlisted,
    })
}

/// Why nothing of a library could be checked ([`check_library`]). Its `Display` is what `antt check` prints.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum LibraryNotChecked {
    /// Its source root cannot be read or holds what the listing refuses ([`module_files`]: a name that cannot be read
    /// by eye, a symbolic link that leads to no file, something named like a module that is no file): the root, then why.
    Unlisted(String),
    /// The session's term arena could not be reserved: the library's name, and the refusal.
    Refused(String, SessionRefused),
}

impl std::fmt::Display for LibraryNotChecked {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            LibraryNotChecked::Unlisted(why) => f.write_str(why),
            LibraryNotChecked::Refused(library, r) => write!(f, "library `{library}`: {r}"),
        }
    }
}

impl From<LibraryNotChecked> for String {
    fn from(e: LibraryNotChecked) -> String {
        e.to_string()
    }
}

fn check_library_on(
    project: &crate::project::Project,
    library: usize,
    opts: CheckOptions,
    road: Road<'_>,
) -> Result<LibraryChecked, LibraryNotChecked> {
    let lib = &project.libraries[library];
    let mut resolve = ProjectModules::new(project.clone(), library);
    // (the listing and the check see each file in one state)
    _ = resolve.kept().map(|kept| kept.keeps_texts(true));
    let (own, unusable) = library_roots(project, (library, None), &mut resolve, opts.limits.stack)
        .map_err(LibraryNotChecked::Unlisted)?;
    // (Each by its whole name. Named short, a module at the top that is spelled like a library which this one declares would be taken for that library's root, and go unchecked:
    // [`Modules::resolve`].)
    let roots: Vec<String> = own.iter().map(|m| project.name_of(m)).collect();
    // (a refused session is the run's failure, not a module's: `antt` prints it and exits 3)
    let refused = |r: SessionRefused| LibraryNotChecked::Refused(lib.name.clone(), r);
    let mut checked = match roots.is_empty() {
        true => LibraryChecked::of_nothing(opts.limits.stack).map_err(refused)?,
        false => resolve.check(&roots, opts, road).map_err(refused)?,
    };
    // a root that never became a report has its file's path all the same
    for m in &mut checked.modules {
        if m.path.is_none() && m.library.is_none() {
            m.path = project.path_of(&resolve.module(&m.name));
        }
    }
    checked.unusable = unusable;
    Ok(checked)
}

/// The files under a library's `src/` that are no module, each with why.
type Unusable = Vec<(std::path::PathBuf, String)>;

/// Every `.antt` file under the `src/` of the library `library`, or of those the ones in `folder`, sorted: the modules that they are, and the files that are
/// none. `Err`: why the files could not be listed. A library whose modules a plug-in makes gives `Err`: the checks that call
/// this go by files and take no plug-in, and a host asks for such a library's modules by name ([`check_modules`]).
fn library_roots(
    project: &crate::project::Project,
    (library, folder): (usize, Option<&std::path::Path>),
    resolve: &mut ProjectModules,
    stack: antt_terms::StackBudget,
) -> Result<(Vec<crate::project::ModuleRef>, Unusable), String> {
    let lib = &project.libraries[library];
    let src = lib.src().ok_or_else(|| no_plugin_for(&lib.name))?;
    let mut files = module_files(src).map_err(|e| format!("{}: {e}", src.display()))?;
    if let Some(folder) = folder {
        let within = |real: std::path::PathBuf| {
            real.starts_with(folder) || real.with_extension("") == folder
        };
        let real = std::fs::canonicalize(src).map_err(|e| format!("{}: {e}", src.display()))?;
        files.retain(|file| (file.strip_prefix(src)).is_ok_and(|it| within(real.join(it))));
    }
    files.sort();
    let mut roots: Vec<crate::project::ModuleRef> = Vec::new();
    let mut unusable: Unusable = Vec::new();
    // (dropped at the end with the texts that it read: what it saw of the modules' children stays, with the resolver)
    let mut tree = tree::Tree::new(stack);
    let modules = (resolve.project).modules_of(files.iter().map(|p| p.as_path()));
    for (p, module) in files.into_iter().zip(modules) {
        match module {
            Some(m) if m.library == library => match resolve.project.usable_module(&m) {
                // (a file that no `mod` line names is no module)
                Ok(()) => match tree.unlisted(&project.name_of(&m), false, resolve) {
                    Some(why) => unusable.push((p, why)),
                    None => roots.push(m),
                },
                Err(why) => {
                    unusable.push((p, format!("module name `{}` is not usable — {why}", m.name)))
                }
            },
            _ => unusable.push((
                p,
                "lies under the source root but maps to no module of this library".into(),
            )),
        }
    }
    Ok((roots, unusable))
}

/// [`check_library`]'s session, for any resolver: the modules named `roots` and everything they
/// import, each elaborated once, dependencies first. A root `resolve` cannot read is reported as
/// a stopped module, and so is one that no chain of `mod` lines leads to ([`tree`]), so every root is accounted for.
/// If another module's path brings such a root in, it is checked and counts as asked for.
///
/// **Name each root whole over a project**, the library's name first ([`crate::project::Project::name_of`]). A short name is read among the libraries first
/// ([`Modules::resolve`]): `store` for the module `c.store` is the root of a library `store` that `c` declares, and `c.store` then goes unchecked, with no word.
///
/// # Errors
/// If the session's term arena cannot be reserved ([`SessionRefused`]): nothing was checked.
pub fn check_modules(
    roots: &[String],
    resolve: &mut Resolve<'_>,
    opts: CheckOptions,
) -> Result<LibraryChecked, SessionRefused> {
    check_modules_on(roots, resolve, opts, Road::Alone)
}

/// What [`print_modules`] gives.
pub struct Prints {
    /// What a check of the same modules says, but that a named module which a plug-in fills was filled: so its report has its
    /// declarations' reports, and says that its checked file was passed over. Each named module's report is in it
    /// ([`LibraryChecked::module`]).
    pub checked: LibraryChecked,
    /// each named module that its plug-in was asked to fill, with its print, in the order of the modules' names
    pub prints: Vec<(String, crate::print::Printed)>,
}

/// The prints of a session in the making: each module's name and print, and the types that were recorded of its groups.
pub(super) type PrintsSoFar = std::cell::RefCell<Vec<(String, crate::print::Printed, Vec<Info>)>>;

/// For a person who asks to see what a host built: the modules `names`, which plug-ins fill, each as a text of the surface language
/// with what the names in it stand for ([`crate::print`]). Nothing in antt goes by a print, and none is kept.
/// docs/printing-what-was-built.md says what is promised of its bytes (in short: the same print for the same antt commit, options, imports
/// and built module, and a print that the stack cuts short says so; nothing across commits of antt), and where a print reads back, as it is meant to, and where not yet.
///
/// It is [`check_modules`] of `names`, under the same options but that nothing is carried ([`CheckOptions::carry`]), on a road of its
/// own, on this thread alone. What the named modules import is loaded from the cache, or checked and written there, as a check
/// does: by need too, for a caller that wants nothing of the session afterward ([`CheckOptions::session_wanted`]). A named module is FILLED, where a check would load it if its checked file holds: its groups go through the session as in a
/// check, installed from its record pack or elaborated. Its checked file is judged and then left as it is. Its record
/// pack is saved as a check saves it, so a second print over the same directory installs what the first elaborated. As every session does, it
/// clears the folder of carried parts.
///
/// A module one of whose imports is refused has its header for a print, and one whose plug-in stopped has what was submitted until then.
/// The last line of such a print says that the module stopped, [`crate::print::Printed::incomplete`] is set, and the module's report
/// says what stopped it. A named module
/// that is a text has no print, being one, and is checked as ever. A name that is no module has no print: its report says so.
///
/// Under [`CheckOptions::record_info`] the types at the names of the named modules' groups are recorded while the groups are checked, as an
/// editor's session records those of the file that it is asked about, and each print comes with them
/// ([`crate::print::Printed::types`]; [`CheckOptions::whole_types`] bounds them, for each module by itself). What that costs: no record
/// pack is used, so that every group of a named module is elaborated. A declaration that meets a limit while its types are recorded is checked again without, and has none.
///
/// # Errors
/// As [`check_modules`].
pub fn print_modules(
    names: &[String],
    resolve: &mut Resolve<'_>,
    opts: CheckOptions,
) -> Result<Prints, SessionRefused> {
    print_modules_keeping(names, resolve, opts, false)
}

/// [`print_modules`] for a host that wants the texts alone. As each module is filled, antt drops its print's places, which take several times the text's memory,
/// and the types that were recorded. So the prints that come back have neither.
///
/// # Errors
/// As [`check_modules`].
pub fn print_texts(
    names: &[String],
    resolve: &mut Resolve<'_>,
    opts: CheckOptions,
) -> Result<Prints, SessionRefused> {
    print_modules_keeping(names, resolve, opts, true)
}

fn print_modules_keeping(
    names: &[String],
    resolve: &mut Resolve<'_>,
    opts: CheckOptions,
    texts_alone: bool,
) -> Result<Prints, SessionRefused> {
    // (each by its own name, as the modules of the graph are called, if the name as written has one)
    let as_written = !matches!(resolve.project(), Some((_, None)));
    let called: Vec<String> = (names.iter())
        .map(|name| match as_written {
            true => resolve.resolve(None, name).unwrap_or_else(|_| name.clone()),
            false => name.clone(),
        })
        .collect();
    let prints = PrintsSoFar::default();
    let road = Road::Printing {
        modules: &called,
        prints: &prints,
        texts_alone,
    };
    let opts = CheckOptions {
        carry: None,
        types_within: None,
        normal_form_of: None,
        ..opts
    };
    let (stack, whole) = (opts.limits.stack, opts.whole_types);
    let implicits_shown = opts.implicits_shown;
    let mut checked = check_modules_on(names, resolve, opts, road)?;
    checked.table.implicits_shown = implicits_shown;
    // (they were filled in an order that hangs on that of `names`)
    let mut made = prints.into_inner();
    made.sort_by(|a, b| a.0.cmp(&b.0));
    if !texts_alone {
        // (now that the session is over: the names' colors, and the types that were recorded, each at its place)
        let modules = checked.modules.iter().map(|m| (m.file, m.name.as_str()));
        // (a look at a row that was not loaded is ignored, and is no panic)
        checked.table.begin_a_run();
        let items =
            crate::print::Items::new(&checked.globals, &checked.table, modules, stack, whole);
        for (_, print, recorded) in &mut made {
            items.lay_over(print, &std::mem::take(recorded));
        }
        checked.table.end_the_run();
    }
    let prints = made.into_iter().map(|(name, print, _)| (name, print));
    let prints = prints.collect();
    Ok(Prints { checked, prints })
}

pub(super) fn check_modules_on(
    roots: &[String],
    resolve: &mut Resolve<'_>,
    opts: CheckOptions,
    road: Road<'_>,
) -> Result<LibraryChecked, SessionRefused> {
    // (a text is asked for in front of the loop, at its visit, behind the loop and in a later attempt: it is read and hashed once)
    let kept = resolve.kept().map(|kept| kept.keeps_texts(true));
    let checked = in_attempts(roots, resolve, opts, road);
    match checked.as_ref().map(|it| it.globals.seconded()) {
        Ok(Some([n, steps])) => crate::report::say(format_args!(
            "KERNELS agree on {n} checks; the second took {steps} steps"
        )),
        Ok(None) if cfg!(antt_recheck) => {
            crate::report::say(format_args!("KERNELS: nothing was checked twice"))
        }
        _ => {}
    }
    if let (Some(before), Some(kept)) = (kept, resolve.kept()) {
        kept.keeps_texts(before);
    }
    checked
}

fn in_attempts(
    roots: &[String],
    resolve: &mut Resolve<'_>,
    opts: CheckOptions,
    road: Road<'_>,
) -> Result<LibraryChecked, SessionRefused> {
    let wanted = opts.session_wanted;
    let first = check_modules_once(roots, resolve, (opts.clone(), wanted), road, None);
    let mut given_up = match first? {
        Ok(checked) => return Ok(checked),
        Err(given_up) => given_up,
    };
    // A file that was left unopened could not be loaded when it was wanted. So the check starts over, with each module
    // loaded or passed over at its own turn. (The first attempt's session is gone by now.)
    // (Or it met a cycle late, a module ended its turn with another id, a lower step ran, or a row was missed. Then valid files are still left unopened.)
    opts.tell(Event::StartsOver);
    let a_cycle = crate::artifact::Refused::NothingAdmitted(A_CYCLE_MET_LATE.into());
    let mut opts = CheckOptions {
        session_wanted: ![a_cycle, came_out_otherwise(), a_row_was_missed()]
            .contains(&given_up.0.why),
        ..opts
    };
    // (A check over parts cannot load whole. It goes by need again, with all that a module reaches in by its statements, and passes over each file that is refused even so.)
    let mut again = loop {
        match check_modules_once(roots, resolve, (opts.clone(), wanted), road, Some(given_up))? {
            Ok(again) => break again,
            Err(once_more) => given_up = once_more,
        }
        opts.session_wanted = true;
        opts.tell(Event::StartsOver);
    };
    // (what the first attempt wrote, this call wrote)
    let first = again.first_attempt.as_ref().expect("it was handed over");
    let by_the_first: crate::hash::TextSet<String> = (first.modules.iter())
        .filter(|m| m.file_written)
        .map(|m| m.name.clone())
        .collect();
    for m in (again.modules.iter_mut()).chain(&mut again.opened_for_nothing) {
        m.file_written |= by_the_first.contains(&m.name);
    }
    Ok(again)
}

/// Writes the parts that the modules `own` call for ([`CheckOptions::carry`], [`crate::carried`]) into the folder
/// [`below::CARRIED`] of the cache's own directory, in place of whatever lay there, or into `handed_back` ([`Own::hands_back`]). `Ok`: the modules of which a part was
/// written. `Err`: why none is written. `hands`: one for each thread beside this one that may read, hash and write.
#[allow(clippy::too_many_arguments)]
fn write_parts(
    own: &Own,
    graph: &DepGraph,
    modules: &[ModuleReport],
    globals: &Globals,
    table: &Table,
    scope_globals: &GlobalTable,
    resolve: &Resolve<'_>,
    (opts, hands): (&CheckOptions, &mut [crate::carried::Hand]),
    (handed_back, idle): (&mut HandedBack, &[bool]),
) -> Result<Vec<String>, String> {
    let helpers = hands.len();
    let Some(cache) = &opts.cache else {
        return Err("no parts were written: the check has no cache directory".into());
    };
    below::remove_the_parts(&cache.dir)
        .map_err(|e| format!("{}: {e}", cache.dir.join(below::CARRIED).display()))?;
    if opts.allow_holes {
        return Err("no parts are written under --allow-holes".into());
    }
    let shown = graph.shown_above.as_ref().err().map(String::as_str);
    if let Some(why) = graph.below.unread().or(shown) {
        return Err(format!("no parts were written: {why}"));
    }
    // (a module that was opened for nothing is neither own nor carried: a check from nothing may not have met it)
    let is_own = |k: usize| !idle[k] && own.holds(&graph.mods[k].text.name);
    // (the steps above take an own module from its checked file)
    let has_a_file = |m: &ModuleReport| {
        use ModuleOrigin::{SourceCached, SourceCachedInPart};
        matches!(m.origin, SourceCached | SourceCachedInPart)
            || m.origin.taken_from_its_file().is_some()
    };
    // (Nothing is stated of an own module that was refused and has no file, or that has none for standing on such a one. What they did bring is followed like the rest.)
    let reports: crate::hash::TextMap<&str, &ModuleReport> =
        modules.iter().map(|m| (m.name.as_str(), m)).collect();
    let report_of = |k: usize| reports.get(graph.mods[k].text.name.as_str());
    let is_whole =
        |m: &ModuleReport| m.stopped.is_none() && m.decls.iter().all(|d| is_filed(d, false));
    let refused = |k: usize| report_of(k).is_some_and(|m| !is_whole(m));
    let left_out: crate::hash::TextSet<&str> = (modules.iter())
        .filter(|m| own.holds(&m.name) && !has_a_file(m))
        .filter(|m| !matches!(m.origin, ModuleOrigin::SourceUnwritten(_)))
        .filter(|m| {
            (graph.index.get(&m.name)).is_none_or(|&k| {
                let reached = graph.reaches(k).into_iter().enumerate();
                refused(k) || (reached.filter(|(_, it)| *it)).any(|(j, _)| refused(j))
            })
        })
        .map(|m| m.name.as_str())
        .collect();
    // (Why `m` has no file: the reports come after those of their imports, so the first at or beneath it that gives a reason is the cause.)
    let why_it_has_none = |m: &ModuleReport| {
        let reached = graph.reaches(*graph.index.get(&m.name)?);
        let beneath = |it: &&ModuleReport| graph.index.get(&it.name).is_some_and(|&j| reached[j]);
        // (what leaves a module no file in part: [`InPart::of`])
        let stops = |e: &&ElabError| {
            e.at_a_limit() || e.blames_antt() || e.cut_short == Some(CutShort::ByALimit)
        };
        let refused = |d: &DeclReport| {
            let found = d.errors.iter().find(stops)?.message.finding();
            let found = crate::message::antt_syntax::clipped(&found, 400);
            let name = crate::names::shown(&d.name);
            Some(format!("`{name}` was not admitted: {found}"))
        };
        (modules.iter().filter(beneath)).find_map(|it| match &it.origin {
            ModuleOrigin::SourceOnly(why) | ModuleOrigin::SourceUnwritten(why) => Some(format!(
                "no checked file could be written for module {}: {}",
                it.name,
                (it.decls.iter().find_map(refused)).unwrap_or_else(|| why.clone())
            )),
            _ => None,
        })
    };
    if let Some(m) = modules
        .iter()
        .find(|m| own.holds(&m.name) && !has_a_file(m) && !left_out.contains(m.name.as_str()))
    {
        let why = why_it_has_none(m);
        let why = why.unwrap_or_else(|| format!("module {} has no checked file", m.name));
        return Err(format!("no parts were written: {why}"));
    }
    // (What a text library's module mentions is not followed: every step is handed that module, and must then be handed what it
    // imports. A lower module under a plug-in's root is what a later step is NOT handed.)
    let under_a_root = |k: usize| {
        let text = &graph.mods[k].text;
        !idle[k] && own.may_carry(&text.name, text.plugin.is_some())
    };
    for k in (0..graph.mods.len()).filter(|&k| !(idle[k] || under_a_root(k) || is_own(k))) {
        if let Some(i) = graph.imports(k).find(|&i| under_a_root(i) && !is_own(i)) {
            return Err(format!(
                "no parts were written: module {}, which every step is handed, imports {}, which lies under a plug-in's root and is not the check's own. A later step would be handed the first and not the second",
                graph.mods[k].text.name, graph.mods[i].text.name
            ));
        }
    }
    let made_here: crate::hash::TextSet<&str> = (modules.iter())
        .filter(|m| has_a_file(m) && m.origin.taken_from_its_file().is_none())
        .map(|m| m.name.as_str())
        .collect();
    // (Each file of the check's own directory that is wanted below is read once, for the modules on its lines, its extensions and its limits. An own module's is read whole, since the
    // steps above will load it; of another the head is enough.)
    let wanted = (graph.mods.iter().enumerate()).map(|(k, m)| {
        let name = m.text.name.as_str();
        let whole = is_own(k) && !left_out.contains(name);
        let kept = graph.heads_for_an_interface.borrow_mut().remove(&k);
        (whole || made_here.contains(name)).then(|| (cache.path_of(name), whole, kept))
    });
    let lower = Vec::from_iter((0..graph.mods.len()).map(|j| !is_own(j) && under_a_root(j)));
    // (a part says which lines above its module are not `pub`)
    for m in (graph.mods.iter().zip(&lower)).filter_map(|(m, lower)| lower.then_some(m)) {
        if let Some(above) = graph.tree.unread_above(&m.text.name) {
            return Err(format!(
                "no parts were written: the `mod` lines of module {above} could not be read, so it is not known who may name module {}. Run this step again with the text of {above} at hand",
                m.text.name
            ));
        }
    }
    let index = &graph.index;
    let read = side_by_side(helpers, wanted.collect(), |wanted| {
        use crate::artifact::{Head, HeadAlone, Header, read_head};
        let (path, whole, kept) = wanted?;
        let told = |h: Head<'_>| {
            let lines = h.imports().iter().chain(h.saw());
            let lines = lines.filter_map(|line| index.get(&line.module).copied());
            let lines = Vec::from_iter(lines.filter(|&j| lower[j]));
            let natives = h.natives().map(<[String]>::to_vec);
            (lines, natives, h.made_under().to_vec())
        };
        let bytes = if whole {
            let anew = || std::io::Error::other("another check has written it anew");
            let is_ours = |it: &Vec<u8>| kept.iter().all(|head| it.starts_with(head));
            std::fs::read(path).and_then(|it| Some(it).filter(is_ours).ok_or_else(anew))
        } else {
            kept.map_or_else(|| read_head(&path), Ok)
        };
        let bytes = bytes.map_err(|e| e.to_string());
        Some(bytes.and_then(|bytes| match whole {
            true => Header::parse(&bytes).map(|h| told(h.head())),
            false => HeadAlone::parse(&bytes).map(|h| told(h.head())),
        }))
    });
    // (a file that cannot be read would hide its extensions from the parts above it)
    for (m, read) in graph.mods.iter().zip(&read) {
        if let Some(Err(e)) = read {
            let name = &m.text.name;
            return Err(format!(
                "module {name} has no checked file in this check's own directory: {e}"
            ));
        }
    }
    // (what an own module's file says that it looked at is read off the file, as the steps above will read it)
    let mut on_the_lines: Vec<usize> = Vec::new();
    for k in (0..graph.mods.len()).filter(|&k| is_own(k)) {
        let name = &graph.mods[k].text.name;
        if left_out.contains(name.as_str()) {
            // (A lower module that an error in a text has stopped brought nothing, and has no part. A stop by a limit or a bug still stops the parts: a step above could not tell it from an error.)
            let refused = |j: usize| {
                matches!(graph.done.get(j), Some(Some(Err(_))))
                    && graph.mods[j].stopped_for.get().is_none()
            };
            on_the_lines.extend(graph.imports(k).filter(|&j| lower[j] && !refused(j)));
            continue;
        }
        let Some(Ok((lines, ..))) = &read[k] else {
            unreachable!("read above")
        };
        // (and a module that a row of its table denotes: a load of the file looks that module's table up)
        let table = graph.done.get(k).and_then(|t| t.as_ref()?.as_ref().ok());
        #[expect(
            clippy::disallowed_fields,
            reason = "the cache's own code: it writes what the steps above need in order to load the module's checked file"
        )]
        let denoted = (table.iter().flat_map(|t| t.and_its_blocks()))
            .flat_map(|t| t.modules.iter().map(|row| row.table.home()));
        let denoted = denoted.filter_map(|module| index.get(module).copied());
        on_the_lines.extend(lines.iter().copied().chain(denoted.filter(|&j| lower[j])));
    }
    // (its extensions and its limits: by the file that this run wrote, else by the one that it found)
    let stated_by = |k: usize| {
        let m = &graph.mods[k];
        let written = (read[k].as_ref()).filter(|_| made_here.contains(m.text.name.as_str()));
        match written.and_then(|it| it.as_ref().ok()) {
            Some((_, natives, limits)) => Some((natives.as_deref(), &limits[..])),
            None => (m.artifact.as_ref().map(CachedFile::head))
                .map(|head| (head.natives(), head.made_under())),
        }
    };
    // (most modules reach the extensions that one of their imports reaches, and share its list)
    let mut natives = vec![std::rc::Rc::default(); graph.mods.len()];
    for &k in &graph.order {
        let own = stated_by(k).and_then(|it| it.0).into_iter().flatten();
        let own = own.chain(&graph.mods[k].natives_beneath);
        let below = || graph.imports(k).map(|i| &natives[i]);
        let all = own.chain(below().flat_map(|it| &**it).copied());
        let all: std::collections::BTreeSet<&String> = all.collect();
        let same = below().find(|it| ***it == all).cloned();
        natives[k] = same.unwrap_or_else(|| std::rc::Rc::new(all));
    }
    let home = |k: usize| {
        let m = &graph.mods[k];
        crate::carried::Home {
            kernel: crate::artifact::kernel_id(),
            name: m.text.name.clone(),
            library: (m.text.library.clone())
                .or_else(|| own_library(resolve).map(str::to_string))
                .unwrap_or_default(),
            made_under: match stated_by(k) {
                // (an interface does not go by the runs that filled the cache)
                Some((_, limits))
                    if !(limits.is_empty() || m.bytes_alone.get() || own.interface) =>
                {
                    limits.to_vec()
                }
                _ => vec![m.made_under(opts)],
            },
            natives: natives[k].iter().copied().cloned().collect(),
            not_pub: graph.tree.lines_not_pub(&m.text.name),
            interface: own.interface,
        }
    };
    let is_unfiled = |m: &&ModuleReport| {
        m.stopped.is_some()
            || matches!(m.origin, ModuleOrigin::SourceOnly(_))
                && !m.decls.iter().all(|d| is_filed(d, false))
    };
    let is_in = |name: &str, of: &str| {
        (name.strip_prefix(of)).is_some_and(|rest| rest.is_empty() || rest.starts_with('.'))
    };
    let shown_without = |unshown: &[&String]| {
        let kept = (own.shows_if_filed.iter()).filter(|it| !unshown.iter().any(|of| is_in(it, of)));
        let must = graph.shown_through.get("").into_iter().flatten();
        let mut todo = Vec::from_iter(must.chain(kept));
        let mut shown = std::collections::BTreeSet::new();
        while let Some(name) = todo.pop() {
            if let Some(through) = graph.shown_through.get(name)
                && shown.insert(name.as_str())
            {
                todo.extend(through);
            }
        }
        shown
    };
    let mut unshown = Vec::from_iter(
        (own.shows_if_filed.iter()).filter(|it| reports.get(it.as_str()).is_some_and(is_unfiled)),
    );
    // (One that is shown by another way too, or lies above or below a shown one, stays: a later step could take its absence for a slip of the text, which a plug-in may drop.)
    let shown = shown_without(&unshown);
    unshown.retain(|it| !shown.iter().any(|of| is_in(it, of) || is_in(of, it)));
    let shown = shown_without(&unshown);
    let is_shown = |k: usize| unshown.is_empty() || shown.contains(&*graph.mods[k].text.name);
    // (a step above could not tell a stop by a limit or a bug from an error in a text)
    for &k in graph.shown_above.iter().flat_map(|it| it.keys()) {
        if let Some(m) = report_of(k).filter(|_| graph.mods[k].stopped_for.get().is_some())
            && let Some(stop) = m.stopped.as_ref().filter(|_| is_shown(k))
        {
            let why = crate::message::antt_syntax::clipped(&stop.words(), 400);
            return Err(format!(
                "no part of module {} can be written: {why}",
                m.name
            ));
        }
    }
    // (the graph cannot be shared between threads, so what they ask of it is taken out first)
    let of_each = |it: &dyn Fn(usize) -> bool| Vec::from_iter((0..graph.mods.len()).map(it));
    let (is_own, under_a_root) = (of_each(&is_own), of_each(&under_a_root));
    let names = Vec::from_iter(graph.mods.iter().map(|m| m.text.name.as_str()));
    let (above, done, nodes) = (&graph.shown_above, &graph.done, &graph.nodes);
    let (is_shown, contents) = (of_each(&is_shown), &graph.artifact_hash);
    let resting = RestsOn::default();
    let within = Vec::from_iter(graph.mods.iter().enumerate().map(|(k, m)| {
        let root = |it: &String| crate::scope::ModuleExports::seen_whole_from(it, &m.text.name);
        let here = !(m.is_part() || graph.of_a_step(k));
        [own.interface && own.shows.iter().any(root), here]
    }));
    let seen_whole = |k| graph.view_wanted(k) == crate::artifact::Seen::Whole;
    let seen_whole = Vec::from_iter((0..graph.mods.len()).map(seen_whole));
    let told = crate::carried::Told {
        scope_globals,
        modules: graph.mods.len(),
        own: &|k| is_own[k],
        can_be_a_part: &|k| under_a_root[k],
        under_a_root_here: &|k| within[k],
        on_the_lines: &on_the_lines,
        shown: &|k| (above.as_ref().ok()?.get(&k).cloned()).filter(|_| is_shown[k]),
        axioms: &|k| {
            (reports.get(names[k]).into_iter().flat_map(|m| &m.decls))
                .filter(|d| d.status == Status::Axiom)
                .cloned()
                .collect()
        },
        passes: &|(globals, table), k, shown| {
            let node = nodes.of(names[k]);
            let covered = Covered::among(node.iter().flat_map(|node| node.rows()));
            DepGraph::passed_on(shown, covered, (table, globals))
        },
        table_of: &|k| done.get(k)?.as_ref()?.as_ref().ok().cloned(),
        seen_whole: &|k| seen_whole[k],
        axioms_under: &|(globals, table), it| {
            let mut all = resting.axioms_under((globals, table), it);
            all.sort_by_key(|d| {
                crate::artifact::item_name(globals, antt_terms::globals::ItemRef::Def(*d))
            });
            all
        },
        rested_on: &|session, own, passed_on| resting.of_a_module(session, own, passed_on),
        name: &|k| names[k].to_string(),
        content: &|k| {
            let rests_on = reports.get(names[k]).map_or(&[][..], |m| &m.rests_on);
            below::Stated::tie(contents[k].as_deref().unwrap_or_default(), rests_on)
        },
        encode: opts.item_encoder,
    };
    let carrying = crate::carried::Carrying {
        g: globals,
        table,
        told: &told,
    };
    // (The modules under an interface's root that this step has checked, and hands on as parts alone. Where an output that was read has a part of one, the hashes that it states are to be met, so none ends there.)
    let under = |k: &usize| {
        let name = &graph.mods[*k].text.name;
        let root = |root: &String| crate::scope::ModuleExports::seen_whole_from(root, name);
        let here = !(graph.mods[*k].is_part() || graph.of_a_step(*k));
        own.interface && here && lower[*k] && own.shows.iter().any(root)
    };
    let (seen, unread) = match own.interface {
        true => below::names_of_parts(&graph.below),
        false => Default::default(),
    };
    if let Some(what) = unread {
        return Err(format!("no parts were written: {what} could not be read"));
    }
    let unseen = |k: &usize| {
        let name = &*graph.mods[*k].text.name;
        seen.binary_search_by(|it| (*it.0).cmp(name)).is_err()
    };
    let checked = || (0..graph.mods.len()).filter(under);
    (table.rests()).will_end_in(checked().filter(unseen).collect());
    let builds = modules.iter().all(|m| m.verdict().builds());
    let parts = crate::carried::parts(&carrying, &home, hands)?;
    // (a part states, or narrows, the limits and the native extensions that its module's checked file states)
    if let Some(m) = modules
        .iter()
        .find(|m| !has_a_file(m) && parts.iter().any(|(name, _)| *name == m.name))
    {
        let name = &m.name;
        let why = why_it_has_none(m).unwrap_or_else(|| {
            format!("it has no checked file in this check. Hand the check {name}'s checked file from the step that owns it")
        });
        return Err(format!("no part of module {name} can be written: {why}"));
    }
    let written: Vec<String> = parts.iter().map(|(name, _)| name.clone()).collect();
    // (beside the parts, what each own module's items rest on: [`crate::carried`], THE RULE)
    let mut rests = crate::carried::own_rests(&carrying, &home, hands);
    rests.retain(|(name, _)| !left_out.contains(name.as_str()));
    if let Some(met) = table.interfaces().filter(|_| builds) {
        // (and their blocks, whose items are named as those of a child module would be)
        let blocks = table.rests().ended_in().clone();
        _ = (met.checked).set(checked().map(told.name).chain(blocks).collect());
    }
    // The steps above take what lies in this directory for this run's verdict. So of an own module of which nothing is stated no checked file of an earlier run stays,
    // but one that this run left for runs under `--allow-holes`.
    let stated: crate::hash::TextSet<&str> = rests.iter().map(|(name, _)| name.as_str()).collect();
    let holed = |(reached, m): (&bool, &DepModule)| {
        *reached && m.artifact_unusable.as_deref() == Some(crate::artifact::HOLED_FILE)
    };
    let list = |there: bool| there.then(|| below::files_in(&cache.dir)).transpose();
    let here = (cache.dir.try_exists().and_then(list))
        .map_err(|e| format!("{}: {e}", cache.dir.display()))?;
    for (name, path) in here.into_iter().flatten() {
        let over_a_hole = |&k: &usize| (graph.reaches(k).iter().zip(&graph.mods)).any(holed);
        let left = (graph.index.get(&name))
            .filter(|k| !idle[**k] && graph.left_for_other_limits.contains(k));
        if own.holds(&name) && !stated.contains(name.as_str()) && !left.is_some_and(over_a_hole) {
            std::fs::remove_file(&path).map_err(|e| format!("{}: {e}", path.display()))?;
        }
    }
    if own.hands_back {
        *handed_back = HandedBack { parts, rests };
        return Ok(written);
    }
    let files: Vec<_> = (parts.into_iter().map(|(name, it)| (name, ".oantt", it)))
        .chain(rests.into_iter().map(|(name, it)| (name, below::RESTS, it)))
        .collect();
    let mut sum = antt_text::hash::Sha256::new();
    for (name, ending, bytes) in &files {
        for it in [name.as_bytes(), ending.as_bytes(), bytes] {
            sum.bytes(it);
        }
    }
    let put = |(path, bytes): (std::path::PathBuf, Vec<u8>)| {
        (path.parent().map_or(Ok(()), std::fs::create_dir_all))
            .and_then(|()| std::fs::write(&path, bytes))
            .map_err(|e| format!("{}: {e}", path.display()))
    };
    below::put_the_parts(&cache.dir, |dir| {
        let folder = dir.join(below::CARRIED);
        let files = (files.into_iter())
