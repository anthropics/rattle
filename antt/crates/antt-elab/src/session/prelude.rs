// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The prelude and the modules of native extensions.

use super::*;
use crate::artifact::BuiltIn;

/// A native extension's module by name: its exports if the session enables the extension, else
/// why an `import` of it is refused.
pub(crate) type NativeModuleEntry = (String, crate::scope::Loaded);

/// The built-in modules' export sets a session's files may import from: `Prim` (also open in
/// every file), `Prim.Axiom` (imported explicitly) and the native extensions' modules.
pub(crate) struct Builtins {
    pub(crate) prim: std::sync::Arc<crate::scope::ModuleExports>,
    pub(crate) axiom: std::sync::Arc<crate::scope::ModuleExports>,
    /// `Prim.Derive`, `Prim.Cof`, and one entry per extension of the registry that ships a module, enabled or not
    pub(crate) natives: Vec<NativeModuleEntry>,
}

/// Of `available`, the built-in modules that antt's prints name, so that any term may name them.
pub(super) fn named_with_no_line(
    available: &crate::scope::LoadedModules,
) -> Vec<NativeModuleEntry> {
    let entry = |name: &str| Some((name.to_string(), available.get(name)?.clone()));
    [DERIVE_MODULE_NAME, COF_MODULE_NAME]
        .into_iter()
        .filter_map(entry)
        .collect()
}

/// The tactics that `Prim` exports, each under its name there, and the forms that are read as a tactic's call is.
pub fn prim_tactics()
-> impl Iterator<Item = (&'static str, std::sync::Arc<dyn crate::tactic::Tactic>)> {
    let form = |(name, form)| (name, std::sync::Arc::new(form) as std::sync::Arc<_>);
    (crate::elab::forms::prim().into_iter()).chain(crate::tactic::Former::ALL.map(form))
}

/// [`prelude`] for a session whose modules `resolve` finds, under `opts` with the native extensions of `resolve`'s
/// project enabled beside its own ([`natives_of`]). It gives those options back: the session goes by them from here on.
/// Every road into a session comes through here, so here the directories below the cache are seen to lie apart from it, and the
/// parts that an earlier check left in the cache's own directory are removed.
/// `entry`: the module whose text the session has in hand, or `""` for a host's entry. `None`: neither, and the caller asks [`crate::interface::Met::have_stayed`] at its end.
pub(super) fn prelude_over(
    scope: &mut GlobalTable,
    (opts, entry): (&CheckOptions, Option<&str>),
    resolve: &mut Resolve<'_>,
) -> Result<(CheckOptions, Prelude), PreludeError> {
    let (mut opts, plugins, looks_again) = (opts.clone(), resolve.plugins(), entry.is_none());
    if opts.cache.is_some() && !resolve.names_are_fixed() {
        let why = "this check has a cache, and a name may mean another module than when the cache was filled: give each library a name of its own, have a resolver of your own say `names_are_fixed`, or run without the cache";
        return Err(SessionRefused::NotApart(why.into()).into());
    }
    use crate::interface::{Taken, is_reached};
    let steps = Vec::from_iter(
        (opts.cache_below.iter())
            .filter(|it| it.is_a_steps())
            .cloned(),
    );
    let (writes, how) = (opts.writes_an_interface(), &opts.interfaces);
    // (only the caller that looks again writes parts, and none are written where holes are allowed)
    let hands_on = writes && looks_again && !opts.allow_holes;
    let takes_steps = how.is_linked() || hands_on && matches!(how, Taken::Unlinked);
    // (a folder may become a step's output while the check runs)
    let over_interfaces =
        writes || !plugins.interfaces().is_empty() || takes_steps && !opts.cache_below.is_empty();
    let asks = over_interfaces || matches!(how, Taken::Unlinked);
    if let Some(step) = steps.first().filter(|_| asks && !takes_steps) {
        return Err(SessionRefused::NotApart(format!(
            "{} is the output of a build step: a check takes that as an interface only if it is given the records of all steps, or writes an interface itself and is told to take them on trust",
            step.dir.display()
        ))
        .into());
    }
    let folder = (steps.iter()).find(|it| takes_steps && !looks_again && it.archive.is_none());
    if let Some(folder) = folder {
        return Err(SessionRefused::NotApart(format!(
            "{} is a folder: this kind of check takes a build step's output as an interface only from an archive",
            folder.dir.display()
        ))
        .into());
    }
    if over_interfaces && !writes && opts.carry.is_some() {
        let why = "a check that takes interfaces can hand on nothing but an interface: have it write one, or nothing";
        return Err(SessionRefused::NotApart(why.into()).into());
    }
    opts.cache_below.extend_from_slice(plugins.interfaces());
    if let Some(words) = below::overlap(opts.cache.as_ref(), &opts.cache_below) {
        return Err(SessionRefused::NotApart(words).into());
    }
    if let Some(it) = (plugins.interfaces().first()).filter(|_| opts.cache.is_none()) {
        return Err(SessionRefused::NotApart(format!(
            "{} is an interface, which is taken on trust as a cached file is, and this run is without the cache: run it with the cache",
            it.dir.display()
        ))
        .into());
    }
    let steps = steps.iter().filter(|_| takes_steps);
    let reach = || (opts.axioms).with_their_reach((resolve.project(), entry), &plugins);
    let mut axioms = how.is_linked().then(reach).unwrap_or_default();
    // (only the steps that a host lists have checked files)
    let lent = steps.clone().next().is_some();
    let by_texts = Vec::from_iter(axioms.iter().filter(|_| lent).map(|it| it.1.clone()));
    let absent = plugins.absent();
    axioms.retain(|it| absent.iter().any(|module| is_reached(module, &it.1)));
    // (what a plug-in makes of a text can depend on more than was read)
    let files_alone = resolve.project().filter(|_| plugins.is_empty() && !lent);
    if let (Some((axiom, _)), None) = (axioms.first(), files_alone) {
        return Err(SessionRefused::NotApart(format!(
            "the axiom {axiom} is allowed by name, but nothing here can confirm its text. With plug-ins or a host's steps, it must lie in a folder of files that is at hand with all that it depends on, and the check must have no entry. If nothing uses the axiom, take it off the list of allowed axioms"
        ))
        .into());
    }
    let lists_texts = matches!(files_alone, Some((_, None)));
    let reader = std::cell::RefCell::new((tree::Tree::new(opts.limits.stack), &mut *resolve));
    let differs = &mut |child: &str, line: &_, is_read: bool| {
        let (tree, resolve) = &mut *reader.borrow_mut();
        let differs = tree.has_another_line(child, line, *resolve);
        differs.map(|it| it && (is_read || plugins.lack(child)))
    };
    let here = &mut |module: &str| {
        let (tree, resolve) = &mut *reader.borrow_mut();
        (!plugins.lack(module) && resolve.named_whole(module).is_ok()).then_some(())?;
        // (no `mod` line leads to it now, and an empty entry matches no record)
        if !tree.is_named(module, *resolve) {
            return Some(String::new());
        }
        let text = resolve.read(module);
        // (nor is a record asked in place of a text that lies here and can't be read)
        let looked = (resolve.kept()).map_or_else(Default::default, |it| it.looked.clone());
        let lies_here = |(project, _)| looked.a_file_of(module, project) == Some(true);
        if text.is_err() && resolve.project().is_some_and(lies_here) {
            return Some(String::new());
        }
        let hash = text.ok().map(|it| it.source_hash());
        tree::as_listed(module, hash, *resolve)
    };
    let witness = crate::interface::Witness { axioms, here };
    let below = steps.chain(plugins.interfaces());
    let met = crate::interface::taken(how, below, (differs, witness));
    let mut met = met.map_err(SessionRefused::NotApart)?;
    (met.by_texts, met.lists_texts) = (by_texts, lists_texts);
    // (Whatever this check writes into its cache directory, the parts that an earlier check left there were made from what lay there
    // before. So they go first, and a check that carries writes them anew at its end: no new file ever lies beside an old part.)
    if let Some(cache) = &opts.cache {
        let _ = below::remove_the_parts(&cache.dir);
    }
    if let Some(why) = tree::Tree::new(opts.limits.stack).a_mount_is_refused(resolve) {
        let why = found::said_by_the_loader(&why);
        let finding = crate::matter::scope::Finding::MountOfTheProjectRefused { why };
        let refused = ElabError::of(Span::default(), finding);
        return Err(PreludeError::Project(refused));
    }
    let project = resolve.project().map(|(project, _)| project);
    let opts = opts.over(project).map_err(PreludeError::Project)?;
    let file = project.map(|project| project.file.as_path());
    // (the files of a cache hold the prelude's hashes)
    #[cfg(antt_second_reading)]
    let _as_ever = crate::second_reading::off();
    // (The editor wants the signatures as they are written, so it elaborates.)
    let cache = (opts.cache.as_ref())
        .filter(|_| !opts.record_info && crate::artifact::build_is_identified());
    let alone = opts.cache_below.is_empty();
    let lends = |it: &&Below| {
        it.archive.is_none() && it.may_hold("Prim") && it.dir.join(BuiltIn::FILE).is_file()
    };
    let dir = cache.and_then(|cache| match alone {
        true => Some(&cache.dir),
        false => opts.cache_below.iter().find(lends).map(|it| &it.dir),
    });
    let mut open = |reads: bool| {
        let writes = alone && (opts.keeps_records)("Prim", true);
        let added = files::added_natives(opts.natives);
        let mut kept = dir.map(|dir| BuiltIn::open(dir, &added, reads, writes));
        *scope = GlobalTable::default();
        let how = (opts.record_info, kept.as_mut());
        (prelude(scope, &opts, file, how), kept)
    };
    let (prelude, kept) = match open(true) {
        (Err(_), Some(BuiltIn { was_used: true, .. })) => open(false),
        opened => opened,
    };
    let mut prelude = prelude?;
    kept.into_iter().for_each(BuiltIn::write);
    prelude.table.folds = opts.folds;
    prelude.table.heads = opts.heads;
    prelude.table.parts_of_the_goal = opts.parts_of_the_goal.clone();
    prelude.table.is_asked_under(&opts);
    if over_interfaces {
        prelude.table.rests().will_be_over(met);
    }
    Ok((opts, prelude))
}

/// Elaborate the built-in prelude into fresh kernel and elaborator tables whose scope entries
/// go in `scope`; hand back the tables, the prelude's ids, and its names as imports for the
/// file's scoper (so a file declaration of the same spelling shadows one). Its declarations are
/// not reported as the user's. A failure to elaborate it is the elaborator's bug, reported as
/// such; a session that cannot be opened is the environment's refusal ([`PreludeError`]). `project_file`: the checked
/// project's, for the words with which the module of an extension that is not enabled is refused.
fn prelude(
    scope: &mut GlobalTable,
    opts: &CheckOptions,
    project_file: Option<&std::path::Path>,
    (editor, mut kept): (bool, Option<&mut BuiltIn>),
) -> Result<Prelude, PreludeError> {
    let (limits, natives) = (opts.limits, opts.natives);
    let judge = super::kernel::Chosen::of(opts.kernel, limits, natives).map_err(|said| {
        let refused = ElabError::new(ElabErrorKind::Unsupported, Span::default(), said);
        PreludeError::Project(refused)
    })?;
    let internal = |m: String| {
        PreludeError::Bug(ElabError::of(
            Span { start: 0, end: 0 },
            crate::matter::internal::Finding::PreludeFailedToElaborate {
                why: found::said_of_the_prelude(&m),
            },
        ))
    };
    let toks = token::lex(PRIM_SRC)
        .and_then(|raw| layout::layout(PRIM_SRC, raw))
        .map_err(|e| internal(ElabError::from(e).message.finding()))?;
    let cst = parse::parse(PRIM_SRC, &toks, limits.stack)
        .map_err(|e| internal(ElabError::from(e).message.finding()))?;
    let bytes = (limits.max_bytes).max(antt_terms::store::Limits::DEFAULT_MAX_BYTES);
    let mut admit = Elaborating::over(
        PRIM_FILE,
        // the file's own session: the user's declarations open their tasks under the caller's
        // limits; the prelude, the elaborator's own fixed text, is elaborated first with no step
        // limit and no less than the usual byte budget (`set_limits` restores the caller's after it); the enabled native
        // extensions are the session's from the start. The one step here that can fail for the
        // environment's reasons. Opened here, after the prelude's text is parsed and not before:
        // under an address-space cap, where this reservation falls among the parser's heap
        // allocations changes the point at which a later growing table is refused
        Globals::try_with_limits(limits.with_no_step_limit().with_max_bytes(bytes))
            .map(|session| judge.behind(session))
            .map_err(|why| {
                SessionRefused::Arena(ArenaRefused {
                    arena: limits.arena_capacity(),
                    why,
                    placeholder: false,
                })
            })?
            // (what is printed over this session is read as surface text)
            .writing_names(crate::names::written)
            .carrying(Box::new(crate::elab::shown_calls::calls_told())),
        Table::default(),
    );
    let mut scoper = Scoper::new(PRIM_SRC, &toks, &cst, PRIM_FILE, scope, limits.stack);
    let filed = scoper.file(&cst.file, &mut admit);
    admit.nothing_kept();
    if let Err(e) = filed {
        return Err(internal(ElabError::from(e).message.finding()));
    }
    if let Some(e) = scoper.errors.first() {
        return Err(internal(e.message.finding()));
    }
    if let Some(d) = admit.decls.iter().find(|d| d.status != Status::Admitted) {
        let no_room = |e: &ElabError| e.limit == Some(crate::elab::error::Limit::Memory);
        if d.errors.iter().any(no_room) {
            return Err(SessionRefused::Arena(ArenaRefused {
                arena: limits.arena_capacity(),
                why: antt_terms::ReserveError::NoRoom,
                placeholder: false,
            })
            .into());
        }
        let why = d
            .errors
            .first()
            .map_or(String::new(), |e| e.message.finding());
        return Err(internal(format!(
            "`{}`: {why}",
            crate::names::shown(&d.name)
        )));
    }
    // (what only the editor reads: the prelude's signatures as written, like any file's)
    if editor {
        (admit.signatures).absorb(declared_signatures(PRIM_SRC, &toks, &cst, PRIM_FILE, false));
    }
    // its names, importable by spelling
    // (every file sees the prelude from outside)
    let mut exports = scoper.module_exports("Prim".to_string()).outside();
    // The KERNEL's builtins — `Prim.Fiber`, `Prim.IsContr`, `Prim.Equiv`, admitted by the kernel
    // itself into every table (docs/kernel/universe.md) — are Prim's exports like the rest: open
    // in every file, shadowed by a file's own declaration of the spelling, always reachable as
    // `Prim.Fiber` (docs/packaging.md §1.1). They have no text in Prim.antt; their sites are
    // distinct empty spans past its end, and hover shows their printed kernel type.
    let mut past_the_text = PRIM_SRC.len() as u32;
    {
        let kp = admit.globals.prelude().clone();
        for (spelling, id) in [
            ("Fiber", kp.fiber),
            ("IsContr", kp.is_contr),
            ("Equiv", kp.equiv),
        ] {
            #[expect(
                clippy::disallowed_methods,
                reason = "the build's own: the prelude's fixed text, elaborated before any module with the recorder off; a checked file states the build"
            )]
            let def = admit.globals.def(id).ok_or_else(|| {
                internal(format!(
                    "the kernel's `Prim.{spelling}` is missing",
                    spelling = crate::names::shown(&spelling)
                ))
            })?;
            past_the_text += 1;
            let at = past_the_text;
            let site = Site {
                file: PRIM_FILE,
                span: Span { start: at, end: at },
            };
            let level_names: Vec<String> = def.level_names.iter().map(|l| l.to_string()).collect();
            // (what only the editor reads, like every written signature)
            if editor {
                let ty = printed(
                    &admit.globals,
                    limits.stack,
                    Reader::At(&Home::default()),
                    def.level_names.to_vec(),
                    def.ty,
                )
                .map_err(|limit| internal(antt_text::words::in_words(&limit).to_string()))?;
                let levels = if level_names.is_empty() {
                    String::new()
                } else {
                    format!(" {}", crate::names::braces(level_names.join(" ")))
                };
                admit
                    .signatures
                    .insert(site, format!("{spelling}{levels} : {ty}"));
            }
            let g = admit.table.enter_row(
                scope,
                Global {
                    name: spelling.to_string(),
                    kind: GlobalKind::Def,
                    site,
                    kernel: KernelRef::Def(id),
                    level_names,
                    level_bounds: Default::default(),
                    // explicit parameters only: no implicit skeleton
                    telescope: Default::default(),
                    determined: Vec::new(),
                    module: crate::elab::ModulePrefix::default(),
                    home: None,
                    set: Default::default(),
                    unfoldable: false,
                    private: false,
                    axiom: false,
                    pattern: false,
                    instance: false,
                    lends: Vec::new(),
                },
            );
            #[expect(
                clippy::disallowed_fields,
                reason = "the prelude's own table, in the making"
            )]
            exports.names.insert(crate::scope::Import {
                own: Default::default(),
                passes: Default::default(),
                spelling: spelling.to_string(),
                global: g,
                fixity: None,
                public: true,
                unfold: true,
            });
        }
    }
    // The TACTICS ([`prim_tactics`]) are Prim's exports too, on the same terms: rows with no text in Prim.antt
    // and nothing in the kernel. Their sites follow the builtins'; hover shows how a call is written and what it does.
    let mut cof_exports = crate::scope::ModuleExports::of_no_text(COF_MODULE_NAME, PRIM_FILE);
    for (name, tactic) in prim_tactics() {
        let shapes = tactic.shapes();
        let ill_made = crate::tactic::ill_shaped(shapes)
            .or_else(|| crate::tactic::ill_optioned(shapes, tactic.options()));
        if let Some(why) = ill_made {
            return Err(internal(format!("the tactic `{name}`: {why}")));
        }
        past_the_text += 1;
        let at = past_the_text;
        let site = Site {
            file: PRIM_FILE,
            span: Span { start: at, end: at },
        };
        if editor {
            let written = crate::tactic::shapes_shown(shapes, name);
            let options = crate::tactic::options_shown(tactic.options());
            admit
                .signatures
                .insert(site, format!("{written}{options}: {}", tactic.summary()));
        }
        let joins = crate::tactic::Former::of(shapes).is_some_and(|it| it.is_a_connective());
        let home = if joins { "Prim.Cof." } else { PRIM_PREFIX };
        let g = (admit.table).enter_tactic(scope, name, tactic, String::new(), site, home);
        let row = crate::scope::Import {
            own: Default::default(),
            passes: Default::default(),
            spelling: name.to_string(),
            global: g,
            fixity: None,
            public: true,
            unfold: true,
        };
        #[expect(
            clippy::disallowed_fields,
            reason = "the prelude's own tables, in the making"
        )]
        {
            if joins {
                cof_exports.names.insert(row.clone());
            }
            exports.names.insert(row);
        }
    }
    #[expect(
        clippy::disallowed_methods,
        reason = "the build's own: the prelude's fixed text, elaborated before any module with the recorder off; a checked file states the build"
    )]
    let by_name = |n: &str| {
        admit
            .table
            .rows()
            .map(|(_, g)| g)
            .find(|g| g.name == n)
            .map(|g| g.kernel)
    };
    let want = |n: &str| {
        internal(format!(
            "no `{n}` of the expected kind",
            n = crate::names::shown(&n)
        ))
    };
    let prim = Prim {
        id: match by_name("Id") {
            Some(KernelRef::Sort(s)) => s,
            _ => return Err(want("Id")),
        },
        refl: match by_name("refl") {
            Some(KernelRef::Con(c)) => c,
            _ => return Err(want("refl")),
        },
        j: match by_name("J") {
            Some(KernelRef::Def(d)) => d,
            _ => return Err(want("J")),
        },
        j_sym: match by_name("J'") {
            Some(KernelRef::Def(d)) => d,
            _ => return Err(want("J'")),
        },
        tr: match by_name("tr") {
            Some(KernelRef::Def(d)) => d,
            _ => return Err(want("tr")),
        },
        coerced: match by_name("coerced") {
            Some(KernelRef::Def(d)) => d,
            _ => return Err(want("coerced")),
        },
        dec: match by_name("Dec") {
            Some(KernelRef::Sort(s)) => s,
            _ => return Err(want("Dec")),
        },
        unit: match by_name("Unit") {
            Some(KernelRef::Record(r)) => r,
            _ => return Err(want("Unit")),
        },
    };
