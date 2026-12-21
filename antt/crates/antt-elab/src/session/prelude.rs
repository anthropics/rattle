













                    "the kernel's `Prim.{spelling}` is missing",
                    &admit.globals,
                    .insert(site, format!("{spelling}{levels} : {ty}"));
                    .signatures
                    // explicit parameters only: no implicit skeleton
                    arena: limits.arena_capacity(),
                    axiom: false,
                    def.level_names.to_vec(),
                    def.ty,
                    determined: Vec::new(),
                    extension: found::as_it_calls_itself(name),
                    format!(" {}", crate::names::braces(level_names.join(" ")))
                    GlobalKind::Con { sort },
                    home: None,
                    instance: false,
                    kernel: KernelRef::Def(id),
                    KernelRef::Con(ConRef { data, con }),
                    kind: GlobalKind::Def,
                    lends: Vec::new(),
                    let why = "the extension lists it as a child module, and ships no module";
                    level_bounds: Default::default(),
                    level_names,
                    limits.stack,
                    module: crate::elab::ModulePrefix::default(),
                    module: found::module(module.name),
                    name: spelling.to_string(),
                    pattern: false,
                    placeholder: false,
                    private: false,
                    Reader::At(&Home::default()),
                    return Err(internal(format!("`{}`: {why}", child.name)));
                    set: Default::default(),
                    site,
                    spelling = crate::names::shown(&spelling)
                    String::new()
                    telescope: Default::default(),
                    unfoldable: false,
                    why,
                "it declares no definition `{op}`",
                &exports,
                &mut admit,
                &prefix,
                (core.map_or("", |it| it.source), module.source),
                (editor, kept.as_deref_mut()),
                )
                ))
                );
                .insert(site, format!("{written}{options}: {}", tactic.summary()));
                .into(),
                .map_err(|limit| internal(antt_text::words::in_words(&limit).to_string()))?;
                .signatures
                admit
                arena: limits.arena_capacity(),
                clippy::disallowed_fields,
                clippy::disallowed_methods,
                cof_exports.names.insert(row.clone());
                crate::matter::internal::Finding::ModuleOfANativeExtensionIsMisnamed {
                earlier,
                enter(&it.name, row, binders(it.formation_ty))
                enter(&it.name, row, it.kinds.len());
                file,
                file: PRIM_FILE,
                fixity: None,
                Global {
                global: g,
                internal(format!(
                let levels = if level_names.is_empty() {
                let row = (
                let row = (GlobalKind::Sort, KernelRef::Sort(SortRef { data, sort }));
                let ty = printed(
                limits.stack,
                module.name,
                module.name.to_string(),
                None => continue,
                Ok(std::sync::Arc::new(whole.clone())),
                op = crate::names::shown(&op)
                own: Default::default(),
                passes: Default::default(),
                placeholder: false,
                public: true,
                reason = "the build's own: the prelude's fixed text, elaborated before any module with the recorder off; a checked file states the build"
                reason = "the prelude's own table, in the making"
                scope,
                scope,
                SessionRefused::Arena(ArenaRefused {
                Some(child) => {
                Span { start: 0, end: 0 },
                span: Span { start: at, end: at },
                spelling: spelling.to_string(),
                unfold: true,
                why: antt_terms::ReserveError::NoRoom,
                why: found::said_of_the_prelude(&m),
                }
                } else {
                })
                },
                },
                };
            "`{}` has a record or a data type so named",
            "`{}`: {why}",
            "a child module's name must be `{}.<name>`, with no further dot",
            "add {key} at the top level of {}, or {flag}",
            "it declares no data type `{}`",
            "its core text has an axiom, a record, a level parameter or a name of another module"
            "no `{n}` of the expected kind",
            "the axiom {axiom} is allowed by name, but nothing here can confirm its text. With plug-ins or a host's steps, it must lie in a folder of files that is at hand with all that it depends on, and the check must have no entry. If nothing uses the axiom, take it off the list of allowed axioms"
            "while `{}` was elaborated an internal check failed, though in the end it was admitted: {}",
            "{flag}, or check this file inside a project whose {} has {key} at its top level",
            "{} is a folder: this kind of check takes a build step's output as an interface only from an archive",
            "{} is an interface, which is taken on trust as a cached file is, and this run is without the cache: run it with the cache",
            "{} is the output of a build step: a check takes that as an interface only if it is given the records of all steps, or writes an interface itself and is told to take them on trust",
            #[expect(
            #[expect(
            &[],
            &mut admit,
            &std::sync::Arc::new(exports.clone()),
            ("", DERIVE_SRC),
            ("Equiv", kp.equiv),
            ("Fiber", kp.fiber),
            ("IsContr", kp.is_contr),
            (DefBody::Sealed, Tm::SubTy(ty, ..)) => (KernelRef::Sealed(d), ty),
            (editor, kept.as_deref_mut()),
            )
            )
            )));
            );
            );
            )]
            )]
            .all(|it| it.starts_with(prefix))
            .bind_native_op(ix, k, def)
            .carrying(Box::new(crate::elab::shown_calls::calls_told())),
            .chain(datas().flat_map(|it| &it.cons).map(|it| &it.name))
            .chain(datas().flat_map(|it| &it.sorts).map(|it| &it.name))
            .cloned(),
            .collect();
            .errors
            .errors
            .filter(|it| it.is_a_steps())
            .find(|g| g.name == n)
            .first()
            .first()
            .into());
            .map(|(_, g)| g)
            .map(|(it, sort)| {
            .map(|g| g.kernel)
            .map(|session| judge.behind(session))
            .map_err(|e| Refusal::of_words(e).message)?;
            .map_err(|why| {
            .map_or(String::new(), |e| e.message.finding());
            .map_or(String::new(), |e| e.message.finding());
            .or_else(|| crate::tactic::ill_optioned(shapes, tactic.options()));
            .rows()
            .table
            .writing_names(crate::names::written)
            // (what is printed over this session is read as surface text)
            // (what only the editor reads, like every written signature)
            _ => (KernelRef::Def(d), def.ty),
            _ => None,
            _ => None,
            _ => return Err(want("coerced")),
            _ => return Err(want("Dec")),
            _ => return Err(want("Id")),
            _ => return Err(want("J")),
            _ => return Err(want("J'")),
            _ => return Err(want("refl")),
            _ => return Err(want("tr")),
            _ => return Err(want("Unit")),
            admit
            builtin_module(
            c.what
            clippy::disallowed_fields,
            clippy::disallowed_fields,
            continue;
            continue; // (a mutual signature's sorts share one declaration, derived once)
            crate::matter::internal::Finding::PreludeFailedToElaborate {
            crate::names::shown(&c.declaration),
            crate::names::shown(&d.name)
            crate::names::shown(&scalar.sort())
            crate::project::PROJECT_FILE
            declared.map(|(declared, _)| admit.signatures.insert(site, declared));
            DERIVE_LIB_FILE,
            DERIVE_MODULE_NAME,
            DERIVE_PREFIX,
            exports.names.insert(crate::scope::Import {
            exports.names.insert(row);
            file.display()
            file: PRIM_FILE,
            fixity: None,
            folder.dir.display()
            format!(
            global: g,
            if editor {
            if joins {
            if let Some(sort) = sorts[it.sort as usize] {
            it.dir.display()
            KernelRef::Sort(s) => Some(s),
            let (file, prefix) = (native_file(ix, k), format!("{}.", module.name));
            let at = past_the_text;
            let core = (ext.children().iter()).find(|it| core_text_of(it) == Some(module.name));
            let declared = declared_as_admitted(&admit.globals, &admit.table, g, stack, None);
            let def = admit.globals.def(id).ok_or_else(|| {
            let earlier = [&native_exports[..], &[parent]].concat();
            let g = admit.table.enter_row(
            let level_names: Vec<String> = def.level_names.iter().map(|l| l.to_string()).collect();
            let options = crate::tactic::options_shown(tactic.options());
            let parent = (
            let site = admit.table.get(g).site;
            let site = Site {
            let spelling = child_spelled(&whole, child.name).map_err(of(child.name))?;
            let table = check(k + 1, *child, &earlier).map_err(of(child.name))?;
            let why = not_enabled((name, ext.requires()), project_file);
            let written = crate::tactic::shapes_shown(shapes, name);
            limits.stack,
            match ext.children().first() {
            n = crate::names::shown(&n)
            native_exports.push((module.name.to_string(), Err(WhyNot::whole(why))));
            own: Default::default(),
            parent.module
            parent.module
            passes: Default::default(),
            past_the_text += 1;
            public: true,
            reason = "the build's own: fixed text, read before any module with the recorder off; a checked file states the build"
            reason = "the prelude's own tables, in the making"
            return Err(internal(format!("the tactic `{name}`: {why}")));
            return Err(of(orphan)("it has a core text, and is no child".into()));
            return Err(PreludeError::Bug(ElabError::of(
            return Err(SessionRefused::Arena(ArenaRefused {
            return Some(String::new());
            return Some(String::new());
            scope,
            Some(KernelRef::Con(c)) => c,
            Some(KernelRef::Def(d)) => d,
            Some(KernelRef::Def(d)) => d,
            Some(KernelRef::Def(d)) => d,
            Some(KernelRef::Def(d)) => d,
            Some(KernelRef::Record(r)) => r,
            Some(KernelRef::Sort(s)) => s,
            Some(KernelRef::Sort(s)) => s,
            Span { start: 0, end: 0 },
            span: Span { start: at, end: at },
            spelling: name.to_string(),
            step.dir.display()
            Tm::Pi(_, _, rest) => Some(rest),
            unfold: true,
            whole.has_the_child(spelling, table.outside());
            || (ext.children().iter().enumerate()).filter(|it| core_text_of(it.1).is_none());
            }
            }
            }
            }
            })
            })
            });
            })?
            })?;
            },
            };
        "it belongs to the native extension `{name}`, which this run has not enabled; to enable it, {remedies}"
        "pass `--allow-native-ext {}` to an `antt` command",
        #[expect(
        #[expect(
        &[],
        &exports,
        &mut admit,
        (!name.contains(['.', '@'])).then(|| rows.push(admit.table.enter_row(scope, row)))?;
        (!plugins.lack(module) && resolve.named_whole(module).is_ok()).then_some(())?;
        ("", AXIOM_SRC),
        (admit.signatures).absorb(declared_signatures(PRIM_SRC, &toks, &cst, PRIM_FILE, false));
        (admit.signatures).absorb(declared_signatures(src, &toks, &cst, file, false));
        (admit.table.native_children).extend(children().map(|(_, child)| child.name));
        (COF_MODULE_NAME.to_string(), Ok(cof_exports.into())),
        (DERIVE_MODULE_NAME.to_string(), Ok(derive_exports)),
        (editor, None),
        (Err(_), Some(BuiltIn { was_used: true, .. })) => open(false),
        (opts.cache_below.iter())
        (prelude(scope, &opts, file, how), kept)
        (read.datas.iter()).try_for_each(|data| derive(scope, admit, *data))?;
        )
        ))
        ))
        ))
        ))
        ))
        ))
        )));
        )));
        )),
        ));
        ));
        ),
        ),
        );
        )]
        )]
        *scope = GlobalTable::default();
        .and_then(|raw| layout::layout(PRIM_SRC, raw))
        .and_then(|raw| layout::layout(src, raw))
        .bind_native_literals(ix, sort)
        .collect()
        .collect();
        .filter(|_| !opts.record_info && crate::artifact::build_is_identified());
        .filter_map(entry)
        .filter_map(|g| match g.kernel {
        .find(|d| d.status != Status::Admitted && !built_in(d))
        .into());
        .into());
        .into());
        .into());
        .into_iter()
        .iter()
        .map(|(_, g)| g)
        .map_err(|e| ElabError::from(e).message.finding())?;
        .map_err(|e| internal(ElabError::from(e).message.finding()))?;
        .map_err(|e| internal(ElabError::from(e).message.finding()))?;
        .map_err(|e| Refusal::of_words(e).message)?;
        .map_err(|m| internal(format!("`{DERIVE_MODULE_NAME}`: {m}")))?;
        .named(module)
        .rows()
        .table
        .with_loaded(std::sync::Arc::new(available));
        // (A child sees all of the module, and so may unfold the operations: it is checked before they are bound, as the module is.)
        // (no `mod` line leads to it now, and an empty entry matches no record)
        // (nor is a record asked in place of a text that lies here and can't be read)
        // allocations changes the point at which a later growing table is refused
        // environment's reasons. Opened here, after the prelude's text is parsed and not before:
        // extensions are the session's from the start. The one step here that can fail for the
        // limit and no less than the usual byte budget (`set_limits` restores the caller's after it); the enabled native
        // limits; the prelude, the elaborator's own fixed text, is elaborated first with no step
        // the file's own session: the user's declarations open their tasks under the caller's
        // under an address-space cap, where this reservation falls among the parser's heap
        ] {
        admit
        admit.decls.truncate(before);
        admit.file,
        admit.table.derived.insert((data.0, d.sort.sort), d);
        admit.table.tell_what_is_derived(scope, derived_for);
        admit.table.warn_of_an_extension(stuck.chain(opened));
        all.join(",")
        axiom_exports: std::sync::Arc::new(axiom_exports),
        AXIOM_FILE,
        AXIOM_MODULE_NAME,
        AXIOM_PREFIX,
        bind_native(&mut admit.globals, ix, ext).map_err(of(module.name))?;
        clippy::disallowed_fields,
        clippy::disallowed_methods,
        clippy::disallowed_methods,
        coerced: match by_name("coerced") {
        cores.retain(|of| children().all(|(_, child)| child.name != *of));
        d.status == Status::Axiom && BUILT_IN_AXIOMS.contains(&&*format!("{prefix}{}", d.name))
        dec: match by_name("Dec") {
        derive(scope, &mut admit, s.data).map_err(internal)?;
        differs.map(|it| it && (is_read || plugins.lack(child)))
        enter(&def.name, (GlobalKind::Def, kernel), binders(ty));
        exports,
        false => Ok(plain),
        false => opts.cache_below.iter().find(lends).map(|it| &it.dir),
        for (it, con) in decl.cons.iter().zip(0..) {
        for (k, child) in children() {
        for (spelling, id) in [
        for g in given {
        globals
        globals: admit.globals,
        Globals::try_with_limits(limits.with_no_step_limit().with_max_bytes(bytes))
        id: match by_name("Id") {
        if !(module.name.starts_with(NATIVE_MODULE_PREFIX) && is_handed_to_every_file(module.name))
        if !natives.contains_ix(ix) {
        if !seen.insert(s.data.0) {
        if !tree.is_named(module, *resolve) {
        if d.errors.iter().any(no_room) {
        if editor {
        if let Some(orphan) = cores.first() {
        if let Some(why) = ill_made {
        if text.is_err() && resolve.project().is_some_and(lies_here) {
        internal(format!(
        it.archive.is_none() && it.may_hold("Prim") && it.dir.join(BuiltIn::FILE).is_file()
        j: match by_name("J") {
        j_sym: match by_name("J'") {
        kept.keep(module, (&admit.globals, &admit.table, scope), made);
        let (ix, ext) = natives.registry().get(name).expect("a registered name");
        let (kernel, ty) = match (&def.body, globals.terms().get(def.ty)) {
        let (tree, resolve) = &mut *reader.borrow_mut();
        let (tree, resolve) = &mut *reader.borrow_mut();
        let _ = below::remove_the_parts(&cache.dir);
        let added = files::added_natives(opts.natives);
        let at = end + 1 + rows.len() as u32;
        let at = past_the_text;
        let before = admit.decls.len();
        let children =
        let children = tables().flat_map(|it| it.modules.iter().map(|row| &row.table));
        let data = decl.id;
        let def = globals.lookup(op).ok_or_else(|| {
        let derived_for = d.sort;
        let differs = tree.has_another_line(child, line, *resolve);
        let finding = crate::matter::scope::Finding::MountOfTheProjectRefused { why };
        let found = builtin_module(
        let found = whole.outside();
        let g = (admit.table).enter_tactic(scope, name, tactic, String::new(), site, home);
        let hash = text.ok().map(|it| it.source_hash());
        let home = if joins { "Prim.Cof." } else { PRIM_PREFIX };
        let how = (opts.record_info, kept.as_mut());
        let ill_made = crate::tactic::ill_shaped(shapes)
        let joins = crate::tactic::Former::of(shapes).is_some_and(|it| it.is_a_connective());
        let kp = admit.globals.prelude().clone();
        let lies_here = |(project, _)| looked.a_file_of(module, project) == Some(true);
        let looked = (resolve.kept()).map_or_else(Default::default, |it| it.looked.clone());
        let made = (admit.table.entered_since(first_row), &own, &exports);
        let mut check = |k, module: antt_terms::native::NativeModule, earlier: &[_]| {
        let mut cores: Vec<_> = ext.children().iter().filter_map(core_text_of).collect();
        let mut kept = dir.map(|dir| BuiltIn::open(dir, &added, reads, writes));
        let mut whole = check(0, module, &native_exports).map_err(of(module.name))?;
        let name = whole.strip_prefix(prefix)?;
        let no_room = |e: &ElabError| e.limit == Some(crate::elab::error::Limit::Memory);
        let of = |module: &'static str| move |m| internal(format!("`{module}`: {m}"));
        let open = matches!(admit.table.get(*g).kernel, KernelRef::Def(_));
        let opened = native_walk::opened_outside(&admit.globals, &admit.table, &found, ext);
        let own = crate::artifact::Own::from_up(&admit.globals, first);
        let refused = ElabError::new(ElabErrorKind::Unsupported, Span::default(), said);
        let refused = ElabError::of(Span::default(), finding);
        let row = crate::scope::Import {
        let row = Global::bare(name, row, Site { file, span }, arguments);
        let shapes = tactic.shapes();
        let site = Site {
        let Some(module) = ext.module() else {
        let sorts: Vec<_> = (decl.sorts.iter().zip(0..))
        let span = Span { start: at, end: at };
        let stuck = walks.into_iter().flat_map(|walk| walk.warnings);
        let table = (tables().chain(children).chain([prim])).find(|it| it.module == name)?;
        let tables = || earlier.iter().filter_map(|it| it.1.as_ref().ok());
        let text = resolve.read(module);
        let under = |ty: &_| match globals.terms().get(*ty) {
        let walks = native_walk::may_get_stuck(&admit.globals, ext);
        let why = "a check that takes interfaces can hand on nothing but an interface: have it write one, or nothing";
        let why = "this check has a cache, and a name may mean another module than when the cache was filled: give each library a name of its own, have a resolver of your own say `names_are_fixed`, or run without the cache";
        let why = d
        let why = d
        let why = found::said_by_the_loader(&why);
        let writes = alone && (opts.keeps_records)("Prim", true);
        limits.stack,
        native_exports,
        native_exports.push((module.name.to_string(), Ok(std::sync::Arc::new(found))));
        None => format!(
        opened => opened,
        past_the_text += 1;
        prelude.table.rests().will_be_over(met);
        PreludeError::Bug(ElabError::of(
        PreludeError::Project(refused)
        prim,
        PRIM_FILE,
        reason = "the build's own: the prelude's fixed text, elaborated before any module with the recorder off; a checked file states the build"
        reason = "the build's own: the prelude's fixed text, elaborated before any module with the recorder off; a checked file states the build"
        reason = "the prelude's own table, in the making"
        refl: match by_name("refl") {
        return Err(
        return Err(e.message.finding());
        return Err(ElabError::from(e).message.finding());
        return Err(format!(
        return Err(format!(
        return Err(format!("`{}` has a module so named already", parent.module));
        return Err(format!("`{}`: {why}", crate::names::shown(&d.name)));
        return Err(internal(e.message.finding()));
        return Err(internal(ElabError::from(e).message.finding()));
        return Err(internal(format!(
        return Err(internal(format!(
        return Err(PreludeError::Project(refused));
        return Err(SessionRefused::NotApart(format!(
        return Err(SessionRefused::NotApart(format!(
        return Err(SessionRefused::NotApart(format!(
        return Err(SessionRefused::NotApart(format!(
        return Err(SessionRefused::NotApart(why.into()).into());
        return Err(SessionRefused::NotApart(why.into()).into());
        return Err(SessionRefused::NotApart(words).into());
        return loaded;
        return Ok(());
        rows.last().copied()
        scope,
        scoper.declare_given(*g, open)?;
        signatures: admit.signatures,
        Some(file) => format!(
        Some(std::sync::Arc::new(table.outside()))
        std::iter::successors(under(&ty), under).count()
        std::mem::replace(&mut admit.kernel_prefix, prefix.to_string()),
        std::sync::Arc::new(found.outside())
        table: admit.table,
        Table::default(),
        tr: match by_name("tr") {
        tree::as_listed(module, hash, *resolve)
        true => Err(format!(
        true => Some(&cache.dir),
        unit: match by_name("Unit") {
        writes || !plugins.interfaces().is_empty() || takes_steps && !opts.cache_below.is_empty();
        {
        {
        || !(defs().map(|it| &it.name))
        || datas().any(|it| it.level_params > 0)
        || defs().any(|it| it.level_params > 0 || matches!(it.body, DefBody::Assumed))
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
        })?;
        },
        },
        },
        },
        },
        },
        },
        },
        };
        };
        };
        };
        };
        };
    #[cfg(antt_second_reading)]
    #[expect(
    #[expect(
    #[expect(
    (core, src): (&str, &'static str),
    (crate::elab::forms::prim().into_iter()).chain(crate::tactic::Former::ALL.map(form))
    (editor, mut kept): (bool, Option<&mut BuiltIn>),
    (editor, mut kept): (bool, Option<&mut BuiltIn>),
    (end, prefix): (u32, &str),
    (met.by_texts, met.lists_texts) = (by_texts, lists_texts);
    (name, requires): (&str, &[&str]),
    (opts, entry): (&CheckOptions, Option<&str>),
    )
    )
    );
    );
    );
    );
    )]
    )]
    )]
    .map_err(|m| internal(format!("`{AXIOM_MODULE_NAME}`: {m}")))?
    .outside();
    // (`Prim.Axiom.x` reads through the qualifier `Prim` — a member of a record or sort `Axiom` —
    // (a folder may become a step's output while the check runs)
    // (every file sees the prelude from outside)
    // (only the caller that looks again writes parts, and none are written where holes are allowed)
    // (only the steps that a host lists have checked files)
    // (The built-ins have no report that could hand a list out, so what was caught there is said aloud.
    // (The editor wants the signatures as they are written, so it elaborates.)
    // (the files of a cache hold the prelude's hashes)
    // (what a plug-in makes of a text can depend on more than was read)
    // (what only the editor reads: the module's signatures as written, like any file's)
    // (what only the editor reads: the prelude's signatures as written, like any file's)
    // (Whatever this check writes into its cache directory, the parts that an earlier check left there were made from what lay there
    // `Prim.Axiom` (AXIOM_SRC): elaborated into the same tables under its own kernel prefix, with
    // `Prim.Fiber` (docs/packaging.md §1.1). They have no text in Prim.antt; their sites are
    // All of them are admitted, or this would have ended above)
    // and nothing in the kernel. Their sites follow the builtins'; hover shows how a call is written and what it does.
    // before. So they go first, and a check that carries writes them anew at its end: no new file ever lies beside an old part.)
    // distinct empty spans past its end, and hover shows their printed kernel type.
    // from here on every task is the user's
    // from the module of that name and are NOT open. A failure is the elaborator's bug as above.
    // in every file, shadowed by a file's own declaration of the spelling, always reachable as
    // is known (`Id`, indexed, gets the `Below` trio only; `⊥`, `Dec`, `∥◌∥₁` as any file's)
    // it declared is then bound to the extension
    // its names, importable by spelling
    // itself into every table (docs/kernel/universe.md) — are Prim's exports like the rest: open
    // line — the library rule that refuses such pairs does not run between the built-ins)
    // module's (an artifact lists a module's own globals only) and a loaded module's items may mention it
    // neither need another program that opens a session.
    // the data types of these two texts get their derived definitions too, now that what those name
    // the DERIVATION LIBRARY (prelude/Derive.antt), elaborated right after the prelude in every session, so that its globals precede every
    // The flag is said to be `antt`'s because not every reader of these words has it: `antt lsp` takes no flag, and
    // The KERNEL's builtins — `Prim.Fiber`, `Prim.IsContr`, `Prim.Equiv`, admitted by the kernel
    // the native extensions' modules: an enabled one's is elaborated like `Prim.Axiom`, then its children are, and what
    // the prelude's names in scope as in any file; its declarations are importable by spelling
    // The TACTICS ([`prim_tactics`]) are Prim's exports too, on the same terms: rows with no text in Prim.antt
    // to export a record or data type `Axiom`, one spelling would change meaning with an import
    // while the module is not imported, and through the module once it is: were the prelude ever
    /// `Prim.Derive`, `Prim.Cof`, and one entry per extension of the registry that ships a module, enabled or not
    [DERIVE_MODULE_NAME, COF_MODULE_NAME]
    ];
    admit.file = file;
    admit.file = saved.0;
    admit.globals.set_home(prefix.len());
    admit.globals.set_limits(limits);
    admit.kernel_prefix = saved.1;
    admit.nothing_kept();
    admit.nothing_kept();
    admit.prim = Some(prim);
    admit.table.data_sigs.extend(sigs);
    admit.table.table_made(&exports);
    admit: &mut Elaborating,
    admit: &mut Elaborating,
    admit: &mut Elaborating,
    available.extend(earlier.iter().cloned());
    available: &crate::scope::LoadedModules,
    axioms.retain(|it| absent.iter().any(|module| is_reached(module, &it.1)));
    child: &'c str,
    clippy::disallowed_fields,
    clippy::disallowed_fields,
    clippy::disallowed_methods,
    clippy::disallowed_methods,
    clippy::disallowed_methods,
    clippy::disallowed_methods,
    core: &str,
    data: antt_terms::syntax::DataId,
    debug_assert!(no_axiom);
    earlier: &[NativeModuleEntry],
    ext: antt_terms::native::ExtensionRef,
    file: FileId,
    for (def, d) in defs().zip(read.admitted.iter().copied()) {
    for (k, op) in scalar.ops().iter().enumerate() {
    for (name, tactic) in prim_tactics() {
    for d in admit.derived_by_the_core(data)? {
    for decl in datas() {
    for g in &given {
    for name in natives.registry().names() {
    for s in sorts {
    format!(
    globals
    globals: &mut Globals,
    if !read.records.is_empty()
    if admit.prim.is_some() {
    if editor {
    if editor {
    if let (Some((axiom, _)), None) = (axioms.first(), files_alone) {
    if let Err(e) = filed {
    if let Err(e) = filed {
    if let Some(c) = admit.caught.borrow().first() {
    if let Some(cache) = &opts.cache {
    if let Some(d) = admit.decls.iter().find(|d| d.status != Status::Admitted) {
    if let Some(d) = admit.decls[first_decl..]
    if let Some(e) = scoper.errors.first() {
    if let Some(e) = scoper.errors.first() {
    if let Some(folder) = folder {
    if let Some(it) = (plugins.interfaces().first()).filter(|_| opts.cache.is_none()) {
    if let Some(kept) = kept {
    if let Some(loaded) = kept.as_mut().and_then(loaded) {
    if let Some(step) = steps.first().filter(|_| asks && !takes_steps) {
    if let Some(why) = tree::Tree::new(opts.limits.stack).a_mount_is_refused(resolve) {
    if let Some(words) = below::overlap(opts.cache.as_ref(), &opts.cache_below) {
    if opts.cache.is_some() && !resolve.names_are_fixed() {
    if over_interfaces && !writes && opts.carry.is_some() {
    if over_interfaces {
    if parent.module_named(&plain).is_some() {
    import_prelude(&mut scoper, prim);
    ix: antt_terms::native::ExtIx,
    kept.into_iter().for_each(BuiltIn::write);
    let (limits, natives) = (opts.limits, opts.natives);
    let (mut opts, plugins, looks_again) = (opts.clone(), resolve.plugins(), entry.is_none());
    let (mut rows, file) = (Vec::new(), admit.file);
    let (prelude, kept) = match open(true) {
    let (writes, how) = (opts.writes_an_interface(), &opts.interfaces);
    let _as_ever = crate::second_reading::off();
    let absent = plugins.absent();
    let all = [requires, &[name]].concat();
    let alone = opts.cache_below.is_empty();
    let asks = over_interfaces || matches!(how, Taken::Unlinked);
    let axiom_exports = builtin_module(
    let below = steps.chain(plugins.interfaces());
    let binders = |ty| {
    let built_in = |d: &DeclReport| {
    let by_name = |n: &str| {
    let by_texts = Vec::from_iter(axioms.iter().filter(|_| lent).map(|it| it.1.clone()));
    let bytes = (limits.max_bytes).max(antt_terms::store::Limits::DEFAULT_MAX_BYTES);
    let cache = (opts.cache.as_ref())
    let cst = parse::parse(PRIM_SRC, &toks, limits.stack)
    let cst = parse::parse(src, &toks, stack).map_err(|e| ElabError::from(e).message.finding())?;
    let datas = || read.datas.iter().filter_map(|data| globals.data(*data));
    let defs = || read.admitted.iter().filter_map(|d| globals.def(*d));
    let derive_exports = {
    let differs = &mut |child: &str, line: &_, is_read: bool| {
    let dir = cache.and_then(|cache| match alone {
    let entry = |name: &str| Some((name.to_string(), available.get(name)?.clone()));
    let exports = scoper.module_exports(module.to_string());
    let exports = std::sync::Arc::new(exports);
    let file = project.map(|project| project.file.as_path());
    let filed = scoper.file(&cst.file, &mut admit);
    let filed = scoper.file(&cst.file, admit);
    let files_alone = resolve.project().filter(|_| plugins.is_empty() && !lent);
    let first = [g.defs().len(), g.datas().len(), g.records().len()].map(|n| n as u32);
    let first_decl = admit.decls.len();
    let first_row = admit.table.mark();
    let flag = format!(
    let folder = (steps.iter()).find(|it| takes_steps && !looks_again && it.archive.is_none());
    let form = |(name, form)| (name, std::sync::Arc::new(form) as std::sync::Arc<_>);
    let g = &admit.globals;
    let given = core_rows(scope, admit, core, (src.len() as u32, prefix))?;
    let globals = &admit.globals;
    let hands_on = writes && looks_again && !opts.allow_holes;
    let here = &mut |module: &str| {
    let internal = |m: String| {
    let judge = super::kernel::Chosen::of(opts.kernel, limits, natives).map_err(|said| {
    let key = crate::project::NATIVE_EXTENSIONS;
    let key = format!("\"{key}\": [\"{}\"]", all.join("\", \""));
    let last = (child.strip_prefix(&parent.module)).and_then(|rest| rest.strip_prefix('.'));
    let lends = |it: &&Below| {
    let lent = steps.clone().next().is_some();
    let lists_texts = matches!(files_alone, Some((_, None)));
    let loaded = |it: &mut &mut BuiltIn| it.load((module, [core, src], file), tables, &table_of);
    let met = crate::interface::taken(how, below, (differs, witness));
    let mut admit = Elaborating::over(
    let mut available = crate::scope::LoadedModules::default();
    let mut axioms = how.is_linked().then(reach).unwrap_or_default();
    let mut cof_exports = crate::scope::ModuleExports::of_no_text(COF_MODULE_NAME, PRIM_FILE);
    let mut enter = |whole: &str, row, arguments| {
    let mut exports = scoper.module_exports("Prim".to_string()).outside();
    let mut met = met.map_err(SessionRefused::NotApart)?;
    let mut native_exports = vec![
    let mut open = |reads: bool| {
    let mut past_the_text = PRIM_SRC.len() as u32;
    let mut prelude = prelude?;
    let mut scoper = Scoper::new(PRIM_SRC, &toks, &cst, PRIM_FILE, scope, limits.stack);
    let mut scoper = Scoper::new(src, &toks, &cst, file, scope, stack)
    let mut seen = crate::hash::Set::new();
    let mut session = antt_text::session::Session::on_globals(&mut admit.globals);
    let no_axiom = exports.names.iter().all(|i| i.spelling != "Axiom");
    let opts = opts.over(project).map_err(PreludeError::Project)?;
    let over_interfaces =
    let plain = Unmarked::of(last);
    let prim = Prim {
    let project = resolve.project().map(|(project, _)| project);
    let reach = || (opts.axioms).with_their_reach((resolve.project(), entry), &plugins);
    let read = session.load(core).map_err(|e| e.to_string())?;
    let reader = std::cell::RefCell::new((tree::Tree::new(opts.limits.stack), &mut *resolve));
    let remedies = match project_file {
    let saved = (
    let sigs = (read.datas.iter()).filter_map(|x| Some((*x, session.data_sig(*x)?.clone())));
    let Some(antt_terms::globals::DataName::Sort(sort)) = globals.lookup_data(scalar.sort()) else {
    let Some(last) = last.filter(|last| crate::project::check_module_segment(last).is_ok()) else {
    let Some(scalar) = ext.scalar() else {
    let sorts: Vec<antt_terms::syntax::SortRef> = admit
    let steps = steps.iter().filter(|_| takes_steps);
    let steps = Vec::from_iter(
    let table_of = |name: &str| {
    let tables = (&mut admit.globals, &mut admit.table, &mut *scope);
    let takes_steps = how.is_linked() || hands_on && matches!(how, Taken::Unlinked);
    let toks = token::lex(PRIM_SRC)
    let toks = token::lex(src)
    let want = |n: &str| {
    let witness = crate::interface::Witness { axioms, here };
    match parent.named(last).iter().any(|i| parent.is_namespace(i)) {
    module: &str,
    Ok(())
    Ok(())
    Ok((opts, prelude))
    Ok(exports)
    Ok(Prelude {
    Ok(rows)
    opts.cache_below.extend_from_slice(plugins.interfaces());
    opts: &CheckOptions,
    parent: &crate::scope::ModuleExports,
    prefix: &str,
    prelude.table.folds = opts.folds;
    prelude.table.heads = opts.heads;
    prelude.table.is_asked_under(&opts);
    prelude.table.parts_of_the_goal = opts.parts_of_the_goal.clone();
    prim: &std::sync::Arc<crate::scope::ModuleExports>,
    project_file: Option<&std::path::Path>,
    project_file: Option<&std::path::Path>,
    pub(crate) axiom: std::sync::Arc<crate::scope::ModuleExports>,
    pub(crate) natives: Vec<NativeModuleEntry>,
    pub(crate) prim: std::sync::Arc<crate::scope::ModuleExports>,
    reason = "the build's own table, in the making"
    reason = "the build's own: a native extension's built-in text, elaborated before any module with the recorder off; a checked file states the build and the extensions"
    reason = "the build's own: fixed text, read before any module with the recorder off"
    reason = "the build's own: fixed text, read before any module with the recorder off"
    resolve: &mut Resolve<'_>,
    scope: &mut GlobalTable,
    scope: &mut GlobalTable,
    scope: &mut GlobalTable,
    scope: &mut GlobalTable,
    scope: &mut GlobalTable,
    stack: antt_terms::StackBudget,
    use antt_terms::globals::DefBody;
    use antt_terms::syntax::{ConRef, SortRef, Tm};
    use crate::interface::{Taken, is_reached};
    {
    {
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
    });
    })?;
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
    };
    };
    };
#[expect(
#[expect(
#[expect(
#[expect(
) -> Result<(), String> {
) -> Result<(), String> {
) -> Result<(CheckOptions, Prelude), PreludeError> {
) -> Result<crate::scope::ModuleExports, String> {
) -> Result<Prelude, PreludeError> {
) -> Result<Unmarked<'c>, String> {
) -> Result<Vec<GlobalId>, String> {
) -> String {
) -> Vec<NativeModuleEntry> {
)]
)]
)]
)]
-> impl Iterator<Item = (&'static str, std::sync::Arc<dyn crate::tactic::Tactic>)> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The prelude and the modules of native extensions.
/// [`prelude`] for a session whose modules `resolve` finds, under `opts` with the native extensions of `resolve`'s
/// `entry`: the module whose text the session has in hand, or `""` for a host's entry. `None`: neither, and the caller asks [`crate::interface::Met::have_stayed`] at its end.
/// `prefix`, with explicit arguments alone. The sites are empty, and lie past `end`, the end of the module's text.
/// A native extension's module by name: its exports if the session enables the extension, else
/// Bind extension `ix`'s literals and operations to what its module, just admitted, declared under
/// caller reports it as the elaborator's own bug: the text is fixed). What `core` declares ([`core_rows`]) comes first, and is the module's too.
/// definition of the module's, and not like what has members: the kernel's names for those begin as the names of the child's items would.
/// Derives what spec §6.7 gives the built-in data declaration `data`.
/// Elaborate one built-in module's source (`Prim.Axiom`'s) after the prelude, into the prelude's
/// Elaborate the built-in prelude into fresh kernel and elaborator tables whose scope entries
/// enable it together with those that it `requires`. `project_file`: the checked project's, where the session is over a project.
/// every file), `Prim.Axiom` (imported explicitly) and the native extensions' modules.
/// Every road into a session comes through here, so here the directories below the cache are seen to lie apart from it, and the
/// extension's module: those of the extensions before it); its whole table under `module`. Under `editor` its
/// file's scoper (so a file declaration of the same spelling shadows one). Its declarations are
/// go in `scope`; hand back the tables, the prelude's ids, and its names as imports for the
/// Has the kernel check the core text `core`, and enters a row for each data type, constructor and definition that it names directly under
/// If `kept` has the module, it is loaded instead.
/// not reported as the user's. A failure to elaborate it is the elaborator's bug, reported as
/// Of `available`, the built-in modules that antt's prints name, so that any term may name them.
/// parts that an earlier check left in the cache's own directory are removed.
/// project enabled beside its own ([`natives_of`]). It gives those options back: the session goes by them from here on.
/// project's, for the words with which the module of an extension that is not enabled is refused.
/// scope unqualified and as `Prim.…`; its `use` lines may name the modules of `earlier` (a native
/// signatures as written are added to `admit.signatures`. Any error is returned as text (the
/// such; a session that cannot be opened is the environment's refusal ([`PreludeError`]). `project_file`: the checked
/// tables: kernel names under `prefix`, sites in `file` (no file on disk), the prelude's names in
/// The built-in modules' export sets a session's files may import from: `Prim` (also open in
/// The last segment of `child`, if that can be the whole name of a further child of the native extension's module whose table is `parent`. It may be spelled like a
/// the names the extension gives. An error is the extension's and its module's disagreement.
/// The tactics that `Prim` exports, each under its name there, and the forms that are read as a tactic's call is.
/// why an `import` of it is refused.
/// Why an import of the module of extension `name` is refused where the extension is not enabled, and the two ways to
fn bind_native(
fn builtin_module(
fn child_spelled<'c>(
fn core_rows(
fn derive(
fn not_enabled(
fn prelude(
pub fn prim_tactics()
pub(crate) struct Builtins {
pub(crate) type NativeModuleEntry = (String, crate::scope::Loaded);
pub(super) fn named_with_no_line(
pub(super) fn prelude_over(
use crate::artifact::BuiltIn;
use super::*;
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
