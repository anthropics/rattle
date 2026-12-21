




















































































                        .map_or(String::new(), |h| format!("; {h}"))
                        .undeclared_hint(&m)
                        crate::message::OwnScope::of_a_text(src, toks, cst, &given).among(&mounts)
                    "not found in library `{lib}` (no file {}){}",
                    && !(a_root && path.is_file() && self.project.usable_module(&own).is_ok())
                    && let Some(path) = self.project.path_of(&own)
                    ..self.clone()
                    .collect(),
                    .expect("a session for the whole project names every module in full"),
                    .map(|library| *found::library(&library.name))
                    // (whether the host gives the root's children, and whether the name is one of them, the loader knows: [`tree::Tree::no_such_beginning`])
                    at: found.at,
                    crate::matter::resource_limit::Finding::StackRanOutOnAFirstReadingOfAFile,
                    interfaces,
                    let first = import.split('.').next().unwrap_or(import);
                    let given = resolve.children_given(module).unwrap_or_default();
                    let given: Vec<String> = given.into_iter().map(|child| child.name).collect();
                    let library = &self.project.libraries[from].name;
                    let made = || {
                    let text = text(&path, &src);
                    library: from,
                    module: Ok(link.module().clone()),
                    name: import.to_string(),
                    path.display(),
                    return Err(WhyNot::no_such_beginning(first, library, false));
                    return Err(WhyNot::whole(why));
                    return Ok(text);
                    scope.get_or_init(made).spell_refusal(&mut why);
                    self.kept.keep_text(name, &path, &src);
                    self.project
                    Span::at(0),
                    why: None,
                    written: link.written.clone(),
                    };
                "`{}` is no library of this project. List it. If this check was not handed it, list it with no dependencies, and register a plug-in for its root whose `Plugin::at_hand` answers false",
                "not found (no module `{}` in this library)",
                "the libraries' dependencies form a cycle, so no module of a library can be imported until the program that embeds antt drops one of them: {}",
                "would be the second module named `{name}` in this session (libraries `{}` and `{}`) — a library/module name clash the project file's checks should have excluded",
                && !h.source_only()
                && (h.refused().is_empty() || refusals_kept)
                && h.source() == source
                )
                ),
                .chain(&libraries[library].deps))
                .collect(),
                .filter(made_by_a_plugin)
                .filter(|row| row.table.module == name)
                .limited_by(Some(crate::elab::error::Limit::Stack)),
                .map(|(name, text)| (name, text.into()))
                .map(|row| Ok(std::sync::Arc::clone(&row.table))),
                // (whether a plug-in has the module is not known here: the walk down the tree says so)
                // declare wanted that library, and is told how to declare it (docs/packaging.md §2.2). Not a root for
                // strict deps: a first segment that names a library of the project which the importer does not
                // the name is a module at the top, by the `mod` lines: [`tree::Tree::no_such_beginning`].)
                // which the session's own library has a usable file. (Of a module's path the loader first asks whether
                at: found.at,
                check_modules_on(roots, &mut over, opts, road)
                crate::names::written(name)
                cycle.join(" → ")
                ElabError::of(
                Err(e) => format!("{}: {e}", path.display()),
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => format!(
                file: file(),
                file: file(),
                if !a_root {
                if let Some(why) = self.project.undeclared_hint(&own)
                if matches!(why, WhyNot::AtTheTop { .. }) {
                let mut over = ProjectModules {
                let own = crate::project::ModuleRef {
                libraries: (project.libraries.iter())
                library: (self.root)
                library: found::library(&project.libraries[library].name),
                library: None,
                library: None,
                module: module.map_err(|why| why.by(&mounts).words()),
                name.split('.').next().unwrap_or(name)
                name: name.to_string(),
                name: name.to_string(),
                name: name.to_string(),
                new.insert(once.len());
                Ok(name)
                Ok(src) => {
                once.push(path);
                once[*first.get()].after_a_refusal &= path.after_a_refusal;
                out.push(NamedByALine {
                own
                path: None,
                path: path.clone(),
                plugin: None,
                plugin: None,
                project_file: found::file(&project.file),
                self.known.insert(name.clone(), m);
                self.known.insert(name.clone(), m.clone());
                self.project.libraries[k.library].name, self.project.libraries[m.library].name
                src: src.as_str().into(),
                src: std::sync::Arc::clone(src),
                why
                why: module.as_ref().err().cloned(),
                written,
                {
                }
                }
                }
                }
                });
                };
                };
            "`use` needs a project file: module `{}` can only be found through an `{}` in the file's directory or above it (antt's docs/packaging.md §2.2), and none governs this text",
            "this file was not checked, because antt could not settle which modules it needs: it read the file's names {times} times, and each time they led to other modules than the time before"
            && let Some(supplied) = &mut text.plugin
            && supplied.built.take().is_some()
            (look(&path).is_none()).then(|| format!("it has no file ({})", path.display()))
            (None, None) => no_plugin_for(lib),
            (None, Some(path)) => match self.kept.read(&path) {
            (Some(why), _) => why,
            (text.src, text.path) = (std::sync::Arc::clone(src), None);
            )
            ))),
            )),
            )),
            )),
            ..NoModule::of(finding)
            ..ProjectModules::new(project, 0)
            .collect();
            .enumerate()
            .expect("in a session for the whole project every importer has been named");
            .filter(|(_, module)| core_text_of(module).is_none())
            .map(move |(k, module)| (native_file(ix, k), module))
            .map(|&l| libraries[l].name.clone())
            .map_err(|why| WhyNot::NotUsable { why })?;
            .map_err(|words| WhyNot::in_the_words_of_a_resolver(None, words))
            .or(self.root)
            .or_else(|| self.project.module_named(name))
            .unwrap_or_else(|| crate::project::ModuleRef {
            .usable_module(&m)
            // (marked only if each reading of the spelling is: [`crate::scope::PathRead::after_a_refusal`])
            // (the check asks tables for its warnings too)
            // (the module as a text must write it)
            continue;
            crate::names::written(name),
            crate::project::PROJECT_FILE
            crate::report::DeclKind::None,
            cycle,
            e.span,
            Err(e) => Err(ElabError::from(e)),
            Err(NoModule::of(No::ProjectFileCannotBeUsed { file, why }))
            Err(why) => Some(Err(why.clone())),
            false => self.inner.no_module(name),
            false => Vec::new(),
            file: file(),
            file: file(),
            file: file(),
            file: found::file(path),
            format!(
            h.kernel() == crate::artifact::kernel_id()
            headers: tree.read().to_vec(),
            headers: Vec::new(),
            if !out.iter().any(|named| named.written == link.written) {
            if !self.known.contains_key(name) {
            inner,
            interfaces: Default::default(),
            kept.forget();
            kept.forget();
            kept: tree::Kept::default(),
            kept: tree::Kept::for_a_run(),
            known: Map::default(),
            let (file, why) = (file(), found::said_by_the_loader(&why));
            let (name, m) = named.as_ref().map_err(WhyNot::clone)?;
            let module = found.module.map_err(|mut why| {
            let mounts = tree.mod_lines().mounts_for(module, resolve);
            let mut names: Vec<String> = (std::iter::once(&library)
            let named = self.resolve_anew(from_library, import, true);
            let own = self.root.filter(|&root| libraries[root].name == first);
            library: (Some(m.library) != self.root).then(|| lib.clone()),
            library: found::library(&modules.project.libraries[root].name),
            library: found::library(&project.libraries[from.library].name),
            may_begin_with: Map::default(),
            module: found::module(&name),
            module: found::module_spelled(&name, &from.name),
            modules.interfaces = found.unwrap_or_default();
            mounts: Map::default(),
            name: name.to_string(),
            names.dedup();
            names.into()
            names.sort();
            None => check_modules_on(roots, self, opts, road),
            None => crate::artifact::sha256(self.src.as_bytes()),
            None => Err(format!(
            None => Err(format!(
            None => No::FileInNoLibraryOfItsProject {
            None => self.inner.read(name),
            None => stopped.as_ref().map(|_| None),
            None => {
            None => {
            None if scoper.met_a_limit() => Some(Some(
            Ok((name, Box::new(modules)))
            Ok(c) => Ok((t, c)),
            Ok(table) => (table.module_named(&Unmarked::of(child)))
            out.push(NamedByALine {
            own.or_else(|| self.project.library(first))
            path: Some(path.to_path_buf()),
            plugin: None,
            project: crate::project::Indexed::new(project),
            rest.split('.').count() <= 2 && rest.split('.').all(|name| !name.is_empty())
            return Default::default();
            return Err(why);
            return Err(why);
            return Err(WhyNot::whole(cycle.clone()));
            return missed;
            return named.map(|(name, _)| name);
            return None;
            return Ok(name.clone());
            return Ok(text(path, src));
            return Some(no_plugin_for(&self.project.libraries[m.library].name));
            return Some(why);
            return why;
            root: None,
            root: Some(root),
            scoper.header_warnings();
            scoper.import(i.clone());
            scoper.missed()
            self.served.insert(name.to_string());
            served: Default::default(),
            Some((src, path)) => Ok(ModuleText {
            Some(_) => Ok(name),
            Some(interfaces) => {
            Some(k) if *k != m => Err(WhyNot::whole(format!(
            Some(library) => No::PathIsNoModuleName {
            Some(limit) => Some(Some(limit.clone().into())),
            Some(m) => m,
            Some(m) => self.named(m).map_err(|why| why.words()),
            Some(src) => Ok(ModuleText {
            Some(supplied) => supplied.source_hash(&self.src),
            src: std::sync::Arc::clone(src),
            Status::Rejected,
            std::collections::hash_map::Entry::Occupied(first) => {
            std::collections::hash_map::Entry::Vacant(new) => {
            String::new(),
            text.src = self.src.borrow().clone();
            texts: (texts.into_iter())
            true => None,
            true => scoper.unused_leaves(),
            why: Box::new(why),
            why: found::said_by_the_loader(&why),
            why: found::said_by_the_resolver_of_a_host(&why),
            why: found::said_of_the_name_of_a_module(&why),
            why: found::said_of_the_project_file(&why),
            }
            }
            }
            }
            }
            }
            }
            })
            }),
            }),
            });
            });
            },
            },
            },
        "internal error: module `{module}`: its check read `{}` as a path, which an earlier pass over the text had not; this is a bug in antt, not in the file being checked: please report this",
        "internal error: module `{module}`: its check used `{}`, which a `use` line brings and an earlier pass over the text had found unused; this is a bug in antt, not in the file being checked: please report this",
        "the modules of library `{library}` are made by a plug-in, and none is registered for `{library}` here: check this with the program that embeds antt together with that plug-in"
        && !it.mentioned.is_empty()
        && let Some(forgotten) = read.asked_for.pop()
        &mut self,
        &mut self,
        &self,
        (!self.0.contains_key(name)).then(|| Child::among(modules(), name))
        (ahead.iter().map(|path| (path.rooted, path.names.as_str()))).collect();
        (AXIOM_FILE, AXIOM_MODULE_NAME),
        (DERIVE_LIB_FILE, DERIVE_MODULE_NAME),
        (mounts.or_insert_with(|| self.project.mounts_of(library))).clone()
        (name != self.module).then(|| self.inner.mark(name))?
        (PRIM_FILE, PRIM_MODULE_NAME),
        (read.paths).retain(|path| !path.names.starts_with(&format!("{forgotten}.")));
        (self.inner.kept().into_iter()).for_each(|it| it.forget_the_text(self.module));
        (self.interfaces.lack(name)).then(|| "no interface includes it".to_string())
        (self.known.get(name).cloned())
        (self.plugin.as_ref()).is_some_and(|s| s.built.is_some())
        (self.plugin.as_ref()).is_some_and(|s| s.keeps_its_imports)
        ))
        ),
        );
        .and_then(|raw| layout::layout(src, raw))
        .and_then(|t| match parse::parse(src, &t, guests.stack) {
        .children_given(m)
        .cloned()
        .collect()
        .collect()
        .collect()
        .collect()
        .filter(move |m| allow_holes && m.decls.iter().any(DeclReport::stands_in))
        .filter(|(_, public)| !public)
        .filter(|_| !text.is_built() && given_children(&text.name, resolve).is_empty())
        .filter(|child| !plugins.absent().contains(&format!("{m}.{child}")))
        .filter(|child| mounts.child(&format!("{m}.{child}")).is_none())
        .filter(|h| {
        .filter(|name| !(name.is_empty() || name.contains(' ')))
        .filter(|r| noted && r.kind == crate::records::ReadKind::HeaderBrings)
        .filter(|written| written.starts_with(NATIVE_MODULE_PREFIX))
        .filter(|w| w.by == crate::scope::Led::ByName)
        .filter_map(|child| Some((child.clone(), resolve.no_module(&format!("{m}.{child}"))?)))
        .filter_map(|m| (m.file.0 as usize).checked_sub(1))
        .find(|(its, _)| *its == file)
        .find(|module| is_handed_to_every_file(module) || children.contains(module))
        .flatten()
        .into_iter()
        .iter()
        .keeping_its_imports(it.keeps_its_imports)
        .map(|(file, m)| (file, (m.name, m.source)))
        .map(|(link, _)| link.written.clone()))
        .map(|child| child.name))
        .map(|name| AskedOutside::Given(name.to_string(), is(name)))
        .map(|r| OfTheHeader::asked_by(&r.name).1)
        .map(|w| w.module.to_string())
        .map_err(ElabError::from)
        .map_err(|no| no.refusal().message.to_string())
        .map_or("prelude", |(_, m)| m.name)
        .map_or_else(Vec::new, |h| h.unused().to_vec())
        .named(it.module)
        .partition(|(link, ..)| is_builtin_module(&link.written));
        .telling_what_it_brings();
        .with_absent(asked.absent)
        .with_given_children(asked.given_children)
        .with_heads(std::sync::Arc::clone(&it.heads))
        .with_homes(std::sync::Arc::clone(&it.homes))
        .with_libraries(asked.libraries)
        .with_libraries_not_at_hand(asked.not_at_hand)
        .with_loaded(std::sync::Arc::clone(&it.available))
        .with_mentioned(it.mentioned.clone())
        .with_mod_lines(std::sync::Arc::clone(&it.mod_lines))
        .with_mounts(asked.mounts)
        .with_plugins(plugins)
        .with_private_links(private_links(it.begins))
        // (a child that is not at hand comes as parts)
        // (a host's project can have two libraries of one name: the session's own then comes first)
        // (a run sees each file in one state: what was missed stays missing, and a file whose text is kept has been read, so it is there)
        // (As the text writes it. The loader's own key is the module's whole name where the first name is read in the module's own scope.)
        // (crate::project::Project::usable_module) — the same refusal its own check gives it
        // (no project file has one, so it is the host that must fix it)
        // (of what is no module of a library only the children are asked, which are the same for all)
        // (through a copy: an interface may cover a file that is read here)
        // (what is kept is what a module's path names; the roots are few)
        // a module named like a library its own library reaches is no module, wherever reached
        // of a project file are named alike; asserted, not assumed
        // two modules never share a name: a library's name is one segment, and no two libraries
        _ => None,
        _ => return None,
        _ => {}
        absent: absent_children(module, header, resolve),
        admit.decls.push(d.settled());
        all.retain(|link| link.written != found.written);
        asked_for: scoper.sought(),
        AskedOutside::Given(name, was) if is(name) != *was => Some(name),
        AXIOM_FILE => ("Axiom.antt", AXIOM_SRC),
        AXIOM_FILE => return AXIOM_MODULE_NAME,
        BuiltAsTexts {
        clippy::disallowed_fields,
        crate::interface::of((&self.project, &self.kept.looked), how, &mut is_named)
        crate::plugin::Plugins::default()
        crate::project::check_module_name(import)?;
        cut_short: match (stopped.iter().chain(&scoper.errors)).find(at_a_limit) {
        d.errors = vec![e.into()];
        Default::default()
        DERIVE_LIB_FILE => ("Derive.antt", DERIVE_SRC),
        DERIVE_LIB_FILE => return DERIVE_MODULE_NAME,
        ElabError::of(top, (*self.why).clone())
        Err(format!(
        Err(why)
        Err(why) => {
        false
        false
        false => !had_some && !of_a_plugin,
        first_or_last.then(|| "its first child module has come, or its last has gone,".into())
        for link in all {
        format!(
        given_children: given_children(module, resolve),
        HeldTexts { inner, texts }
        how: (&crate::interface::Taken, &[&String]),
        if !but.iter().any(|name| name.canonical() == i.spelling) {
        if !out.iter().any(|named| named.written == written) {
        if admit.reported.contains(&e.span) {
        if from.is_none() {
        if let Err(why) = self.project.usable_module(&m) {
        if let missed @ Some(_) = self.kept.missing(name, false) {
        if let Some((path, src)) = self.kept.text(name) {
        if let Some(cycle) = &self.cycle {
        if let Some(kept) = inner.kept() {
        if let Some(kept) = self.inner.kept() {
        if let Some(named) = self.kept.named(from_library, import) {
        if let Some(src) = self.texts.get(name)
        if let Some(why) = self.kept.missing(name, true) {
        if let Some(why) = self.left_to_an_interface(name) {
        if let why @ Some(_) = self.left_to_an_interface(name) {
        if name == self.module && text.src != *self.src.borrow() {
        if self.kept.text(name).is_some() {
        InHand { inner, module, src }
        inner: &'a mut Resolve<'r>,
        led_into: by_name(scoper.walked()),
        let (file, why) = (file(), found::said_by_the_loader(&why));
        let (mut copy, mut tree) = (None, tree::Tree::new(stack));
        let (parent, child) = name.rsplit_once('.').filter(|_| is_builtin_module(name))?;
        let by_its_name = || {
        let cycle = cycle.or_else(|| project.ill_mounted());
        let cycle = project.dependency_cycle().map(|cycle| {
        let finding = crate::matter::no_module::Finding::HostSaysThatTheFileIsNoModule {
        let finding = No::NoModLinesLeadToTheFile {
        let first = name.split('.').next().unwrap_or(name);
        let found = self.its_interfaces((&opts.interfaces, &writes), opts.limits.stack);
        let from_library = (from.and_then(|s| self.library_of(s)))
        let lib = &self.project.libraries[m.library].name;
        let libraries = &self.project.libraries;
        let libraries = &self.project.libraries;
        let library = library.filter(|_| self.cycle.is_none());
        let library = self.library_of(from).or(self.root).or(Some(0));
        let library = self.library_of(from).or(self.root)?;
        let look = &mut |at: &std::path::Path| self.kept.what_is_at(name, at);
        let look = &mut |at: &std::path::Path| self.kept.what_is_at(name, at);
        let m = match named {
        let m = self.module(name);
        let m = self.module(name);
        let made_by_a_plugin = |&l: &usize| libraries[l].src().is_none();
        let modules = || self.0.sorted().map(|(module, _)| module.as_str());
        let mounts = self.mounts.entry(library);
        let mut all: Vec<_> = found.links().map(|(.., make)| make().0).collect();
        let mut d = DeclReport::new(
        let mut is_named = |it: &str| tree.is_named(it, copy.get_or_insert_with(|| self.clone()));
        let mut text = self.inner.read(name)?;
        let mut text = self.inner.read(name)?;
        let name = self.project.name_of(&m);
        let named = (self.project.resolve(from, import)).map_err(WhyNot::whole)?;
        let named = self.resolve_anew(from_library, import, false);
        let names = self.may_begin_with.entry(library).or_insert_with(|| {
        let path = self.project.path_by(&m, look);
        let shipped = (ext.module().into_iter()).chain(ext.children().iter().copied());
        let Some(library) = library.filter(|_| !self.project.mounts.is_empty()) else {
        let Some(path) = self.project.path_by(&m, look) else {
        let text = (src, file, (parsed.0.clone(), parsed.1.copy_as_parsed()));
        let text = (src, file, parsed);
        let text = |path: &std::path::Path, src: &std::sync::Arc<str>| ModuleText {
        let texts = Map::default();
        let top = Span { start: 0, end: 0 };
        let why = (self.project.no_module_file(&m, look)).or_else(|| {
        let why = match (self.project.no_module_file(&m, look), path) {
        let writes = opts.carry.iter().filter(|it| it.interface);
        let writes = Vec::from_iter(writes.flat_map(|it| &it.shows));
        let written = (path.whole.split('.').take(found.names).collect::<Vec<_>>()).join(".");
        libraries: resolve.may_begin_with(module),
        match &self.plugin {
        match found.map_err(SessionRefused::NotApart)? {
        match handed(parent)? {
        match seen.entry((path.rooted, path.names.clone())) {
        match self.0.get(name) {
        match self.known.get(&name) {
        match self.project.module_named(name) {
        match self.texts.contains_key(name) {
        match self.texts.get(name) {
        missed.first().map_or("", |path| &path.names)
        missed.is_empty() || excused,
        missed: {
        module: &'a str,
        mounts: lines.mounts_for(module, resolve),
        mut inner: Box<Resolve<'r>>,
        name: impl Into<String>,
        named.map(|(name, _)| name)
        NoModule {
        NoModule::of(finding)
        NoModule::of(No::ProjectFileCannotBeUsed {
        None
        None
        None
        None
        None
        None => Ok(()),
        not_at_hand: plugins.absent().iter().filter(named).cloned().collect(),
        Ok((self.named(m.clone())?, m))
        Ok(found) => {
        Ok(import.to_string())
        Ok(name.to_string())
        Ok(text)
        Ok(text)
        opts: CheckOptions,
        passed_over: scoper.has_passed_over(),
        path: Option<std::path::PathBuf>,
        paths: each_once(scoper.paths()),
        PRIM_FILE => ("Prim.antt", PRIM_SRC),
        ProjectModules {
        ProjectModules {
        read.paths.pop();
        read.unused = scoper.used_leaves();
        read_as_asked(text, it, scope_globals, (asked, plugins), stack, fault)
        read_once(text, it, scope_globals, (told.clone(), all), stack, fault)
        reason = "the build's own table: it goes with the build, which every cached file states"
        return Err(NoModule {
        return Err(NoModule::of(match project.library_holding(path) {
        return Err(NoModule::of(No::ModuleHasTwoFiles { file, why }));
        return Err(NoModule::of(No::NoProjectFile { file: file() }));
        return Err(NoModule::of(No::UnusableModuleName {
        return Ok(());
        road: Road<'_>,
        roots: &[String],
        scoper = scoper.passing_over_what_is_known();
        self.inner
        self.inner.children_given(name)
        self.inner.children_given(name)
        self.inner.children_given(name)
        self.inner.kept()
        self.inner.kept()
        self.inner.kept()
        self.inner.may_begin_with(from)
        self.inner.may_begin_with(from)
        self.inner.may_begin_with(from)
        self.inner.mounts(from)
        self.inner.mounts(from)
        self.inner.mounts(from)
        self.inner.named_whole(name)
        self.inner.named_whole(name)
        self.inner.named_whole(name)
        self.inner.names_are_fixed()
        self.inner.names_are_fixed()
        self.inner.names_are_fixed()
        self.inner.no_module(name)
        self.inner.no_module(name)
        self.inner.plugins()
        self.inner.plugins()
        self.inner.plugins()
        self.inner.project()
        self.inner.project()
        self.inner.project()
        self.inner.resolve(from, import)
        self.inner.resolve(from, import)
        self.inner.resolve(from, import)
        self.inner.resolve_or_why(from, import)
        self.inner.resolve_or_why(from, import)
        self.inner.resolve_or_why(from, import)
        self.inner.wants_its_text(name)
        self.inner.wants_its_text(name)
        self.inner.wants_its_text(name)
        self.interfaces.clone()
        self.kept.keep_missing(name, false, &why);
        self.kept.keep_missing(name, true, &why);
        self.kept.keep_named(from_library, import, &named);
        self.known.get(name).map(|m| m.library).or_else(by_its_name)
        self.project
        self.project.names_differ()
        self.project.usable_module(&m)?;
        self.read(name).err()
        self.resolve(from, import)
        self.resolve_or_why(from, import).map_err(|why| why.words())
        self.served.iter().map(String::as_str)
        self.texts.insert(name.into(), (text.into(), path));
        shipped
        Some(&mut self.kept)
        Some((&*self.project, self.root))
        Some(std::sync::Arc::clone(names))
        Some(why)
        Some(why) => Err(why),
        Span::at(0),
        src: &'a std::cell::RefCell<std::sync::Arc<str>>,
        stack: antt_terms::StackBudget,
        stopped.is_none() && !names.unread && scoper.errors.is_empty() && !scoper.has_gone_on();
        text: impl Into<std::sync::Arc<str>>,
        texts: impl IntoIterator<Item = (String, T)>,
        true
        true
        true => had_some,
        unused: match whole {
        used.iter().map(|leaf| (leaf.start, leaf.end)).collect();
        whole,
        wrong.is_none(),
        wrong.map_or("", |leaf| leaf.text(src))
        {
        |e: &&crate::scope::ScopeError| e.kind == crate::scope::ScopeErrorKind::ResourceLimit;
        || (name.strip_prefix(NATIVE_MODULE_PREFIX)).is_some_and(|rest| {
        || name == AXIOM_MODULE_NAME
        || name == COF_MODULE_NAME
        || name == DERIVE_MODULE_NAME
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
        })
        })
        })
        }));
        }));
        });
        });
        });
        })?;
        },
        },
        },
        };
        };
        };
        };
        };
        };
        };
        };
    #[cfg(test)]
    #[cfg(test)]
    #[cfg(test)]
    #[cfg_attr(not(test), expect(unused_mut))]
    #[cfg_attr(not(test), expect(unused_variables))] fault: &TestFault,
    #[expect(
    ((asked, plugins), all): ((walks::OfTheResolver, crate::plugin::Plugins), bool),
    (admit.group_reads.iter().flat_map(|group| &*group.reads))
    (begins
    (begins.iter().map(|(link, _)| &link.written))
    (built_in.into_iter().map(|(written, ..)| (written, true))).collect()
    (file.map(CachedFile::head))
    (header, lines): (&tree::Header, &tree::ModLines),
    (header.mods.iter().map(|child| &child.name))
    (module, excused): (&str, bool),
    (moved.map(|name| format!("its child module `{name}` has come or gone"))).or_else(|| {
    (native_modules(natives).into_iter())
    (native_modules(natives).iter())
    (read, parsed)
    (reports.iter())
    (resolve
    (site.span.end as usize <= text.len()).then_some((name, text))
    (src, file): (&str, FileId),
    (src, file, (toks, cst)): (&str, FileId, (Tokens, Cst)),
    (src, file, parsed): (&str, FileId, &(Tokens, Cst)),
    (stack, interfaces): (antt_terms::StackBudget, &crate::interface::Taken),
    (u32::MAX / 2..=u32::MAX - 4 - antt_terms::native::MAX_EXTENSIONS as u32).contains(&file.0)
    (walked.into_iter())
    )
    )
    ) -> BuiltAsTexts<'r> {
    ) -> InHand<'a, 'r> {
    ) -> Result<LibraryChecked, SessionRefused> {
    ) -> Result<Option<crate::plugin::Plugins>, String> {
    ) {
    );
    );
    )]
    *mentioned = files;
    .chain(native.map(|(file, m)| (file, m.name)))
    .collect()
    .collect()
    .into_iter()
    // (`Modules::read` takes a module's name: a project's resolver panics on a string that can be no module's)
    // (a refusal that names no declaration is told to no admitter: that of a `module _` header over nothing that has a name, say)
    // (made if a refusal says how a path is written in this text)
    ///
    /// ([`Checked::headers`])
    /// ([`crate::carried`]). It is held to no library's declared dependencies. A resolver that goes by libraries learns here which
    /// ([`Kept::forget`]): it may have been asked about these modules when they were built.
    /// ([`tree`]). `None`, the rule: read its header.
    /// ([`WhyNot::InWords`]). A resolver that tells its reasons apart defines this one, and `resolve` by its words. One that wraps another hands both on, or the inner one's
    /// ([`WhyNot::NoSuchBeginning`]); a library that is not a declared dependency, docs/packaging.md §2.2). Where
    /// (`crate::judged`). `None`, the rule: there is none to be had more cheaply than the module, which is then read and hashed.
    /// (shared: in a check of a whole project the same text is handed out again, [`check_project`])
    /// [`check_modules_on`], over the interfaces of the project.
    /// [`crate::interface::of`]
    /// [`crate::interface::of`] the project
    /// [`Modules::resolve`] for a path written in a module of the library `from`; or, if `a_root`, for a root of the session, whose own library is `from`.
    /// [`Modules::resolve`] with the reason as data: what the loader calls. As it stands here it has the words of `resolve` and no more
    /// `Err` says why the import names nothing it may name (not a module name; a first name that is no library's
    /// `Err`: the name begins with no library's name, or is no usable module's.
    /// `from` is `None` for a root of the session: there a first name that is no library's is a module at the top of the
    /// `None`: the session is for the whole project, and every module is named to it in full ([`check_project`])
    /// `texts`: each module's name ([`Prints::prints`] has it) and its text. What `inner` has kept of what it has seen is forgotten
    /// A MARK of the module `name`, had without the module: a string that is another whenever anything that [`Modules::read`] would hand over is another
    /// a node without text.
    /// and read by the methods above, like any others.
    /// by library, made when first asked: [`Modules::may_begin_with`]
    /// by module
    /// by module: its text, and where that lies if it is a file's
    /// dependencies. `None`, as where there is no library: a path may begin with any module's name. It agrees with [`Modules::resolve`], and costs
    /// dependency's module, elaborated here because something imports it. In a session for a whole
    /// does, which is to read its syntax, run its tactics and fill its modules with groups. Its modules are found, named
    /// each header and asks each plug-in once ([`Kept`]). The default, `None`, keeps nothing: each walk reads the headers itself.
    /// from [`Modules::resolve_or_why`]: the loader may ask for the first alone.
    /// host built by hand can have
    /// it belongs to a library
    /// its name ([`Modules::resolve`]'s): dotted, with its library's name as first segment when
    /// Libraries of files are not found by name, because a host may open an entry beside one (`std.Prelude` beside antt's `std`). A host
    /// library the name belongs to, so that from here on the module is what an import would have found: a module of its own library.
    /// likewise: [`Modules::mounts`]
    /// may open one under a plug-in's root too: nothing refuses it, and the name is taken as a claim to be that library's module.
    /// module at the top that is spelled like a declared library is taken for that library's root.
    /// more: it was asked about the modules when they were texts.
    /// native extensions the session enables ([`natives_of`]): under a resolver that answers `None` no file is asked.
    /// nothing that grows with the number of libraries once a library has been asked about. Two modules for which it gives the very same `Arc` must get the same answers
    /// plug-in's library that the name's first segment names. `None`: neither, and the module counts as one of the session's own library.
    /// project ([`check_project`]) no library is the session's own, and every module states its library
    /// read as a file's text is.
    /// reasons come out as words alone.
    /// session's own library, `Data.Vec` for `mathlib.Data.Vec`. The libraries come first: whoever knows a root's library names it whole, or a
    /// start. It is the place at which a check of the file reports the module if it cannot be had
    /// taken for one in which every print read back.
    /// that of a module and, behind a dot, a child that one of its `mod` lines declares.
    /// that project ([`ProjectModules`]: a file read as it is on disk; over it, [`crate::plugin::WithPlugins`]); `None` elsewhere.
    /// the beginning of the `use` path that names the module, as written
    /// The children of the module `name`, where they are given and not read off the `mod` lines of its header
    /// The file's one error, at its top.
    /// The libraries with whose names a path that is written in the module `from` may begin, sorted: the module's own, and those that this declares as
    /// the library it belongs to when that is NOT the session's own (docs/packaging.md §2.2): a
    /// The library whose dependencies the imports of the module `name` are held to: the one this resolver gave the name out for, else the
    /// The module `name` is `text`, which lies at `path` if it is a file's. A second text for a name takes the first one's place.
    /// the module behind each name [`Modules::resolve`] or [`Modules::named_whole`] has given out
    /// The module whose whole name in the session is `name`, which nobody wrote as a path: an import line of a part
    /// the module's name, or why the file cannot name it, in antt's words ([`crate::message::WhyNot::words`] of `why`)
    /// The modules that have been read as texts from here, in the order of their names. So that a run in which none was cannot be
    /// The name of `m`, which an import resolved to or a part's import line names, if it is a usable module.
    /// The name of the module that `import` names if it names one: a beginning of a path from a library's name on, for the module named `from`.
    /// The plug-ins that the host registered for this session ([`crate::plugin::WithPlugins`]): for what only a plug-in
    /// The project and the index of the session's own library in it, when every module is one of a library of
    /// The resolver for a session of the whole of `project`, in which no library is the session's own.
    /// The resolver inside, for a host that goes on to check the modules as they are built. What it has kept is forgotten once
    /// The text of the module `name`, or why it cannot be had. The name is one that [`Modules::resolve`] or [`Modules::named_whole`] returned, or
    /// there is no library — every resolver but [`ProjectModules`] — the name is the written one.
    /// was found for it ([`crate::plugin::PluginModule::built`]). Then the refusal is final: the module is not taken for
    /// What a first name means in the scope of the module that writes it is settled before this is asked ([`tree::Tree::find_all`]).
    /// What a host's own resolver says of the text at `path`.
    /// what else was said of it, when it is a plug-in's ([`crate::plugin`]) or a part
    /// What stands for the module's source in the cache: a hash of its text, and of what else its plug-in said of it.
    /// where a `mod` line is wanting: the headers read on the walk from the library's root toward the file
    /// where it ends, in the first path that begins so: in the token that holds its last segment, from that token's
    /// where it was read from, when it is a file (the editor maps cross-file sites through it)
    /// Where libraries are mounted for the text of the module `from` ([`crate::project::Mount`]). The children are the same whatever `from` is, and are asked for with an empty one.
    /// Where what has been seen of modules' children through this resolver is kept, so that the thread that checks reads
    /// Whether [`Modules::read`] has refused `name` though the module is there: its plug-in has it and does not build it, and no text
    /// Whether its plug-in fills it with groups ([`crate::plugin::PluginModule::built`]): then `src` is for places, and is not
    /// Whether the module that a name means follows from the name and [`Modules::project`] alone, in the same way for all who share a cache. If not, a session with a cache is refused: no cached file says which name led to which module.
    /// whole project ([`check_project`]) has no library of its own. It is also the project whose file says which
    /// why no module of a library can be imported: the libraries' dependencies form a cycle, or a mount is ill made, which a project that a
    /// why the file cannot name it, as data: `Some` exactly where `module` is `Err`
    /// Why the module `name` cannot be had, if it cannot.
    /// Why the module `name` is not read, if an interface stands for it.
    /// With `Some`, a module's name, and its file if it has one, can be had from the project alone, before it is read. A session for the
    [
    ]
    admit: &walks::Left,
    ahead: &[crate::scope::PathRead],
    allow_holes: bool,
    antt_text::show::may_be_its_module(whole)
    asked: walks::OfTheResolver,
    assert!(
    assert!(
    but: &[crate::names::Name],
    child.name.strip_suffix(".core")
    clippy::disallowed_methods,
    crate::project::check_module_name(name).map_err(WhyNot::whole)?;
    cst: &Cst,
    cycle: Option<String>,
    drop(scoper);
    ElabError::internal(
    fault: &TestFault,
    fault: &TestFault,
    file: Option<&CachedFile>,
    FileId(u32::MAX - 4 - (k * antt_terms::native::MAX_EXTENSIONS + ix.index()) as u32)
    fn children_given(&mut self, _name: &str) -> Option<Vec<Child>> {
    fn children_given(&mut self, name: &str) -> Option<Vec<Child>> {
    fn children_given(&mut self, name: &str) -> Option<Vec<Child>> {
    fn children_given(&mut self, name: &str) -> Option<Vec<Child>> {
    fn children_given(&mut self, name: &str) -> Option<Vec<Child>> {
    fn drop(&mut self) {
    fn its_interfaces(
    fn kept(&mut self) -> Option<&mut Kept> {
    fn kept(&mut self) -> Option<&mut Kept> {
    fn kept(&mut self) -> Option<&mut Kept> {
    fn kept(&mut self) -> Option<&mut Kept> {
    fn kept(&mut self) -> Option<&mut Kept> {
    fn left_to_an_interface(&self, name: &str) -> Option<String> {
    fn library_of(&self, name: &str) -> Option<usize> {
    fn mark(&mut self, _name: &str) -> Option<String> {
    fn mark(&mut self, name: &str) -> Option<String> {
    fn may_begin_with(&mut self, _from: &str) -> Option<std::sync::Arc<[String]>> {
    fn may_begin_with(&mut self, from: &str) -> Option<std::sync::Arc<[String]>> {
    fn may_begin_with(&mut self, from: &str) -> Option<std::sync::Arc<[String]>> {
    fn may_begin_with(&mut self, from: &str) -> Option<std::sync::Arc<[String]>> {
    fn may_begin_with(&mut self, from: &str) -> Option<std::sync::Arc<[String]>> {
    fn mounts(&mut self, _from: &str) -> antt_text::show::Mounts {
    fn mounts(&mut self, from: &str) -> antt_text::show::Mounts {
    fn mounts(&mut self, from: &str) -> antt_text::show::Mounts {
    fn mounts(&mut self, from: &str) -> antt_text::show::Mounts {
    fn mounts(&mut self, from: &str) -> antt_text::show::Mounts {
    fn named_whole(&mut self, name: &str) -> Result<String, String> {
    fn named_whole(&mut self, name: &str) -> Result<String, String> {
    fn named_whole(&mut self, name: &str) -> Result<String, String> {
    fn named_whole(&mut self, name: &str) -> Result<String, String> {
    fn named_whole(&mut self, name: &str) -> Result<String, String> {
    fn names_are_fixed(&self) -> bool {
    fn names_are_fixed(&self) -> bool {
    fn names_are_fixed(&self) -> bool {
    fn names_are_fixed(&self) -> bool {
    fn names_are_fixed(&self) -> bool {
    fn names_are_fixed(&self) -> bool {
    fn names_are_fixed(&self) -> bool {
    fn no_module(&mut self, name: &str) -> Option<String> {
    fn no_module(&mut self, name: &str) -> Option<String> {
    fn no_module(&mut self, name: &str) -> Option<String> {
    fn no_module(&mut self, name: &str) -> Option<String> {
    fn no_module(&mut self, name: &str) -> Option<String> {
    fn of(why: crate::matter::no_module::Finding) -> NoModule {
    fn plugins(&self) -> crate::plugin::Plugins {
    fn plugins(&self) -> crate::plugin::Plugins {
    fn plugins(&self) -> crate::plugin::Plugins {
    fn plugins(&self) -> crate::plugin::Plugins {
    fn plugins(&self) -> crate::plugin::Plugins {
    fn project(&self) -> Option<(&crate::project::Project, Option<usize>)> {
    fn project(&self) -> Option<(&crate::project::Project, Option<usize>)> {
    fn project(&self) -> Option<(&crate::project::Project, Option<usize>)> {
    fn project(&self) -> Option<(&crate::project::Project, Option<usize>)> {
    fn project(&self) -> Option<(&crate::project::Project, Option<usize>)> {
    fn read(&mut self, name: &str) -> Result<ModuleText, String> {
    fn read(&mut self, name: &str) -> Result<ModuleText, String> {
    fn read(&mut self, name: &str) -> Result<ModuleText, String> {
    fn read(&mut self, name: &str) -> Result<ModuleText, String> {
    fn read(&mut self, name: &str) -> Result<ModuleText, String> {
    fn read(&mut self, name: &str) -> Result<ModuleText, String> {
    fn read(&mut self, name: &str) -> Result<ModuleText, String>;
    fn resolve(&mut self, _from: Option<&str>, import: &str) -> Result<String, String> {
    fn resolve(&mut self, from: Option<&str>, import: &str) -> Result<String, String> {
    fn resolve(&mut self, from: Option<&str>, import: &str) -> Result<String, String> {
    fn resolve(&mut self, from: Option<&str>, import: &str) -> Result<String, String> {
    fn resolve(&mut self, from: Option<&str>, import: &str) -> Result<String, String> {
    fn resolve_anew(&mut self, from: usize, import: &str, a_root: bool) -> tree::Named {
    fn resolve_or_why(&mut self, from: Option<&str>, import: &str) -> Result<String, WhyNot> {
    fn resolve_or_why(&mut self, from: Option<&str>, import: &str) -> Result<String, WhyNot> {
    fn resolve_or_why(&mut self, from: Option<&str>, import: &str) -> Result<String, WhyNot> {
    fn resolve_or_why(&mut self, from: Option<&str>, import: &str) -> Result<String, WhyNot> {
    fn resolve_or_why(&mut self, from: Option<&str>, import: &str) -> Result<String, WhyNot> {
    fn wants_its_text(&mut self, _name: &str) -> bool {
    fn wants_its_text(&mut self, name: &str) -> bool {
    fn wants_its_text(&mut self, name: &str) -> bool {
    fn wants_its_text(&mut self, name: &str) -> bool {
    for (path, found) in header.paths.iter().zip(all) {
    for e in scoper.errors.drain(..) {
    for i in &prim.names {
    for path in paths {
    format!(
    from: &str,
    given: &[String],
    guests: token::Guests<'_>,
    h: crate::artifact::Head<'_>,
    handed(name).cloned().or_else(|| {
    handed: impl Fn(&str) -> Option<&'l crate::scope::Loaded>,
    header: &tree::Header,
    if !all {
    if (fault.0.as_ref()).is_some_and(|f| f.at == FaultAt::NamesAloneForget)
    if (fault.0.as_ref()).is_some_and(|f| f.at == FaultAt::NamesAloneMiscall) {
    if (fault.0.as_ref()).is_some_and(|f| f.at == FaultAt::NamesAloneWavers)
    if is_builtin_module(name) {
    if let Err(why) = project.usable_module(&from) {
    if let Some(why) = project.has_two_files(&from, &mut |at| looked.at(&name, at)) {
    if let Some(why) = tree.unlisted(&name, false, &mut modules) {
    import_prelude(&mut scoper, it.prim_exports);
    import_prelude_but(scoper, prim, &[]);
    inner: &'a mut Resolve<'r>,
    inner: Box<Resolve<'r>>,
    inner: Box<Resolve<'r>>,
    interfaces: crate::plugin::Plugins,
    is_builtin_module(name) && (name.strip_prefix(NATIVE_MODULE_PREFIX)).is_none_or(one_name)
    it: &Given<'_>,
    it: &Given<'_>,
    it: &Given<'_>,
    it: &Given<'_>,
    it: &Given<'_>,
    kept: tree::Kept,
    known: Map<String, crate::project::ModuleRef>,
    let (built_in, files): (Vec<_>, Vec<_>) = (std::mem::take(mentioned).into_iter())
    let (header, mut tree) = (tree::Header::of_cst(src, toks, cst), tree::Tree::new(stack));
    let (mounts, plugins) = (resolve.mounts(m), resolve.plugins());
    let (name, text) = match site.file {
    let (root, name) = (from.library, project.name_of(&from));
    let ahead: crate::hash::TextSet<(bool, &str)> =
    let all = tree.find_all(&header, module, resolve);
    let asked = asked_of_the_resolver(it.module, (it.header, &it.mod_lines), resolve);
    let asked = asked_of_the_resolver(it.module, (it.header, &it.mod_lines), resolve);
    let at_a_limit =
    let file = || found::file(path);
    let first_or_last = match given.is_empty() {
    let given = given_children(&m.text.name, resolve);
    let had_some = h.asked().contains(&AskedOutside::SomeGiven);
    let how = (stack, &crate::interface::Taken::Mounted);
    let is = |name: &str| (given.iter()).any(|child| Unmarked::of(child).characters() == name);
    let is = |name: &str| (given.iter()).any(|child| Unmarked::of(child).characters() == name);
    let located = crate::project::Project::locate(path);
    let located = located.map_err(|why| {
    let missed = Vec::from_iter(really.extract_if(.., missed));
    let missed = |path: &mut crate::scope::PathRead| !ahead.contains(&(path.rooted, &*path.names));
    let moved = h.asked().iter().find_map(|it| match it {
    let mut modules = ProjectModules::new(project, root);
    let mut names = crate::scope::NamesOnly::new(file);
    let mut once: Vec<crate::scope::PathRead> = Vec::new();
    let mut out: Vec<NamedByALine> = Vec::new();
    let mut read = ByNamesAlone {
    let mut read = |all| {
    let mut scoper = scoper
    let mut scoper = with_what_was_asked(scoper, it, asked, plugins).reading_on();
    let mut seen: crate::hash::TextMap<(bool, String), usize> = Default::default();
    let mut tree = tree::Tree::new(stack);
    let named = |root: &&String| (resolve.resolve(Some(module), root)).is_ok_and(|it| it == **root);
    let native = native_modules(natives).into_iter();
    let noted = !m.is_built() && (m.text.plugin.is_some() || !given.is_empty());
    let of = |(ix, ext): (_, antt_terms::native::ExtensionRef)| {
    let one_name = |rest: &str| !rest.contains('.');
    let parsed = parse_module(src, token::Guests::new(&plugins, stack));
    let plugins = resolve.plugins();
    let plugins = resolve.plugins();
    let read = (parsed.as_ref().ok()).map(|parsed| {
    let rows = scope_globals.len();
    let scope = std::cell::OnceCell::new();
    let scoper = Scoper::new(src, &toks, &cst, file, scope_globals, stack);
    let Some(from) = project.module_of(path) else {
    let Some(project) = located else {
    let stands = read.unused.is_empty() || !read.passed_over || !read.missed.is_empty();
    let stopped = scoper.file(&cst.file, &mut names).err();
    let used: crate::hash::Set<(u32, u32)> =
    let whole =
    let wrong = (unused.iter()).find(|leaf| used.contains(&(leaf.start, leaf.end)));
    located: Located,
    looked: crate::project::Looked,
    m: &DepModule,
    m: &str,
    match file {
    match modules.its_interfaces((interfaces, &[]), stack) {
    match tree::Tree::new(stack).out_of_reach(name, from, resolve) {
    may_begin_with: Map<usize, std::sync::Arc<[String]>>,
    mentioned: &mut Vec<(Link, Span, Result<(), WhyNot>)>,
    missed.is_empty()
    module: &'a str,
    module: &str,
    module: &str,
    modules.kept.looked = looked;
    mounts: Map<usize, antt_text::show::Mounts>,
    name == PRIM_MODULE_NAME
    name: &str,
    name: &str,
    natives.iter().flat_map(of).collect()
    natives: antt_terms::native::NativeSet,
    natives: antt_terms::native::NativeSet,
    natives: antt_terms::native::NativeSet,
    of_a_plugin: bool,
    once
    out
    path: &std::path::Path,
    path: &std::path::Path,
    plugins: crate::plugin::Plugins,
    prim: &std::sync::Arc<crate::scope::ModuleExports>,
    prim: &std::sync::Arc<crate::scope::ModuleExports>,
    pub at: Span,
    pub fn hold(
    pub fn into_inner(mut self) -> Box<Resolve<'r>> {
    pub fn new(inner: Box<Resolve<'r>>) -> HeldTexts<'r> {
    pub fn new(project: crate::project::Project, root: usize) -> Self {
    pub fn new<T: Into<std::sync::Arc<str>>>(
    pub fn served(&self) -> impl Iterator<Item = &str> {
    pub library: Option<String>,
    pub module: Result<String, String>,
    pub name: String,
    pub path: Option<std::path::PathBuf>,
    pub plugin: Option<crate::plugin::Supplied>,
    pub src: std::sync::Arc<str>,
    pub why: Option<crate::message::WhyNot>,
    pub written: String,
    pub(crate) fn by_a_host(path: &std::path::Path, why: String) -> NoModule {
    pub(crate) fn is_built(&self) -> bool {
    pub(crate) fn refusal(&self) -> ElabError {
    pub(crate) fn source_hash(&self) -> String {
    pub(super) fn check(
    pub(super) fn keeps_its_imports(&self) -> bool {
    pub(super) fn module(&self, name: &str) -> crate::project::ModuleRef {
    pub(super) fn named(&mut self, m: crate::project::ModuleRef) -> Result<String, WhyNot> {
    pub(super) fn new(
    pub(super) fn of_all(project: crate::project::Project) -> Self {
    pub(super) headers: Vec<tree::HeaderRead>,
    pub(super) project: crate::project::Indexed,
    read(false).or_else(|| read(true)).expect("all was read")
    really: &mut Vec<crate::scope::PathRead>,
    reason = "the build's own table: it goes with the build, which every cached file states"
    refusals_kept: bool,
    reports: &[ModuleReport],
    resolve: &mut Resolve<'_>,
    resolve: &mut Resolve<'_>,
    resolve: &mut Resolve<'_>,
    resolve: &mut Resolve<'_>,
    resolve: &mut Resolve<'_>,
    resolve: &mut Resolve<'_>,
    resolve: &mut Resolve<'_>,
    resolve: &mut Resolve<'_>,
    resolver_under(path, located, how, Default::default())
    root: Option<usize>,
    scope_globals.rewind(rows);
    scope_globals: &mut GlobalTable,
    scope_globals: &mut GlobalTable,
    scope_globals: &mut GlobalTable,
    scoper
    scoper.qualify("Prim", std::sync::Arc::clone(prim));
    scoper: &mut Scoper<'_, '_>,
    scoper: &mut Scoper<'_, '_>,
    scoper: Scoper<'a, 't>,
    scoper: Scoper<'a, 't>,
    served: std::collections::BTreeSet<String>,
    source: &str,
    src: &'a std::cell::RefCell<std::sync::Arc<str>>,
    src: &str,
    src: &str,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stands.then_some(read)
    text: &ModuleText,
    texts: Map<String, (std::sync::Arc<str>, Option<std::path::PathBuf>)>,
    texts: Map<String, std::sync::Arc<str>>,
    token::lex_with(src, guests)
    toks: &Tokens,
    told: (walks::OfTheResolver, crate::plugin::Plugins),
    use crate::matter::no_module::Finding as No;
    walks::OfTheResolver {
    why: Box<crate::matter::no_module::Finding>,
    with_what_was_asked(scoper, it, asked, resolve.plugins())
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
    }
    }
    }
    }
    }
    })
    })
    });
    });
    })?;
    };
    };
    };
    };
    };
    };
    };
#[derive(Clone)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[expect(
) -> (Option<ByNamesAlone>, Result<(Tokens, Cst), ElabError>) {
) -> bool {
) -> ByNamesAlone {
) -> Found {
) -> impl Iterator<Item = (FileId, &'static str)> {
) -> impl Iterator<Item = usize> {
) -> Map<FileId, (&'static str, &'static str)> {
) -> Option<ByNamesAlone> {
) -> Option<crate::scope::Loaded> {
) -> Option<String> {
) -> Result<(), WhyNot> {
) -> Result<(String, Box<Resolve<'static>>), String> {
) -> Result<(Tokens, Cst), ElabError> {
) -> Scoper<'a, 't> {
) -> Scoper<'a, 't> {
) -> std::collections::BTreeSet<AskedOutside> {
) -> Vec<(FileId, antt_terms::native::NativeModule)> {
) -> Vec<(Link, bool)> {
) -> Vec<(String, String)> {
) -> Vec<NamedByALine> {
) -> Vec<Span> {
) -> walks::OfTheResolver {
) {
) {
)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Where modules' texts come from, and the reading of a text by its names alone.
///
///
///
///
///
///
///
///
///   `module`, as for any module's: so `src` is to be the text that `resolve` has for it.
///   changed a header since empties what is kept first ([`Kept::forget`]).
///   check stops.
///   its header cannot be read, and where `name` is one that [`crate::project::check_module_name`] refuses, in that call's words.
///   name of one segment that `check_module_name` lets by is `Ok`, whether or not there is such a library. A built-in module is `Ok` for everybody ([`is_builtin_module`]).
///   not at hand ([`crate::plugin::Plugin::at_hand`]). This call knows of no part.
///   whose library is not at hand ([`crate::plugin::Plugin::at_hand`]). This call knows of no part.
/// ([`crate::plugin::WithPlugins`]).
/// ([`crate::project::Project::name_of`]), and reads each from its `src/`-relative path.
/// ([`crate::project::Source::Plugin`]) and the files' resolver is asked for one: no plug-in stands in front of it
/// ([`crate::report::library_kernel_views`]).
/// ([`entry::ImportLine`], [`crate::plugin::BuiltImport`]). No session is needed, and nothing is checked. `stack`: the calling thread's budget.
/// ([`Modules::children_given`]).
/// ([`tree`]). [`ProjectModules`] serves a file, which is a module of a project's library;
/// (`Scoper::held`), and the checked file's `natives` line is made of `begins`. So no
/// (A text that is no plug-in's notes nothing while it has none.)
/// (Its paths are read as the modules of its own library write them: the library that `resolve` met it in, else the
/// **A host may call it**, to learn where a header's paths begin by antt's own rule and not by a copy of it. It asks through the very resolver that it then hands to the check. What
/// **It does not say what the text depends on.** A line may be unused, and a term may name a module by a path with no line. That is known
/// - `Ok` says that `from` may name the module, and not that the module can be had: a `mod` line may declare a child that has no text. Above a library's root there is no line, so a
/// - `Ok` says that the file may name the module, and not that the module can be had. The loader may yet refuse it: its text cannot be read, it closes a cycle of imports, its own
/// - Before a path that goes through a row which denotes a module stands what else the loader fetches for it, by whole paths: the module that has the row, say.
/// - Of the text that it checks the loader takes the `mod` lines from that very text, unless the resolver gives that module's children. This call asks `resolve` for the children of
/// - Over a cache with directories below it ([`CheckOptions::cache_below`]), the loader takes a part of a module that lies there for a child under a plug-in's root whose library is
/// - The children that the walk sees through `resolve` are kept with the resolver, if it keeps anything, and a later call is answered from them ([`Modules::kept`]). A host that has
/// - The loader also knows of parts. Over a cache with directories below it ([`CheckOptions::cache_below`]), a part of a module that lies there is a child under a plug-in's root
/// - The reason is [`WhyNot::Private`] or [`WhyNot::NoSuchChild`]; or [`WhyNot::InWords`], where the children of a module on the way cannot be seen, since its text cannot be had or
/// - Whether `from`'s library declares `name`'s as a dependency is not asked: [`Modules::resolve`] says that.
/// [`crate::plugin::PluginModule::built`] and the host holds the text ([`HeldTexts`]). The module's syntax, identity, tactics and
/// [`crate::plugin::WithPlugins`] puts the modules that plug-ins make beside those of another resolver; [`HeldTexts`] has the texts
/// [`DepGraph::begun_with`] gives a module's mark, to stand with what the header begins with. So a native extension's module that a text
/// [`import_prelude`], less the names `but`, to which `Prim` still leads.
/// [`MemoryModules`] sources held in memory, [`NoModules`] one such text that imports nothing;
/// [`native_texts`].)
/// [`resolver_for`], given what the project file says of `path`: for a caller that keeps the answer, to see later
/// `if let Some(kept) = resolve.kept() { kept.forget() }`.
/// `inner`'s to say. For a host whose plug-in has modules that it does not build ([`crate::plugin::PluginModule::built`]), such as an
/// `IsContr` and `Equiv`, which are declared in no text: [`prelude`] puts their sites past the
/// `parsed` stays as it is. The text is read a second time if the first reading passed over some of it and calls a leaf unused.
/// `Prim.Native.X.a` the text alone says which part is that module. Its children are rows of its table.
/// `pub`, so that a test need not write out the parents that say nothing else. (The text that a test checks is not
/// `use Prim.…` elsewhere would pass over for the prelude, in silence); or no chain of `mod` lines leads to it from its
/// A module that a `use` line of a header names ([`named_by_the_use_lines`]).
/// A module's text lexed, laid out and parsed (the parser's descent probed against the stack of `guests`).
/// A resolver in which one module, a text, is the text that the caller has in hand. All else that is said of that module is `inner`'s.
/// a walk sees through a resolver, of headers and of what plug-ins answer, is kept with the resolver ([`Modules::kept`]), and the check is answered from that. A resolver that keeps
/// and its declared dependencies'. An `Err` says why the file is no module of a library, and then it is not
/// and that the plug-in does not build the module. That is what the session is told where a plug-in answers `None` for
/// antt's own tests call it too: the second readings of a text (`crates/antt/tests/coverage_second_reading`) and a unit test's host, which have to hand a scope checker the tables
/// antt's. It costs the module its check, and the modules that import it theirs: the rest keep their verdicts.
/// author's files that the host has read itself: it stands inside [`crate::plugin::WithPlugins`], in `inner`'s place.
/// by the dependency's name and then the module's ([`crate::project::Project::resolve`]); the
/// checked, or the whole of it (docs/packaging.md §2.2): an import names a module of the importing
/// checked: no project file is found for it; the project file cannot be read; the file lies in none of the
/// children stay as its plug-in states them. A text for any other name is never looked at, and everything else is `inner`'s to say:
/// elaborated right after the prelude in every session ([`prelude`]), and is not open: a file names it by its path.
/// enters in the table of globals are taken out again. Nothing that it refuses is reported. `None`: the text does not parse. Also returns the untouched parse.
/// extension's module, or else the prelude.
/// file began `use Prim.{everything that Prim exports}`, except that they yield to another
/// file, so the import graph has no node for it.
/// first. From the root of `name`'s library down, each module on the way must declare the next as its child: by a `mod` line of its header, or among the children that are given for
/// For a test or a measurement of whether prints read back ([`print_modules`]). No check uses it. It is a resolver in which modules
/// from a check's own record alone ([`ModuleReport::walked`]).
/// grows, so each new reading has a listed path more, and no text is known that comes here. If one does, that is a fault of
/// here unless the test puts it here. So the module that it is checked as counts as one with no text: the modules
/// How a session finds the modules that `use` lines name: by dotted name, the module's text or the
/// In every build: each dotted name that the real scope check of the module `module` has read as a path (`really`) was read as one by the reading
/// In every build: of the leaves of the `use` lines of the module `module`, whose text is `src`, that the reading ahead called unused (`unused`), the
/// In-memory libraries (tests; a tool holding sources itself): modules by dotted name. A name of one segment is a
/// it ([`Modules::children_given`]). And the child must be `pub`, unless `from` is the module that declares it or stands below that. So for a `from` of another library `Ok` says
/// it has a text for, and that its plug-in builds, it says what `inner` says, but that the text is this one, which lies in no file,
/// It is for modules UNDER A PLUG-IN'S ROOT, of which [`crate::plugin::WithPlugins`] takes the text and the path alone. Of any other
/// It keeps what it has found out about which modules exist ([`Modules::kept`]): each module's children, and what each
/// It stands OVER the resolver that has the plug-ins ([`crate::plugin::WithPlugins`]), whichever plug-ins those are. Of a module that
/// its text: the print reads back if each declaration has the status and the kernel's hashes that it had
/// library's root module ([`tree`]). `stack`: the calling thread's budget.
/// library's root module. A module that has no text here is taken to declare what lies under it, each child
/// loaded from source and elaborated first — the cache-free ground truth).
/// module it says too little: not which library the module is of, nor that its `mod` lines are to be read. It does not check
/// module that nobody fetched. `excused`: [`Scoper::refused_a_line`]; then the answer may be no, and such names are dropped from `really`.
/// module's import: `Scoper::import`).
/// module's library by its plain name, or a module of one of that library's declared dependencies
/// module): an `import` in it is refused. No file is checked with it ([`resolver_for`]).
/// modules of the session's native extensions.
/// names by a path alone is on the checked file's `natives` line, like one that a `use` line names.
/// Not for an editor's session: [`crate::plugin::Plugin::place`] is still asked of the plug-in, which knows nothing of this text.
/// nothing is asked again, and is to answer the same.
/// Of `paths`, each spelling once, where it was first read.
/// Of `walked`, the modules that a name led into ([`crate::scope::Led::ByName`]).
/// Of the children that module `m`'s `mod` lines declare, those that cannot be had, each with why: such a line is
/// Of the modules `begins` ([`DepGraph::begun_with`]), those whose `mod` line is not marked `pub`, as written.
/// of those that a plug-in has and does not build. ([`BuiltAsTexts`] is for a test of the prints.)
/// One module's source text, as a resolver found it (docs/packaging.md §1.2 item 4: modules are
/// path names. A host that holds one while the files may change empties that before it asks again:
/// plug-in's library that its name begins with, else the session's own.)
/// prelude's end. (The text of a native extension's module comes from
/// prelude's, `Prim.Axiom`'s or `Prim.Derive`'s. `None` for a site of any other file, and for the kernel's own `Fiber`,
/// project file that governs it ([`crate::project::Project::locate`]) says which library it belongs to; its imports are that library's modules
/// project's libraries; its place gives it a name that no `use` could write (`src/Prim.antt`, which every
/// real scope check has used none (`used`). Else antt warns of a leaf that the text needs.
/// reason it cannot be had (no such file in the library; unreadable), and which children its header declares
/// refused.
/// reported as rejections of a nameless declaration.
/// Scope errors outside any group (a clause with no signature, a fixity naming nothing):
/// session knows every module, those of `root` too, by its one name, the library's first
/// so with no texts it is `inner`.
/// Takes the built-in modules out of `mentioned` ([`DepGraph::mentioned_in`]): they are no files, so no edge leads to one. Gives them as
/// text is read by such a path and leaves a file that does not say so.
/// Texts that a host holds, over another resolver: a module whose name is among them is read from there, and everything else is
/// that a header names, and the incremental oracle.
/// that each step down to `name` is a `pub` child: a `pub mod` line, or a child given as `pub`. The loader makes the same walk for a module that a host names as data
/// that elaborates nothing (`ahead`), by which the module's edges stand. Else a lawful path of the text may just have been refused for want of a
/// that plug-ins build are texts instead. Check the modules through `inner`, and again through this with each module's print for
/// The built-in module `Prim.Derive` (prelude/Derive.antt): the lemmas that `hlevel` and what antt derives name (docs/elaborator/s6 §6.7). It is
/// The built-in module of the connectives of cofibrations, which the prelude lends to every file. It has no text.
/// The built-in module that declares the item of the whole name `whole` ([`antt_text::show::may_be_its_module`]). `children`: the whole names of the child
/// The built-in module whose sites carry `file`, for a hover's label: `Prim.Axiom`, `Prim.Derive`, an enabled
/// The built-in modules that a file can name, each by the file id that its sites carry.
/// The child module whose core text `child` is, if it is listed as that: `M.core` for `M`.
/// The file id that the sites of extension `ix`'s text number `k` carry (no file on disk): its module is number 0, and the module's children follow.
/// the file id the derivation library is scoped as (its entries are recognized by it)
/// The file name under `prelude/` and the text of the built-in module in which `site` lies: the
/// The leaves of the header's `use` lines that nothing uses, as `file`, the checked file of the module `text`, states them: if it is of this build and for this
/// The modules that the extensions of `natives` ship, the child modules too, each by the file id that its sites carry.
/// The modules that the paths of the `use` lines begin with, in the parsed text of the module `module`, whose modules `resolve` finds: each as
/// The name and the text of each of [`native_modules`].
/// the name: a text held outside every plug-in's root replaces that module's file. So hold texts only under plug-ins' roots.
/// The names of module `m`'s children where they are given and not declared by its `mod` lines
/// The native extensions' modules among `begins`. The reader of names goes down a path to such a module only if it is one of these
/// The numbers of the modules among `reports` that have a declaration which stands in by its signature.
/// The prelude's names, unqualified and as `Prim.…` (spec §1.4; docs/packaging.md §1.1: as if the
/// the real check is given. It runs over a copy of the parse, since a scope check adds to the tokens and to the tree, and the rows that it
/// The resolver for a session of `project` whose own library is `root` — a file of it being
/// The resolver for a text that is held in memory and imports nothing (tests; a front end's entry that names its own
/// The resolver type the session's entry points take.
/// The text `src`, the file `file`, scope-checked with nothing elaborated ([`crate::scope::NamesOnly`]), by the scope checker's own rules and with what
/// The text may be an editor's, and the resolver may serve other checks.
/// under its name are its children, whether or not its own `mod` lines declare them.)
/// very text, whose hash is `source`. None for a module that a host now gives a child, and none for one that a plug-in fills.
/// What [`crate::project::Project::locate`] answers for a path.
/// What `handed` gives for the module `name`. A child of a native extension's module is had through that module.
/// What a module of the library `library` is told where the project says that a plug-in makes the library's modules
/// What a module, or the entry file, is told whose text has been read `times` times with nothing elaborated, each time with an edge that came or went. What such readings list only
/// What has changed, if the children `given` now answer a question of the file with the head `h` otherwise.
/// What the display asked of the header for the reports of the text `m`, as questions about its given children: a child hides a library of its spelling, and no binder is named like it.
/// Whether `file` lies among the ids that [`native_file`] gives to children.
/// Whether `name` is a built-in module that every file is handed under its own name. A native extension's module has one segment after the prefix, so that of a path
/// Whether `name`, a module's name, is that of a built-in module (`Prim`, `Prim.Axiom`, `Prim.Derive`, `Prim.Cof`, `Prim.Native.X` or a child of that): never a
/// whether it still stands. `looked` is told of what it and the resolver look at.
/// Whether the module `from` may name the module `name`, by the tree of modules: `Err` says why it may not. Both are whole names, as a session names a module, the library's name
/// Which module a text is and how it finds its imports, or why it is no module of a library.
/// Which module the file at `path` is, and how it finds its imports: the ONE way (docs/packaging.md §2.2). The
/// Why a file is no module of a library ([`resolver_for`]).
/// written and once, in source order, the built-in modules among them ([`tree`]). It is what the loader itself reads off a header.
fn read_once(
impl Drop for InHand<'_, '_> {
impl Modules for BuiltAsTexts<'_> {
impl Modules for HeldTexts<'_> {
impl Modules for InHand<'_, '_> {
impl Modules for MemoryModules {
impl Modules for NoModules {
impl Modules for ProjectModules {
impl ModuleText {
impl NoModule {
impl ProjectModules {
impl<'a, 'r> InHand<'a, 'r> {
impl<'r> BuiltAsTexts<'r> {
impl<'r> HeldTexts<'r> {
pub const COF_MODULE_NAME: &str = "Prim.Cof";
pub const DERIVE_MODULE_NAME: &str = "Prim.Derive";
pub const DERIVE_SRC: &str = include_str!("../../prelude/Derive.antt");
pub fn is_builtin_module(name: &str) -> bool {
pub fn may_name(
pub fn named_by_the_use_lines(
pub fn resolver_for(
pub struct BuiltAsTexts<'r> {
pub struct HeldTexts<'r> {
pub struct MemoryModules(pub Map<String, String>);
pub struct ModuleText {
pub struct NamedByALine {
pub struct NoModules;
pub struct ProjectModules {
pub trait Modules {
pub type Resolve<'r> = dyn Modules + 'r;
pub(crate) const DERIVE_PREFIX: &str = "Prim.Derive.";
pub(crate) fn built_in_modules(
pub(crate) fn builtin_module_of<'w>(whole: &'w str, children: &[&str]) -> Option<&'w str> {
pub(crate) fn builtin_text(site: Site) -> Option<(&'static str, &'static str)> {
pub(crate) fn had_by_name<'l>(
pub(crate) fn is_handed_to_every_file(name: &str) -> bool {
pub(crate) fn may_be_a_native_childs(file: FileId) -> bool {
pub(crate) fn native_texts(
pub(crate) fn no_plugin_for(library: &str) -> String {
pub(crate) fn resolver_under(
pub(crate) struct NoModule {
pub(crate) type Found = Result<(String, Box<Resolve<'static>>), NoModule>;
pub(crate) type Located = Result<Option<crate::project::Project>, String>;
pub(super) const DERIVE_LIB_FILE: FileId = FileId(u32::MAX - 2);
pub(super) fn absent_children(
pub(super) fn asked_by_the_display(
pub(super) fn asked_of_the_resolver(
pub(super) fn asked_otherwise(
pub(super) fn built_in_taken_out(
pub(super) fn builtin_origin(file: FileId, natives: antt_terms::native::NativeSet) -> &'static str {
pub(super) fn by_name(walked: Vec<crate::scope::Walked>) -> Vec<String> {
pub(super) fn core_text_of(child: &antt_terms::native::NativeModule) -> Option<&'static str> {
pub(super) fn each_once(paths: Vec<crate::scope::PathRead>) -> Vec<crate::scope::PathRead> {
pub(super) fn every_path_was_read_ahead(
pub(super) fn given_children(m: &str, resolve: &mut Resolve<'_>) -> Vec<String> {
pub(super) fn import_prelude(
pub(super) fn import_prelude_but(
pub(super) fn native_file(ix: antt_terms::native::ExtIx, k: usize) -> FileId {
pub(super) fn native_modules(
pub(super) fn natives_among(begins: &[(Link, bool)]) -> impl Iterator<Item = String> + '_ {
pub(super) fn no_unused_leaf_was_used(module: &str, src: &str, unused: &[Span], used: &[Span]) {
pub(super) fn parse_module(
pub(super) fn private_links(begins: &[(Link, bool)]) -> Vec<String> {
pub(super) fn read_as_asked(
pub(super) fn read_by_names_alone(
pub(super) fn readings_do_not_settle(times: usize) -> ElabError {
pub(super) fn report_loose_scope_errors(scoper: &mut Scoper<'_, '_>, admit: &mut Elaborating) {
pub(super) fn unused_by_its_file(
pub(super) fn with_holes_among(
pub(super) fn with_what_it_is_given<'a, 't>(
pub(super) fn with_what_was_asked<'a, 't>(
pub(super) struct InHand<'a, 'r> {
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
