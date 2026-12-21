




























                                ast: m.ast,
                                text: Rc::clone(text),
                            .into_iter()
                            .map(|g| (c.body, g))
                            body: clause.body,
                            d,
                            home,
                            pats,
                            places,
                            Rc::new(Home {
                            }),
                        )),
                        ..
                        ..
                        .any(|(_, binders, _)| binders.iter().any(explicit)),
                        .is_some(),
                        .iter()
                        .map(|written| *pats = written)
                        _ => None,
                        child.source.split_once("\n\n").expect("a header").1,
                        ClauseLhs::Alias => Vec::new(),
                        ClauseLhs::Patterns { pats, .. } => pats.clone(),
                        elims_elsewhere: 0,
                        functions: Vec::new(),
                        include_str!("../../../../tools/arith/src/Lib.antt"),
                        let (home, places) = (Rc::clone(&home), telescope(&home, ty).0);
                        let case = c.pattern();
                        let def = Def {
                        op: Head::Global(g, _),
                        op: Head::Sibling(tok),
                        return declared.get(tok).copied();
                        ScopedKind::Data(d) => Some((
                        self.prog.defs.insert(text.declared[&name], def);
                        std::mem::take(&mut c.where_)
                        stopped,
                        text,
                        unscoped: Vec::new(),
                        written_out(&self.prog, &case, name).as_ref() != Some(&case)
                        };
                    .all(|m| matches!(m.kind, ScopedKind::Data(_))) =>
                    .collect();
                    .collect();
                    .collect();
                    .collect();
                    .filter_map(|m| match m.kind {
                    .flat_map(|(_, binders, _)| binders.iter().filter_map(|b| b.name))
                    .flat_map(|c| {
                    .into_iter()
                    .iter()
                    .iter()
                    .iter()
                    .iter_mut()
                    .join("\n"),
                    .map(|p| p.ty.and_then(head_of) == Some(sort))
                    ]
                    _ => return None,
                    alone: block.len() == 1,
                    ast,
                    ast,
                    available.insert(module.clone(), found);
                    ClauseLhs::Alias => true,
                    ClauseLhs::Patterns { pats, .. } => each_written_out(&self.prog, pats, name)
                    clauses,
                    clauses.as_slice(),
                    cons.push(declared[name]);
                    continue;
                    declared,
                    direct,
                    false => child.source.to_string(),
                    fields,
                    file,
                    fixity: None,
                    home,
                    if !pats.iter().any(refutable) {
                    labels,
                    let at = text.toks.span(name);
                    let found = self.module(&module, resolve).map(seen);
                    let line = r.field_opened.iter().flatten().next_back();
                    let named = text.spelled(name).to_string();
                    let names = &line.expect("it ends in the line").names;
                    let one = |n| fields_by_their_names(toks, globals, std::slice::from_ref(n));
                    let pats = match &clause.lhs {
                    let why = "a `pattern abbrev` that this reading does not write out";
                    matches!(ast.get(TmRef(n)), Tm::Elim { cases, .. } if cases.iter().any(|c| {
                    mentioned.push(module);
                    Module {
                    module_parameters,
                    modules
                    name,
                    None,
                    owner,
                    public: true,
                    return (!names.is_empty()).then(|| names.iter().flat_map(one).collect());
                    return self.passed_over.push((named, at, why.to_string()));
                    return Some(fields_by_their_names(toks, globals, names));
                    row,
                    self.prog.cons.insert(declared[name], con.clone());
                    self.take(text, group, Some((owner, (name, body))), out);
                    self.take(text, member, owner, out);
                    so_far = (clauses.iter().flat_map(|c| &c.where_).last()).expect("the line")
                    sort,
                    spelling: Unmarked::of(child.name).last().kept(),
                    src,
                    table: built_in(r, child.name, &text),
                    target = *inner;
                    target,
                    text: Rc::clone(text),
                    text: Rc::clone(text),
                    Tm::App(f, _) => t = *f,
                    Tm::Head(Head::Global(g, _))
                    Tm::Head(Head::Sibling(tok))
                    toks,
                    top_level,
                    true => [
                    ty,
                    under,
                    | Tm::OpApp {
                    | Tm::OpApp {
                    }
                    }
                    } => return Some(*g),
                    } => {
                    })
                    })
                    }))
                    },
                    };
                "the built-in module {name} does not scope: {:?} {:?}",
                && prog.table.get(*g).site.file == session::PRIM_FILE =>
                &as_a_pattern(prog, ast, whole, &mut given, *span, blank)?,
                &cst,
                &mut self.prog.table,
                &src,
                &toks,
                (false, false) => Shape::Mixed,
                (false, true) => Shape::Plain {
                (true, _) => Shape::Higher,
                ) {
                );
                .is_none()
                .then(|| std::sync::Arc::new(scoper.module_exports(name.to_string())));
                // (what `Arith` has as core text is read here from its source, which stands in for the module's header)
                // a `pattern abbrev` in a clause's patterns is read as the constructors that its text writes
                // a definition that types may be unfolded through. (Not one under an explicit
                // first, and its arguments would be laid against the wrong places.)
                // parameter of a `mod _` block: from outside the block it takes that parameter
                _ => unreachable!("a function or a record is cut off at an `open` line"),
                antt_terms::StackBudget::UNLIMITED,
                blank,
                block: Vec::new(),
                break (names, stopped, exports);
                cons,
                continue;
                declared: BTreeMap::new(),
                elims_elsewhere,
                err.message.finding(),
                fields_opened: None,
                file,
                file,
                file: self.file,
                file: session::PRIM_FILE,
                fixity: None,
                for (body, group) in inner {
                for member in members {
                for name in &c.names {
                functions,
                functions.truncate(before.0);
                given.push((binder(*x), Some(p.clone())));
                global,
                groups: Vec::new(),
                has_path |= con.is_path(head_of(target) == Some(sort));
                home: Rc::clone(home),
                if !mentioned.contains(&module) {
                if in_a_case || !read {
                if let ([clause], true, false) = (
                if let Tm::Sub(inner, _) = ast.get(target) {
                if members
                indices: telescope(home, d.ty).0,
                inside.entry((f.name, body.0)).or_default().push(*variable);
                inside.insert((f.name, clause.body.0), fixed.clone());
                kind,
                kind,
                let (con, span) = (con.clone(), *span);
                let (fields, mut target) = telescope(home, c.ty);
                let (owner, under) = (owner.map_or(name, |o| o.0), owner.map(|o| o.1));
                let (row, labels) = (Some(*fields.get(toks.text(n.field))?), Vec::new());
                let (toks, declared) = Default::default();
                let ArgPat::Explicit(p) = p else { return None };
                let block: Vec<(Rc<Home>, DataDecl)> = members
                let con = Con {
                let direct = fields
                let explicit = |b: &Binder| b.kind == BinderKind::Explicit;
                let home = Rc::new(Home {
                let home = Rc::new(Home {
                let in_a_case = (0..ast.len() as u32).any(|n| {
                let inner: Vec<(TmRef, Scoped)> = clauses
                let module_parameters = modules
                let read = (clauses.iter_mut()).all(|c| match &mut c.lhs {
                let Some(module) = module_on_the_path(why, name, &below, resolve) else {
                let stopped = Some(e.render(&src));
                let text = match child.name.ends_with(".Arith") {
                let text = Rc::new(Text {
                let top_level = owner.is_none();
                match ast.get(t) {
                module.stopped,
                module.stopped.is_none() && module.unscoped.is_empty(),
                module.unscoped
                mut clauses,
                name,
                name: spelling.to_string(),
                name: toks.text(tok).to_string(),
                None => f.module_parameters.clone(),
                out.push(Function {
                own: false,
                params: d.params.iter().map(|b| Place::of(home, b)).collect(),
                passes: Default::default(),
                prog,
                public: true,
                return (
                return Some(Pat::Con { con, span, pats });
                rows.push(ModuleRow {
                ScopedKind::Function { clauses, .. } => {
                ScopedKind::Open { names, .. } => {
                ScopedKind::Record(r) => {
                scoper.import(i.clone());
                self.declare(&[(home, d)]);
                self.declare(&block);
                shape: Shape::Mixed,
                site,
                site,
                Some(FieldOpened {
                Some(fixed) => fixed.clone(),
                span: Span::at(session::PRIM_SRC.len()),
                span: toks.span(tok),
                spelling: spelling.to_string(),
                std::sync::Arc::make_mut(parent(r)).modules = ModuleRows::new(rows.clone());
                stopped,
                text,
                toks.span(g),
                toks.text(g).to_string(),
                ty,
                unfold: true,
                unscoped,
                unscoped: Vec::new(),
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
                });
                });
                });
                });
                });
                });
                },
                };
                };
                };
            && (0..block.len()).all(|k| self.prog.sorts[&sort_of(k)].indices.is_empty());
            &whole.module,
            (
            (char::MODULE_NAME, &self.native_char),
            (entry.shape, entry.block) = (shape, together.clone());
            (module != from && resolve.read(&module).is_ok()).then_some(module)
            (name, GlobalKind::Tactic(t.shapes(), besides))
            (nat::MODULE_NAME, &self.native_nat),
            (readings, fixed)
            (string::MODULE_NAME, &self.native_string),
            )
            )
            );
            )?
            ..
            ..(*self.prim).clone()
            .insert(name.to_string(), Err("is being read".to_string()));
            .named(name);
            .unwrap_or_else(|| vec![Default::default(); group.len()])
            .with_mentioned(mentioned.clone())
            .with_modules(std::sync::Arc::new(available.clone()))
            // (with all that is declared in the same group: they call one another)
            // the global at the head of an application, if its head is one
            _ => {}
            args.insert(0, *a);
            args.splice(0..0, holes.iter().copied().collect::<Option<Vec<_>>>()?);
            assert!(
            ast, kind, modules, ..
            available.insert(module.to_string(), Ok(std::sync::Arc::clone(exports)));
            available.insert(written, found);
            axiom: std::sync::Arc::clone(&nothing),
            below.extend(above.map(|(above, _)| format!("{above}.")));
            beside_a_child: Vec::new(),
            block_in: 0,
            ClauseLhs::Alias => true,
            ClauseLhs::Patterns { pats, .. } => !pats.iter().any(refutable),
            clauses.remove(k);
            declared,
            declared,
            drop(scoper);
            Err(e) => {
            exports,
            exports.expect("a text that did not stop has exports")
            exports.ok_or_else(|| stopped.unwrap_or_default())
            exports: BTreeMap::new(),
            false => std::sync::Arc::new(whole.outside()),
            fields.insert(&row.name, GlobalId(k as u32));
            file,
            file: FileId(0),
            FileId(self.next_file)
            for (_, _, why) in &names.unscoped {
            for (body, variable) in &readings.free {
            for (x, p) in names.iter().zip(&pats) {
            for c in &d.cons {
            for child in children.iter().filter(|it| !it.name.ends_with(".core")) {
            for clause in &f.clauses {
            for i in &self.prim.names {
            group.iter().map(field).collect()
            groups,
            hidden: Default::default(),
            higher.push(has_path);
            id
            identity: String::new(),
            if mentioned.len() == before {
            if prog.table.get(*g).name == "tt"
            if self.passed_over.len() > before.1 {
            if session::is_builtin_module(&written) {
            let (_, p) = given.iter_mut().find(|(y, _)| y == x)?;
            let (ast, (names, body)) = (&def.home.ast, def.under_its_binders()?);
            let (ast, declared) = (&home.ast, &home.text.declared);
            let (module, exports) = r.text(name, src.to_string(), &mut session::NoModules);
            let (module, exports) = self.text(name, text.src.to_string(), resolve);
            let (mut cons, mut has_path) = (Vec::new(), false);
            let (options, set) = (t.options(), t.its_own_set());
            let (written, found) = (line.written, line.module);
            let above = found.as_ref().ok().and_then(|m| m.rsplit_once('.'));
            let before = (functions.len(), self.passed_over.len());
            let before = mentioned.len();
            let besides = antt_elab::tactic::Besides { options, set };
            let binder = |x: TokIx| BinderId::at(def.home.text.toks.span(x));
            let def = prog.defs.get(g)?;
            let entry = (self.prog.sorts.get_mut(&together[k])).expect("entered above");
            let entry = GlobalEntry {
            let entry = Sort {
            let exports = stopped
            let field = |n: &OpenedName| {
            let fields = records.entry(record).or_default();
            let fixed = match f.under.and_then(|(f, body)| inside.get(&(f, body.0))) {
            let found = found.and_then(|m| self.module(&m, resolve)).map(seen);
            let global = r.prog.table.push(entry);
            let head_of = |mut t: TmRef| loop {
            let id = globals.push(GlobalEntry {
            let module = resolve.resolve(Some(from), &written).ok()?;
            let mut given = Vec::new();
            let mut names = Names {
            let mut rows = Vec::new();
            let mut scoper = Scoper::new(
            let parts = (parts.iter()).map(|p| as_a_pattern(prog, ast, *p, given, span, blank));
            let parts = parts.iter().map(|p| written_out(prog, p, blank));
            let parts = parts.iter().map(|p| written_out(prog, p, blank));
            let PatHead::Def(g) = con else {
            let pats = each_written_out(prog, pats, blank)?;
            let readings = f.readings(prog, &fixed, None);
            let shape = match (has_path, plain) {
            let site = Site {
            let site = Site {
            let sort = declared[&d.name];
            let stopped = (scoper.file(&cst.file, &mut names).err()).map(|e| e.message.finding());
            let stopped = module.stopped.clone();
            let whole = (names.len() == pats.len()).then_some(body)?;
            let written = format!("{start}{}", &path[..end]);
            match &so_far.kind {
            Module {
            module: session::COF_MODULE_NAME.to_string(),
            module: String::new(),
            modules: BTreeMap::new(),
            modules: Default::default(),
            name,
            names: Default::default(),
            namespaces: Default::default(),
            native_char: std::sync::Arc::clone(&nothing),
            native_nat: std::sync::Arc::clone(&nothing),
            native_string: nothing,
            next_file: 1,
            Ok(parsed) => parsed,
            Ok(std::sync::Arc::clone(&self.axiom)),
            Ok(std::sync::Arc::clone(&self.prim)),
            op
            op, args: holes, ..
            out.push((tok, id));
            passed_over: Vec::new(),
            Pat::Record(*span, labels.clone(), parts.collect::<Option<_>>()?)
            Pat::Tuple(parts.collect::<Option<_>>()?)
            prim.names.insert(Import {
            prim: std::sync::Arc::clone(&nothing),
            prog, ast, *a, given, span, blank,
            prog: Program::default(),
            reach: Default::default(),
            return known.clone();
            return Some(p.take().unwrap_or(Pat::Anon(blank)));
            return Some(Pat::Anon(blank));
            return Some(Pat::Tuple(parts.collect::<Option<_>>()?));
            ScopedKind::Data(d) => {
            ScopedKind::Function {
            ScopedKind::Mutual(members)
            ScopedKind::Mutual(members) => {
            scoper.qualify(session::PRIM_MODULE_NAME, std::sync::Arc::clone(&self.prim));
            sealed: Default::default(),
            self.fields_opened = Some(fields_by_their_names(toks, globals, names));
            self.modules.insert(name.to_string(), module);
            self.next_file += 1;
            self.prog.sorts.insert(sort, entry);
            self.take(&text, group, None, &mut functions);
            session::AXIOM_MODULE_NAME.to_string(),
            session::PRIM_FILE
            session::PRIM_MODULE_NAME.to_string(),
            src,
            syntax: Vec::new(),
            taken_at: Default::default(),
            takes: Default::default(),
            toks,
            true => whole,
            unscoped,
            whole: true,
            written_out(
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
            } if !clauses.is_empty() => {
            });
            });
            },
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
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &self,
        (
        (records.values().rev().find_map(all))
        )
        ) {
        );
        );
        )?))
        .collect()
        .flat_map(of_a_group)
        // (a child is read after its parent and the children before it, and is a row of the parent's table)
        // (each module's table as this one sees it)
        // (in this order: each imports those before it)
        // (Rows of earlier passes stay in `prog.table`. Only `fields_by_their_names` still sees them.)
        // (the kernel's own builtins are the prelude's exports too, with no text in it, and so are the tactics)
        // (the prelude's table has the rows of `Prim.Cof`)
        // (the scope checker knows the prelude's names, which a file may shadow, by their file id)
        // (what an import cycle meets)
        // A path that no `use` line names is refused until its module is loaded. So the text is scoped again with the modules that its refusals name, until a pass names no new one.
        ] {
        _ => (0..group.ast.len() as u32).filter(is_elim).count(),
        _ => return None,
        _ => return None,
        add_children(&mut r, |r| &mut r.native_nat, &nat::CHILDREN);
        add_children(&mut r, |r| &mut r.native_string, &string::CHILDREN);
        ArgPat::Explicit(p) => Some(ArgPat::Explicit(written_out(prog, p, blank)?)),
        ArgPat::Named(n, p) => Some(ArgPat::Named(*n, written_out(prog, p, blank)?)),
        available.insert(
        available.insert(
        available.insert(cof.module.clone(), Ok(cof.into()));
        ends.iter().find_map(|&end| {
        entered
        err: &ScopeError,
        exports
        file: FileId,
        for (home, d) in block {
        for (k, has_path) in higher.into_iter().enumerate() {
        for (module, exports) in [
        for (spelling, kind) in builtins.into_iter().chain(tactics) {
        for group in groups {
        for line in session::named_by_the_use_lines(&src, &toks, &cst, name, resolve, stack) {
        globals: &mut GlobalTable,
        globals: &mut GlobalTable,
        globals: &mut GlobalTable,
        globals: &mut GlobalTable,
        group.declares(&mut |tok, kind| {
        group: &Scoped,
        group: &Scoped,
        group: Option<TokIx>,
        group: Scoped,
        head = *f;
        Head::Con(named) => PatHead::Con(named.clone()),
        Head::Global(g, _)
        Head::Global(g, _) if prog.table.patterns.contains(g) => PatHead::Def(*g),
        Head::Local(x) if args.is_empty() => {
        if let Arg::Explicit(a) = arg {
        if let GlobalKind::Field { record, .. } = row.kind {
        if let ScopedKind::Open { names, .. } = &group.kind {
        if let Some(k) = without {
        if let Some(known) = self.exports.get(name) {
        leaf => leaf.clone(),
        let (names, stopped, exports) = loop {
        let (toks, cst) = match antt_elab::parse_file(&src, StackBudget::UNLIMITED) {
        let add_children = |r: &mut Reader, parent: Parent, children: &[NativeModule]| {
        let all = |fields: &BTreeMap<&str, GlobalId>| -> Option<FieldsOpened> {
        let built_in = |r: &mut Reader, name: &str, src: &str| {
        let builtins = ["Fiber", "IsContr", "Equiv"].map(|spelling| (spelling, GlobalKind::Def));
        let cof = ModuleExports {
        let elims_elsewhere = groups.iter().map(elims_elsewhere).sum();
        let entered = enter_unscoped(toks, globals, file, names);
        let exports = resolve.read(name).and_then(|text| {
        let file = if name == session::PRIM_MODULE_NAME {
        let mut available = Available::default();
        let mut below = vec![format!("{name}.")];
        let mut clauses = self.clauses.clone();
        let mut functions = Vec::new();
        let mut higher = Vec::new();
        let mut inside: BTreeMap<(TokIx, u32), Vec<TokIx>> = BTreeMap::new();
        let mut mentioned: Vec<String> = Vec::new();
        let mut out = Vec::new();
        let mut prim = (*built_in(&mut r, session::PRIM_MODULE_NAME, session::PRIM_SRC)).clone();
        let mut r = Reader {
        let mut unscoped = unscoped;
        let name = self.home.text.toks.span(self.name);
        let Names {
        let nothing = std::sync::Arc::new(ModuleExports {
        let plain = !higher.contains(&true)
        let read = |f: &Function| {
        let refused = |g: TokIx| {
        let Scoped {
        let seen = |whole: std::sync::Arc<ModuleExports>| match ModuleExports::seen_whole_from(
        let sort_of = |k: usize| block[k].0.text.declared[&block[k].1.name];
        let stack = antt_terms::StackBudget::UNLIMITED;
        let tactics = session::prim_tactics().map(|(name, t)| {
        let text = Rc::new(Text {
        let together: Vec<GlobalId> = (0..block.len()).map(sort_of).collect();
        loop {
        match kind {
        mut so_far: &Scoped,
        name: &str,
        name: &str,
        names: &[(TokIx, GlobalKind, Option<Span>)],
        Ok(out)
        out: &mut Vec<(TokIx, GlobalId)>,
        out: &mut Vec<Function>,
        owner: Option<(TokIx, (TokIx, TmRef))>,
        Pat::Con { con, span, pats } => {
        Pat::Record(span, labels, parts) => {
        Pat::Tuple(parts) => {
        r
        r.axiom = built_in(&mut r, session::AXIOM_MODULE_NAME, session::AXIOM_SRC);
        r.native_char = built_in(&mut r, char::MODULE_NAME, char::MODULE);
        r.native_nat = built_in(&mut r, nat::MODULE_NAME, nat::MODULE);
        r.native_string = built_in(&mut r, string::MODULE_NAME, string::MODULE);
        r.prim = std::sync::Arc::new(prim);
        read_function(prog, &self.home, self.name, self.ty, &clauses, fixed)
        resolve: &mut dyn Modules,
        resolve: &mut dyn Modules,
        ScopedKind::Function { clauses, .. } if !clauses.is_empty() => 0,
        ScopedKind::Mutual(members) => members.iter().map(elims_elsewhere).sum(),
        self.clauses.iter().all(|c| match &c.lhs {
        self.clauses.iter().fold(name, |all, c| all.join(c.span))
        self.declared.extend(entered.iter().copied());
        self.declared.extend(out.iter().copied());
        self.enter(toks, globals, group, &mut out);
        self.exports
        self.exports.insert(name.to_string(), exports.clone());
        self.fields_opened.take()
        self.functions.iter().map(read).collect()
        self.groups.push(group.clone());
        self.home.text.spelled(self.name)
        self.unscoped.extend(group.map(refused));
        Some(ArgPat::Explicit(as_a_pattern(
        src: String,
        text: &Rc<Text>,
        Tm::Head(head) => head,
        Tm::OpApp {
        Tm::Tuple(parts) => {
        toks: Toks<'_>,
        toks: Toks<'_>,
        toks: Toks<'_>,
        toks: Toks<'_>,
        type Parent = fn(&mut Reader) -> &mut std::sync::Arc<ModuleExports>;
        unscoped.append(&mut self.passed_over);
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
        } = group;
        } = names;
        } => {
        } else {
        })
        })
        });
        });
        });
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
    (names.chunk_by(|a, b| a.under == b.under))
    ) -> (Module, Option<std::sync::Arc<ModuleExports>>) {
    ) -> Option<FieldsOpened> {
    ) -> Result<std::sync::Arc<ModuleExports>, String> {
    ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
    ) -> Vec<(TokIx, GlobalId)> {
    ) {
    ) {
    // (a `use` line among declarations names a whole module, so the whole path is tried first)
    /// ([`Module::readings`]); with `without`, of it less that one clause.
    /// [`Admit::fields_of_the_open`]
    /// `elim` expressions in declarations that are no functions with clauses: not read
    /// A reader that has read the built-in prelude, `Prim.Axiom` and the modules of the extensions `nat`, `char` and `string`.
    /// Enter a group's data declarations and list its functions, `where`-bound ones after their
    /// Enter one data declaration: the sorts of a `mutual` block, or one sort.
    /// for a `where`-bound function: the function and (by its body) the clause whose block holds it
    /// From its signature's name to its last clause's end.
    /// function whose `where` block (at any depth) holds it
    /// imports first; enter its data declarations; list its functions.
    /// No pattern of it is a constructor or a tuple: its clauses cover whatever its types are.
    /// owners.
    /// Parse and scope `src` as the module `name` (empty: a file that is no module), its
    /// that nothing it does can refine: its modules' parameters and, for a `where`-bound function,
    /// the functions of the text at hand that are not read, as [`Module::unscoped`] lists them
    /// the groups that the scope checker refused, or that are not read for a `pattern abbrev`: a name of each, where it stands, and why
    /// the groups the scope checker refused: each one's first name, where it stands, and why
    /// The module named `name`, read once, with everything it imports.
    /// the modules of the extensions `nat`, `char` and `string`
    /// the parameters of the `mod _` blocks it stands in
    /// The second reading of every function, in order; beside each, the variables bound outside it
    /// the top-level declaration it belongs to, under which antt reports it: itself, or the
    /// what its owner has of those and the variables that the owner's clause leaves undetermined.
    /// What the second reading makes of it, the variables `fixed` being bound outside it
    /// why the scope checker (or the parser) stopped before the text's end, if it did
    Admit, Available, Clause, ClauseLhs, DataDecl, FieldOpened, FieldsOpened, FileId, GlobalEntry,
    Arg, ArgPat, Ast, Binder, BinderId, BinderKind, GlobalId, Head, Pat, PatHead, Tm, TmRef,
    ast: &Ast,
    axiom: std::sync::Arc<ModuleExports>,
    below: &[String],
    blank: TokIx,
    Con, Def, Home, Place, Program, Readings, Shape, Sort, Text, read_function, refutable,
    declared: BTreeMap<TokIx, GlobalId>,
    exports: BTreeMap<String, Result<std::sync::Arc<ModuleExports>, String>>,
    fields_opened: Option<FieldsOpened>,
    file: FileId,
    fn admit(
    fn declare(&mut self, block: &[(Rc<Home>, DataDecl)]) {
    fn enter(
    fn fields_ahead(
    fn fields_of_the_open(&mut self) -> Option<FieldsOpened> {
    fn take(
    fn unscoped(
    for (k, row) in globals.entries.iter().enumerate() {
    from: &str,
    given: &mut Vec<(BinderId, Option<Pat>)>,
    GlobalKind, GlobalTable, Import, ModuleExports, ModuleRow, ModuleRows, OpenedName, ScopeError,
    globals: &GlobalTable,
    groups: Vec<Scoped>,
    let (mut head, mut args) = (t, Vec::new());
    let arg = |a: &TmRef| {
    let con = match head {
    let dots = path.rmatch_indices('.').map(|(at, _)| at);
    let ends: Vec<usize> = whole.into_iter().chain(dots).collect();
    let head = match ast.get(head) {
    let is_elim = |n: &u32| matches!(group.ast.get(TmRef(*n)), Tm::Elim { .. });
    let mut records: BTreeMap<GlobalId, BTreeMap<&str, GlobalId>> = BTreeMap::new();
    let of_a_group = |group: &[OpenedName]| -> FieldsOpened {
    let one = |p: &ArgPat| match p {
    let path = path.strip_prefix("package.").unwrap_or(path);
    let path = why.strip_prefix('`')?.split('`').next()?;
    let pats = args.iter().map(arg).collect::<Option<_>>()?;
    let starts = std::iter::once("").chain(below.iter().map(String::as_str));
    let whole = why.contains("leads to no module").then_some(path.len());
    match &group.kind {
    names: &[OpenedName],
    native_char: std::sync::Arc<ModuleExports>,
    native_nat: std::sync::Arc<ModuleExports>,
    native_string: std::sync::Arc<ModuleExports>,
    next_file: u32,
    passed_over: Vec<(String, Span, String)>,
    pats.iter().map(one).collect()
    prim: std::sync::Arc<ModuleExports>,
    prog: &Program,
    pub clauses: Vec<Clause>,
    pub elims_elsewhere: usize,
    pub fn extent(&self) -> Span {
    pub fn module(
    pub fn new() -> Reader {
    pub fn only_variables(&self) -> bool {
    pub fn readings(&self, prog: &Program) -> Vec<(Readings, Vec<TokIx>)> {
    pub fn readings(&self, prog: &Program, fixed: &[TokIx], without: Option<usize>) -> Readings {
    pub fn spelled(&self) -> &str {
    pub fn text(
    pub functions: Vec<Function>,
    pub home: Rc<Home>,
    pub module_parameters: Vec<TokIx>,
    pub modules: BTreeMap<String, Module>,
    pub name: TokIx,
    pub owner: TokIx,
    pub prog: Program,
    pub stopped: Option<String>,
    pub text: Rc<Text>,
    pub ty: TmRef,
    pub under: Option<(TokIx, TmRef)>,
    pub unscoped: Vec<(String, Span, String)>,
    resolve: &mut dyn Modules,
    Scoped, ScopedKind, Scoper, Site, Toks, enter_unscoped,
    Some(match p {
    Some(Pat::Con { con, span, pats })
    span: Span,
    starts.into_iter().find_map(|start| {
    t: TmRef,
    telescope,
    toks: Toks<'_>,
    unscoped: Vec<(String, Span, String)>,
    while let Tm::App(f, arg) = ast.get(head) {
    why: &str,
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
    };
    };
    };
    };
    };
) -> FieldsOpened {
) -> Option<Pat> {
) -> Option<String> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! a session that admits every group by its names alone. Nothing is elaborated here and the clause
//! compiler is never entered, so what comes out is the patterns and declarations as written, with
//! From source text to what [`crate::decide`] reads: antt's own parser and scope checker, driven by
//! names resolved, and each `pattern abbrev` written out from its text.
/// `below` (`lib.A.`). The first is taken that names a module with a text, other than `from`.
/// `p` with each `pattern abbrev` replaced by what its clause writes. `None`: one writes more than constructors, tuples, `tt`, its arguments and such names. `blank`: a token for a `_`.
/// A function with at least one clause, top-level or `where`-bound.
/// clauses.
/// declaration its sort and constructors, a record itself and its fields.
/// fields which one group lists. Only an operator's fixity hangs on it.
/// How many `elim` expressions stand in those declarations of a group that are no functions with
/// One text, read.
/// The fields that the names of an `open` line may be. No type is known here, so of the records read so far the last is taken that has all the
/// The module that the refusal `why` names, if any: `why` begins with a dotted name in backticks. Each prefix of the name is tried as written, the longest first, then behind each of
/// The session's side of scope checking, names only: a function becomes a definition, a data
/// The term `t` as a pattern, with what is `given` for each variable where it first stands, and `_` where it stands again.
/// The texts read so far, in one table of names.
fn as_a_pattern(
fn each_written_out(prog: &Program, pats: &[ArgPat], blank: TokIx) -> Option<Vec<ArgPat>> {
fn elims_elsewhere(group: &Scoped) -> usize {
fn fields_by_their_names(
fn module_on_the_path(
fn written_out(prog: &Program, p: &Pat, blank: TokIx) -> Option<Pat> {
impl Admit for Names {
impl Function {
impl Module {
impl Names {
impl Reader {
pub struct Function {
pub struct Module {
pub struct Reader {
struct Names {
use antt_elab::ast::{
use antt_elab::scope::{
use antt_elab::session::{self, Modules};
use antt_elab::span::Span;
use antt_elab::token::TokIx;
use antt_native::{char, nat, string};
use antt_terms::native::NativeModule;
use antt_terms::StackBudget;
use antt_text::atoms::Unmarked;
use crate::decide::{
use std::collections::BTreeMap;
use std::rc::Rc;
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
};
};
};
