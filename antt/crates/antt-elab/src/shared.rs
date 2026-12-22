





























                                "its normal form",
                                args,
                                con,
                                kids: Vec::with_capacity(args.len()),
                                limit,
                                of: self.data_type(c, next_ty),
                                ty,
                                value,
                            &globals.data(s.data).expect("declared").sorts[s.sort as usize].name,
                            (false, false) => "}",
                            (false, true) => " }",
                            (self.r.m).holds_beside(size_of::<Open<'h>>() + 4 * args.len());
                            (true, _) => "⦄",
                            ))
                            *t,
                            .write_constructor(globals.data(c.data).expect("declared"), c.con)?,
                            crate::session::Reader::At(&home),
                            globals,
                            None
                            NotShared::Kernel(antt_text::session::not_printed(
                            self.used_at(k, ty);
                            Some(k)
                            stack,
                            stack.push(Open {
                            text.ends_with(antt_text::show::close_brace_needs_a_space_after);
                            todo.push(Todo::Close(field));
                            todo.push(Todo::Node(kid, false, false));
                            todo.push(Todo::Node(kid, true, false));
                            todo.push(Todo::Open(field));
                            todo.push(Todo::Text(" "));
                            Vec::new(),
                            });
                        );
                        )?,
                        *t
                        .collect()
                        .map(|(module, there)| (module.to_string(), there.to_string())),
                        .map(|row| row.name)
                        // (an implicit argument is given by its name)
                        _ => unreachable!("a node is a constructor's or a sort's"),
                        _ => {
                        continue;
                        continue;
                        continue;
                        continue;
                        KernelRef::Con(c) => names
                        KernelRef::Sort(s) => names.write(
                        let apart =
                        let home = antt_text::show::Home::default();
                        let lit = crate::session::printed(
                        let name = crate::names::written(&field.name);
                        None => {
                        Some(&k) => {
                        Some(Some(field)) => {
                        text.push(' ');
                        text.push_str(" = ");
                        text.push_str(&lit.map_err(|limit| {
                        text.push_str(&name);
                        text.push_str(crate::names::bracket_pair(field.instance, &name).0);
                        text.push_str(match (field.instance, apart) {
                        text.push_str(s);
                        UNTYPED
                        }
                        }
                        }
                        }
                        });
                        })?);
                    "`{shown}` is private to its module (it is not marked `pub`), so no text outside could name it"
                    "`{shown}`, or a block around it, is not marked `pub`. If a block of this file passes it on, ask from a file that imports this one"
                    "it holds {what}, and only constructors of data types and native literals can be printed so"
                    (crate::exports::list(m, src, &toks, &cst).into_iter())
                    *t = if *t < UNTYPED && is_plain(*t) {
                    .into(),
                    .saturating_add(written[k])
                    .saturating_add(written[signature(k)]);
                    // (The text is read back. `{-` opens a comment and `{!` a probe, `-}` and `!}` close them, and a name may begin
                    // or end so: a space keeps each brace from such a character, as in `crate::names::braces`)
                    1
                    break;
                    clippy::disallowed_methods,
                    continue;
                    heads.insert(item, w);
                    let con = self.r.con(c);
                    let dom = self.r.m.pi_dom(pi);
                    let earlier = |_: &mut Machine<'h>, j| args.get(j);
                    let levels = Vec::from_iter(levels.iter().map(Level::to_string));
                    let t = &mut ty[j as usize];
                    let t = self.r.literal(value);
                    let ty = self.type_of(con, next_ty);
                    let w = match item {
                    match hidden.and_then(|h| h.get(i)) {
                    match self.met.get(&value) {
                    next = args.get(k);
                    next_ty = (top.of).map(|of| self.r.m.entry_type(of, top.con.con, k, earlier));
                    Node::Con(c, kids) => (KernelRef::Con(*c), &[][..], kids),
                    Node::Lit(t) => {
                    Node::Sort(s, levels, kids) => (KernelRef::Sort(*s), &**levels, kids),
                    None => (path.rsplit_once('.'))
                    reason = "read when the check is over, for a text that is shown"
                    return Ok(done.expect("the stack is empty only once the root is finished"));
                    self.value(it, Some(dom)).ok()?
                    Some(module) => Some((module.to_string(), bare.to_string())),
                    Some(self.node(Node::Lit(t)))
                    text.push(' ');
                    text.push('(');
                    text.push_str(&called(j));
                    text.push_str(&crate::names::braces(levels.join(", ")));
                    todo.push(Todo::Text(")"));
                    Todo::Close(field) => {
                    Todo::Node(j, a, d) => (j as usize, a, d),
                    Todo::Open(field) => {
                    Todo::Text(s) => {
                    written[j as usize]
                    }
                    }
                    }
                    }
                    }
                    }
                    } else {
                    };
                    };
                "`{shown}` is declared in no module, so no text could name it"
                "antt found no way to write `{}` in a module beside this file, so the text could not name it: {why}",
                "its normal form",
                "its type is not a data type whose arguments are data types and first-order data"
                "the text would have over {} million nodes (the value has {values} as a graph); either the value or its type is that large, or the sharing lies in values that have no one type that can be written, which are written out at every use",
                #[expect(
                && (saves >= WORTH_A_NAME || written[k] > LARGEST_BODY);
                && k != root
                && row.site.span.start == row.site.span.end;
                && ty[k] < UNTYPED
                (kids.into_iter()).fold(head, |f, x| ts.add(Tm::App(f, x)))
                ));
                ),
                ),
                )]
                *names.declared.entry(word).or_insert(0) += 1;
                ..crate::message::Import::module(m)
                .chain(names.qualifiers.values().map(String::as_str));
                .chain(self.module.as_deref())
                .collect(),
                .for_each(|&j| reached[j as usize] = true);
                .iter()
                .kids()
                .map(|around| [false, true].map(|importing_it| around.beside(importing_it))),
                _ => return Err(what_it_is(self.r.m, value)),
                _ => {
                _ if Machine::is_literal(value) => {
                a.saturating_add(if named[j as usize] {
                antt_text::refusal::Refusal::of_words(antt_terms::globals::limit_error(met)),
                continue;
                continue;
                continue;
                crate::names::shown(full)
                done = Some(k);
                false => called(k),
                false => format!(
                false => write(m).into_owned(),
                false => writeln!(imports, "use {} as {}", from(m), write(q)),
                for &j in nodes[k].kids() {
                for (i, &kid) in kids.iter().enumerate().rev() {
                globals.limits().stack,
                if !heads.contains_key(&item) {
                if !levels.is_empty() {
                if as_argument && !(kids.is_empty() && levels.is_empty()) {
                if k < args.len() {
                if named[j] && !defined {
                implicit.insert(row.kernel, &row.telescope);
                in_value[j as usize] |= in_value[k];
                LARGEST_TEXT / 1_000_000
                let (item, levels, kids) = match &nodes[j] {
                let (j, as_argument, defined) = match t {
                let (k, args) = (top.kids.len(), top.args);
                let head = ts.add(Tm::DataTy(*sort, ts.level_args(&levels)));
                let hidden = implicit.get(&item);
                let k = self.node(Node::Con(open.con, open.kids.into()));
                let levels = Vec::from_iter(levels.iter().map(|it| ts.level(it.clone())));
                let open = stack.pop().expect("it was just looked at");
                let rows = checked.table.rows().map(|it| it.1);
                let shown = rows.filter(|row| row.site.file == r.file && !row.private);
                let Some(top) = stack.last_mut() else {
                match path.strip_suffix(bare).and_then(|m| m.strip_suffix('.')) {
                met: Map::default(),
                names: using.iter().map(|b| b.to_string()).collect(),
                nodes: Vec::new(),
                None => "its module is private to this file's module and the modules below it. Mark the `mod` line on the way to it `pub`, or pass the item on by a `pub` line in this file",
                q.push('\'');
                r,
                r.plugin.as_ref().is_some_and(|it| it.built.is_some())
                reached[signature(k)] = true;
                return refuse(format!(
                return shown.map(|row| row.name.clone()).collect();
                same: Map::default(),
                self.met.insert(open.value, k);
                self.r.m.holds_beside(16);
                self.used_at(k, open.ty);
                Some(_) => "no path leads from there to its module. antt can miss a module that this file does not import: a `use` line for one that passes the item on may help",
                stack,
                text.push_str(&heads[&item]);
                Todo::Node(k as u32, false, true),
                Todo::Node(sort, false, false),
                Todo::Text(" = "),
                Todo::Text("\n"),
                Todo::Text("\n"),
                Todo::Text(&head),
                top.kids.extend(done.take());
                true => crate::names::written(own).into_owned(),
                true => crate::names::written_behind_package(m),
                true => format!(
                true => writeln!(imports, "use {}", from(m)),
                ty: Vec::new(),
                under: at.lv,
                uses[j as usize] += 1;
                uses[ty[k] as usize] += 1;
                View::Con(c, args) => {
                View::Data(..) => Some(self.sort(it)).filter(|&k| k != UNTYPED)?,
                whole = whole
                why,
                |(toks, cst)| {
                |_| BTreeSet::new(),
                || self.declared.contains_key(q.as_str())
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } else {
                })
                },
                };
                };
                };
            "a path constructor, or a composite or a coercion in a higher or indexed type"
            (w.value(v, Some(ty))).map(|root| (w.nodes, w.ty, root, root_ty))
            )
            ))
            ))
            )));
            ));
            );
            );
            .filter(|&k| k < UNTYPED);
            .map_err(NotShared::Kernel)?;
            .ok()
            .then_some(SortRef { data, sort })
            // (a module that a plug-in builds, or that comes from an interface, has no text to read)
            // (a path leads there from the file itself: so only a `mod` line of the file's own module bars the way)
            // (the value itself is for whoever takes the text for a module; the definitions that it is made of are not.
            // (under its own name, which might hold a dot; else under the one name of the row that renames it)
            // `next` is a finished node, or a constructor to go into
            // a finished node goes to the constructor that waits for it; one that has all its
            // Each unfolds everywhere: the text stands for one value, and `refl` shows that it is that value)
            // fields is finished in its turn
            /// ` {x = ` or ` ⦃x = `, for the argument of this binder
            /// a node; whether it stands as an argument; whether its own definition is being written
            /// the closer of such a group
            ];
            around: (self.table.around.as_ref())
            checked: self,
            Close(&'t ImplicitBinder),
            crate::parse_file(src, stack).map_or_else(
            declared: Map::default(),
            definitions += 1;
            definitions,
            Err(e) => return Err(failed(e)),
            exports: BTreeMap::new(),
            false => format!("{own}·"),
            for &j in nodes[k].kids() {
            for word in parts.chain([name]).filter(|_| !of_a_core_text) {
            if !(reached[k] && (named[k] || k == root)) {
            if !reached[k] {
            if let Some(r) = report.filter(built) {
            if matches!(row.kernel, KernelRef::Con(_) | KernelRef::Sort(_)) {
            if named[k] || k == root {
            if ty[k] < UNTYPED {
            if ty[k] == UNTYPED {
            if uses[k] == 0 {
            imports: BTreeMap::new(),
            kids.push(match self.r.m.view(it) {
            let (pi, it) = (self.r.m.force(rest), self.r.m.force(x));
            let (stack, why) = (
            let _ = match m.rsplit('.').next() == Some(q.as_str()) {
            let _ = write!(text, "\n{mark}{head} : ");
            let _ = writeln!(imports, "{}", crate::names::use_line(&line));
            let at = r.holding(&symbols);
            let built = |r: &&crate::session::ModuleReport| {
            let head = match k == root {
            let library = antt_text::show::first_name(m);
            let line = crate::message::Import {
            let line = line.by_the_path_as_written(&from(&path(m)));
            let m = &*path(m);
            let mark = if k == root { "abbrev pub " } else { "abbrev " };
            let mut brought = (names.imports.values().flatten().copied())
            let mut done = match self.r.m.view(value) {
            let mut q = m.rsplit('.').next().unwrap_or(&m).to_string();
            let mut todo = vec![
            let mut w = Walk {
            let name = crate::elab::in_its_block(&row.name, row.kind);
            let of_a_core_text = crate::session::may_be_a_native_childs(row.site.file)
            let parts = crate::elab::parts_of(name);
            let report = checked.modules.iter().find(|r| r.name == m);
            let root_ty = w.sort(ty);
            let saves = u64::from(uses[k].saturating_sub(1)).saturating_mul(written[k] - 1);
            let sort = signature(k) as u32;
            let src = report.map_or(own, |r| &*r.src);
            let ty = w.r.eval(at, its_type);
            let v = w.r.eval(at, body);
            let value = self.r.datum(next).ok_or(STUCK)?;
            let why = match self.checked.table.out_of_reach(full) {
            loop {
            match library == own || brought.any(|name| name == library) {
            modules: (self.modules.iter().map(|m| m.name.as_str()))
            named[k] = matches!(nodes[k], Node::Con(..))
            Node(u32, bool, bool),
            Node::Con(_, kids) | Node::Sort(_, _, kids) => kids,
            Node::Con(con, _) => ts.add(Tm::Con(*con, ts.args(&kids))),
            Node::Lit(_) => &[],
            Node::Lit(t) => *t,
            Node::Sort(sort, levels, _) => {
            nodes: values,
            nodes[k]
            None => return Ok((m.to_string(), bare.to_string())),
            None => spelled.rsplit('.').next().unwrap_or(&spelled),
            None => ty.map_or(UNTYPED, |ty| self.sort(ty)),
            NotShared::Kernel(antt_text::session::not_computed(
            NotShared::Refused(format!(
            Ok(Err(what)) => {
            Ok(Ok(walked)) => walked,
            Open(&'t ImplicitBinder),
            qualifiers: BTreeMap::new(),
            r.m.computes_at_length = true;
            rest = self.r.m.pi_cod(pi, x);
            return cut(prefix.len() - 1);
            return Err(NotShared::Refused(format!(
            return Err(NotShared::Refused(match own == bare {
            return k;
            return k;
            return None;
            return Ok(crate::names::written(bare).into_owned());
            return Ok(shown.into_owned());
            return refuse(
            return refuse("it has level parameters, so it has no one value: print an instance of it, a definition without them".into());
            return refuse("it was admitted without a body".into());
            return refuse(format!(
            return self.write(&con.name);
            return Some(self.r.m.data_value(data, plain.sort, self.under, &[]));
            self.imports.entry(m).or_default().insert(bare);
            self.qualifiers.insert(m.clone(), q);
            self.r.m.meter.tick_steps(1);
            Some(_) => "shared",
            Some(_) => None,
            Some(antt_text::show::Spelling::OutOfReach(_)) => importing_it.way_to(full),
            Some(sort) => self.node(Node::Sort(sort, [].into(), [].into())),
            Some(Spelling::Through(path)) => {
            src,
            stack,
            stem.push('·');
            Text(&'t str),
            text: imports + &text,
            true => "shared·".to_string(),
            ty
            UNTYPED
            way => way,
            while let Some(t) = todo.pop() {
            while self.qualifiers.values().any(|other| *other == q)
            written[k] = (nodes[k].kids().iter()).fold(1u64, |a, &j| {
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
            }));
            });
            });
            };
            };
            };
            };
            };
            };
            };
        &'s self,
        &mut self,
        &self,
        (d.params.is_empty() && d.level_params == 0 && indices == 0)
        (in_value[root], uses[root], uses[root_ty as usize]) = (true, 1, 1);
        *(names.declared.entry(crate::session::PRIM_MODULE_NAME)).or_insert(0) += 1;
        *known = if *known == UNSEEN || *known == ty {
        .and_then(|m| cut(m.len()))
        // (a block that is not `pub` may have its names passed on)
        // (a name of the text hides a library of its spelling)
        // (a name with a hole is an operator's, and so would be any name made from it)
        // (an `as` name is written behind its module's qualifier: whether it is free in the text is not looked into)
        // (as `antt nf` looks at it: abstract definitions unfold too, and a body may have been left out)
        // (the prelude is open in every file, and its names are written in full)
        // (the prelude's names are written behind `Prim`)
        // ---- how often a node is used, from the root down: in a value, and in the type of a value,
        // ---- the graph
        // ---- the kernel's word that this is the value, at this type
        // ---- the names
        // ---- the text
        // ---- what is written after all: the root's definition, and whatever a written definition
        // ---- which nodes get a definition. `written`: a node's size where it is written out, a
        // a type that could not be written: that is used nowhere.)
        // definition's name counting as one.
        // each argument at its type, read along the sort's own type, `(ps : Γ) → (δ : Δ) → Type ℓ`
        // names in its body or in its signature
        // the module's last segment, primed until it is no other module's here and no declared name
        // the node twice (the list, the key), its children twice, its type, the map's slot
        // what is still to be written of the line in hand, last first
        // What stands inside a value without a type has none either, unless its type is its sort's name.
        // which arguments of a constructor or a sort are implicit, under what names
        // which is written if that value gets a definition. (The list also holds what was walked of
        _ => "a type, or a cubical form",
        _ if v.neutral() => STUCK,
        bare: &str,
        con: u32,
        crate::session::confirmed(globals, d, term, "its normal form")
        data: &'s antt_terms::data::DataDecl,
        drop(region);
        enum Todo<'t> {
        for (_, row) in self.table.rows() {
        for (m, q) in &names.qualifiers {
        for (m, using) in &names.imports {
        for k in (0..n).rev() {
        for k in (0..n).rev() {
        for k in (0..n).rev() {
        for k in 0..n {
        for k in 0..n {
        for x in args.iter() {
        full: &str,
        if !(self.out_of_reach(&con.name)).is_some_and(|it| it.is_out_of_reach()) {
        if !crate::session::is_builtin_module(m) && !passed_on && !self.exported(m).contains(bare) {
        if !self.qualifiers.contains_key(&m) {
        if counted && there == bare && self.declared.get(bare) == Some(&1) {
        if def.level_params > 0 {
        if full.starts_with(prefix) {
        if let Some(&k) = self.met.get(&ty) {
        if let Some(&k) = self.same.get(&n) {
        if let Some(plain) = self.plain_sort(con) {
        if m == "Prim" {
        if root_ty == UNTYPED {
        if whole > LARGEST_TEXT {
        k
        k
        let (checked, own, stack) = (self.checked, self.src, self.stack);
        let (data, con) = (self.r.m.con_place(c).0, self.r.con(c));
        let (data, sort) = (con.data, d.cons[con.con as usize].sort);
        let (levels, ts) = (self.r.m.terms.levels(lv.levels()).iter(), self.r.ts);
        let (m, bare) = (&full[..full.len() - own.len() - 1], own);
        let (m, there) = self.module_written(full, m, bare)?;
        let (mut next, mut next_ty) = (root, root_ty);
        let (mut rest, mut kids) = (self.r.m.function(ty).0, Vec::with_capacity(args.len()));
        let (n, root) = (nodes.len(), root as usize);
        let (nodes, ty, root, root_ty) = match walked {
        let [without_the_file, importing_it] = self.around.as_ref()?;
        let bare = con.name.rsplit('.').next().unwrap_or(&con.name);
        let called = |k: usize| crate::names::written(&format!("{stem}{k}")).into_owned();
        let con = &data.cons[con as usize];
        let counted = !full.starts_with(crate::report::ARITH);
        let d = (self.r.g.data(con.data)).expect("a value's constructor is declared");
        let d = self.lookup_written(name).ok_or(NotShared::Unknown)?;
        let data = DataId(self.r.m.outer_id(data.0).1);
        let def = globals.def(d).ok_or(NotShared::Unknown)?;
        let failed = |met| {
        let from = |m: &str| {
        let full = &*self.checked.table.as_asked(&self.checked.globals, full);
        let globals = &self.globals;
        let indices = d.sorts[sort as usize].nindices;
        let is_plain = |t: u32| matches!(&nodes[t as usize], Node::Sort(_, levels, kids) if levels.is_empty() && kids.is_empty());
        let k = k.expect("2³² nodes are more than any memory limit lets a task hold");
        let k = self.sort_anew(ty).unwrap_or(UNTYPED);
        let k = u32::try_from(self.nodes.len())
        let kids = Vec::from_iter(node.kids().iter().map(|&k| made[k as usize]));
        let known = &mut self.ty[k as usize];
        let levels = levels.map(|&l| ts.get_level(self.r.level(l))).collect();
        let looked = antt_terms::store::catch_resource_limit(looked).map_err(failed)?;
        let looked = || crate::session::looked_at(globals, d);
        let mut definitions = 0;
        let mut heads: Map<KernelRef, String> = Map::default();
        let mut implicit: Map<KernelRef, &[Option<ImplicitBinder>]> = Map::default();
        let mut imports = String::new();
        let mut in_value = vec![false; n];
        let mut named = vec![false; n];
        let mut names = Names {
        let mut reached = vec![false; n];
        let mut stack: Vec<Open<'h>> = Vec::new();
        let mut stem = match own.contains(antt_text::atoms::HOLE) {
        let mut text = String::new();
        let mut ty = ty;
        let mut uses = vec![0u32; n];
        let mut whole: u64 = 0;
        let mut written = vec![0u64; n];
        let own = antt_text::names::bare(bare);
        let own = match antt_text::names::made_last(&spelled) {
        let passed_on = own != bare && self.out_of_reach(full).is_some();
        let path = |m| self.table.home.mounts.written(m);
        let refuse = |why: String| Err(NotShared::Refused(why));
        let region = globals.terms().scratch_unless_open();
        let shown = crate::names::shown(full);
        let signature = |k: usize| if k == root { root_ty } else { ty[k] } as usize;
        let size = size_of::<Node>() + 4 * n.kids().len();
        let Some((body, its_type, symbols)) = looked else {
        let Some((m, bare)) = home(&self.modules, &self.checked.table.native_children, full) else {
        let sort = SortRef { data, sort };
        let spelled = crate::names::spelled(name);
        let term = antt_terms::store::catch_resource_limit(term).map_err(failed)?;
        let term = || term_of(globals.terms(), &nodes, root, root_ty);
        let through = match self.out_of_reach(full) {
        let ty = self.r.m.force(ty);
        let ty = self.r.m.force(ty?);
        let ty = self.write(&data.sorts[con.sort as usize].name)?;
        let values = in_value.iter().filter(|v| **v).count();
        let View::Data(data, sort, lv, args) = self.r.m.view(ty) else {
        let walked = crate::values::over_the_items(globals, globals.limits(), |r| {
        let write = crate::names::written;
        loop {
        m: &str,
        made.push(match node {
        match self {
        match self.plain_sort(con) {
        match without_the_file.way_to(full) {
        matches!(self.r.m.view(ty), View::Data(of, ..) if of == data).then_some(ty)
        name: &str,
        Ok(crate::names::shown(&format!("{}.{there}", self.qualifiers[&m])).into_owned())
        Ok(format!("{ty}.{}", crate::names::written(bare)))
        Ok(Shared {
        reached[root] = true;
        return cut(crate::session::builtin_module_of(full, children)?.len());
        self.exports.entry(m).or_insert_with(|| {
        self.met.insert(ty, k);
        self.nodes.push(n.clone());
        self.r.m.holds_beside(16);
        self.r.m.holds_beside(2 * size + 4 + 16);
        self.r.m.meter.probe();
        self.same.insert(n, k);
        self.ty.push(UNSEEN);
        Some(self.node(Node::Sort(sort, levels, kids.into())))
        src: &'s str,
        stack: antt_terms::StackBudget,
        through.ok_or_else(|| {
        use antt_text::show::Spelling;
        View::Data(..) | View::Record(..) => SHORT,
        View::Function if m.has_lenv(v) && m.kind(v) != Kind::Line => SHORT,
        View::Lam(..) | View::Function | View::ExtLam(_) => "a function or a path",
        View::PathCon(..) | View::Cube(Kind::FHCom | Kind::FCoe | Kind::HComType) => {
        View::Rec(..) => "a record's value",
        while (self.table.rows()).any(|(_, row)| row.name.starts_with(&stem)) {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else {
        })
        })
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
    (antt_text::show::may_be_its_module(full).find(|m| modules.contains(m)))
    ) -> Result<(String, String), NotShared> {
    ) -> Result<Shared, NotShared> {
    ) -> Result<String, NotShared> {
    ///
    ///
    /// ([`WORTH_A_NAME`]), and a node whose body would be large ([`LARGEST_BODY`]); but only a node with one
    /// [`LARGEST_TEXT`] written nodes. Runs the evaluator: call on the kernel's large stack, whose
    /// `m` through one that passes `m` on, `lib.Open.K` for `lib.Hid.K`. With it, the item's name there: `bare`, its name in `m`, or the `as` name under
    /// `src` is the checked file's text.
    /// a constructor over its fields
    /// a data type: a sort, its level arguments, its parameters and indices
    /// a native literal, as its read-back
    /// and first-order data. Calls itself as deep as types stand inside types, so it probes the stack.
    /// budget is `stack`.
    /// by module, as a module beside the file can write it ([`Self::module_written`]): the bare names that a `use` line brings in from it
    /// by module, likewise: the name under which a `use` line brings the module itself in, where a name of it is written
    /// computing or printing met a limit, or the kernel did not confirm the value, as for [`Checked::normal_form`]
    /// data types and native literals; a name that the text could not import; a text of over
    /// declared by that name; else qualified by the name under which the text brings its module in.
    /// definitions `name·K` (`shared·K` if `name` is an operator; with more dots where a declared name starts with that stem) that keep the value's sharing.
    /// every module that the session holds, the file's own among them
    /// for each node that is a value: the node of its type, or [`UNSEEN`] or [`UNTYPED`]
    /// found), as the text of a module: `name`'s last segment defined anew, at its type, over
    /// how many constructors and literals the value has as a graph, equal ones counted once
    /// how many definitions the text has, the root's among them
    /// how often a bare name is declared in all that the session holds, by itself or as a part of an operator's name. What a core text declares is left out, and always written qualified.
    /// How such a module writes the module that a `use` line takes the item `full` from: `m`, if a path leads there. Else a module that passes the item on, or the text of
    /// How the item `full` is written in a new module beside the checked file, if no path leads from there to its module ([`crate::elab::around::Around::way_to`]).
    /// its data type, if the types of its fields can be told
    /// its type's node, or [`UNTYPED`]
    /// memory.
    /// neither a constructor's value nor a literal.
    /// no admitted definition has the name
    /// own, so a deep value costs memory and not the thread's stack. `Err`: what was met that is
    /// qualified
    /// Refused: a definition with level parameters or without a body; a type other than a data type
    /// the checked file's own text
    /// The constructor number `con` of `data`: by its own name ([`Self::write`]). Or, where the text has no way to write that, behind its data type, `N.s`, which is read
    /// The data type under whose parameters the fields of `c` have their types.
    /// The kernel name `full` as the text writes it: bare, if nothing else that the session holds is
    /// the module's text
    /// The node for `n`, made if there is none. What the walk holds is counted against the task's
    /// the node of a constructor's value, and of a data type ([`UNTYPED`]: it cannot be written)
    /// The node of the type `ty`, or [`UNTYPED`] unless it is a data type whose arguments are data types
    /// The node of the type of a value made by `con` that stands where a `ty` is wanted.
    /// The node of the value `root`, which stands where a `root_ty` is wanted. It keeps a stack of its
    /// The normal form of the admitted definition `name` ([`Checked::normal_form`] says how it is
    /// The sort of `con`'s values, if their type is that sort's name alone.
    /// the symbols under which all is read
    /// The text is for such a module, and not for the file itself, which also sees what is private to it: its own `mod` lines that are not `pub`.
    /// The value `k` is used at the type `ty`.
    /// the value, or where it is declared, is outside what this command prints: the reason, a clause
    /// to stand after a colon
    /// type that can be written ([`UNTYPED`]). Any other is written out wherever it is used.
    /// what a module exports, read off its parse tree ([`crate::exports`])
    /// What gets a definition: a node that is used more than once, if that saves enough
    /// what lies around a new module beside the checked file, for which the text is written: one that does not import the file, and one that does
    /// What the file itself passes on is taken only where there is no other way: a text that imports the file is read only if all of the file is admitted.
    /// wherever the type is.
    /// which that module passes it on. Refused where antt finds no such module.
    /// whose arguments are data types and first-order data; a value that holds anything but constructors of
    args: Run<'h>,
    around: Option<[crate::elab::around::Around; 2]>,
    checked: &'s Checked,
    clippy::disallowed_fields,
    clippy::disallowed_methods,
    Con(ConRef, Box<[u32]>),
    con: ConRef,
    const SHORT: &str = "a type, or a constructor or eliminator short of arguments";
    declared: Map<&'s str, u32>,
    exports: BTreeMap<&'s str, BTreeSet<String>>,
    fn data_type(&mut self, c: ConId, ty: Option<Val>) -> Option<Val> {
    fn exported(&mut self, m: &'s str) -> &BTreeSet<String> {
    fn kids(&self) -> &[u32] {
    fn module_written(
    fn node(&mut self, n: Node) -> u32 {
    fn out_of_reach(&self, full: &str) -> Option<antt_text::show::Spelling> {
    fn plain_sort(&self, con: ConRef) -> Option<SortRef> {
    fn sort(&mut self, ty: Val) -> u32 {
    fn sort_anew(&mut self, ty: Val) -> Option<u32> {
    fn type_of(&mut self, con: ConRef, ty: Option<Val>) -> u32 {
    fn used_at(&mut self, k: u32, ty: u32) {
    fn value(&mut self, root: Val, root_ty: Option<Val>) -> Result<u32, &'static str> {
    fn write(&mut self, full: &'s str) -> Result<String, NotShared> {
    fn write_constructor(
    for node in nodes {
    for prefix in ["Prim.Axiom.", "Prim.Derive.", "Prim."] {
    if full.starts_with(crate::session::NATIVE_MODULE_PREFIX) {
    imports: BTreeMap<String, BTreeSet<&'s str>>,
    Kernel(antt_text::refusal::Refusal),
    kids: Vec<u32>,
    let cut = |m: usize| (full.len() > m + 1).then(|| (&full[..m], &full[m + 1..]));
    let mut made = Vec::with_capacity(nodes.len());
    Lit(TmId),
    match m.view(v) {
    met: Map<Val, u32>,
    modules: Vec<&'s str>,
    nodes: Vec<Node>,
    of: Option<Val>,
    pub definitions: usize,
    pub fn normal_form_shared<'s>(
    pub nodes: usize,
    pub text: String,
    qualifiers: BTreeMap<String, String>,
    r: &'w mut Reader<'a, 'h>,
    reason = "everything here is read after the check has ended, never inside a group's elaboration"
    Refused(String),
    same: Map<Node, u32>,
    Sort(SortRef, Box<[Level]>, Box<[u32]>),
    src: &'s str,
    stack: antt_terms::StackBudget,
    ts.add(Tm::The(made[ty as usize], made[root]))
    ty: u32,
    ty: Vec<u32>,
    under: Lenv,
    Unknown,
    value: Val,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#![allow(
#[derive(Clone, PartialEq, Eq, Hash)]
)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//! (`docs/slow-checks/4-long-run.md`). Here the VALUE is walked, not its read-back. One
//! `antt nf --shared`: the normal form of a definition whose value is closed first-order data, printed
//! `antt nf` prints a tree. A value that a computation built can be small as a graph and beyond
//! as a module of definitions that keeps the sharing the value has in the task's memory.
//! confirms that the definition equals the graph, taken as a term. The text is written from that graph. To
//! constructor's value in memory is one node, however many places hold it, and a node that is used
//! each value's type along, and a type is a node like any other: a sort over its arguments.
//! learn that the text is the value too, prove it: `refl` between the printed name and the original.
//! often enough gets a definition of its own. A definition needs a signature, so the walk carries
//! printing as a tree: 53,603 nodes against 6 × 10⁸³ in the case that this was made for
//! The text is written for a new module beside the checked file: its `use` lines name each module as such a module can write it.
//! The walk is over the elaborator's values, which are not trusted: before anything is printed, the kernel
/// (uses − 1) × (its written size − 1). Below that a name with its signature costs more than it saves.
/// A constructor whose fields are being walked.
/// A node that is used more than once gets a definition if that saves this many written nodes:
/// A node whose written size passes this gets a definition though it is used once: a definition's
/// A walk over closed values and their types. Children come before parents, and equal nodes are one.
/// at two types (`nil`), or at a type that [`Walk::sort`] cannot write.
/// body is one kernel task, and the reader follows its nesting on the stack.
/// For the refusal: what a value is that is no first-order data.
/// In [`Walk::ty`]: no use of the node has been seen yet.
/// In [`Walk::ty`]: the node has no one type that can be written, so it gets no definition. It was met
/// longest of `modules` that the name begins with. `children`: as for [`crate::session::builtin_module_of`].
/// The graph as a term: the node `root`, at the type `ty`.
/// The module that declares the kernel name `full`, and the bare name: a built-in module, or the
/// The names that the text uses: how each is written, and the imports that they need.
/// The whole text has at most this many written nodes (a whole number of millions: the refusal says so).
/// What [`Checked::normal_form_shared`] answers.
/// Why [`Checked::normal_form_shared`] has no text.
const LARGEST_BODY: u64 = 2_000;
const LARGEST_TEXT: u64 = 5_000_000;
const STUCK: &str = "a stuck term (it rests on a definition without a body)";
const UNSEEN: u32 = u32::MAX;
const UNTYPED: u32 = u32::MAX - 1;
const WORTH_A_NAME: u64 = 16;
enum Node {
fn home<'a>(modules: &[&'a str], children: &[&str], full: &'a str) -> Option<(&'a str, &'a str)> {
fn term_of(ts: &Terms, nodes: &[Node], root: usize, ty: u32) -> TmId {
fn what_it_is(m: &Machine<'_>, v: Val) -> &'static str {
impl Checked {
impl Node {
impl<'h> Walk<'_, '_, 'h> {
impl<'s> Names<'s> {
pub enum NotShared {
pub struct Shared {
struct Names<'s> {
struct Open<'h> {
struct Walk<'w, 'a, 'h> {
use antt_terms::level::Level;
use antt_terms::syntax::{ConRef, DataId, SortRef, Terms, Tm, TmId};
use antt_values::{ConId, Kind, Lenv, Machine, Run, Val, View};
use crate::ast::ImplicitBinder;
use crate::elab::KernelRef;
use crate::hash::Map;
use crate::session::Checked;
use crate::values::read::Reader;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;
}
}
}
}
}
}
}
}
}
}
}
}
}
