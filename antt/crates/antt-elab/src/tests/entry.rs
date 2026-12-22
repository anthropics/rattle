










































































































































































































































































                                    group,
                                    name_of,
                                    names.toks(),
                                    UNLIMITED
                                "{what}: {unbound:?}"
                                ),
                                ..
                                b"",
                                crate::incr::key::GroupKey::scoping_fault(
                                fixity,
                                format!("constructor of {}", row(sort).name)
                                GroupKey::scoping_fault(names.toks(), name_of, group, budget);
                                index,
                                matches!(unbound, Some(NoKey::TooDeep(_))),
                                name_of,
                                names.toks(),
                                None
                                record,
                                UNLIMITED,
                            "{}: the builder refused it: {m}",
                            && !covered(&antt_text::atoms::canonical(&same[0].spelling))
                            && !crate::scope::is_made(&same[0])
                            )
                            );
                            );
                            .finish(group);
                            assert!(
                            assert!(matches!(key, Err(NoKey::TooDeep(_))), "{what}: {key:?}");
                            assert_eq!(
                            contents: Some(crate::ast::TmRef(0)),
                            crate::incr::key::GroupKey::begin(
                            first.as_deref().unwrap_or("?")
                            GlobalKind::Con { sort } => {
                            GlobalKind::Field {
                            k => format!("{k:?}"),
                            let budget = antt_terms::StackBudget::at_thread_entry(STACK);
                            let key = GroupKey::begin(names.toks(), name_of, b"", budget);
                            let key = key.finish_checked(group);
                            let key = key.map(|(key, ..)| key.expect("hashed").to_hex());
                            let unbound =
                            let what: String = text.chars().skip(48).take(30).collect();
                            name: None,
                            }
                            } => format!("field {index} of {}, {fixity:?}", row(record).name),
                        "{}: the builder made another tree",
                        (self.names.text(*n).to_string(), kind)
                        )
                        .any(|name| crate::scope::names_an_opened_value(tk.tokens(), name)),
                        .expect("a project");
                        .expect("a thread")
                        .expect("a thread")
                        .expect("the two walks")
                        .expect("the two walks")
                        .finish(g);
                        .finish(group);
                        .iter()
                        .join()
                        .join()
                        .map(|(tree, _)| tree),
                        .map(|it| ImportLine::new(it, Span::default())),
                        .name("runs_the_resolver_nests_by_a_loop_take_no_stack".into())
                        .spawn_scoped(s, || {
                        .spawn_scoped(s, || {
                        .stack_size(256 << 10)
                        .stack_size(STACK)
                        .then(|| Tm::Head(Head::global(GlobalId(u32::MAX - 7))))
                        .then(|| Tm::Head(Head::Local(crate::ast::BinderId::at_byte(3))))
                        _ => DeclaredKind::Def,
                        _ => None,
                        args: Vec::new(),
                        false => LeafForm::Item,
                        first.as_deref().unwrap_or("?")
                        g.ast.replace(t, Tm::Head(Head::Local(first_n)));
                        GlobalKind::Con { .. } => DeclaredKind::Con,
                        GlobalKind::Record => DeclaredKind::Record,
                        GlobalKind::Sort => DeclaredKind::Sort,
                        let kind = match row(*g).kind {
                        let path = format!("{module}.{}", row.spelling.characters());
                        let path = format!("{module}.{}", same[0].spelling);
                        let unfoldable = leaf.unfoldable && same.iter().all(|row| row.unfold);
                        line(path, false, LeafForm::Module)
                        line(path, unfoldable, LeafForm::Item)
                        None => globals.get(g).name.as_str().into(),
                        op: Head::Hole {
                        out: &crate::session::entry::Submitted<'static>| {
                        panic!(
                        parts: Vec::new(),
                        return;
                        same[0].public
                        Some(k) => k.to_string().into(),
                        super::build::canon(&group),
                        super::build::canon(rebuilt.scoped()),
                        Tm::Head(Head::Global(s, _)) => Some(*s),
                        true => LeafForm::Module,
                        || lists
                        || matches!(&group.kind, crate::scope::ScopedKind::Record(r) if r.field_opened.iter().any(Option::is_some)),
                        || opens_in_a_where_block(group)
                        })
                        })
                        },
                        };
                       pub k : N\nk = z\n\nabbrev pub G : Type 0\nG = P (z + k)\n";
                    "TIMING {} {what}: submit {:.3}s whole {:.3}s decls {n} admitted {admitted} reused {reused} on_trust {} pack {}",
                    "{} {} {:?} {} {steps:?} {metas:?} {} {errors:?} {goals:?} {owed:?} {:?} {:?} {:?} {:?}",
                    "{}\t{made}\t{canon}",
                    && e.message.finding().contains("malformed declaration")),
                    &faked,
                    &module,
                    &mut *modules,
                    &src,
                    &|g| Session::global(&fake, g).expect("a row").clone(),
                    );
                    .collect(),
                    .collect();
                    .collect();
                    .collect::<Vec<_>>()
                    .count();
                    .expect("held")
                    .expect("held")
                    .expect("the group");
                    .expect("ℕ is mentioned in add's type");
                    .filter(|d| d.status == Status::Admitted)
                    .filter(|row| row.public && !covered(row.spelling.characters()))
                    .filter(|same| {
                    .find(|g| names.toks().text(g.declared_names()[0]) == name)
                    .find_map(|k| match g.ast.get(crate::ast::TmRef(k)) {
                    .iter()
                    .map(|(n, g)| {
                    .map(|e| (&e.kind, e.span, e.message.finding(), &e.related))
                    .map(|e| (e.span, e.message.finding()))
                    .map(|g| (g.span, crate::report::goal_text(g)))
                    .map(|p| p.to_path_buf())
                    .map(|row| {
                    .map(|same| {
                    .ok()
                    .ok()?
                    .strip_prefix(r)
                    .to_hex(),
                    .to_hex(),
                    .to_string()
                    .unwrap_or_else(|m| {
                    _ => DeclaredKind::Def,
                    _ => None,
                    all.as_secs_f64(),
                    applied: at_levels(leaf),
                    assert_eq!(
                    at: FaultAt::Body,
                    at: line.at,
                    at: toks.span(leaf.path),
                    builder: Option<antt_terms::StackBudget>,
                    by_likeness: holds_an_action
                    by_paths
                    bytes.as_ref().map_or(0, Vec::len),
                    crate::ast::Tm::Head(crate::ast::Head::Global(id, _)) => Some(*id),
                    crate::incr::key::GroupKey::begin(names.toks(), name_of, b"", UNLIMITED)
                    crate::incr::key::GroupKey::begin(names.toks(), name_of, b"", UNLIMITED)
                    crate::session::resolver_for(&path, antt_terms::StackBudget::UNLIMITED)
                    d.assumed,
                    d.assumed,
                    d.auxiliary
                    d.depends_on_holes,
                    d.depends_on_holes.clone(),
                    d.depends_on_unadmitted,
                    d.kind.name(),
                    d.name,
                    d.name.clone(),
                    d.notes,
                    d.signature.name(),
                    d.span,
                    d.status,
                    d.ty = crate::ast::TmRef(u32::MAX);
                    declaration: declaration.to_string(),
                    dir: cache.clone(),
                    fin.globals.admitted_on_trust(),
                    first.as_deref().unwrap_or("?")
                    fixity: None,
                    form: Some(form),
                    g.ast.children(t, &mut kids);
                    g.modules.iter().map(|(id, _, _)| id.0).collect(),
                    GlobalKind::Con { .. } => DeclaredKind::Con,
                    GlobalKind::Record => DeclaredKind::Record,
                    GlobalKind::Sort => DeclaredKind::Sort,
                    if matches!(g.ast.get(t), Tm::Head(Head::Local(_))) {
                    key.expect("hashed").to_hex(),
                    kids.clear();
                    kind: match kind {
                    let form = match leaf.groups.is_empty() {
                    likeness: crate::incr::key::GroupKey::likeness(tk, &name_of, &bare, unlimited)
                    match self.made.iter().position(|made| *made == g) {
                    matches!(t, Tm::App(..)).then(|| Tm::OpApp {
                    matches!(t, Tm::Head(Head::Con(_))).then(|| Tm::Head(Head::Con(vec![sort])))
                    matches!(t, Tm::Head(Head::Con(_))).then(|| Tm::Head(Head::Con(Vec::new())))
                    matches!(t, Tm::Head(Head::Global(..)))
                    matches!(t, Tm::Head(Head::Global(..))).then(|| Tm::Type(Level::Param(3)))
                    matches!(t, Tm::Head(Head::Local(_)))
                    matches!(t, Tm::Head(Head::Sibling(_))).then(|| Tm::Head(Head::Opened { k: 0 }))
                    matches!(t, Tm::Head(Head::Sibling(_))).then(|| Tm::Head(Head::Sibling(n)))
                    matches!(t, Tm::Head(Head::Sibling(_))).then(|| Tm::Head(Head::Where(name)))
                    module: line.written,
                    name: less_its_hint(first.as_deref().unwrap_or_default()),
                    name: self.1.of_token(*t),
                    names.toks().text(g.declared_names()[0]).to_string(),
                    names.toks().text(g.declared_names()[0]).to_string(),
                    None,
                    None,
                    None,
                    opens_a_term: (group.members().into_iter())
                    opts(),
                    panic!("add is a function")
                    panic!("add is a function")
                    panic!("add is a function")
                    panic!("add is a function")
                    panic!("add is a function")
                    panic!("add's first clause has patterns")
                    panic!("add's first clause's body is the variable n")
                    panic!("its last pattern is the variable n")
                    path,
                    path.file_name().unwrap().to_string_lossy(),
                    pats.last().cloned()
                    private: false,
                    public: leaf.public,
                    records,
                    records: Option<crate::session::entry::Records<'_>>| {
                    rename: leaf.alias.map(|alias| nm(&text(alias))),
                    return vec![line(whole, leaf.unfoldable, form)];
                    std::thread::Builder::new()
                    std::thread::Builder::new()
                    SUBMIT_TIME.get().as_secs_f64(),
                    threads: 0,
                    todo.extend(kids.iter().copied());
                    tree: crate::incr::key::GroupKey::tree(tk, &name_of, &bare),
                    unfoldable,
                    }
                    }
                    })
                    })
                    })
                    })
                    });
                    });
                    });
                    },
                    };
                "45263613f7abf8807074bcf842baac199ce94f4c6c8e339735a60702a65ea8a5",
                "68f78cf9910e7676b07d478ccc388debd86f198eb110e7e3719ee1e7f13bed95",
                "A",
                "A",
                "abbrev pub it : (A : Type 0) → (a : A) → Id A a a\nit A a = Id.refl\n",
                "b",
                "field 1 of Pt, Some(Fixity { assoc: Left, level: 6 })"
                "from Lib use D\n\nabbrev pub over : Type 0\nover = D\n",
                "Id.App",
                "its items were admitted but its rows did not enter: no definition M.absent after loading"
                "kernel": {"def": format!("M.{derived}")},
                "levels": [], "telescope": [], "determined": [], "module": [],
                "Lib.Nat",
                "Lib.Nat.Deep",
                "Line",
                "Main".to_string(),
                "name": derived, "scope_name": derived, "kind": "def", "span": k_from("B :"),
                "Over",
                "pub data 𝔹 : Type 0 where\n  true : 𝔹\n  false : 𝔹\n",
                "pub mod Deep\npub from Lib.Nat.Deep use 𝔹, true\n\npub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n",
                "sum",
                "{module}: its header is refused as data: {}",
                "◌+◌",
                && it.message.finding() == it.message.to_string()
                && let Finding::NotInScope { what } = &**finding
                && let Unbound::RefusedByTheHost { reason } = what.why
                && what.also.is_none()
                &[],
                &fin.globals
                &format!("{data}\nabbrev after : Type 1\nafter = Type 0\n"),
                &long_o,
                &long_r,
                &mut NoModules,
                (
                (
                (
                (e.name.clone(), ty, e.note.clone().unwrap_or_default())
                (line.leaves(false, false).iter()).any(|it| it.path == leaf.path)
                (module.to_string(), c.declaration.clone())
                (out.minted.iter())
                )
                )
                )
                )
                )
                )
                ));
                ),
                );
                *name = TokIx(u32::MAX - 1);
                ..
                ..CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
                ..CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
                ..CheckOptions::on(stack)
                ..CheckOptions::on(stack)
                ..GuestScope::default()
                ..GuestScope::default()
                .0
                .1
                .any(|e| e.message.finding().contains(words)
                .chain(
                .collect();
                .collect();
                .collect();
                .collect::<Vec<_>>()
                .collect::<Vec<_>>(),
                .collect::<Vec<_>>(),
                .collect::<Vec<_>>(),
                .expect("a name");
                .expect("a project");
                .expect("a term");
                .expect("built")
                .expect("drives");
                .expect("what drove once drives again")
                .filter(|l| l.module != crate::session::PRIM_MODULE_NAME)
                .find_map(|k| match g.ast.get(crate::ast::TmRef(k)) {
                .first()
                .for_each(|it| it.applied.clone_from(&applied));
                .given(&nm(&format!("f{k}")), "the host", ty)
                .iter()
                .iter()
                .iter()
                .iter()
                .map(|(_, said)| said.split(' ').next().expect("a word").to_string())
                .map(|(t, kind, _)| Declared {
                .map(|dir| crate::session::Cache { dir, threads: 0 })
                .map(|e| e.message.finding())
                .map(|e| e.message.finding())
                .map(|e| e.message.finding())
                .map(|e| e.message.matter().map(|m| m.code()))
                .map(|line| ImportLine {
                .map_or(String::new(), |e| e.message.finding()),
                .minted[0]
                .rev()
                .submit(&names, &g.function(name, ty).expect("closes"))
                .term(&mut names, &mut g, body, of_the_body)
                .text(b.scoped().declared_names()[0])
                .then(|| Tm::Head(Head::global(GlobalId(u32::MAX - 7))))
                .to_string()
                .toks()
                .unwrap_or_else(|| panic!("{what}: {n} is reported"))
                // (`add zero n = n`: the first clause's `n`, used in the second clause's body in
                // (A line's definition is named after its first name, which the print may change, so it goes by its number. A host cannot mark such a line `pub`.)
                // (a twin's names take their numbers in the scope checker's stream too, so that what it makes next is numbered alike in both)
                // (byte 3 of the text is inside the word `data`: no binder's name is written there)
                // (the prelude is open in every file and is no import line; the built-in
                // (the scope checker does not say these through `Admit::unscoped`; no test here looks at
                // (the token of `n`, a pattern variable: a name, and not one the group declares)
                // (what the incremental oracle's `render` holds of a declaration, with places as they are and not as lines of a text)
                // `Prim.Axiom` is given one like any other module: `Entry::prelude`)
                // place of one of that clause's own variables)
                // what a text with a refused private or operator group exports)
                ["g"] => (r.rows.0[list].as_array_mut().unwrap()).extend(extra.clone()),
                ["R", ..] | ["w"] => continue,
                [lent, local]: [&str; 2],
                _ => unreachable!("the line"),
                _ => {}
                abbrev pub tag : (A : Type 0) ⦃c : C A⦄ → N\ntag A ⦃c⦄ = c.tag\n\nabbrev pub any : (A : Type 0) → C A\nany A = record { tag = z }\n\n\
                abbrev pub tag : (A : Type 0) ⦃c : C A⦄ → N\ntag A ⦃c⦄ = c.tag\n\ninstance pub at_n : C N\nat_n = record { tag = z }\n\npub twice : ⦃c : C N⦄ → N → ⦃c : C N⦄ → N\ntwice n = n\n\npub alone : ⦃c : C N⦄ → N\nalone = z\n\npub data D ⦃c : C N⦄ : Type 0 where\n  d0 : D\n";
                allow_holes,
                allow_holes,
                allow_holes: true,
                alter(tk, &mut group);
                antt_terms::syntax::DefId(c.globals.defs().len() as u32 - 1),
                assert!(out.refused.is_none(), "{:?}", out.refused);
                assert_eq!(c.during, ItsOwnRun);
                assert_eq!(globals.push(e), *g);
                assert_eq!(globals.push(e), *g);
                assert_eq!(globals.push(e), *g, "{}", self.1.text(*n));
                assert_eq!(key.expect("hashed").to_hex(), pin, "{name}");
                assoc: crate::cst::Assoc::Left,
                axiom g : N → Tr (s z)\n\naxiom m : {b : N} → Tr (s b) → Tr (s b) → Tr b\n\nh : N → Tr z\n";
                bare.private |= lists;
                body = g.app(body, Argument::Explicit(term), at);
                body = g.app(head, Argument::Explicit(call), at);
                body,
                Box::new(NoModules) as Box<crate::session::Resolve<'static>>,
                Built::from_scoper(group, self.entry.identity())
                bytes
                cache: Some(crate::session::Cache {
                clauses[0].span = Span::new(1 << 30, (1 << 30) + 1);
                crate::ast::BinderKind::Instance,
                crate::session::named_by_the_use_lines(src, &toks, &cst, module, modules, stack);
                d.depends_on_unadmitted.clone(),
                d.errors
                d.name.clone(),
                d.name.to_string(),
                d.notes.clone(),
                d.sorts[0].name.to_string(),
                d.span,
                d.status,
                d.steps.elaboration,
                d.steps.kernel,
                dir: dir.join(cache),
                dir: dir.join(fault.unwrap_or("none")),
                driven,
                earlier: &[&[u8]],
                else {
                eprintln!(
                fake.seed(&e.name, e.kind);
                fake: line(
                fake_kept: (fake.refused.len(), fake.submitted.len()),
                fake_refused: faked.refused.is_some(),
                Fault {
                fixity: None,
                format!(
                g.body_hash(g.lookup(&d.name).expect("held"))
                g.data_hash(d.id).expect("held").to_hex(),
                g.global(n, at),
                g.iface_hash(g.lookup(&d.name).expect("held"))
                g.record_hash(r.id).expect("held").to_hex(),
                g.universe(Level::num(0), at),
                given!($name),
                globals: $lent.into_iter().map(lend).collect(),
                if let crate::scope::ScopedKind::Data(d) = &mut ms[0].kind {
                if twin.is_none() && AT_TICKETS.get().is_none() {
                items.chain(modules).collect()
                kind: match kind {
                let (fin, _, _, _) = driven(
                let (key, _, _) =
                let (key, _, _) =
                let (made, canon) = group_digests(group);
                let (module, mut modules) =
                let (mut todo, mut kids) = (vec![clauses[1].body], Vec::new());
                let (own, n, head) = (g.sibling(f, at), g.local(n, at), g.global(takes, at));
                let admitted = (fin.report.decls.iter())
                let all = started.elapsed();
                let below = whole.strip_suffix(".*").filter(|_| leaf.glob(src, &toks));
                let bytes = (fin.records.into_iter().next()).map(|r| r.bytes.expect("a pack"));
                let call = g.app(own, Argument::Explicit(n), at);
                let crate::scope::ClauseLhs::Patterns { pats, .. } = &clauses[0].lhs else {
                let crate::scope::ScopedKind::Function { clauses, .. } = &g.kind else {
                let crate::scope::ScopedKind::Function { clauses, .. } = &g.kind else {
                let crate::scope::ScopedKind::Function { clauses, .. } = &mut g.kind else {
                let crate::scope::ScopedKind::Function { name, .. } = &g.kind else {
                let crate::scope::ScopedKind::Function { name, .. } = &mut g.kind else {
                let e = self.0.global(*g).expect("minted").clone();
                let e = self.0.global(*g).expect("minted").clone();
                let e = self.0.global(*g).expect("minted").clone();
                let errors: Vec<_> = (d.errors.iter())
                let goals: Vec<_> = (d.goals.iter())
                let group = *(groups.iter())
                let group = *groups.last().expect("f");
                let items = (table.names.chunk_by(|a, b| a.spelling == b.spelling))
                let line = r.field_opened[0].as_mut().expect("the line");
                let line = |path: String, unfoldable: bool, form: LeafForm| UseLine {
                let lists = matches!(&group.kind, crate::scope::ScopedKind::Open { names, .. } if names.is_empty());
                let metas = (d.counters.metas_created, d.counters.metas_solved);
                let modules = (table.modules.iter())
                let mut bare = super::print::comparable(group);
                let n = fin.report.decls.len();
                let name = *name;
                let name_of = |g: GlobalId| -> std::sync::Arc<str> {
                let out = driver.entry.submit_refused(&names, &[], loose.clone());
                let owed: Vec<_> = d.obligations.iter().map(crate::report::obligation_text).collect();
                let pack = run("recording-cold", Some(Records::default())).expect("bytes");
                let rebuilt = super::build::rebuild(b, &mut self.blocks, self.names, &group, twin)
                let reused = fin.report.decls.iter().filter(|d| d.reused).count();
                let so_far = self.entry.elaboration_from_records().join(" ");
                let Some((module, Some(Ok(table)))) = below.map(|m| (m, available.get(m))) else {
                let Some(crate::ast::ArgPat::Explicit(crate::ast::Pat::Var(n))) =
                let sort = (0..g.ast.len() as u32)
                let started = std::time::Instant::now();
                let steps = (d.steps.elaboration, d.steps.kernel, d.steps.generated);
                let term = (entry.term(&mut names, &mut g, at, &scope)).expect("a term");
                let Tm::Head(Head::Local(first_n)) = g.ast.get(clauses[0].body).clone() else {
                let twin = self.twin.as_ref();
                let ty = e.ty.as_ref().expect("a variable has a type").glued.clone();
                let unlimited = antt_terms::StackBudget::UNLIMITED;
                let whole = leaf.whole(src, &toks);
                level: 6,
                levels: Some(levels),
                line.ahead.iter_mut().for_each(|star| star.1 = None);
                line.names.iter_mut().for_each(no_row);
                lines.push((first.clone().unwrap_or_default(), so_far, out.installed));
                lines.push(format!(
                locals: Vec::from_iter((!$blocks.is_empty()).then(|| (nm("y"), y))),
                mod _ (x : N) (u : Is {! 2 !}) where\n  d : N → N\n  d z = x\n  d (s n) = x\n\n  e : N\n  e = x\n";
                name: self.names.of_token(*t),
                name: text(name),
                None => (names, crate::ast::Passes::new(levels)),
                None,
                None,
                opts,
                panic!("add's second clause's body uses a variable");
                pasted: &str| {
                pat,
                path.canonicalize()
                private: false,
                pub data Box : Type 0 where\n  box : ⦃o : C N⦄ → Box\n";
                pub data Q (c : C) : Type 0 where\n";
                pub f : (A : Type 0) → {B : Type 0} → B → A → A\nf A b a = a\n";
                pub record Over : Type 1 where\n  pub K : Type 0\n  pub c : C K\n  pub run : ⦃c : C K⦄ → N\n\n\
                pub tag : ⦃c : C⦄ → N\ntag = z\n\npub other : C\nother = record { tag = z }\n\n\
                public,
                r.name.to_string(),
                real: line(&|g| self.real.global(g).expect("a row").clone(), &real),
                rebuilt
                records,
                refused.message
                refused: real.refused.is_some(),
                reported: real.reports.iter().map(|r| r.status).collect(),
                return reason;
                rewrite_first(g, &|t| {
                rewrite_first(g, &|t| {
                rewrite_first(g, &|t| {
                rewrite_first(g, &|t| {
                rewrite_first(g, &|t| {
                rewrite_first(g, &|t| {
                rewrite_first(g, &|t| {
                rewrite_first(g, &|t| {
                rewrite_first(g, &|t| {
                run("no-records", None);
                run("warm", Some(Records { earlier: &[&pack] }));
                ScopedKind::Open { names, .. } => names.iter_mut().for_each(no_row),
                self.rebuilt += 1;
                Some(&[]),
                Some(_) => (names, crate::ast::Passes::same()),
                src,
                std::thread::scope(|s| {
                std::thread::scope(|s| {
                String::new(),
                String::new(),
                SUBMIT_TIME.set(std::time::Duration::ZERO);
                threads: 0,
                threads: 0,
                tk.tokens().grow_as(self.names.toks().tokens());
                trees.push(Tree {
                ty,
                uses,
                uses: super::leaves(&[$leaves]),
                value,
                while let Some(t) = todo.pop() {
                }
                }
                }
                })
                })
                })
                })
                })
                })
                })
                })
                })
                })
                })
                })
                })
                }),
                });
                });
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
                };
                };
                };
               abbrev bad : A\nbad = q\n";
               abbrev plain : N\nplain = zero\n";
               abbrev plain : N\nplain = zero\n";
               abbrev pub R : Type 0 → Type 1\nR B = record { U : Type 0 ; y : B }\n";
               data B : Type 0 where\n  b : B\n\nabbrev badB : B\nbadB = a\n";
               data B : Type 0 where\n  b : B\n\nabbrev h : A → O → B\nh x y = ?\n";
               data C : Type 0 where\n  c : C\n\nabbrev badC : C\nbadC = b\n";
               data C : Type 0 where\n  c : C\n\nabbrev h3 : A → B → A\nh3 mid y = ?\n";
               data C : Type 0 where\n  c : C\n\nabbrev q : (mid : A) → P mid → B\nq mid x = b\n\n\
               f : L → N\nf m = z ∙ z\n  where\n    open m use ◌∙◌\n\n\
               first : A\nfirst = f\n\nsecond : A\nsecond = f\n";
               pub data B : Type 0 where\n  b : B\n\n\
               pub data B : Type 0 where\n  b : B\n\n\
               pub data B : Type 0 where\n  b : B\n\nabbrev badB : B\nbadB = a\n\nabbrev badA : A\nbadA = b\n\n\
               record Listed : Type 0 where\n  m : L\n  open m use ◌∙◌\n  law : Id N (z ∙ z) z\n\n\
               record Starred : Type 0 where\n  m : L\n  open m use *\n  law : Id N (z ∙ z) z\n";
             abbrev f : N → N\nf n = {f:9}\n\naxiom g : N → N\n\naxiom g-is : (n : N) → Path (g n) {lemma:5}\n\nno : Path z z\nno i = z\n\n\
             abbrev slow : N → N\nslow z = z\nslow (s n) = drain n (slow n)\n\ndata Q (a b : N) (e : Id N (slow a) z) : Type 0 where\n\n\
             mod _ (n : T) (p : P n) (r : R) (q : P (r.f p)) where\n  abbrev a : Type 1\n  a = {first}\n\n  abbrev b : Type 1\n  b = Type 0\n\n\
             mod _ (p : Path N z z) (x : Q 900 {numeral} refl) where\n  t : N\n  t = z\n\n  u : N\n  u = z\n"
             mod _ (x : _) where\n  abbrev c : P x → N\n  c q = x\n\n  abbrev d : x → Type 0\n  d q = x\n"
             ruleset R = ({set:8})\n\nt : (n : N) → Path (f (g n)) n\nt n = search R\n\nu : (n : N) → Path (f (g n)) n\nu = t\n{below}"
            !crate::session::kernel::is_clean(&crate::session::trust_but_for_idle_axioms(
            !out.reports.iter().any(dropped),
            !pool.free.is_empty(),
            " + a + b".repeat(n)
            " [ i = 0 ↦ a ] [ i = 1 ↦ b ]".repeat(n)
            "(T : Type 0) → T.k",
            "(U' : Type 0) → U' → U.row.0",
            "024a21759097cb0c49e3225991ff5623286f09794b0752b804d2589bbbe39f9c",
            "2ba7049eaf71826884c38bb044747255a0c653ba4ee93f65e977feb4b7c7d4bf",
            "37d014461081270c244afdc5bd58bae43726595661bd11f56653c883c9ade733",
            "4387ff0b9d20e1b43e8760b8a961c900e0bdcf934e0808f35643f059a7fe4eb4",
            "4f52406e802405445d8a044bc848d59159d2b533955c63a0302afdcf01177ce3"
            "5573b4f1845770cd5b2730feda296ddecdb373d090351d6d93b6212fc230e19d",
            "709be586db169ea505e73d6648e327d7d454e7c47b40f4b794500ed54980905a",
            "71262cb001a7f020fd0d09ed96f7cf6c3e451ec8ab9957ddb3c5ff41cf67e0a7",
            "754a4279680a665449b5ae8f6d9b569c9f6a15bf807e976c643d7175bc23bafa",
            "8c0cb251bc6d6ddc6c9876c84421cb0b09e1351a5c14cd03f5120ba9a0cbcfe9",
            "8c102d21d57e7a0d60e2db06bd0ad3b12285aa552cde5127e67f37511871821b",
            "8c102d21d57e7a0d60e2db06bd0ad3b12285aa552cde5127e67f37511871821b",
            "`.k` projects from a record",
            "`.no`: the components of a `×` type",
            "`lib.Low.two`: no module, record or data type `lib.Low` is in scope; {ONLY_IF}: add `use lib.Low`, and write `Low.two` or the path as it stands"
            "`shut-one` cannot be unfolded here: use a lemma about it; or, if you can change where it is declared, mark it `unfoldable` there"
            "`where`-function",
            "`{word}` is no hole: antt reads it as `_`, with its arguments and projections, as it reads what a goal prints. For a hole, write `?`, or `?name` with a name that is not all digits"
            "`ℕ` is not a definition: `unfolding` names definitions"
            "a global past the session's rows",
            "a level parameter the group has no name for",
            "a member of the group that the group does not declare",
            "a name of an open left unrewritten",
            "a variable that no binder in force binds",
            "a variable whose binder is written in the group and does not enclose the use",
            "a where-function no clause of it declares",
            "A",
            "A",
            "A",
            "a",
            "a",
            "a2f3542e350a198db3fde0760d4a2d1166ca9281447809235533b33226b40c14",
            "abbrev f : (i : 𝕀) → N [ {} ↦ zero ]\nf = f\n",
            "abbrev f : N → N\nf x = let {} = x in zero\n",
            "abbrev pub f : Type 1\nf = Type 0\n\npub data X : Type 0 where\n  c : X\n",
            "abbrev pub Line : (A : Type 0) (a b : A) → Type 0\nLine A a b = (i : 𝕀) → (A{})\n",
            "abbrev thing : Type 1\nthing = Type 0\n".to_string(),
            "again",
            "an empty candidate set",
            "an operator whose head is a hole with contents",
            "an operator's head is a hole with contents",
            "B" => assert_eq!(r, RecordUse::NotFound { given: 3 }),
            "b5d936229a51a2bf3df000b84a2496264e57a854b0f17f9959a12841357700a9",
            "bc".contains(name),
            "brought in by an `open`",
            "but this has type `U'.0`",
            "c",
            "c0b3aa4a3ae2e040b41ad20ad251a5602e3e9eeee12cab501ba70b599bb2509c",
            "c981a580a80ebca919a73a8c7a2d4b79e616fb6acb6c41e72d7c0524cba03ce7",
            "candidate set is empty",
            "cmp",
            "d",
            "d1e78dccebccf49052067d0cf1c5a3eddb93ae87d708d988a36fb222c77501fc",
            "d3d3ef94b0948dbf792c436a59f5f306a66021fa7c74c95870c9df5faa981fc3",
            "data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev drain : N → N → N\ndrain z m = m\ndrain (s n) m = drain n m\n\n\
            "data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev Path : N → N → Type 0\nPath a b = (i : 𝕀) → N [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
            "data N : Type 0 where\n  z : N\n\ndata P : N → Type 0 where\n\nabbrev T : Type 0\nT = {t}\n\nrecord R : Type 0 where\n  f : {{k : N}} → P k → N\n\n\
            "e7183ff930d02e4a7f899833dff4239329216f8ee7bdf1b81b6b5d3620bc7ed1",
            "expected type `A`, but this has type `U.row.0`",
            "expected type `one.First.A`, but this has type `(mid : one.First.A) → one.First.P mid → package.mid.Second.B`"
            "f",
            "f",
            "f9733de4f6275d91620e2297bd666d347bee4264d4ce33e6761e1d66c4b16ccd",
            "fdc48891e2f7731d999845ee2f97f1982317a0ab923b9de2f50fa020763d12d7",
            "from lib.K use R as a, c\npub use lib.X as a\npub from lib.X use c\n",
            "g",
            "group {k}"
            "group {k}"
            "group {k}: {:?}",
            "h",
            "h",
            "is not a constructor",
            "is not among the binders around that use",
            "is not among the binders around that use",
            "k2",
            "keep",
            "lam",
            "level parameter number 3",
            "Lib".to_string(),
            "lib.A",
            "lib.K",
            "lib.Low.P (z + c)",
            "lib.P",
            "lib.X",
            "Line",
            "M",
            "M",
            "M",
            "M",
            "M",
            "M",
            "M",
            "M",
            "Main".to_string(),
            "Main".to_string(),
            "mod Low {u} where\n\n",
            "N",
            "nest",
            "not a piece of the source text",
            "one of this group's own declarations",
            "one report for the group submitted again: {:?}",
            "P (lib.Low.◌+◌ z c)",
            "P",
            "package.lib.Low.P (z + c)",
            "pair",
            "pred",
            "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nabbrev pub ◌+◌ : ℕ → ℕ → ℕ\nzero + m = m\nsuc n + m = suc (n + m)\n\nabbrev pub sum : ℕ → ℕ → ℕ\nsum a b = a + b{}\n",
            "pub mod B\n\nabbrev pub top : Type 1\ntop = Type 0\n",
            "pub record R : Type 2 where\n  pub f : Type 1\n\npub data K : Type 0 where\n  c : K\n",
            "Q (lib.Low.z * c)",
            "Q",
            "record {U as U' : Type 0; y : U.row.0}",
            "something that is no constructor in a constructor's candidate set",
            "T.m.no → T",
            "the name table that came with it has only",
            "the session has only",
            "three",
            "tr",
            "twice",
            "U.row true; A true; A.tr true; x true; ",
            "under",
            "{:?}",
            "{at}"
            "{edited}\n{:?}",
            "{first}: a report says that its group's record was dropped"
            "{first}: the entry refused a group that antt's own scope checker made: {:?}",
            "{first}: the submit and its reports disagree on whether it was installed"
            "{first}: the submit and the entry's list disagree on whether it was installed"
            "{line}\n\npub record R : Type 2 where\n  pub max : Type 1\n\nabbrev pub lim : R\nlim = record {{ max = Type 0 }}\n\nabbrev pub other : R\nother = lim\n"
            "{line}{}pub record L : Type 0 where\n",
            "{mark}"
            "{mark}mutual\n  pub ev : Type 1\n  ev = Type 0\n  pub od : Type 1\n  od = Type 0\n"
            "{module}"
            "{module}: {refused:?}"
            "{name}: {report:?}"
            "{name}: {report:?}"
            "{ONLY_IF}; `Low` means something else here, so choose a name that is free here, say `X`: add `use lib.Low as X`, and write `X.two` or the path as it stands"
            "{read:?}"
            "{what}: nothing ran"
            "{what}: {:?}",
            "{words}"
            "{words}: {errors:?}"
            "{}, {what}",
            "{}, {what}",
            "{}, {what}",
            "{}: the tickets ran out",
            "λ U. U",
            "λ x. ?",
            "λ x. x",
            "λ x. x.0",
            "λ x. x.0",
            "λ y. y",
            "λ y. y",
            "ℕ",
            "ℕ",
            && !second.contains("lib.Second."),
            && !why.contains("bug in antt"),
            && !why.contains("internal error")
            && e.kind == crate::elab::error::ElabErrorKind::Internal),
            && e.message.finding().contains("malformed declaration")),
            && e.message.finding().contains("Please report it")
            && first.as_deref() == Some(which)
            && let Err(why) = self.entry.next_module(m)
            && said.ends_with(", or it is gone"),
            && second.contains("`lib.First.A`")
            && why.contains("M.R.absent"),
            &**finding
            &**finding
            &[],
            &[line],
            &cst,
            &cst,
            &cst,
            &format!("{data}\nabbrev after : Type 1\nafter = Type 0\n"),
            &holed.globals
            &module,
            &mut *modules,
            &mut modules,
            &mut NoModules,
            &mut NoModules,
            &mut NoModules,
            &mut NoModules,
            &mut NoModules,
            &mut NoModules,
            &mut NoModules,
            &mut NoModules,
            &mut NoModules,
            &mut NoModules,
            &mut self,
            &mut self,
            &mut self,
            &mut self,
            &mut self,
            &mut self,
            &mut self,
            &mut self,
            &mut table,
            &mut table,
            &mut table,
            &read_off
            &toks,
            &toks,
            &toks,
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            (
            ("add", Status::Admitted),
            ("bad", Status::Rejected),
            ("Bool".to_string(), 0, 2),
            ("Bool".to_string(), 2, 0),
            ("far".into(), vec![far.into()]),
            ("h".into(), vec![]),
            ("Id.refl", "abbrev pub wrong : Type 0\nwrong = Type 0\n"),
            ("K U.row.0 → A", "A"),
            ("last".into(), vec![]),
            ("Lib", "pub data D : Type 0 where\n  d : D\n"),
            ("lib.A", a.as_str()),
            ("lib.A.lim", "abbrev pub max : Type 2\nmax = Type 1\n"),
            ("lib.F", "pub use lib.A as AA\n"),
            ("Nat".to_string(), 0, 2),
            ("Nat".to_string(), 2, 0),
            ("near".into(), vec![near.into()]),
            ("one", None),
            ("One".to_string(), 0, 1)
            ("Other".to_string(), 0, 1)
            ("Pt", "Record"),
            ("Pt", None),
            ("px", "field 0 of Pt, None"),
            ("R U.row.0 → A", "A"),
            ("rejected", None),
            ("suc", None),
            ("two", Status::Admitted),
            ("U.row.0 → A", "A"),
            ("U.row.0 → A", "A"),
            ("U.row.0 → A", "A"),
            ("unscoped", None),
            ("uses", Status::Skipped),
            ("zero", None),
            ("zero", None),
            ("ℕ", None),
            ("ℕ", Status::Admitted),
            ("◌+◌", Some(6)),
            ("◌⊗◌", Some(7)),
            ("◌⊛◌", Some(7)),
            ("𝔹", None),
            (0, 0),
            (0..g.ast.len() as u32)
            (add.steps.elaboration, add.steps.kernel),
            (again.records[0].installed, again.records[0].made),
            (again.records[0].installed, again.records[0].made),
            (bit(&outside, "ev"), bit(&outside, "od")),
            (body, scope(of_the_body, true)),
            (entry.term(&mut names, &mut $g, place($text), &scope)).expect("in scope")
            (entry.term(&mut names, &mut g, at, &GuestScope::default())).expect_err("no term");
            (entry.term(&mut names, &mut g, at, &scope).err()).map(|e| e.message.to_string())
            (entry.term(&mut names, &mut g, place(term), &scope(lends))).expect("in scope")
            (entry.term(&mut names, &mut g, place(term), &scope(lends))).expect("in scope")
            (entry.term(&mut names, &mut g, place(term), &scope(lent))).expect("in scope")
            (fin.report.decls.iter().find(|d| d.name == n))
            (g.function(names.name(&nm($name), place($name)).expect("a name"), ty)).expect("built")
            (holes.records[0].made, 0),
            (kept, status),
            (line.applied.as_ref()).is_some_and(|it| it.levels.is_none())
            (may, may),
            (on.len(), 0)
            (r.notes.iter())
            (t.reused, t.status),
            (ty, scope(of_the_type, false)),
            (w.where_function(names.name(&nm($name), place($name)).expect("a name"), ty))
            )
            )
            )
            )
            )
            )
            )
            )
            )) && !fin.is_clean()
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            );
            );
            )],
            )],
            *globals = self.real.scope_table().clone();
            ..
            ..
            ..CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
            ..CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
            ..CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
            ..CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
            ..CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
            ..CheckOptions::on(stack)
            ..CheckOptions::on(UNLIMITED)
            ..CheckOptions::on(UNLIMITED)
            ..CheckOptions::on(UNLIMITED)
            ..CheckOptions::on(UNLIMITED)
            ..GuestScope::default()
            ..GuestScope::default()
            ..GuestScope::default()
            ..GuestScope::default()
            ..GuestScope::default()
            ..GuestScope::default()
            ..GuestScope::default()
            ..GuestScope::default()
            ..GuestScope::default()
            ..sized
            ..sized
            .0
            .0
            .0
            .1
            .all(|d| d.status == Status::Admitted)
            .all(|d| d.status == Status::Admitted)
            .all(|d| d.status == Status::Admitted)
            .all(|d| d.status == Status::Admitted)
            .all(|d| d.status == Status::Admitted),
            .all(|m| !m.group_records.is_empty())
            .all(|r| r.1 == Status::Admitted && !r.2 && r.3.is_empty())
            .and_then(|r| {
            .any(|(_, g)| crate::scope::nested_action_of(&g.by).is_some());
            .any(|(_, n)| n.contains("An added name stands on that line as it was declared: ")),
            .any(|(_, note)| note.contains("that can never hold here")),
            .any(|e| e.message.finding().contains("`Oops` is not in scope"))
            .any(|e| e.message.finding().contains("a term is part of itself")),
            .any(|e| e.message.finding().contains("cannot be a name"))
            .any(|e| matches!(e.kind, crate::elab::error::ElabErrorKind::KernelRejected(_))),
            .any(|w| matches!(w.kind, ScopedKind::Open { .. }) || opens_in_a_where_block(w)),
            .append(true)
            .as_ref()
            .as_str()
            .chain(generated)
            .clone()
            .clone()
            .clone();
            .collect()
            .collect()
            .collect()
            .collect()
            .collect()
            .collect()
            .collect()
            .collect()
            .collect()
            .collect())
            .collect(),
            .collect(),
            .collect(),
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect::<Vec<_>>()
            .collect::<Vec<_>>()
            .collect::<Vec<_>>(),
            .collect::<Vec<_>>(),
            .collect::<Vec<_>>(),
            .contains("1 of the names it says the group declares is not in the name table"),
            .contains("a module named `A.B`, or under it, was begun earlier"),
            .contains("begun earlier")
            .contains("begun earlier")
            .contains("begun earlier")
            .contains("import lines loaded")
            .contains("internal error: antt's scope checker produced a malformed declaration")
            .contains("the name table that came with it has only")
            .create(true)
            .declared_names()
            .decls
            .decls
            .decls
            .decls
            .decls
            .decls
            .decls
            .decls
            .decls
            .entry
            .errors
            .expect("a global of this text")
            .expect("a name");
            .expect("a report")
            .expect("a type"),
            .expect("add's clauses have an application");
            .expect("built");
            .expect("declared");
            .expect("drives")
            .expect("it");
            .expect("reported")
            .expect("reported")
            .expect("the digest file opens");
            .expect("the digest file takes a module's lines");
            .expect("the group")
            .expect("the text has one");
            .expect_err("no line names the lower module");
            .filter(|body| body.contains("elim "))
            .filter(|d| d.name == "k")
            .filter(|d| d.status != Status::Admitted);
            .filter(|it| ["a", "b"].contains(it));
            .filter(|leaf| !giving.iter().any(|it| it.path == leaf.path))
            .filter(|r| r.module == module)
            .filter_map(|r| r.bytes.as_ref().ok().cloned())
            .filter_map(|t| theirs.generated(TokIx(t)))
            .find(|(n, _)| n == name)
            .find(|(name, _)| name == n)
            .find(|d| d.name == "A")
            .find(|d| d.name == "p")
            .find(|d| d.name == "ℕ-isSet")
            .find(|d| d.name == declaration)
            .find(|k| matches!(g.ast.get(TmRef(*k)), Tm::App(..)))
            .find(|r| r.0 == n)
            .find(|r| r.0 == n)
            .find(|t| tk.text(*t) == "⊔")
            .finding()
            .finding()
            .finding()
            .finding()
            .first()
            .flat_map(|d| d.errors.iter().map(|e| e.message.finding()))
            .flat_map(|leaf| {
            .fold((0, 0), |all, r| (all.0 + r.0, all.1 + r.1)),
            .function($names.name(&nm($name), $place($name)).expect("a name"), ty)
            .global(g)
            .global(GlobalId(2))
            .imported
            .into()
            .into(),
            .into_iter()
            .into_iter()
            .into_iter()
            .into_iter()
            .is_some_and(|it| it.contains("which is meant"));
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .map(leaf)
            .map(TokIx)
            .map(|(_, _, installed)| installed)
            .map(|(_, ids)| ids.clone())
            .map(|(_, said)| said.clone())
            .map(|(_, said)| said.clone())
            .map(|(module, c)| {
            .map(|(n, k)| (n.to_string(), k))
            .map(|(name, public)| crate::session::Child {
            .map(|(t, kind, _)| Declared {
            .map(|a| a.body.to_string())
            .map(|dir| crate::session::Cache { dir, threads: 0 }),
            .map(|d| (d.name.clone(), d.depends_on_holes.clone()))
            .map(|d| (d.name.clone(), d.record.clone()))
            .map(|d| (d.record.clone(), d.record.word()))
            .map(|d| {
            .map(|d| {
            .map(|e| (d.name.clone(), e.message.finding()))
            .map(|e| (e.name.as_str(), e.kind)),
            .map(|e| e.message.finding())
            .map(|e| {
            .map(|g| {
            .map(|g| {
            .map(|i| i.spelling.as_str())
            .map(|k| Level::param(LevelParam(k as u32), 0)),
            .map(|k| names.place(crate::span::Handle(k)))
            .map(|l| format!("{}\t{l}\n", shown.display()))
            .map(|m| m.name.as_str())
            .map(|r| (r.made, r.installed))
            .map(|r| (r.module.as_str(), r.made))
            .map(|r| (r.module.clone(), r.installed, r.made))
            .map(|term| (entry.term(&mut names, &mut g, place(term), &scope)).expect("in scope"));
            .map(|term| (entry.term(&mut names, &mut g, place(term), &scope)).expect("in scope"));
            .map(|term| (entry.term(&mut names, &mut g, place(term), &scope)).expect("in scope"));
            .map(|t| tk.text(*t).to_string());
            .message
            .message
            .message
            .name
            .name(&nm(w), Span::new(s, s + w.len()))
            .next_module("A")
            .next_module("A")
            .next_module("B")
            .next_module("Lib")
            .open(file)
            .push((first.unwrap_or_default(), out.reports.len()));
            .record
            .replace("\"scope_name\":\"A\"", "\"scope_name\":\"other\"")
            .replace("\"scope_name\":\"one\"", "\"scope_name\":\"other\"")
            .replace(TmRef(k), Tm::App(TmRef(k), Arg::Explicit(TmRef(k))));
            .report
            .report
            .report
            .report
            .report
            .report
            .report
            .status,
            .submit_refused(self.names, &declared, err.clone());
            .unwrap()
            .unwrap_err()
            .unwrap_err()
            .unwrap_err()
            .unwrap_err()
            .unwrap_or_else(|| path.to_path_buf());
            // (a gate that goes by the kind hears it)
            // (the scope checker's table: the same rows the recording session made)
            0 => Admitted,
            8 => Skipped,
            9 => HasHoles,
            ["c", "x"],
            ["c", "x"],
            ["c", "x"],
            ["c", "x,lib"],
            ["lib.Low.{P as e, z, ◌+◌}"; 2],
            ["lib.Low.{P as Q, ◌+◌ as ◌*◌}"; 2],
            ["Prim.Derive", "incr.Base", "incr.Defs", "incr.Mid"]
            ["z", "s", "Endo", "takes"].map(|it| entry.named("lib.Low", &nm(it))[0].global);
            [all, "lib.Low.{P, z, ◌+◌ as ◌*◌}"],
            [all, "lib.Low.{z, ◌+◌}"],
            [true, true, true, true, false, false, false],
            _ => assert_eq!(r, RecordUse::NotInstalled { from, why }, "{name}"),
            _ => None,
            _ => Rejected,
            _ => unreachable!("a function or a record"),
            _ => Vec::new(),
            _ => {}
            _file: FileId,
            _file: FileId,
            _file: FileId,
            _globals: &mut GlobalTable,
            _globals: &mut GlobalTable,
            _group: Option<TokIx>,
            _group: Option<TokIx>,
            _group: Option<TokIx>,
            _names: &[(TokIx, GlobalKind, Option<Span>)],
            _names: &[(TokIx, GlobalKind, Option<Span>)],
            _tk: Toks<'_>,
            _tk: Toks<'_>,
            _tk: Toks<'_>,
            add.errors
            add.errors
            admitted && !g.reported.is_empty(),
            allow_holes: true,
            allow_holes: true,
            allow_holes: true,
            allow_holes: true,
            allow_holes: true,
            antt_terms::StackBudget::UNLIMITED,
            antt_terms::StackBudget::UNLIMITED,
            antt_terms::StackBudget::UNLIMITED,
            antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED).with_arena(by_hand);
            assert!(!e.message.to_string().contains("`use` line"), "{e:?}");
            assert!(!out.installed);
            assert!(said.contains("`L.t1`"), "{said}");
            assert!(said.contains("a path that the front end lends"), "{said}");
            assert_eq!(codes, [Some(code)], "{name}");
            assert_eq!(d.record, want, "{}", d.name);
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            assert_eq!(goal.glued, ty_text);
            at,
            at,
            at,
            at: FaultAt::KeyOutOfStack,
            at: FaultAt::SpoiledGroup,
            at: FaultAt::UnrecordedRead,
            at: Span::at(0),
            at: Span::default(),
            at: Span::default(),
            axioms: crate::session::AcceptedAxioms::Only(axioms),
            behind(d, "other"),
            behind(d, "row"),
            behind(value, "row"),
            blocks: Default::default(),
            BOUND.with_borrow_mut(|it| it.extend(built.pattern_variables(self.names)));
            Box::new(NoModules) as Box<crate::session::Resolve<'static>>,
            Box::new(NoModules) as Box<crate::session::Resolve<'static>>,
            builder,
            builder,
            builder: None,
            by_paths.retain(|path| !named.iter().any(|line| line.written == *path));
            bytes: (0, text.len() as u32),
            cache,
            cache: Some(Cache {
            cache: Some(Cache {
            CheckOptions {
            CheckOptions {
            CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
            CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
            CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
            cold.records[0].installed,
            cold.records[0].made
            cold.records[0].module.as_str(),
            crate::ast::Fixity {
            crate::scope::Import::lent(&nm("K"), k, None),
            crate::scope::Import::lent(&nm("R"), r, None),
            crate::scope::ScopedKind::Mutual(ms) => {
            crate::scope::ScopedKind::Record(r) => r.ty = crate::ast::TmRef(u32::MAX),
            crate::session::PRIM_MODULE_NAME.to_string(),
            crate::session::resolver_for(&path, antt_terms::StackBudget::UNLIMITED)
            d.depends_on_unadmitted.clone(),
            d.errors
            d.errors
            d.errors
            d.errors[0].message.matter()
            d.errors[0].message.matter()
            d.name.clone(),
            d.name.clone(),
            d.name.clone(),
            d.notes.iter().map(|n| n.1.clone()).collect::<Vec<_>>(),
            d.status,
            d.status,
            d.status,
            d.steps.elaboration,
            d.steps.elaboration,
            d.steps.elaboration,
            d.steps.kernel,
            d.steps.kernel,
            d.steps.kernel,
            declaration: "add".into(),
            declaration: fault.into(),
            declaration: fault.unwrap_or("nothing of this name").into(),
            decls: 0,
            deeper("(", "i = 0", " ∧ i = 0)")
            dir.clone()
            dir: dir.clone(),
            dir: dir.to_path_buf(),
            driven(
            driven("lib.First", src, nothing, none, None, None, opts, None)
            earlier: &slices(&first),
            entry
            entry,
            Entry::open("Host", &[], &mut resolve, CheckOptions::on(UNLIMITED)).expect("opens");
            Entry::open("Host", &lines, &mut resolve, CheckOptions::on(UNLIMITED)).expect("opens");
            Entry::open("Host", &lines, &mut resolve, CheckOptions::on(UNLIMITED)).expect("opens");
            Entry::open(host, &lines, &mut resolve, CheckOptions::on(UNLIMITED)).expect("opens");
            Entry::open_recording("Host", &lines, &mut resolve, opts, records).expect("opens");
            Entry::open_recording("Host", &lines, &mut resolve, opts, records).expect("opens");
            eprintln!(
            Err(_) => (
            Err(OpenError::Name(why)) => why,
            Err(other) => panic!("{other}"),
            err: &ScopeError,
            err: &ScopeError,
            err: &ScopeError,
            err: &ScopeError,
            errors.iter().any(|m| m.contains(words)),
            exported(&plain),
            exported(fin),
            f = names.given(&nm("top"), "the host", at).expect("a name");
            field("found"),
            fields_opened: None,
            file: FileId,
            FileId(0),
            FileId(0),
            FileId(0),
            fin.elaboration_from_cache(),
            fin.elaboration_from_cache(),
            fin.elaboration_from_records(),
            fin.globals.lookup(&format!("{module}.after")).is_none(),
            fin.is_clean()
            fin.report.decls.iter().map(line).collect::<Vec<_>>(),
            fixity: None,
            fixity: None,
            fixity: None,
            for (_, g) in &out.minted {
            for (_, g) in &out.minted {
            for (n, g) in &out.minted {
            for _ in 0..2 {
            for e in &self.real.scope_table().entries {
            for_a_report: true,
            forged.put(r);
            free,
            from += term.len() + 1;
            from,
            from: RecordFrom::CacheDirectory,
            from: RecordFrom::CacheDirectory,
            from: RecordFrom::ThisRun,
            g = builder.group(&[], &[]);
            g.ast.replace(r, new);
            g.clause(Lhs::Alias, body, vec![helper], at);
            g.clause(Lhs::Alias, body, Vec::new(), at);
            g.clause(Lhs::Alias, body, Vec::new(), place($body));
            g.clause(Lhs::Alias, is, Vec::new(), at);
            g.clause(Lhs::Alias, is, Vec::new(), ty);
            g.clause(Lhs::Patterns { pats, head_parts }, body, Vec::new(), at);
            g.constructor_ref(vec![c], at),
            g.fake_kept,
            g.fake_kept,
            g.global(d, at),
            g.global(p, at),
            g.reported
            g.set_abstract();
            given: Default::default(),
            globals: &mut GlobalTable,
            globals: &mut GlobalTable,
            globals: &mut GlobalTable,
            globals: &mut GlobalTable,
            globals: &mut GlobalTable,
            globals: &mut GlobalTable,
            globals: globals.to_vec(),
            globals: lent.split_whitespace().map(lend).collect(),
            globals: vec![crate::scope::Import::lent(&nm("e"), lent, None)],
            globals: vec![crate::scope::Import::lent(&nm(lent), k, None)],
            group: &Scoped,
            group: &Scoped,
            group: &Scoped,
            group: &Scoped,
            group: Option<TokIx>,
            GuestScope {
            hit += 1;
            how(&mut group);
            how(&mut r);
            how,
            if !driver.refused_at.contains(&loose.span) {
            if k > 0 { (1, 0) } else { (0, 1) },
            if k >= 2 { (1, 0) } else { (0, 1) },
            if let Some(alter) = self.alter {
            if let Some(crate::matter::Matter::Scope(finding)) = it.message.matter()
            if let Some(lines) = sink {
            if let Some(lines) = sink {
            if let Some(trees) = sink {
            if recursive {
            Import::lent(&nm("c"), c, None),
            Import::lent(&nm("D"), d, None),
            in_a_block: false,
            instances: Vec::from_iter(listed.then(|| (other, Vec::new()))),
            interned: sized.interned * 2,
            item.module().map(str::to_string),
            item.module().map(str::to_string),
            item.whole().expect("known").to_string(),
            item.whole().expect("known").to_string(),
            items: vec![antt_terms::globals::ItemRef::Def(
            kept: 0,
            kernel_items(&plain),
            kernel_items(fin),
            kind: DeclaredKind::Def,
            kind: DeclaredKind::Def,
            kind: DeclaredKind::Def,
            kind: Default::default(),
            kind: Default::default(),
            kind: Instance,
            let (ty, is, name) = (
            let (value, body, ty) = (term!(g, "any N"), term!(g, "tag N"), None);
            let applied = line.applied.as_ref()?;
            let at = Span::new(from, from + term.len());
            let below = Vec::from_iter(recursive.then(|| ArgPat::explicit(Pat::var(n))));
            let body = (entry.term(&mut names, &mut g, at, &scope)).expect("a hole");
            let body = (entry.term(&mut names, &mut g, place($body), &scope)).expect("a term");
            let body = (entry.term(&mut names, &mut w, place($text), &scope)).expect("a term");
            let body = g.where_ref(f, at);
            let built = Built::from_scoper(group, fake.identity());
            let built = Built::from_scoper(group.clone(), self.0.identity());
            let built = Built::from_scoper(group.clone(), self.0.identity());
            let built = Built::from_scoper(group.clone(), self.real.identity());
            let codes: Vec<_> = errors
            let con = PatHead::Con(vec![if recursive { s } else { z }]);
            let declared: Vec<Declared<'static>> = (names.iter())
            let errors = spoiled.decls.iter().flat_map(|d| &d.errors);
            let f = given!(&format!("f{nth}"));
            let f = names
            let faked = Session::submit(&mut fake, self.names, &built);
            let found = super::internal::in_modules(modules).into_iter();
            let from = src.find(part).expect("there");
            let from = src.find(part).expect("there");
            let goal = report.goals[0].goal.as_ref().expect("a goal");
            let head_parts = vec![at];
            let helper = g.where_function(f, ty).expect("closes");
            let is = entry
            let its = |line: &&crate::cst::UseDecl| {
            let lend = |(it, g)| crate::scope::Import::lent(&nm(it), g, None);
            let levels = applied.levels.as_ref()?.iter();
            let levels = levels.map(|l| level_over(l, &declared, &text)).collect();
            let line = cst.use_lines().find(its)?;
            let line = |row: &dyn Fn(GlobalId) -> GlobalEntry,
            let modules = std::iter::once(&finished.report).chain(&finished.imported);
            let mut body = g.constructor_ref(vec![z], at);
            let mut by_paths = named_by_paths((src, &toks, &cst), module, modules, stack);
            let mut fake = RecordingSession::on_stack(antt_terms::StackBudget::UNLIMITED);
            let mut g = builder.group(&[], $blocks);
            let mut g = builder.group(&[], $blocks);
            let mut g = builder.group(&[], &[&$block]);
            let mut g = builder.group(&[], &[]);
            let mut g = builder.group(&[], &[]);
            let mut group = group.clone();
            let mut r = r.clone();
            let mut uses = super::leaves(leaves);
            let mut w = builder.group(&[], &[]);
            let named =
            let names = text(line.tree.span_tokens().0).split('.').count();
            let of = entry.term(&mut names, &mut g, ty, &alone).expect("a type");
            let of_the_body = if k == 2 { &beside } else { &alone };
            let opts = CheckOptions {
            let opts = || CheckOptions {
            let out = entry.submit(&names, &g.function(f, of).expect("closes"));
            let out = entry.submit(&names, &g.function(f, ty).expect("closes"));
            let out = self.0.submit(self.1, &built);
            let out = self.0.submit(self.1, &built);
            let out = self.0.submit_refused(self.1, &declared, err.clone());
            let part = src.split('|').nth(nth).expect("a part");
            let part = src.split('|').nth(nth).expect("a part");
            let parts_of = Let {
            let pats = vec![ArgPat::explicit(g.pat_con(con, below, at))];
            let real = self.real.submit(self.names, &built);
            let records = Some(Records { earlier });
            let rows = r.rows.0["globals"].as_array_mut().unwrap();
            let run = |what: &str, records: Option<Records<'_>>| {
            let said = out.reports[0].errors[0].words();
            let said = report.errors[0].words();
            let scope = GuestScope {
            let shown = out.reports[0].goals[0].goal.as_ref().expect("a type");
            let spoiled = run(Some((name, another_field)), &earlier).report;
            let stack = opts.limits.stack;
            let text = format!("data N : Type 0 where\n  zero : N\n  suc : N → N\n\n{text}");
            let ty = $ty(&mut g);
            let ty = (entry.term(&mut names, &mut g, place("Type 1"), &scope)).expect("a type");
            let ty = (entry.term(&mut names, &mut w, place("Type 1"), &scope)).expect("a type");
            line("mid", "one.First.A", ""),
            line("y", "package.mid.Second.B", "")
            locals: vec![(nm("n"), n)],
            locals: vec![(nm("T"), t), (nm("U"), u)],
            locals: Vec::from_iter(local.split(',').filter(|_| locals).map(|it| (nm(it), x))),
            low.collect::<String>()
            made: Vec::new(),
            match r.rows.names()[..] {
            matches!(&refused[..], [why] if why.contains("is a data type or a record this session already holds")),
            matches!(t, Tm::Head(Head::Con(_))).then(|| Tm::Head(Head::Con(Vec::new())))
            matches!(t, Tm::Head(Head::Global(..)))
            MemoryModules((texts.iter().map(|(n, t)| (n.to_string(), t.to_string()))).collect());
            message: "`Nope` is not in scope".into(),
            message: "`Nope` is not in scope".into(),
            module,
            module: "Lib.Nat".into(),
            module: "No.Such".into(),
            module: "Prim.Native.NoSuch".into(),
            module: line.to_string(),
            module: module.to_string(),
            module: module.to_string(),
            modules_at: &[],
            MODULES_REFUSED.with_borrow_mut(|r| r.push(why));
            moved: 0,
            ms.iter_mut().for_each(|m| sign(tk, m));
            name: "M.B".to_string(),
            name: broken,
            name: foreign,
            name: name.to_string(),
            name: o,
            name: x,
            names
            names.given(&nm($it), "the host", at).expect("a name")
            names: &[(TokIx, GlobalKind, Option<Span>)],
            names: &[(TokIx, GlobalKind, Option<Span>)],
            names: &names,
            nest("(_ , ", "y", ")")
            nodes,
            None => Built::from_scoper(group, self.entry.identity()),
            None => driven(),
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            None,
            nth += 1;
            Ok(_) => "opened".to_string(),
            Ok(found) => found,
            Ok(out.minted.into_iter().map(|(n, g)| (n.tok(), g)).collect())
            Ok(out.minted.into_iter().map(|(n, g)| (n.tok(), g)).collect())
            Ok(real.minted.into_iter().map(|(n, g)| (n.tok(), g)).collect())
            Ok(std::sync::Arc::new(entry.prelude().clone())),
            one,
            opts(allow_holes),
            opts,
            opts,
            opts,
            opts,
            opts,
            opts,
            out.installed,
            out.minted.into_iter().map(|(n, g)| (n.tok(), g)).collect()
            out.refused
            out.refused.is_none() || self.spoil.is_some_and(|(which, _)| which == first),
            out.reports
            out.reports.is_empty() || out.installed == out.reports.iter().any(reported),
            out.reports[0].status == crate::session::Status::Admitted,
            p.errors
            p.errors.first().map_or(Value::Null, matter_of),
            p.status,
            panic!("reported")
            panic!("the test's text scopes: {err:?}")
            panic!("the test's text scopes: {err:?}")
            panic!("{finding:?}")
            panic!("{finding:?}")
            panic!("{i}: {d:?}")
            panic!("{list} {held}: {:?}", g.record)
            panic!("{name}: one goal, not {}", d.goals.len())
            panic!("{term}: {}", it.message)
            panic!("{}", d.errors[0].words())
            panic!("{}", d.errors[0].words())
            parts.push(g.let_(parts_of, at));
            path(None, "N.row", Local(r), ""),
            path(None, "N.row.deep", Local(s), ""),
            path(None, "P.c", Global(c), ""),
            path(None, "U.row", Local(row), ""),
            path(None, "Unit.x", Global(d), ""),
            path(Some(Global(d)), "made", Global(c), ""),
            path(Some(Global(value)), "con", Global(con), ""),
            path(Some(Global(value)), "ty", Global(d), ""),
            path(Some(Local(r)), "in", Local(s), ""),
            path(Some(Local(t)), "no.way", Local(s), ""),
            path(Some(Local(t)), "row", Local(r), ""),
            path(Some(Local(value)), "k", Global(k), ""),
            path(Some(Local(value)), "tr", Local(bound), ""),
            path.display()
            path.display()
            path.display()
            path.display()
            paths: Vec::from_iter(lends.then(|| path(None, "U.s", Global(lent), ""))),
            paths: Vec::from_iter(lent.map(|(names, lent)| path(Some(Local(t)), names, lent, ""))),
            plain.report.decls.iter().map(line).collect::<Vec<_>>(),
            private: false,
            private: false,
            private: false,
            promised: None,
            r.report.0[0]["goals"][0]["waiting"] = json!([[k_from("h :"), "a name"]])
            r.report.0[0]["notes"] = json!([[k_from("h :"), "tactic", "a note"]])
            r.rows.0["globals"].as_array_mut().unwrap().push(json!({
            read,
            read: ReadKind::Scope,
            read_off = (named.into_iter())
            rebuilt: 0,
            recorded(
            records,
            records,
            records,
            records,
            records,
            records,
            records,
            refused,
            refused_at: Vec::new(),
            Related::PartOfTheGoal(it) => Some(it.at.text(&text)),
            report.on_trust.iter().any(|n| &**n == name),
            report.on_trust.iter().any(|n| &**n == name),
            RESOLVED.set(scoper.finish());
            return None;
            return;
            rows.push(rows[0].clone());
            rows: nothing.table.mark(),
            rows[1].as_object_mut().unwrap().remove("span");
            ROWS_WALKED.get()
            ROWS_WALKED.set(0);
            run("warmup(imports cached)", None);
            run_with(true, rebuilding(), Some(Records { earlier }))
            runs: sized.runs * 2,
            s.reports[0].errors
            s.reports[0].status,
            scope(&["lib.Low as L", "lib.Low.{L}"]),
            scope(&["lib.Low as L"]),
            ScopedKind::Function { clauses, .. } => match &mut clauses[0].where_[0].kind {
            ScopedKind::Record(r) => {
            scoper.import(i.clone());
            scoper.import(i.clone());
            scoper.import(i.clone());
            self.0.admit(tk, globals, group)
            self.0.unscoped(tk, globals, file, group, names, err)
            self.1 = Some(group.clone());
            self.1.toks().tokens().grow_as(tk.tokens());
            self.1.toks().tokens().grow_as(tk.tokens());
            self.entry.elaboration_from_records().len() > listed,
            self.submit(&built, first.as_deref().unwrap_or("?"));
            self.taken.push(Taken {
            serde_json::from_str(&how(r.rows.0.to_string())).expect("still JSON"),
            shown.glued.to_string()
            Some(&[]),
            Some(&[]),
            Some(&[]),
            Some(&[]),
            Some(&[]),
            Some(&[]),
            Some(&[]),
            Some(&[]),
            Some((2, crate::ast::Passes::by([at_one]))),
            Some(_) if !super::build::expressible(&group) => {
            Some(b) => {
            Some(crate::cst::Decl::Module {
            Some(declaration) => with_planted_fault(
            Some(match applied.rest {
            Some(Records { earlier }),
            span: Span::new(1 << 20, (1 << 20) + 1),
            span: Span::new(1 << 20, (1 << 20) + 1),
            Span::new(from, from + part.len())
            Span::new(from, from + part.len())
            spoil,
            spoil,
            spoil,
            spoil,
            spoil,
            spoil: None,
            src,
            src,
            src,
            src,
            src,
            src,
            src,
            src,
            src,
            src,
            Status::Admitted,
            Status::Rejected,
            Status::Rejected,
            std::fs::remove_file(f.path()).expect("removed");
            submitted: Vec::new(),
            super::internal::none(found.map(|f| format!("{}: {f}", path.display())).collect());
            t.record
            text("n", "no", "n", "\nv : N\nv = z\n"),
            text("N", "Type 0").replace("b = Type 0", "b = N → Type 0"),
            text,
            text,
            text,
            text,
            threads: 0,
            threads: 0,
            through_the_entry_spoiling("M", lone, &[], &mut NoModules, Some(("add", how)));
            through_the_entry_spoiling("M", NAT, &[], &mut NoModules, Some(("add", how)));
            tickets: Vec::new(),
            tk: Toks<'_>,
            tk: Toks<'_>,
            tk: Toks<'_>,
            tk: Toks<'_>,
            tk: Toks<'_>,
            TokIx(u32::MAX - 1),
            true,
            twin: None,
            ty = g.global(endo, at);
            ty,
            unfolds: Vec::new(),
            use crate::session::entry::{Declared, DeclaredKind};
            uses.iter_mut()
            uses: super::leaves(&["lib.A as Q", "lib.F", "lib.A.{lim}"]),
            uses: super::leaves(&["M.{C, P, Q, tag}"]),
            uses: super::leaves(&[leaf]),
            uses: super::leaves(&[leaf]),
            uses: super::leaves(&[leaves]),
            uses: super::leaves(leaves),
            vec![crate::ast::ImplicitBinder::of(
            w.clause(Lhs::Alias, body, Vec::new(), place($text));
            why: crate::session::NotUsed::Declined(why),
            why: crate::session::NotUsed::Declined(why),
            why: NotUsed::Declined(
            why: NotUsed::Declined(_),
            why: NotUsed::Declined(why),
            why: NotUsed::Stale { .. },
            with_scoped_groups_of(&text, |names, name_of, groups| {
            with_scoped_groups_of(text, |names, name_of, groups| {
            words.contains("bound around this text"),
            wrong.push(format!("{n}: {told}"));
            {
            |g| {
            |g| {
            |g| {
            |g| {
            |g| {
            |g| {
            |g| {
            |g| {
            |g| {
            |g| {
            |g| {
            |g| {
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            })
            })
            })
            })
            })
            })
            })
            })
            })
            }) => Vec::from_iter(levels.names.iter().map(|it| text(*it))),
            }))
            }),
            }),
            });
            },
            },
            },
            },
            },
            },
            },
            },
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
            };
         abbrev pub g : N\ng = let ((a , b) , (c , (d , e))) = zero in b\n",
        !crate::session::kernel::is_clean(&crate::session::trust_but_for_idle_axioms(
        !d.errors.is_empty()
        !lines.is_empty(),
        "-- a comment\nabbrev front : Type 1\nfront = Type 0\n\n{SUMS}\nabbrev tail : ℕ\ntail = suc two\n"
        "10d9d7be2bdc9071cfc16fbd30843d167e2b45b8dee8b3ea62822ced7011e6ca"
        "205cd12f1c11480c06fcc56211155d6afae8a074969674d571fa9ea59feafb3c"
        "`Q.B.x`: module `lib.A` has no `B` that can be named from here"
        "a b c d e f g h x|{of_x}|x.old.0 → x.entry.now.0|x.old.0 → (x).old|(x).old → (x).old|x.old → x.old|λ y. y|λ x. x|λ x. x.old|λ y. ?|λ x. ?"
        "a longer text, so that its tokens are past this one's: y z w",
        "A",
        "a",
        "a",
        "abbrev h : Type 1\nh = ?\n\nabbrev rests : Type 1\nrests = h\n\n{}\nabbrev viaWhere : Bool → Bool\nviaWhere y = go y\n  where\n    go : (x : Bool) → Bool\n    go x = true\n",
        "abbrev pub ab : Type 1\nab = Type 0\n",
        "abbrev pub two : Type 1\ntwo = Type 0\n".to_string(),
        "abbrev x : Nope\n",
        "add (suc m) n = add m (suc n)",
        "add (suc m) n = add m (suc n)",
        "add (suc m) n = suc (add m n)",
        "add (suc m) n = suc (add m n)",
        "and the user's error is still reported: {:?}",
        "as in `the_keys_of_a_fixed_text_are_what_they_were`"
        "by",
        "data B : Type 0 where
        "data N : Type 0 where\n  z : N\n\none : N\none = z\n",
        "data ℕ : Type 0 where
        "from Id.App use it\n\nabbrev pub again : (A : Type 0) → (a : A) → Id A a a\nagain = it\n";
        "from L use ℕ, zero, P, mk, one\n\np : P one\np = mk zero\n\nq : P one\nq = mk zero\n";
        "from the module itself and below"
        "g",
        "its items were admitted but its rows did not enter: no definition M.absent after loading"
        "L.g",
        "L.◌+◌",
        "let T : ?12 = Type 0 in T",
        "let U : ?12 = Type 1 in U",
        "lib.App",
        "lib.Low".to_string(),
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M",
        "M.",
        "Main",
        "Path",
        "pub data N : Type 0 where\n  zero : N\n\nabbrev pub f : N\nf = λ ((a , b) , (c , (d , e))). d\n\n\
        "pub data ℕ : Type 0 where
        "Q.g",
        "s",
        "Second.e"
        "the block has no eliminator of its own any more"
        "the kernel is who refuses it: {:?}",
        "the key of a group of the fixed text is not what it was. Either what a key is made of changed: if that is meant, say so in the change and pin the new keys. Or the walk's count of binders changed, which is a bug."
        "the report carries the text its places point into"
        "the scope checker's own export list"
        "the text no longer gives a numbered auxiliary, so it tests nothing here"
        "Tr",
        "tt",
        "V",
        "what follows is still checked"
        "what the entry says after its last group is what the finished run says"
        "x",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{:?}",
        "{bare}"
        "{h:?}"
        "{held:?}"
        "{refused:?}"
        "{refused:?}"
        "{refused:?}"
        "{refused}"
        "{refused}"
        "{said}"
        "{said}"
        "{said}"
        "{second}"
        "{statuses:?}"
        "{statuses:?}"
        "{why}"
        "{why}"
        "{why}"
        "{why}"
        "{}",
        "{}",
        "{}",
        "{}",
        "{}: a pack antt wrote is not its own re-encoding",
        "{}: other bytes",
        "◌+◌",
        &(dyn Fn(GlobalId) -> std::sync::Arc<str> + Sync),
        &*fin.report.src, src,
        &[&first],
        &[],
        &[],
        &[],
        &[],
        &[],
        &[],
        &[],
        &[],
        &[Declared {
        &[Declared {
        &[Declared {
        &[line],
        &Before {
        &c.decls,
        &c.globals,
        &c.table,
        &crate::scope::GlobalTable::default(),
        &crate::session::trust_but_for_idle_axioms(&cold.globals)
        &crate::session::trust_but_for_idle_axioms(&warm.globals)
        &cst,
        &cst,
        &fin.exports.names[..],
        &lines,
        &module,
        &mut *modules,
        &mut a,
        &mut b,
        &mut dropped,
        &mut lib,
        &mut MemoryModules(map()),
        &mut modules,
        &mut names,
        &mut names,
        &mut names,
        &mut names,
        &mut NoModules,
        &mut NoModules,
        &mut NoModules,
        &mut NoModules,
        &mut NoModules,
        &mut NoModules,
        &mut NoModules,
        &mut NoModules,
        &mut NoModules,
        &mut NoModules,
        &mut NoModules,
        &mut NoModules,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut table,
        &mut table,
        &mut unused,
        &name_of,
        &names,
        &names,
        &names,
        &names,
        &names,
        &names,
        &NameTable<'_, 'static>,
        &scope
        &scope,
        &scope,
        &scope,
        &scope,
        &scoped[..],
        &text.replace("abbrev k : B\nk = t", "abbrev k : C\nk = u"),
        &toks,
        &toks,
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        (
        ("", None),
        ("(a b : ", ") × Type 0"),
        ("(a b : ", ") → Type 0"),
        ("(b).own → T", "λ y. y", "but this has type `(b).own`"),
        ("(by)", Some(11)),
        ("(z +◌)", Some(4)),
        ("[ 0 = 1 ↦ a ]", Some(0)),
        ("a", LetBind::Name(o), true),
        ("a", None, "T.f"),
        ("a", Some(0)),
        ("a.f", Some(0)),
        ("a.yes", None),
        ("b", "λ y. y", "`(x).old`, but this has type `x.old.0`"),
        ("B", &|r| {
        ("b", ("A.tr → A", "A"), "λ A. A", "but this has type `g`"),
        ("b", LetBind::Instance(o), false),
        ("b", Some(("f", Global(d))), "(T).f"),
        ("b.up.k → T", "λ y. y", "but this has type `T.k`"),
        ("broken", Status::Rejected)
        ("c", "λ x. x", "but this has type `x'.entry.now.0`"),
        ("c", Some(("f", Local(u))), "(T).f"),
        ("D", "P.c", true),
        ("D", "search only S", true),
        ("d", "λ x. x.old", "`.old` projects from a record"),
        ("d", Some(("f.g", Local(u))), "(T).f"),
        ("derived", of("B", "derived"), "M.B"),
        ("Dz", "c", false),
        ("Dz", "D.made", true),
        ("Dz", "P.c", true),
        ("Dz", "search only (S, w)", true),
        ("Dz", "search only S", false),
        ("e", ("B → B × B", "B"), "λ x. x", "expected type `A × A`"),
        ("e", Some(("ff", Local(u))), "T.f"),
        ("f", "record-of-an-open-is-not-told"),
        ("first_of (assumption, simp (a))", Some(0)),
        ("f|{M : C} → Q M → P M.tag|λ q. ?", false, "P (M).tag"),
        ("g", ("A.k A → A", "A"), "λ x. x", "type `lib.Low.K A`"),
        ("g", Some(2)),
        ("globals", behind_another_name, "M.R"),
        ("globals", field_first, "M.R.f"),
        ("globals", misread, "M.R"),
        ("globals", of("k", "globals"), "M.k"),
        ("globals", sort_and_con, "M.B"),
        ("h", &|r| r.report.0[0]["goals"][0]["span"] = k_from("h :")),
        ("h", &|r| r.report.0[0]["span"] = k_from("h :")),
        ("h", &|r| {
        ("h", &|r| {
        ("Id Dz f7 w", "refl", true),
        ("Id Dz P.c P.c", "?", false),
        ("k", &|r| {
        ("K.k → K.Tr.up.k", "λ y. y", ""),
        ("K.k → T", "λ K. K", "but this has type `(lib.Low.d).up.k`"),
        ("L.a", None),
        ("L.g", Some(8)),
        ("lib.A.B", "abbrev pub x : Type 1\nx = Type 0\n"),
        ("lib.First.A".to_string(), Some("lib.First".to_string()))
        ("lib.H", &["lib.Q"], "Q.pp.a.f", true),
        ("lib.H", &["lib.Q"], "Q.pp.c", true),
        ("lib.Low.{M as e}", "Host.e", false),
        ("lib.Low.{N}", "e", true),
        ("lib.P.H", &["lib.P"], "P.a.f", true),
        ("lib.P.H", &["lib.Q", "lib.P.{a}"], "Q.pp.a.f", true),
        ("lib.P.H", &["lib.Q"], "Q.pp.c", false),
        ("lib.P.H", &["lib.Q"][..], "Q.pp.a.f", false),
        ("lib.P.H", &["lib.Q.pp"], "pp.a.f", false),
        ("lib.Q", "pub use lib.P as pp\n"),
        ("lib.Second.B".to_string(), Some("lib.Second".to_string()))
        ("lib.Second.B".to_string(), Some("lib.Second".to_string()))
        ("Listed", "record-of-an-opened-field-is-not-told"),
        ("m (g x) z", "z"),
        ("M", 0, 3)
        ("N", "drop c", true),
        ("N", "drop P.c", false),
        ("N", "let x = c in z", true),
        ("one", false, true)
        ("one", Status::Rejected)
        ("package.L.g", None),
        ("Path N z z", Some(6)),
        ("Prim.tt", None),
        ("Q.a", None),
        ("Q.g", Some(7)),
        ("Q.m.0 → T", "λ y. y", "but this has type `T.m.0`"),
        ("Q.up.k → T", "λ y. y", "but this has type `T.k`"),
        ("Q.x.k → T.k", "λ y. y", ""),
        ("s z", Some(1)),
        ("Same.x.k → T", "λ y. y", "but this has type `K.k`"),
        ("st (g st)", "g st"),
        ("st (s z)", "s z"),
        ("st (st (λ y. y))", "λ y. y"),
        ("st (st z)", "z"),
        ("st x", "x"),
        ("Starred", "record-of-an-opened-field-is-not-told"),
        ("T → T", "λ K. ?", "T.m T.k Q.up"),
        ("T → T", "λ Q. ?", "K.k T.m T.k"),
        ("T → T", "λ T. ?", "K.k Q.up"),
        ("T → T", "λ y. ?", "K.k T.m T.k Q.up"),
        ("T.dk → Same.x.k", "λ y. y", ""),
        ("T.k → T", "λ T. T", "but this has type `Q.up.k`"),
        ("T.k → T.Tr.up.k", "λ y. y", ""),
        ("T.m.0 → b.m.0", "λ y. y", ""),
        ("T.m.1 → T", "λ y. y", "`T`, but this has type `T.m.1`"),
        ("T.other", None),
        ("T.Tr", Some(9)),
        ("T.Tr.no", Some(9)),
        ("T.Tr.yes", None),
        ("tt", Some(5)),
        ("unfold a in z", Some(0)),
        ("unfold L.g in z", Some(8)),
        ("V", Some(10)),
        ("x L.+ x", Some(12)),
        ("x Q.+ x", None),
        ("x", None),
        ("z + z", Some(4)),
        ("λ (a b : ", "). Type 0"),
        ("λ (s, b). s", None),
        ("λ a. a", None),
        ("λ L. L.g", None),
        ("λ n. elim n [ z ↦ z | a ↦ a ]", None),
        ("λ n. elim n [ z ↦ z | s ↦ z ]", Some(1)),
        ("λ T. T.Tr", None),
        ($block:ident, $name:literal, $body:literal) => {{
        ($blocks:expr, $leaves:expr, $lent:expr, $ty:expr) => {{
        ($g:expr, $text:expr) => {
        ($it:expr) => {
        ($name:expr, $blocks:expr) => {{
        ($name:literal, $text:literal) => {{
        (*n, entry.global(*id).map(|e| e.name.as_str())),
        (1, 1, 0)
        (2, "no-records", "declined")
        (2, &installed(), "declined")
        (4, 1, 0)
        (["e", "lib.Low.{M as e}", ""], "Host.e"),
        (["e", "lib.Low.{M as e}", "u"], "u"),
        (["e", "lib.Low.{N}", "e"], "e"),
        (["e", "lib.Low.{N}", "u e"], "e"),
        (["e", "lib.Low.{N}", "u"], "u"),
        (["lib.Low"; 2], ["c", "x"], "Low.P (Low.◌+◌ Low.z c)"),
        (["tt", "lib.Low.{N}", ""], "Host.tt"),
        (["tt", "lib.Low.{N}", "tt"], "tt"),
        ([all, all], ["c", "c"], "P (z + lib.Low.k)"),
        ([all, all], ["c", "P"], "lib.Low.P (z + c)"),
        ([all, all], ["c", "x"], "P (z + c)"),
        ([all, all], ["c", "x,c"], "P (z + lib.Low.k)"),
        ([all, all], ["c", "x,P"], "lib.Low.P (z + c)"),
        ([all, all], ["z", "x"], "P (lib.Low.z + z)"),
        ([all, few], ["c", "x"], "lib.Low.P (lib.Low.◌+◌ z c)"),
        ([few, all], ["c", "x"], "lib.Low.P (lib.Low.◌+◌ z c)"),
        (all, "P (z + c)", true),
        (bit(&outside, "shut"), bit(&outside, "clear")),
        (bound, "Type 0"),
        (broken, Some("broken"))
        (c.decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("{n} is reported"))
        (c.decls.iter().map(|d| (d.name.clone(), d.reused))).collect()
        (cold.len(), cold[0].1, cold[1].1),
        (cold.records.iter())
        (cold.records[0].made, 0),
        (crate::artifact::ItemEncoder::default(), &Default::default()),
        (d.status, d.reused)
        (d.status, errors.collect::<Vec<_>>(), d.steps.elaboration)
        (driven(&module, &src, None, &mut *modules, None, None, opts, None).expect("drives")).0
        (entry.exports().names.iter())
        (entry.submit(&names, &g.function(name, of).expect("closes"))).minted[0].1
        (entry.term(&mut names, &mut g, at, &GuestScope::default())).expect_err("no term");
        (entry.term(&mut names, &mut g, at, &named)).expect("a line of the scope names the module");
        (entry.term(&mut names, &mut g, place(term), &scope)).expect("in scope")
        (entry.term(&mut names, &mut g, Span::new(0, 5), &both)).expect_err("no path goes down");
        (entry.term(&mut names, &mut with_a_hole, at, &scope)).expect("in scope")
        (errors.chain(listed.map(|line| line.name.clone()))).collect::<String>()
        (f.records.iter())
        (f.report.decls.iter())
        (f.report.decls.iter())
        (false, true)
        (few, "lib.Low.P (lib.Low.◌+◌ z c)", false),
        (field("mixed"), vec![named("B"), None, named("C")]),
        (field("plain"), vec![]),
        (fin, said)
        (fin.imported.iter().map(|m| m.name.as_str())).collect::<Vec<_>>(),
        (fin.report.caught.len(), imported, all)
        (fin.report.decls.iter())
        (fin.report.decls.iter())
        (fin.report.decls.iter().map(|d| (d.name.as_str(), d.status))).collect();
        (fin.report.decls.iter().map(|d| (d.name.as_str(), d.status))).collect::<Vec<_>>(),
        (fin.report.decls.iter().map(|d| (d.name.as_str(), d.status))).collect::<Vec<_>>(),
        (fin.report.decls.iter().map(|d| (d.name.as_str(), d.status))).collect::<Vec<_>>(),
        (first.clone(), true, Status::Rejected),
        (format!("\n{first}"), false, Status::Rejected),
        (goal.context.iter())
        (h.as_declared, h.line.as_deref()),
        (id("f"), vec![None, named("B")]),
        (id("R"), vec![]),
        (keys_of(text).into_iter())
        (name.as_str(), key.as_str()),
        (of.iter().filter(|d| d.1).map(|d| d.0.clone())).collect()
        (one.name.as_str(), one.installed, one.admitted),
        (options.parts_of_the_goal).push(crate::session::WantedArgument { of, place });
        (options.parts_of_the_goal).push(crate::session::WantedArgument { of, place });
        (p.notes.iter())
        (p.reused, words.contains("These fit the goal"))
        (p.status, why.as_str()),
        (r.expect("recorded").rows.0[list].as_array().unwrap()).clone()
        (rebuilt_under, cst.module_line())
        (records.installed, records.made, records.dropped),
        (records.installed, records.made, records.dropped),
        (rep.name.as_str(), rep.status),
        (report.goals.first()).map_or_else(|| report.errors[0].words().to_string(), goal)
        (report_lines(fin), errors.collect::<Vec<_>>())
        (row, "Type 0 × Type 0"),
        (s.reports[0].notes.iter())
        (scope.globals).extend(it.map(|it| Import::lent(&f, it.1, None)));
        (second.name.as_str(), second.status),
        (set.errors.iter()).any(|e| e.message.finding().contains("the session has only")
        (shown, pack, out.installed)
        (shown, pack.expect("a pack"), out.installed)
        (submitted.reports[0].notes.iter())
        (text("N → N", "Type 0"), ""),
        (text("N", "N → Type 0"), "b"),
        (text("n", "no", "(s n)", ""), true, Status::Rejected),
        (text("n", "no, g-is", "n", ""), false, Status::Admitted),
        (text("s n", "no", "n", ""), false, Status::Rejected),
        (text.decls.iter().flat_map(|d| &d.auxiliary))
        (true, Some("unfolding open-one")),
        (value, "Type 0"),
        (warm.len(), &warm[0].0, warm[1].1),
        (warm.records[0].installed, warm.records[0].made),
        (with_one, false, "P tag"),
        (with_one, true, "P (tag ⦃c = x⦄)"),
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
        ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
        ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
        ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
        ) -> Vec<(TokIx, GlobalId)> {
        ) -> Vec<(TokIx, GlobalId)> {
        ) -> Vec<(TokIx, GlobalId)> {
        ) -> Vec<(TokIx, GlobalId)> {
        ) {
        ))
        )) && !holed.is_clean()
        )),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        ),
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        )]
        )])
        *globals = self.entry.scope_table().clone();
        *globals = self.entry.scope_table().clone();
        *globals = self.entry.scope_table().clone();
        ..bare.clone()
        ..bare.clone()
        ..CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
        ..CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
        ..CheckOptions::on(stack)
        ..CheckOptions::on(stack)
        ..CheckOptions::on(stack)
        ..CheckOptions::on(UNLIMITED)
        ..CheckOptions::on(UNLIMITED)
        ..CheckOptions::on(UNLIMITED)
        ..Default::default()
        ..GuestScope::default()
        ..GuestScope::default()
        ..GuestScope::default()
        ..GuestScope::default()
        ..GuestScope::default()
        ..GuestScope::default()
        ..GuestScope::default()
        ..GuestScope::default()
        ..GuestScope::default()
        ..GuestScope::default()
        ..GuestScope::default()
        ..GuestScope::default()
        ..GuestScope::default()
        ..GuestScope::default()
        ..GuestScope::default()
        ..GuestScope::default()
        ..listed.clone()
        ..named_and_listed.clone()
        .0
        .0
        .chain((g.datas().iter().flatten()).map(|d| {
        .chain((g.records().iter().flatten()).map(|r| {
        .chain([(
        .collect()
        .collect()
        .collect()
        .collect()
        .collect()
        .collect(),
        .collect(),
        .collect(),
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .decls
        .errors
        .expect("a definition derived for `B`");
        .expect("a header");
        .expect("a header");
        .expect("a header");
        .expect("a report");
        .expect("behind `package.`, by its whole path, which a line names");
        .expect("built");
        .expect("built");
        .expect("built");
        .expect("built");
        .expect("built");
        .expect("built");
        .expect("built");
        .expect("built");
        .expect("by its whole path, which a line names");
        .expect("drives")
        .expect("drives")
        .expect("the text lexes, lays out, parses and scopes as a whole")
        .expect("what drove once drives again");
        .expect_err("no line of the scope names the module");
        .expect_err("no line of the scope names the module");
        .filter(|d| d.name == "half")
        .filter(|d| d.name == "k")
        .filter(|d| d.reused)
        .filter(|how| *how != super::build::AtTickets::Ranges)
        .filter(|n| n.starts_with("M.R"))
        .filter(|t| toks.kind(*t) == crate::token::TokKind::QName && !of_a_line(t))
        .filter_map(|t| text(t).rsplit_once('.'))
        .find(|d| d.name == "p")
        .find(|i| i.spelling == "two")
        .find_map(|d| d.name.strip_prefix("M."))
        .first()
        .function(names.name(&nm("a"), place("a")).expect("a name"), a_ty)
        .function(names.name(&nm("a"), place("a")).expect("a name"), ty)
        .function(names.name(&nm("a"), place("a")).expect("a name"), ty)
        .function(names.name(&nm("b"), place("b")).expect("a name"), b_ty)
        .function(names.name(&nm("b"), place("b")).expect("a name"), b_ty)
        .function(names.name(&nm("c"), place("c")).expect("a name"), ty)
        .function(names.name(&nm("d"), place("d")).expect("a name"), ty)
        .function(names.name(&nm("e"), place("e")).expect("a name"), ty)
        .get()
        .global;
        .into_iter()
        .into_iter()
        .into_iter()
        .iter()
        .iter()
        .join("../../fixtures/surface/libraries/incr/src/Top.antt");
        .map(TokIx)
        .map(|(at, scope)| (entry.term(&mut names, &mut g, at, &scope)).expect("in scope"));
        .map(|(it, at)| Var::named(&mut names, &nm(it), Span::new(at, at + 1)).expect("a name"));
        .map(|(it, nth)| path((it == "Tr").then_some(Local(t)), it, Refused(nth), ""));
        .map(|(line, found)| (line.module.clone(), found.clone()))
        .map(|(n, k)| (n.to_string(), k.to_string()))
        .map(|(name, text)| (name.to_string(), text.to_string()))
        .map(|(name, text)| (name.to_string(), text.to_string()))
        .map(|(path, last)| (path, if last == "*" { "«*»" } else { last }))
        .map(|(path, last)| format!("from {path} use {last}\n"));
        .map(|(s, f)| (s.to_string(), f))
        .map(|(x, at)| Var::named(&mut names, &nm(x), Span::new(at, at + 1)).expect("a name"));
        .map(|at| (entry.term(&mut names, &mut g, at, &Default::default())).is_ok());
        .map(|b| {
        .map(|d| &d.record)
        .map(|d| d.name.as_str())
        .map(|d| {
        .map(|d| {
        .map(|e| e.ty.as_ref().expect("a variable has a type").glued.as_str())
        .map(|it| (entry.term(&mut names, &mut g, place(it.0), &scope(it.1))).expect("in scope"));
        .map(|i| (i.spelling.clone(), i.global.0, i.fixity))
        .map(|leaf| format!("use {}\n", text(*leaf.groups.first().unwrap_or(&leaf.path))));
        .map(|r| crate::records::Record { key, ..r.clone() })
        .map(|r| r.bytes.clone().expect("the pack reads back"))
        .map(|term| (entry.term(&mut names, &mut g, place(term), &scope)).expect("in scope"));
        .map_or(String::new(), |e| e.message.finding());
        .module_header(params.into(), place("a"))
        .module_header(vec![param], place(text))
        .module_header(vec![param], place(text))
        .named("M");
        .named("M");
        .named(module);
        .names
        .replace("add :", "pub add :")
        .replace("add :", "pub add :")
        .replace("data ℕ :", "pub data ℕ :")
        .replace("data ℕ :", "pub data ℕ :")
        .replace("two :", "pub two :");
        .replace("two :", "pub two :");
        .report
        .unwrap()
        .with_arena(antt_terms::syntax::ArenaCapacity::with_nodes(1 << 16));
        .with_mentioned(loaded)
        .with_modules(available)
        // (`report_loose_scope_errors`): so a front end hands it over like any other refusal of its own.)
        // (a bare `*` would be the glob)
        // (a group that does not scope is refused and the file goes on: `Driver::unscoped`)
        // (A host may not give a child that is spelled like a definition of the module, as a text may.)
        // (a lemma that is not in the set)
        // (A line that is given as data holds no glob. So a glob is spelled out here into the leaves that it stands for: one for each spelling among the `pub` rows of
        // (a name of the shape of a native extension's module, which no extension ships)
        // (a row that gives no place is read as placed at the text's first byte)
        // (and a variable that the term can't write is kept off a path, as in a text)
        // (another term of the group might not have `A`)
        // (every run is asked: what a run caught is compared with nothing below)
        // (it names places in the text)
        // (nor does it give terms: the print writes such a line for the group that lists them)
        // (one write per module, so that lines of two modules never interleave)
        // (rejected whole as the text's mistake: `refused` stays `None`. `B` has no level
        // (so that a path goes down from a module that a line brings, as in a file)
        // (the leaves that come with the term bring no instance, so no line is advised)
        // (the module declares `e` first)
        // (the prelude is open in every antt file: session/texts.rs `import_prelude`)
        // (the scope checker reads the import line of `src` itself; the entry was given it as data)
        // (What the scope checker refuses outside any group, such as a fixity line that names nothing of its block, it tells no admitter. Of a text the session reports that under no name
        // (without the option `h` is not admitted and `rests` is skipped: no record)
        // and from those packs: all is installed unchecked, and nothing else moves
        // parameter; `lub`, the record and the block each have one or two, all moved)
        // the child's table, but those that a `mod` line of the file covers. A glob yields to a declaration and to another leaf of the file too, which this does not model: such a text fails here.)
        // the first application becomes an application of itself to itself
        /// (a group the scope checker refused is told to the session with its names, as a front
        /// end does, and the text goes on)
        1,
        [
        [
        [
        [
        [
        [
        [
        [
        ["A", "N", "s", "c", "both"].map(|it| crate::scope::Import::lent(&nm(it), id(it), None));
        ["broken"]
        ["D", "c", "e", "Dz", "w", "S"].map(|it| names.given(&nm(it), "host", at).expect("a name"));
        ["Id", "J", "Path", "Unit", "tt"]
        ["Id.App"]
        ["K", "R"].map(|it| entry.imports()[0].1.as_ref().expect("lib.Low").named(it)[0].global);
        ["Lib.Nat"]
        ["T", "R", "S"].map(|x| Var::named(&mut names, &nm(x), place(x)).expect("a name"));
        ["T", "U"].map(|x| Var::given(&mut names, &nm(x), "the host", place("a")).expect("a name"));
        ["ℕ", "add", "two", "apart"]
        [(
        [("again", Status::Admitted)]
        [("four", Status::Admitted)]
        [("hidden".to_string(), None)]
        [("Nat", 2), ("Bool", 2)]
        [("ℕ", 1), ("add", 1), ("two", 1), ("bad", 1), ("uses", 1)]
        [(false, true), (false, false)]
        [told(&helped), told(&unhelped)],
        ]
        ]
        ]
        ]
        ]
        ]
        ]
        ]
        ]
        ]
        ] {
        ],
        ],
        ],
        ],
        ],
        ],
        ];
        ];
        _ => false,
        _ => None,
        _file: FileId,
        _group: Option<TokIx>,
        _tk: Toks<'_>,
        add.errors
        add.errors
        add.errors
        add.errors.iter().any(|e| e
        allow_holes,
        allow_holes: true,
        allow_holes: true,
        allow_holes: true,
        allow_holes: true,
        alter,
        alter: Option<fn(Toks<'_>, &mut Scoped)>,
        antt_terms::StackBudget::UNLIMITED,
        antt_terms::StackBudget::UNLIMITED,
        antt_terms::syntax::ArenaCapacity {
        antt_terms::syntax::ArenaCapacity {
        antt_terms::with_large_stack(move |stack| {
        antt_text::hash::Sha256::digest(b"a key"),
        apart : (x : A) → Path A a (up x) → ⊥\napart x e = cc\n\none : (x y : A) → Path A (up x) (up y) → Path A x y\none x y e = cc\n\n\
        ArgPat, Argument, Bind, Blank, LamBind, Let, LetBind, Lhs, Pat, PatHead, Var,
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(!extra.is_empty(), "{held}");
        assert!(!g.refused, "group {k}");
        assert!(!g.refused, "group {k}");
        assert!(!g.refused, "group {k}");
        assert!(!line.contains("→ h)"), "{line}");
        assert!(!out.installed);
        assert!(!run.elaboration_from_records().contains(&declined), "{i}");
        assert!(!shared, "{at}: a key of one pack is in the other");
        assert!(all(expected), "group {k}: {:?}", g.reported);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(d.notes[0].1.starts_with("`idle` is an"), "{:?}", d.notes);
        assert!(fin.elaboration_from_cache().is_empty());
        assert!(fin.elaboration_from_records().is_empty());
        assert!(fin.elaboration_from_records().is_empty());
        assert!(fin.is_clean());
        assert!(first.globals.lookup(name).is_some(), "{name}");
        assert!(line.contains("e1 (y → hy) ↦ "), "{line}");
        assert!(on.records().iter().all(|r| off.peek(&r.key).is_none()));
        assert!(out.reports[0].errors.is_empty(), "{:?}", out.reports[0]);
        assert!(p.unfolding_help.is_none(), "{said}");
        assert!(packs(&again) == packs(&holed), "other bytes");
        assert!(packs(&again) == theirs, "{at}: other bytes");
        assert!(packs(&warm) == packs(&fresh), "other bytes");
        assert!(packs(&warm) == packs(&fresh), "{edited}");
        assert!(said.contains("leaves out `⦃c⦄`"), "{said}");
        assert!(said.contains("may name them: `one`"), "{said}");
        assert!(said.contains("the element of `Unit` is `tt`"), "{said}");
        assert!(said.is_none() == read && either != read, "{term}: {said:?}");
        assert!(said.is_none_or(|it| it.contains("binds both an instance")));
        assert!(sans_keys(&off).iter().all(|without| with.contains(without)));
        assert!(sans_keys(&on) == sans_keys(&off), "{at}: other records");
        assert!(ty.contains(said) && ty.contains("U.k") == lends, "{ty}");
        assert!(walked(1) < 250);
        assert!(walked(2) > 500);
        assert!(why.contains("`Lib.D` is a data type"), "{under}: {why}");
        assert!(why.contains("outside the group's own text"), "{i}: {why}");
        assert!(why.contains(&format!("one describes `{held}`")), "{why}");
        assert!(words.contains(said), "{words}");
        assert!(words.contains(said), "{words}");
        assert!(words.contains(said), "{words}");
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!((&*again.0, again.2), (shown, from_the_record));
        assert_eq!((&*again.0, again.2), (shown, from_the_record));
        assert_eq!((p.reused, p.unfolding_help.is_none()), (unhelped, unhelped));
        assert_eq!((t.status, u.status), (Status::Admitted, Status::Admitted));
        assert_eq!(add.status, Status::Rejected, "{what}");
        assert_eq!(at, Some(part), "{body}");
        assert_eq!(by_name("ℕ").status, Status::Admitted, "{what}");
        assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
        assert_eq!(entry.implicit_arguments(row), Some(&told[..]));
        assert_eq!(exported(&again), exported(&plain), "{at}");
        assert_eq!(exported(&holes), exported(&plain), "{at}");
        assert_eq!(found, wanted, "{term}");
        assert_eq!(g.refused, k >= 2, "group {k}");
        assert_eq!(goal(leaves, names, &[], "?").0, shown);
        assert_eq!(goal(scope, &[]).0, shown, "{scope:?}");
        assert_eq!(goal.glued, shown);
        assert_eq!(kernel_items(&again), kernel_items(&plain), "{at}");
        assert_eq!(kernel_items(&holes), kernel_items(&plain), "{at}");
        assert_eq!(kernel_items(&run), kernel_items(&scratch));
        assert_eq!(kernel_items(&run), kernel_items(&scratch), "{i}");
        assert_eq!(kernel_items(&run), kernel_items(&scratch), "{list} {held}");
        assert_eq!(kernel_items(&warm), kernel_items(&fresh));
        assert_eq!(keys_of(&format!("f : Type 1\nf = {nest}\n")).len(), 1);
        assert_eq!(lines(&again), lines(&plain), "{at}");
        assert_eq!(lines(&holes), lines(&plain), "{at}");
        assert_eq!(listed, ["lib.First.a", "lib.Second.b"]);
        assert_eq!(not, &["lib.Second.b"][..usize::from(lacks)]);
        assert_eq!(of(&body, name), installed(), "{name}");
        assert_eq!(of_plain(n).1, Status::Skipped, "{n}");
        assert_eq!(on.len(), off.len() + 2);
        assert_eq!(out.reports[0].goals[0].goal_text(), shown);
        assert_eq!(p.status, Status::Rejected);
        assert_eq!(packs(&run), packs(&scratch));
        assert_eq!(r, RecordUse::Installed { from }, "{name}");
        assert_eq!(r, RecordUse::NotFound { given: 0 }, "{name}");
        assert_eq!(read[0].as_deref(), Some(said));
        assert_eq!(rejected, k > 0, "group {k}: {:?}", g.reported);
        assert_eq!(report.status == Status::Admitted, admitted, "{body}");
        assert_eq!(report_lines(&holed)[2..], report_lines(&off)[2..]);
        assert_eq!(report_lines(&run), report_lines(&scratch));
        assert_eq!(report_lines(&run), report_lines(&scratch), "{i}");
        assert_eq!(report_lines(&run), report_lines(&scratch), "{list} {held}");
        assert_eq!(report_lines(&warm), report_lines(&fresh));
        assert_eq!(report_lines(&warm), report_lines(&fresh), "{edited}");
        assert_eq!(reused(&run), ["b", "a", "c"]);
        assert_eq!(run.elaboration_from_records(), ["B", "k"], "{list} {held}");
        assert_eq!(run.elaboration_from_records().len(), 2, "{i}");
        assert_eq!(said(&warm), said(&recorded("M", &edited, &[])), "{edited}");
        assert_eq!(said.contains("write `e`"), advised, "{said}");
        assert_eq!(said.is_some(), refused, "{said:?}");
        assert_eq!(self.real, self.fake, "group {k}");
        assert_eq!(self.refused, self.fake_refused, "group {k}: refused");
        assert_eq!(status(name), (Status::Admitted, true), "{name}");
        assert_eq!(t.steps, u.steps);
        assert_eq!(the_type.status, Status::Rejected, "{module}");
        assert_eq!(two.depends_on_unadmitted, ["add"], "{what}");
        assert_eq!(two.status, Status::Skipped, "{what}");
        assert_eq!(under.collect::<String>(), kept, "{edited}");
        assert_eq!(warm.records[0].installed, on.len() - 1, "all but `h`");
        assert_ne!(key, under_less, "{by_hand:?}");
        at,
        at: Span::at(0),
        at: Span::default(),
        at: Span::default(),
        at: Span::default(),
        at: Span::default(),
        at: Span::new(4, 10),
        at: Span::new(4, 11),
        at: Span::new(4, 5),
        at: Span::new(4, 5),
        at: Span::new(4, 5),
        at: Span::new(4, 5),
        at: Span::new(4, 5),
        at_the_last,
        b.errors[0]
        b.errors[0].message.finding()
        b_body,
        bare.starts_with(&format!("kernel={} ", crate::artifact::kernel_id())),
        behind,
        bit(&fin.exports, "shut") && bit(&fin.exports, "clear"),
        blocks
        blocks: Default::default(),
        body,
        body,
        both[0].auxiliary.iter().any(numbered),
        bound,
        BOUND.take(),
        builder,
        builder,
        built.report.decls.iter().map(line).collect::<Vec<_>>(),
        built.report.decls.iter().map(line).collect::<Vec<_>>(),
        built: &Built<'static>,
        by_name("bad").status,
        c.group_records.iter().map(|g| g.name.clone()).collect()
        c.table.get(rows[0]).site.file,
        cache: cache
        cache: cache.map(|dir| crate::session::Cache {
        cache: IMPORTS_FROM.with_borrow(|dir| {
        check_with(
        CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
        CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
        CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
        CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
        CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
        CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
        CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
        CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
        CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
        CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
        CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
        CheckOptions::on(antt_terms::StackBudget::UNLIMITED),
        CheckOptions::on(UNLIMITED),
        children.retain(|child| !declared.contains(&child.name));
        coe 0 1 (k. A) (unfold g in com 0 1 (k. A) a [ ]).0 × record { p as w : Type (u ⊔ 1) }";
        cold.report
        computed_types: true,
        context(&fin, "h3"),
        crate::ast::BinderKind::Explicit,
        crate::incr::key::Extent {
        crate::report::matter_json(&mut o, &e.message, &|at| json!([at.start, at.end]));
        crate::report::terms_json(&mut o, &e.message);
        d.errors
        d.errors[0].message.finding()
        d.errors[0].message.finding()
        d.notes[0].0
        d.unwrap_or_else(|| panic!("no report of {name}"))
        declined
        declined(&run, "one"),
        decoded(&first[0]).encode() == first[0],
        deep : A → N\ndeep (up (up x)) = deep x\ndeep _ = z\n\nsame : (x y : A) → Id A (up x) (up y) → Id A x y\nsame x y refl = refl\n\nnone : (x : A) → Id A a (up x) → ⊥\nnone x = elim [ ]\n\ndata F : A → Type 0 where\n  fs : (n : A) → F n → F (up n)\n\nback : (n : A) (i j : F n) → Id (F (up n)) (fs n i) (fs n j) → Id (F n) i j\nback n i j refl = refl\n\nnamed : IsSet A\nnamed = A.set_by_fields\n\nlevel : IsSet B\nlevel = hlevel\n";
        Default::default(),
        do d ← elim (f ⦃x = y⦄ {0, u}) as (λ m. T) [ z ↦ [ a, b ] | s (n → h) ↦ record r { p = {! q !}; } ]; \
        driven(
        driven(
        driven(
        Driver {
        driver.entry.elaboration_from_cache(),
        driver.entry.elaboration_from_records(),
        driver.entry.is_clean(),
        drop(crate::build::Builder::nth(stack, 0, entry.identity().clone()).module_line(&levels));
        e.message
        else {
        else {
        else {
        else {
        else {
        else {
        entry
        entry
        entry
        entry
        entry,
        entry,
        entry, builder, names, place, "a", "Type 1", "Type 0", &scope
        entry.prints();
        entry.records();
        entry.submit(&names, &g.function(e, of_e).expect("closes"));
        entry.term(&mut names, &mut g, place(term), &scope)
        Entry::open("Host", &[], &mut NoModules, CheckOptions::on(UNLIMITED)).expect("opens");
        Entry::open("Host", &[], &mut NoModules, CheckOptions::on(UNLIMITED)).expect("opens");
        Entry::open("Host", &[], &mut NoModules, CheckOptions::on(UNLIMITED)).expect("opens");
        Entry::open("Host", &[], &mut NoModules, CheckOptions::on(UNLIMITED)).expect("opens");
        Entry::open("Host", &[], &mut NoModules, CheckOptions::on(UNLIMITED)).expect("opens");
        Entry::open("Host", &[], &mut NoModules, CheckOptions::on(UNLIMITED)).expect("opens");
        Entry::open("Host", &[], &mut NoModules, CheckOptions::on(UNLIMITED)).expect("opens");
        Entry::open("Host", &[], &mut NoModules, CheckOptions::on(UNLIMITED)).expect("opens");
        Entry::open("Host", &[], &mut NoModules, CheckOptions::on(UNLIMITED)).expect("opens");
        Entry::open("Host", &[], &mut NoModules, CheckOptions::on(UNLIMITED)).expect("opens");
        Entry::open("Host", &[], &mut NoModules, CheckOptions::on(UNLIMITED)).expect("opens");
        Entry::open("Host", &[], &mut resolve, CheckOptions::on(UNLIMITED)).expect("opens");
        Entry::open("Host", &lines, &mut modules, CheckOptions::on(UNLIMITED)).expect("opens");
        Entry::open("Host", &lines, &mut modules, CheckOptions::on(UNLIMITED)).expect("opens");
        Entry::open("Host", &lines, &mut modules, CheckOptions::on(UNLIMITED)).expect("opens");
        Entry::open("Host", &lines, &mut resolve, CheckOptions::on(UNLIMITED)).expect("opens");
        Entry::open("Host", &lines, &mut resolve, CheckOptions::on(UNLIMITED)).expect("opens");
        Entry::open("Host", &lines, &mut resolve, CheckOptions::on(UNLIMITED)).expect("opens");
        Entry::open("Host", &lines, &mut resolve, CheckOptions::on(UNLIMITED)).expect("opens");
        Entry::open("Host", &lines, &mut resolve, CheckOptions::on(UNLIMITED)).expect("opens");
        Entry::open("Host", &lines, &mut resolve, CheckOptions::on(UNLIMITED)).expect("opens");
        Entry::open("Host", &lines, &mut resolve, CheckOptions::on(UNLIMITED)).expect("opens");
        Entry::open("Host", &lines, &mut resolve, CheckOptions::on(UNLIMITED)).expect("opens");
        Entry::open("M", &lines, &mut resolve, CheckOptions::on(UNLIMITED)).expect("opens");
        eprintln!("could not be driven: {}", path.display());
        Err(_) => (
        Err(_) => (
        err,
        err: &ScopeError,
        errors.chain(lines).collect::<String>()
        errors: (decls.iter().flat_map(|d| &d.errors))
        errors: errors.collect(),
        extra["kernel"] = serde_json::json!({"def": "M.absent"});
        extra["name"] = serde_json::json!("h2");
        f.exports.names.iter().map(|i| i.spelling.clone()).collect()
        false,
        Fault {
        fields
        fields: fields.split_terminator('.').map(nm).collect(),
        fields_opened: None,
        file,
        file.decls.iter().map(line).collect::<Vec<_>>()
        FileId(0),
        FileId(0),
        fin.expect("drives").0
        fin.imported
        fin.report.decls.iter().map(line).collect::<Vec<_>>(),
        first
        first
        first: &str,
        fn admit(
        fn admit(
        fn admit(
        fn admit(
        fn unscoped(
        fn unscoped(
        fn unscoped(
        fn unscoped(
        for (text, name, pin) in [
        for d in &c.decls {
        for d in &c.decls {
        for d in &fin.report.decls {
        for e in &out.reports[0].errors {
        for earlier in [Vec::new(), slices(&kept)] {
        for i in &prelude.names {
        for i in &prelude.names {
        for i in &prelude.names {
        for loose in &scoper.errors {
        for pat in [LetBind::Instance(o), second] {
        for r in good.records() {
        for recursive in [false, true] {
        for text in texts {
        forged.put(r);
        format!(
        format!(
        format!(
        format!(
        format!(
        format!(
        format!(
        format!(
        format!("abbrev f : N → N\nf x = {}\n", nest("suc (", "x", ")")),
        format!("abbrev f : N → N\nf {} = zero\n", nest("(suc ", "x", ")")),
        format!("abbrev f : Type {}\nf = f\n", deeper("(", "0", " ⊔ 0)")),
        format!("{}{inner}{}", open.repeat(deep), close.repeat(deep))
        free.reverse();
        from += term.len() + 1;
        from,
        from: RecordFrom::CacheDirectory,
        from_records
        g.agree(k);
        g.agree(k);
        g.agree(k);
        g.agree(k);
        g.app(f, Argument::Explicit(x), at),
        g.app(f, crate::build::Argument::Explicit(it), place("j"))
        g.app(head, Argument::Explicit(c), at)
        g.app(head, Argument::Explicit(n), at)
        g.ast
        g.clause(crate::build::Lhs::Alias, body, Vec::new(), $place($body));
        g.clause(crate::build::Lhs::Alias, is, Vec::new(), at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        g.clause(Lhs::Alias, body, Vec::new(), name);
        g.clause(Lhs::Alias, body, Vec::new(), name);
        g.clause(Lhs::Alias, body, Vec::new(), place(name));
        g.clause(Lhs::Alias, body, Vec::new(), place(name));
        g.clause(Lhs::Alias, body, Vec::new(), place(name));
        g.clause(Lhs::Alias, body, Vec::new(), place(name));
        g.clause(Lhs::Alias, body, Vec::new(), place(name));
        g.clause(Lhs::Alias, e_is, Vec::new(), name);
        g.clause(Lhs::Alias, is, Vec::new(), at);
        g.clause(Lhs::Alias, term, Vec::new(), at);
        g.clause(Lhs::Alias, term, Vec::new(), place(body));
        g.constructor_decl(&[con], end);
        g.fixities.push((
        g.levels.iter_mut().for_each(|l| *l = at);
        g.sealing.unfolding.push((Span::new(0, 1), id));
        g.set_abstract();
        g.universe(Level::num(0), at),
        gl.push(extra);
        globals: &mut GlobalTable,
        globals: &mut GlobalTable,
        globals: &mut GlobalTable,
        globals: vec![
        globals: vec![
        globals: vec![crate::scope::Import::lent(&nm("A"), a, None)],
        globals: vec![crate::scope::Import::lent(&nm("Id"), id, None)],
        globals: vec![crate::scope::Import::lent(&nm("R"), r, None)],
        globals: vec![lent("R", r), lent("K", data)],
        globals: vec![lent("T", value), lent("D", d)],
        goal!(none, "lib.Low.{N}", [("e", earlier)], own),
        goal(leaves, names, &[], &format!("let h : {shown} = ? in h"));
        got, want,
        got, want,
        group: &Scoped,
        GROUP_DIGESTS.set(Some(Vec::new()));
        GROUP_DIGESTS.with_borrow_mut(|sink| {
        groups
        groups
        groups: (submitted.len(), rebuilt),
        groups[1].real,
        GuestScope::default(),
        heads: Some(|_| false),
        held.iter().any(|n| n == "M.y") && !held.iter().any(|n| n == "M.k"),
        hex(format!("{:?}", super::build::canon(g))),
        hex(format!("{g:?}")),
        holds_an_action
        holed,
        holes(&in_modules(&[("far", "B"), ("last", "C")], run)),
        if body == "?" {
        if f.file_name().to_string_lossy().ends_with(".oantt") {
        if k == 2 {
        if let crate::scope::ScopedKind::Mutual(ms) = &mut g.kind {
        if let Err(refused) = entry.headed(children, &uses, &loaded) {
        if let Some((_, m)) = (self.modules_at.iter()).find(|(at, _)| Some(*at) == first.as_deref())
        if let Some((finished, ..)) = &ran {
        if let Some((which, how)) = self.spoil
        if let Some(new) = pick(g.ast.get(r)) {
        if nested {
        if r.rows.names().contains(&name) {
        if told != said && (whole || !told.contains(said)) {
        if TREES.with_borrow(|sink| sink.is_some()) {
        if TREES.with_borrow(|sink| sink.is_some()) {
        if TWICE.get().is_some() && TWICE.get() == first.as_deref() {
        imported: finished.imported.iter().map(|m| m.name.clone()).collect(),
        ImportLine {
        ImportLine {
        ImportLine {
        INSTALLED_SO_FAR.set(Some(Vec::new()));
        INSTALLED_SO_FAR.with_borrow_mut(|sink| {
        instances: vec![(Global(at_n), Vec::new())],
        instances: vec![(Local(over), vec![nm("c")])],
        json!([k, k + 1])
        json!({ "code": "unfolding-of-no-definition", "item": { "spelled": "ℕ", "whole": "L.ℕ", "module": "L" } })
        json!({ "code": "unfolding-of-what-does-not-unfold-here", "definition": { "spelled": "shut-one", "whole": "L.shut-one", "module": "L" } })
        kept.into_iter().map(line).collect::<Vec<_>>(),
        kernel: kernel_items(&finished),
        kernel_items(&after),
        kernel_items(&in_modules(at, || run(&filled, &[], true)))
        key_of(&operators(1), "sum"),
        key_of(&restrictions(1), "Line"),
        kind: crate::ast::BinderKind::Explicit,
        kind: crate::ast::BinderKind::Explicit,
        kind: crate::ast::BinderKind::Explicit,
        kind: crate::ast::BinderKind::Explicit,
        kind: crate::ast::BinderKind::Explicit,
        kind: crate::ast::BinderKind::Explicit,
        kind: Default::default(),
        kind: Default::default(),
        kind: Explicit,
        left || packs(&own) == first,
        let (alone, beside) = (
        let (at, mut g) = (place(name), builder.group(&[], &[]));
        let (at, mut g) = (place(name), builder.group(&[], &[]));
        let (at, mut g) = (place(name), builder.group(&[], &[]));
        let (f, mut g) = (nm(&format!("f{k}")), b.group(&[], &[&block]));
        let (fin, _) =
        let (fin, _) =
        let (fin, _) = through_the_entry("M", &src, &[], &mut NoModules);
        let (fin, _) = through_the_entry_spoiling(module, &src, &line, &mut lib(), spoil);
        let (head, d, c) = (
        let (head, n) = (g.global_from_outside(b, at), g.global(n, at));
        let (holed, off) = (run(&src, true, &[]), run(&src, false, &[]));
        let (module, mut modules) =
        let (module, mut modules) = match crate::session::resolver_for(path, stack) {
        let (mut g, at) = (builder.group(&[], &[]), Span::new(0, end));
        let (mut names, mut builder) = (NameTable::unbranded("? f"), entry.builder());
        let (mut names, mut builder) = (NameTable::unbranded(&src), entry.builder());
        let (mut names, mut builder) = (NameTable::unbranded(src), entry.builder());
        let (mut names, mut builder) = (NameTable::unbranded(src), entry.builder());
        let (mut names, mut builder) = (NameTable::unbranded(term), entry.builder());
        let (mut names, mut builder) = (NameTable::unbranded(text), entry.builder());
        let (mut ty, mut f) = (g.global(endo, at), f);
        let (none, nothing) = (&mut NoModules, Some(&[][..]));
        let (of, place) = ("T.Tr".into(), crate::session::ArgumentPlace::FromTheEnd(0));
        let (on, off) = (decoded(&packs(&holed)[0]), decoded(&packs(&off)[0]));
        let (on, off) = (decoded(&packs(&holes)[0]), decoded(&first[0]));
        let (own, theirs) = (self.names.toks().tokens(), tk.tokens());
        let (ty, body) = (Span::new(0, 4), Span::new(5, src.len()));
        let [.., t, u] = &fin.report.decls[..] else {
        let [goal] = d.goals.as_slice() else {
        let [name, ty, body] = [0, 1, 2].map(|nth| {
        let [name, ty, body] = [0, 1, 2].map(|nth| {
        let [of, is] = [1, 0].map(|l| g.universe(crate::build::Level::num(l), at));
        let [of, is] = [1, 0].map(|l| g.universe(crate::build::Level::num(l), at));
        let [of_e, e_is] = [1, 0].map(|l| g.universe(crate::build::Level::num(l), name));
        let [ty, body] = [
        let [ty, body] = ["(T).f → (T).f", "λ x. ?"]
        let [ty, body] = [("(U.k A → A) → A", true), ("λ y. y _", lends)].map(|(term, lends)| {
        let [ty, body] = [("U.k A → A", true), ("λ x. x", lends)].map(|(term, lends)| {
        let [ty, body] = [ty, (body, "A")].map(|(term, lent)| {
        let [ty, body] = [ty, body]
        let [ty, term] = [ty, body]
        let [z, s, endo, takes] =
        let _ = (entry.term(&mut names, &mut g, at, &upper_alone))
        let a = format!(
        let add = by_name("add");
        let admitted = g.reported.iter().all(|s| *s == Status::Admitted);
        let again = goal(["e", leaf, ""], &[&earlier]);
        let again = goal([leaves; 2], ["c", "x"], &[&earlier], "?");
        let again = granted(&slices(&theirs));
        let again = run(&src, true, &slices(&packs(&holed)));
        let again = run(unhelped, &slices(&kept));
        let all = it
        let all = |s: Status| !g.reported.is_empty() && g.reported.iter().all(|r| *r == s);
        let all: Vec<(String, String)> = (fin.all_caught().into_iter())
        let at = (0..tk.tokens().len() as u32)
        let at = path.display();
        let at = refused.related.iter().find_map(|it| match it {
        let at = Span::new(0, 1);
        let at = Span::new(0, 1);
        let at = Span::new(0, src.len());
        let at = Span::new(from, from + src[from..].find('|').unwrap_or(1));
        let at = Span::new(from, from + term.len());
        let at = src.find(&format!("{x} ")).expect("in the text");
        let at = src.find(&format!("{x} ")).expect("in the text");
        let at: &'static [(&'static str, &'static str)] = Box::leak(Box::new([("after", module)]));
        let at: &'static [(&'static str, &'static str)] = Box::leak(Box::new([(name, "A")]));
        let at_levels = |leaf: &crate::cst::UseLeaf| {
        let axioms = ["lib.First.a", accepted].map(str::to_string).to_vec();
        let blank = Blank::at(&mut names, Span::new(k, k + 1)).expect("a blank");
        let body = ($entry.term(&mut $names, &mut g, $place($body), $scope)).expect("a term");
        let body = (entry.term(&mut names, &mut g, at, &scope)).expect("a hole");
        let body = (entry.term(&mut names, &mut g, body, &scope)).expect("a hole");
        let body = (entry.term(&mut names, &mut g, place(term), &scope)).expect("in scope");
        let body = (entry.term(&mut names, &mut g, place(term), scope)).expect("in scope");
        let body = g.lam([t, r, s].map(LamBind::Name).into(), body, at);
        let body = g.lam(vec![LamBind::Name(over)], body, at);
        let body = g.lam(vec![LamBind::Name(x)], body, name);
        let body = g.tuple(parts, at);
        let built = match self.builder.as_mut() {
        let by_name = |n: &str| {
        let c = check_with_fault(src, "M", &mut NoModules, opts, fault);
        let c = check_with_fault(src, "M", &mut NoModules, opts, fault);
        let c = crate::session::check_with(&text, "T", &mut crate::session::NoModules, options);
        let cache = cache.clone();
        let cache = Some(crate::session::Cache {
        let children: Vec<crate::session::Child> = (cst.mods().into_iter())
        let chunk: String = (lines.iter())
        let covered = |name: &str| children.iter().any(|c| c.name == name);
        let crate::matter::constructor_of_wrong_type::Finding::OfAnotherDataType { of, .. } =
        let crate::matter::constructor_of_wrong_type::Finding::OfAnotherDataType { of, .. } =
        let crate::session::RecordUse::NotInstalled {
        let crate::session::RecordUse::NotInstalled {
        let d = (f.report.decls.iter())
        let d = (fin.report.decls.iter())
        let d = (fin.report.decls.iter().find(|d| d.name == "bad")).expect("reported");
        let d = (fin.report.decls.iter().find(|d| d.name == name)).expect("reported");
        let d = (fin.report.decls.iter().find(|d| d.name == name)).expect("reported");
        let d = (fin.report.decls.iter().find(|d| d.name == name)).expect("reported");
        let d = (fin.report.decls.iter().find(|d| d.name == name)).expect("reported");
        let d = (run.report.decls.iter()).find(|d| d.name == declined);
        let d = fin.report.decls.iter().find(|d| d.name == name);
        let d = run.report.decls.iter().find(|d| d.name == name).unwrap();
        let data = format!("data {name} : Type 0 where\n  b : {name}\n");
        let declared = match cst.module_line() {
        let declared = names.given(&f, "host", at).expect("a name");
        let declared: Vec<Declared<'static>> = (names.iter())
        let declared: Vec<String> = cst.declares().into_iter().map(text).collect();
        let dropped = |d: &crate::session::DeclReport| matches!(d.record, Dropped { .. });
        let e = names.given(&nm("e"), "the host", name).expect("a name");
        let either = said
        let end = g.sibling(d, at);
        let entry: Entry<'static> = Entry::open("M", &[], &mut NoModules, opts).expect("opens");
        let errors = d.errors.iter().map(|e| (e.span, e.message.finding()));
        let errors = fin.report.decls.iter().map(|d| format!("{:?}", d.errors));
        let errors = out.reports[0].errors.iter().map(|e| e.words().into_owned());
        let errors = out.reports[0].errors.iter().map(|e| e.words().into_owned());
        let errors = out.reports[0].errors.iter().map(|e| e.words().into_owned());
        let errors: Vec<String> = (fin.report.decls.iter())
        let expected = match k {
        let f = names.given(&nm("f"), "the host", at).expect("a name");
        let f = names.name(&nm("f"), name).expect("a name");
        let f = names.name(&nm("f"), name).expect("a name");
        let f = names.name(&nm("f"), Span::new(2, 3)).expect("a name");
        let fault = Fault {
        let fault = Fault {
        let field = ArgPat::instance(label, Pat::anon(blank));
        let fields = self.entry.fields_ahead(self.names, so_far);
        let files = [
        let files = [("lib.Low".to_string(), LOW.to_string())];
        let files = [("lib.Low".to_string(), low.to_string())];
        let files = [("lib.Low".to_string(), low.to_string())];
        let files = files.iter().map(|(n, s)| (n.to_string(), s.to_string()));
        let files = files.iter().map(|(n, s)| (n.to_string(), s.to_string()));
        let filled = src.replace("h = ?", "h = Type 0");
        let fin = driven(
        let fin = driven(
        let fin = fin.expect("drives").0;
        let fin = fin.expect("it scopes").0;
        let fin = in_modules(&[("b", "lib.Second")], || {
        let fin = in_modules(at, || recorded(module, &joined, &[]));
        let fin = in_modules(at, || {
        let fin = in_modules(second, || recorded("one.First", src, &[]));
        let fin = recorded("M", &text, &[]);
        let fin = recorded("M", text, earlier);
        let first = group
        let found = read.err().map(|it| {
        let fresh = recorded("M", &edited, &[]);
        let fresh = run(&filled, true, &[]);
        let from = g.nodes();
        let from = src.find(&format!("|{it}|")).expect("it is there") + 1;
        let from = src.find(&format!("|{word}")).expect(word) + 1;
        let from = src.find(word).expect(word);
        let from = src.find(word).expect(word);
        let from = src.find(word).expect(word);
        let from = src.find(word).expect(word);
        let from = src.find(word).expect(word);
        let from = src.find(word).expect(word);
        let from = src.find(word).expect(word);
        let from = src.find(word).expect(word);
        let from = src.find(word).expect(word);
        let from = src.find(word).expect(word);
        let from = src.find(word).expect(word);
        let from = src.find(word).expect(word);
        let from = src.find(word).expect(word);
        let from = src.rfind(it).expect("there");
        let from = src.rfind(word).expect(word);
        let from_a_library = first(&whole) == first(&line.written);
        let g = g
        let g = run.report.decls.iter().find(|d| d.name == "g").unwrap();
        let generated = out.generated.into_iter().map(|(n, g)| (n.tok(), g));
        let gives_terms = |line: &&crate::cst::UseDecl| {
        let giving = cst.use_lines().filter(gives_terms);
        let giving = Vec::from_iter(giving.flat_map(|line| line.leaves(false, false)));
        let gl = v["globals"].as_array_mut().expect("a globals list");
        let goal = out.reports[0].goals[0].goal.as_ref().expect("a type");
        let goal = |it: &crate::report::Goal| it.goal.as_ref().expect("a type").glued.to_string();
        let granted = |earlier: &[&[u8]]| {
        let head = g.app(head, Argument::Explicit(d), at);
        let holds_an_action = (own.end()..theirs.end())
        let holds_an_action = self.copies_what_grew(tk);
        let holes = granted(&[]);
        let id = mentioned.expect("the body mentions a definition");
        let imported: usize = fin.imported.iter().map(|m| m.caught.len()).sum();
        let it = made.minted.first().filter(|_| admitted);
        let item = &of.0[0];
        let item = &of.0[0];
        let joined = format!("abbrev pub Below : Type 1\nBelow = Type 0\n\n{data}");
        let k = (0..g.ast.len() as u32)
        let k = entry.named("lib.Low", &nm("k"))[0].global;
        let k = text.find("k :").unwrap() - text.find(group).unwrap();
        let key = prefix(CheckOptions::under(limits));
        let lend = |it| crate::scope::Import::lent(&nm(it), own, None);
        let lends = term.contains("U.s");
        let levels = levels.iter().flat_map(|it| &it.names);
        let levels = Vec::from_iter(levels.map(|it| names.of_token(*it)));
        let limits =
        let line = ImportLine {
        let lines = (out.reports[0].goals.iter()).flat_map(|goal| &goal.context);
        let lines = ["lib.A", "lib.F"].map(|module| ImportLine {
        let lines = ["lib.P", "lib.Q"].map(|module| ImportLine {
        let lines = [ImportLine::new("lib.Low", Span::default())];
        let lines = [ImportLine::new("lib.Low", Span::default())];
        let lines = [ImportLine::new("lib.Low", Span::default())];
        let lines = [ImportLine::new("lib.Low", Span::default())];
        let lines = [ImportLine::new("M", Span::default())];
        let lines = lines.map(|line| format!("{} {}; ", line.name, line.in_scope));
        let lines = |f: &Finished| f.report.decls.iter().map(line).collect::<Vec<_>>();
        let listed = out.reports[0].goals.iter().flat_map(|goal| &goal.opened);
        let listed = out.reports[0].goals.iter().flat_map(|goal| &goal.opened);
        let listed = self.entry.elaboration_from_records().len();
        let listed = Vec::from_iter(fin.axioms().iter().map(|it| it.whole_name()));
        let loaded = available.sorted().map(|(m, _)| m.clone()).collect();
        let loaded = std::sync::Arc::new(crate::scope::with_reasons_in_words(&available));
        let low = "pub data N : Type 0 where\n\npub M : Type 1\nM = Type 0\n";
        let low = (0..500).map(|k| format!("abbrev pub t{k} : Type 1\nt{k} = Type 0\n\n"));
        let low = format!(
        let made = entry.submit(&names, &g.function(declared, ty).expect("closes"));
        let mark: fn(&mut Scoped) = |it| it.ast.derive_nothing();
        let mentioned =
        let module: &'static str = Box::leak(module.to_string().into_boxed_str());
        let most = 8 * toks.toks.len() as u32 + 8;
        let mut builder = entry.builder();
        let mut builder = entry.builder();
        let mut builder = entry.builder();
        let mut children = children;
        let mut done = entry.finish(&names);
        let mut driven = || through_the_entry("Main", src, &lines, &mut lib).0;
        let mut entry =
        let mut entry =
        let mut entry =
        let mut entry =
        let mut entry =
        let mut entry =
        let mut entry = Entry::open("Host", &lines, &mut modules, opts).expect("opens");
        let mut entry = Entry::open("Host", &lines, &mut resolve, opts).expect("opens");
        let mut extra = gl[0].clone();
        let mut forged = good.emptied();
        let mut free: Vec<Span> = (0..most)
        let mut from = 0;
        let mut g = $builder.group(&[], &[]);
        let mut g = builder.group(&[], &[&block]);
        let mut g = builder.group(&[], &[&block]);
        let mut g = builder.group(&[], &[&block]);
        let mut g = builder.group(&[], &[&block]);
        let mut g = builder.group(&[], &[]);
        let mut g = builder.group(&[], &[]);
        let mut g = builder.group(&[], &[]);
        let mut g = builder.group(&[], &[]);
        let mut g = builder.group(&[], &[]);
        let mut g = builder.group(&[], &[]);
        let mut g = builder.group(&[], &[]);
        let mut g = builder.group(&[], &[]);
        let mut g = builder.group(&[], &[]);
        let mut g = builder.group(&[], &[]);
        let mut g = builder.group(&[], &[]);
        let mut g = builder.group(&[], &[]);
        let mut g = builder.group(&[], &[]);
        let mut g = builder.group(&[], &[]);
        let mut g = builder.group(&[], &[]);
        let mut group = group.clone();
        let mut lib = MemoryModules([("L".to_string(), text.to_string())].into_iter().collect());
        let mut lib = MemoryModules([("L".to_string(), text.to_string())].into_iter().collect());
        let mut lib = MemoryModules([("Lib.Nat".to_string(), nat.clone())].into_iter().collect());
        let mut modules =
        let mut modules = MemoryModules([("M".into(), text.into())].into_iter().collect());
        let mut names = NameTable::unbranded(&src[..end]);
        let mut names = NameTable::unbranded(src);
        let mut names = NameTable::unbranded(src);
        let mut o = json!({});
        let mut options = CheckOptions::on(antt_terms::StackBudget::UNLIMITED);
        let mut options = CheckOptions::on(UNLIMITED);
        let mut out = std::fs::OpenOptions::new()
        let mut parts = Vec::new();
        let mut r = r.clone();
        let mut resolve = MemoryModules([("lib.Low".to_string(), low)].into_iter().collect());
        let mut resolve = MemoryModules(Default::default());
        let mut resolve = MemoryModules(files.collect());
        let mut resolve = MemoryModules(files.collect());
        let mut resolve = MemoryModules(files.into_iter().collect());
        let mut resolve = MemoryModules(files.into_iter().collect());
        let mut resolve = MemoryModules(files.into_iter().collect());
        let mut scoper = Scoper::new(
        let mut scoper = Scoper::new(
        let mut scoper = Scoper::new(
        let mut v = r.rows.0.clone();
        let mut walked = |k: usize| {
        let n = Var::given(&mut names, &nm("n"), "the host", at).expect("a variable");
        let name = (names.given(&nm(&format!("f{n}")), "the host", place(body))).expect("a name");
        let name = names.given(&nm(it), "the host", at).expect("a name");
        let name = names.name(&nm(name), at).expect("a name");
        let name = names.name(&nm(name), at).expect("a name");
        let name = names.name(&nm(name), at).expect("a name");
        let name = names.name(&nm(name), place(name)).expect("a name");
        let name = names.name(&nm(name), place(name)).expect("a name");
        let name = names.name(&nm(name), place(name)).expect("a name");
        let name = names.name(&nm(name), place(name)).expect("a name");
        let name = names.name(&nm(name), place(name)).expect("a name");
        let name: &'static str = Box::leak(name.to_string().into_boxed_str());
        let nest = format!("{}Type 0{}", opens.repeat(60), closes.repeat(60));
        let no_row = |n: &mut OpenedName| n.ahead.as_mut().expect("it was asked").0 = None;
        let nodes = g.nodes() - from;
        let not = Vec::from_iter(fin.report.not_accepted.iter().map(|it| it.whole_name()));
        let of = "M.Seq".to_string();
        let of = |r: &crate::session::DeclReport| {
        let one = free.pop().expect("there are eight");
        let only = [lines[0].clone()];
        let opts = CheckOptions {
        let opts = CheckOptions {
        let opts = CheckOptions {
        let opts = CheckOptions {
        let opts = CheckOptions {
        let opts = CheckOptions {
        let opts = CheckOptions {
        let opts = CheckOptions {
        let opts = CheckOptions {
        let opts = CheckOptions {
        let opts = CheckOptions::on(antt_terms::StackBudget::UNLIMITED);
        let opts = CheckOptions::on(antt_terms::StackBudget::UNLIMITED);
        let opts = CheckOptions::on(antt_terms::StackBudget::UNLIMITED);
        let opts = CheckOptions::on(antt_terms::StackBudget::UNLIMITED);
        let opts = CheckOptions::on(antt_terms::StackBudget::UNLIMITED);
        let other = Global(entry.named("M", &nm("other"))[0].global);
        let out = entry.submit(&names, &g.function(f, ty).expect("closes"));
        let out = entry.submit(&names, &g.function(f, ty).expect("closes"));
        let out = entry.submit(&names, &g.function(f, ty).expect("closes"));
        let out = entry.submit(&names, &g.function(f, ty).expect("closes"));
        let out = entry.submit(&names, &g.function(name, ty).expect("closes"));
        let out = entry.submit(&names, &g.function(name, ty).expect("closes"));
        let out = entry.submit(&names, &g.function(name, ty).expect("closes"));
        let out = entry.submit(&names, &g.function(name, ty).expect("closes"));
        let out = entry.submit(&names, &g.function(name, ty).expect("closes"));
        let out = entry.submit(&names, &g.function(name, ty).expect("closes"));
        let out = entry.submit(&names, &g.function(name, ty).expect("closes"));
        let out = entry.submit(&names, &g.function(name, ty).expect("closes"));
        let out = entry.submit(&names, &g.function(name, ty).expect("closes"));
        let out = self
        let out = self.entry.submit(self.names, built);
        let out = self.submit(&built, first.as_deref().unwrap_or("?"));
        let outside = fin.exports.outside();
        let own = (entry.submit(&names, &g.function(own, of).expect("closes"))).minted[0].1;
        let own = names.given(&nm(own), "the host", at).expect("a name");
        let p = &ran.0.report.decls[0];
        let p = again.report.decls.last().expect("reported");
        let p = fin
        let p = fin.report.decls.last().expect("reported");
        let pack = done.records.remove(0).bytes.expect("a pack");
        let pack = entry.finish(&names).records.remove(0).bytes;
        let pat = g.pat_con(PatHead::Con(vec![con]), vec![field], at);
        let path = std::path::PathBuf::from(f);
        let r = (good.records().iter()).find(|r| r.rows.names().first() == Some(&name));
        let r = crate::ast::TmRef(k);
        let ran = driven(
        let ran = driven(
        let ran = driven(
        let ran = driven(
        let ran = driven(
        let ran = through_the_entry_spoiling("M", src, &line, &mut lib, spoil);
        let read = entry.term(&mut names, &mut builder.group(&[], &[]), at, &scope);
        let read = src.split(';').map(|term| {
        let read: Vec<_> = read.collect();
        let records = earlier.map(|earlier| Records { earlier });
        let records = Records { earlier };
        let records = Records { earlier };
        let records = Some(crate::session::entry::Records { earlier });
        let records = Some(Records { earlier });
        let records = Some(Records { earlier });
        let records = Some(Records { earlier });
        let records = Some(Records { earlier });
        let refused =
        let refused = &c.decls.last().expect("h").errors[0];
        let refused = (entry.term(&mut names, &mut g, at, &scope)).expect_err("no such path");
        let refused = entry.term(&mut names, &mut g, place(cut_off), &listed);
        let refused = MODULES_REFUSED.take();
        let refused = Vec::from_iter(read.iter().map(Option::is_some));
        let rejected = !g.reported.is_empty() && g.reported.iter().all(|s| *s == Status::Rejected);
        let report = &made.reports[0];
        let report = &out.reports[0];
        let reported = |d: &crate::session::DeclReport| matches!(d.record, Installed { .. });
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let run = recorded("M", &bac, &slices(bytes));
        let run = recorded("M", text, &[&forged.encode()]);
        let run = run(&[&with_record_rewritten(&good, declined, forgery)]);
        let run = |src: &str, allow_holes, earlier: &[&[u8]]| {
        let s = other_src.find(w).unwrap();
        let s = src.find(what).expect("in the text");
        let said = "`Q.lim.max`: `Q.lim` is both a definition and the way to a module below `lib.A`. Before a dot it means the module, which can't be reached that way. For the field of the definition, write `(Q.lim).max`. For a name in that module, if it is `pub`, bring the name in by a `use` line";
        let said = entry.term(&mut names, &mut g, Span::new(0, term.len()), &scope);
        let said = INSTALLED_SO_FAR.take().expect("set above");
        let said = out.refused.map(|it| it.message.to_string());
        let said = p.errors[0].words();
        let said = refused.expect_err("refused").message.to_string();
        let said = refused.message.to_string();
        let said = refused.message.to_string();
        let said = said.err().map(|e| e.message.to_string());
        let said: Vec<bool> = said
        let scope = GuestScope {
        let scope = GuestScope {
        let scope = GuestScope {
        let scope = GuestScope {
        let scope = GuestScope {
        let scope = GuestScope {
        let scope = GuestScope {
        let scope = GuestScope {
        let scope = |leaves: &[&str]| {
        let scope = |leaves: &str, locals: bool| GuestScope {
        let shared = on.records().iter().any(|r| off.peek(&r.key).is_some());
        let shown = (root.canonicalize().ok())
        let shown = out.reports[0].goals[0].goal.as_ref().expect("a type");
        let shown = out.reports[0].goals[0].goal.as_ref().expect("a type");
        let shown = shown.glued.to_string();
        let shown = shown.normal.clone().unwrap_or(shown.glued.clone());
        let Some(crate::matter::Matter::ConstructorOfWrongType(finding)) =
        let Some(crate::matter::Matter::ConstructorOfWrongType(finding)) =
        let spoil = marked.then_some(("A", mark));
        let spoil = Some(("p", unfold_the_last_mentioned as fn(&mut Scoped)));
        let spoil: Spoil = unhelped.then_some(("p", |g| g.sealing.no_help = true));
        let spoil: Spoil = unhelped.then_some(("p", |g| g.sealing.no_help = true));
        let spoil: Spoil = unhelped.then_some(("p", |g| g.sealing.no_help = true));
        let src = "L.t1|L.t2 → L.t2";
        let src = "Q.lim.max;lib.A.lim.max;package.lib.A.lim.max;F.AA.lim.max;(Q.lim).max;Q.other.max;lim.max";
        let src = format!(
        let src = format!("from L use ℕ, {name}\n\np : ℕ\np = {name}\n");
        let src = format!("f|lib.Low.N → lib.Low.G|let g : package.lib.Low.G = ({pasted}) in g");
        let src = std::fs::read_to_string(&path).expect("readable");
        let stack = antt_terms::StackBudget::UNLIMITED;
        let started = std::time::Instant::now();
        let stated = place("Type 0 → Type 0 → Type 0 × Type 0 → Type 0");
        let submitted = $entry.submit(&$names, &g);
        let t = (warm.report.decls.iter().find(|d| d.name == "t")).expect("reported");
        let term = (entry.term(&mut names, &mut g, place(body), &scope)).expect("a term");
        let text = "pub data ℕ : Type 0 where\n  zero : ℕ\n\nunfoldable pub open-one : ℕ\nopen-one = zero\n\npub shut-one : ℕ\nshut-one = zero\n";
        let text = crate::session::check_with(super::faults::SRC, "A", &mut NoModules, opts);
        let text = format!(
        let text = format!("{head}h x = {body}\n");
        let text = |t: TokIx| toks.text(src, t).to_string();
        let texts = [
        let the_type = (fin.report.decls.iter().find(|d| d.name == name)).expect("declared");
        let theirs = packs(&holes);
        let told = told.join(" ");
        let told: Vec<_> = errors.chain(listed.map(|line| line.name.clone())).collect();
        let two = by_name("two");
        let ty = ($entry.term(&mut $names, &mut g, $place($ty), $scope)).expect("a type");
        let ty = (entry.term(&mut names, &mut g, place("Over → N"), &bare)).expect("a type");
        let ty = (entry.term(&mut names, &mut g, place(ty_text), &scope)).expect("a type");
        let ty = (entry.term(&mut names, &mut g, stated, &GuestScope::default())).expect("a type");
        let ty = (entry.term(&mut names, &mut g, ty, &scope)).expect("a type");
        let ty = format!("{:?}", out.reports[0].obligations[0].ty);
        let ty = g.global(own, at);
        let ty = term!(g, "N × N");
        let under = reused(&warm)
        let uses: Vec<UseLine> = (cst.uses().iter())
        let warm = recorded("M", &edited, &slices(&packs(&cold)));
        let warm = recorded("M", &edited, &slices(&packs(&cold)));
        let warm = run(&filled, true, &slices(&packs(&holed)));
        let whole = line.module.ok().filter(|it| it != module)?;
        let whole = said.is_empty() || body.ends_with('?');
        let why = NotUsed::Stale {
        let why = opened(under, "Over");
        let with = sans_keys(&on);
        let words = out.reports[0].errors[0].words().into_owned();
        let words = p.errors[0].words();
        let words = told(name, "x.old.0 → (x).old", body);
        let words = told(name, ty, body);
        let x = Var::generated(&mut names, &nm("x"), "the host", name).expect("a name");
        levels: vec![(nm("b"), 1)],
        Lhs::Alias,
        Lhs::Alias,
        list.iter().map(|a| a.whole_name()).collect()
        listed.collect::<Vec<_>>(),
        locals: vec![(nm("A"), name)],
        locals: vec![(nm("g"), over)],
        locals: vec![(nm("Low"), low)],
        locals: vec![(nm("T"), t), (nm("U"), t)],
        locals: vec![(nm("x"), x), (nm("T"), t)],
        locals: vec![(nm("x"), x)],
        locals: vec![(nm(name), value)],
        made: Vec::new(),
        match &mut g.kind {
        match &mut g.kind {
        match declaration {
        match Entry::open(
        match name.as_str() {
        matter,
        matter_of(&p.errors[0]),
        Max(a, _, b) => Some(over(a)?.max(&over(b)?)),
        means,
        MemoryModules([("L".to_string(), text.to_string())].into_iter().collect())
        message: "`let` cannot be a name".into(),
        message: "`Oops` is not in scope".into(),
        module,
        module,
        module: "Id.App".into(),
        module: "L".into(),
        module: "L".into(),
        module: "L".into(),
        module: "L".into(),
        module: "L".into(),
        module: "Lib".to_string(),
        module: "lib.Low".to_string(),
        module: "lib.Low".to_string(),
        module: "lib.Low".to_string(),
        module: "Lib.Nat".into(),
        module: "Lib.Nat".into(),
        module: module.clone(),
        module: module.to_string(),
        modules(&first),
        modules(&second),
        modules,
        modules_at: MODULES_AT.get(),
        MODULES_REFUSED.set(Vec::new());
        moved: pool.map_or(0, |pool| pool.moved),
        mutual\n  data A : Type 0 where\n    a : A\n    up : A → A\n    ab : B → A\n\n  data B : Type 0 where\n    b : A → B\n\n\
        mutual\n  f : A → N\n  f a = z\n  f (up x) = s (f x)\n  f (ab y) = g y\n\n  g : B → N\n  g (b x) = f x\n\n\
        name,
        name,
        name,
        name: x,
        name: x,
        name: y,
        name: y,
        named("h", "A.h")
        names,
        names: &'n NameTable<'s, 'static>,
        names: &[(TokIx, GlobalKind, Option<Span>)],
        names: &names,
        names: &names,
        names: names.split('.').map(nm).collect(),
        NAT,
        NAT,
        NAT,
        None => Entry::open(module, imports, modules, opts).ok()?,
        None => {
        None,
        None,
        None,
        None,
        None,
        None,
        None,
        None,
        None,
        None,
        None,
        None,
        None,
        None,
        None,
        Num(n) => Some(Level::constant(text(*n).parse().ok()?)),
        o["matter"].take()
        of(&late, "A"),
        Ok((out.minted.into_iter().map(|(n, g)| (n.tok(), g)))
        Ok(found) => found,
        Ok(found) => found,
        open.into_iter().map(line).collect::<Vec<_>>(),
        opts,
        opts,
        opts,
        other
        other => panic!("{name}: {other:?}"),
        out
        out.minted.into_iter().map(|(n, g)| (n.tok(), g)).collect()
        out.reports
        out.reports.len(),
        out.reports[0].status == crate::session::Status::Admitted
        out.write_all(chunk.as_bytes())
        own.grow_as(theirs);
        owner("badA"),
        owner("badB"),
        owner("badC"),
        p.notes
        packs: (finished.records.iter())
        panic!(
        panic!("a record, or another refusal")
        panic!("one name entered: {:?}", out.minted)
        panic!("one report: {:?}", out.reports)
        panic!("one report: {:?}", out.reports)
        panic!("three lines, in the order given")
        panic!("{:?}", of(&declined, "A"))
        panic!("{k:?}")
        Paren { inner, .. } => over(inner),
        passes_over: (finished.report.decls.iter().flat_map(|d| &d.notes))
        pat,
        path(None, "a.yes", Local(t), ""),
        path(None, "Q.m", Local(b), "m"),
        path(None, "Q.up", Local(b), "up"),
        path(None, "Q.x.k", Local(b), "up.k"),
        path(None, "Same.x", Global(data), ""),
        path(Some(Global(data)), "k", Global(d), "up.k"),
        path(Some(Global(data)), "Tr", Global(d), ""),
        path(Some(Local(b)), "no", Local(t), ""),
        path(Some(Local(b)), "own", Global(data), "up"),
        path(Some(Local(t)), "dk", Global(d), "up.k"),
        path(Some(Local(t)), "k", Local(b), "up.k"),
        path(Some(Local(t)), "m", Local(b), "m"),
        path(Some(Local(t)), "m", Local(b), "m"),
        path(Some(Local(t)), "Tr", Local(b), ""),
        path(Some(Local(t)), "Tr.yes", Local(t), ""),
        path.display()
        path.display()
        path.display()
        path.display()
        paths: refused.chain(lent).collect(),
        paths: vec![
        paths: vec![
        paths: vec![
        paths: vec![
        paths: vec![path(Some(Local(x)), "old", Local(x), "entry.now")],
        paths: Vec::from_iter(lends.then(|| path(None, "U.k", Global(k), ""))),
        pats.push(ArgPat::explicit(pat));
        place("let T : (?12).carrier = Type 0 in T"),
        place("let T : ?12 = Type 0 in T"),
        place("let T : ?12 = Type 0 in T"),
        place("let T : ?12 = Type 0 in T"),
        place("let U : ?13 = Type 0 in U"),
        place("let U : ?13 = Type 0 in U"),
        place("let X : ?14 = Type 0 in X"),
        place,
        plain.report.decls.iter().map(line).collect::<Vec<_>>()
        plain.report.decls.iter().map(line).collect::<Vec<_>>(),
        Plus(l, _, n) => over(l)?.plus(text(*n).parse().ok()?),
        prefix(options)
        print: PRINTED.take(),
        PRINTED.set(driver.entry.printed());
        PRINTED.take(),
        r.report = crate::records::ReportJson(serde_json::json!([]));
        r.rows = crate::records::Rows(
        r.rows = crate::records::Rows(v);
        ran
        ran.expect("drives").0
        ran.expect("drives").0
        ran.expect("drives").0
        ran.expect("it scopes").0
        read(&mut header, "Type b").expect("lent"),
        real,
        real: Entry<'static>,
        rebuilding(),
        rebuilt: 0,
        rebuilt_under.map(|stack| crate::build::Builder::nth(stack, 0, entry.identity().clone()));
        recorded(
        recorded("Bool", &other, &[])
        recorded("Bool", &other, &slices(&handed))
        recorded("lib.First", src, &[])
        recorded("lib.First", src, &[])
        recorded("N", &format!("{n}{a}{b}{c}"), &[])
        recorded("Nat", &one, &[])
        recorded("one.First", src, &[])
        RECORDED.set(driver.entry.recorded());
        RECORDED.take(),
        recorded: RECORDED.take(),
        RecordingSession::on_stack(antt_terms::StackBudget::UNLIMITED),
        RecordingSession::on_stack(antt_terms::StackBudget::UNLIMITED),
        records,
        records,
        records: (finished.records.iter())
        RecordUse::NotInstalled {
        RecordUse::NotInstalled {
        RecordUse::NotInstalled {
        RecordUse::NotInstalled {
        RecordUse::NotInstalled { from, .. } => Some(*from),
        refused
        refused.contains("expected type `P (Host.f n)`"),
        refused.contains("the place of its error is outside the text"),
        refused.message
        refused.message.finding().contains("outside the text"),
        refused.message.to_string(),
        refused.message.to_string(),
        refused.message.to_string().ends_with(&format!(
        refused[0].contains("`A.B` is a data type or a record this session already holds"),
        refused_at: Vec::new(),
        rep.errors
        rep.errors
        report_lines(&cold)
        report_lines(&recorded("M", &longer, &[]))
        report_lines(&run),
        RESOLVED.take(),
        resolved: RESOLVED.take(),
        return (0, false);
        reused(&recorded("M", &edited, &both)),
        rewrite_first(g, &|t| {
        rewrite_first(g, &|t| {
        rows(&after)
        rows(&plain)
        rows(&warm)
        rows.replace("\"name\":\"A\"", "\"name\":\"other\"")
        rows.replace("\"name\":\"one\"", "\"name\":\"other\"")
        run.report
        run_with(false, None, Some(Default::default())).expect("what drove once drives again");
        s.reports.iter().map(of).collect::<Vec<_>>()
        said.contains("expected type `T`, but this has type `T.row`"),
        said.starts_with(
        said.starts_with("how `M.k` resolves here, its type, its declared shape (")
        said: (decls.iter())
        scoped_exports = scoper.exports();
        ScopedKind::Function { clauses, .. } => (clauses.iter().flat_map(|c| &c.where_))
        ScopedKind::Mutual(members) => members.iter().any(opens_in_a_where_block),
        ScopeError {
        ScopeError {
        scoper.file(&cst.file, &mut again).expect("scopes");
        scoper.file(&cst.file, &mut both).expect("scopes");
        scoper.file(&cst.file, &mut driver).ok()?;
        scoper.qualify("Prim", std::sync::Arc::clone(&prelude));
        scoper.qualify("Prim", std::sync::Arc::clone(&prelude));
        scoper.qualify("Prim", std::sync::Arc::clone(&prelude));
        scratch
        second
        second.contains("`B`")
        second.errors
        self.copies_what_grew(tk);
        self.fields_opened = out.fields_opened;
        self.fields_opened.take()
        self.made.extend(out.generated.iter().map(|it| it.1));
        self.real.iter().map(|(n, _)| n.as_str()).collect()
        self.refused_at.push(err.span);
        self.submitted
        session
        session.submitted.iter().map(|b| b.scoped()).collect(),
        set.errors
        so_far: &Scoped,
        Some("ℕ")
        Some(&[]),
        Some(&[]),
        Some(&[]),
        Some(("suc", GlobalKind::Con { sort: GlobalId(0) }))
        Some(crate::session::entry::Records {
        Some(i) => i,
        Some(if from_a_library { line.written } else { whole })
        Some(imports),
        Some(r) => Entry::open_recording(module, imports, modules, opts, r).ok()?,
        Some(Records { earlier }),
        Some(stack),
        span: at("Oops"),
        span: Span::new(0, 3),
        Span::new(at, at + x.len())
        Span::new(at, at + x.len())
        Span::new(from, from + it.len())
        Span::new(from, from + word.len())
        Span::new(from, from + word.len())
        Span::new(from, from + word.len())
        Span::new(from, from + word.len())
        Span::new(from, from + word.len())
        Span::new(from, from + word.len())
        Span::new(from, from + word.len())
        Span::new(from, from + word.len())
        Span::new(from, from + word.len())
        Span::new(from, from + word.len())
        Span::new(from, from + word.len())
        Span::new(from, from + word.len())
        Span::new(from, from + word.len())
        Span::new(from, from + word.len())
        Span::new(from, from + word.len())
        Span::new(s, s + what.len())
        spoil,
        spoil,
        src,
        src,
        src,
        Status::Admitted
        Status::Rejected,
        statuses.contains(&("rejected", Status::Rejected)),
        statuses.contains(&("unscoped", Status::Rejected)),
        statuses: decls.iter().map(|d| (d.name.clone(), d.status)).collect(),
        statuses: statuses.collect(),
        String::from_utf8_lossy(entry.key_prefix()).into_owned()
        SUBMIT_TIME.set(SUBMIT_TIME.get() + started.elapsed());
        submitted,
        submitted: Vec::new(),
        super::build::TICKETS.set(Some(super::build::Pool {
        super::faults::SRC
        taken(
        taken: Vec::new(),
        taken: Vec<Taken>,
        term!(inner, "C N"),
        term!(inner, "N"),
        term!(inner, "tag Box"),
        text,
        text,
        through
        through.0.global(GlobalId(0)).map(|e| e.name.as_str()),
        through_the_entry("Main", src, &only, &mut lib)
        through_the_entry("Nat", &text, &[], &mut NoModules).0
        through_the_entry_spoiling("M", src, &line, &mut lib, spoil)
        tk: Toks<'_>,
        tk: Toks<'_>,
        trees,
        TREES.take(),
        TREES.with_borrow_mut(|sink| {
        TWICE.set(None);
        TWICE.set(Some("k"));
        twin: TWIN.get().then(Default::default),
        ty,
        ty,
        ty,
        ty,
        ty: (entry.term(&mut names, &mut header, place("R"), &with_r)).expect("a type"),
        ty: (entry.term(&mut names, &mut header, place(ty), &GuestScope::default()))
        ty: (entry.term(&mut names, &mut header, place(ty), &scope)).expect("a type"),
        ty: ty.expect("a type"),
        under_instances_always: true,
        under_instances_always: true,
        under_the_block!(block, "a", "Type 0"),
        under_the_block!(block, "b", "Type 0"),
        under_the_block!(block, "c", "Type 0"),
        under_the_block!(block, "d", "let U : ?13 = Type 0 in U"),
        under_the_block!(block, "e", "let Q : ?15 = Type 0 in Q"),
        under_the_block!(block, "f", "Type 0"),
        use crate::ast::{Head, Tm};
        use crate::session::entry::{Declared, DeclaredKind};
        use crate::session::entry::{LeafForm, UseLine};
        use crate::session::RecordUse::{Dropped, Installed};
        use std::io::Write as _;
        uses: ["N", "Over", "tag", "twice", "alone", "at_n", "D"]
        uses: ["N", "z", "C", "tag", "any", "Box"].map(leaf).into(),
        uses: super::leaves(&["L.{N, P, z, s, a, g, ◌+◌, ◌by◌}", "L as Q"]),
        uses: super::leaves(&["L.{N, z, drop}"]),
        uses: super::leaves(&["lib.A as Q", "lib.A.B"]),
        uses: super::leaves(&["lib.A"]),
        uses: super::leaves(&["lib.Low"]),
        uses: super::leaves(&["lib.Low.{Unit, Id as Path, J◌}", "Prim.{Dec, Dec as tt}"]),
        value,
        Var(x) => (declared.iter().position(|it| *it == text(*x)))
        vec![
        vec![Bind::Named {
        Vec::from_iter(all.map(|d| (d.name.clone(), d.errors[0].message.to_string())))
        Vec::new(),
        Vec::new(),
        Vec<&Scoped>,
        walked(0);
        why.contains("the row `a` stands for an item admitted before its group"),
        why.starts_with(
        why.starts_with("its items were admitted but its rows did not enter: ")
        why.starts_with("not found: a `Prim.Native.…` module belongs to a native extension")
        why: NotUsed::Declined(why),
        why: NotUsed::Stale {
        {
        {
        |fin: &Finished, name| (fin.report.decls.iter().find(|d| d.name == name)).map(|d| d.status);
        |name: &str, ty: &str, note: &str| (name.to_string(), ty.to_string(), note.to_string());
        |records: Vec<&str>, cache: Vec<&str>, clean| (records.join(" "), cache.join(" "), clean);
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } = &d.unwrap().record
        } = &g.record
        } => why,
        })
        })
        })
        })
        })
        }))
        }))
        }));
        }),
        }),
        }),
        }),
        }),
        }),
        }),
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        });
        },
        },
        },
        },
        },
        },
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
        };
        };
        };
        }]
        }],
        }],
        }],
        }};
        }};
        }};
        }};
    (
    ($entry:ident, $builder:ident, $names:ident, $place:ident, $name:literal, $ty:literal, $body:literal, $scope:expr) => {{
    (_, _, _, _, _) = (
    (defs.into_iter())
    (fin, submitted)
    (fin, submitted, exports)
    (fin.exports.names.iter())
    (fin.records.iter())
    (fin.report.decls.iter())
    (fin.report.decls.iter())
    (if made { GENERATED } else { name }).to_string()
    (n, true)
    (scope.globals).push(Import::lent(&nm("Dz"), made.minted[0].1, None));
    (scope.globals).push(Import::lent(&nm("S"), made.minted[0].1, None));
    (scope.globals).push(Import::lent(&nm("w"), made.minted[0].1, None));
    (src, toks, cst): (&str, &crate::token::Tokens, &crate::cst::Cst),
    (uses.steps.elaboration, uses.steps.kernel)
    )
    )
    )
    )
    )
    )
    )
    )
    )
    )
    )
    )
    )
    )
    )
    )
    ) -> crate::session::entry::Submitted<'static> {
    ) -> Option<crate::scope::FieldsOpened> {
    ) -> R,
    ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
    ) -> Vec<(TokIx, GlobalId)> {
    ))
    ))
    ))
    ))
    ));
    ));
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    )];
    .0
    .0
    .expect("a term");
    .expect("a term");
    .expect("a term");
    .expect("a term");
    .expect("drives")
    .expect("opens");
    .expect("opens");
    .expect("opens");
    .expect("opens");
    .expect("opens");
    .expect("opens");
    .expect("opens");
    .expect("opens");
    .expect("scopes");
    .expect("scopes");
    .expect("the text lexes, lays out, parses and scopes as a whole")
    .expect("the text lexes, lays out, parses and scopes as a whole");
    .expect("what drove once drives again");
    .file(&cst.file, &mut through)
    .file(&cst.file, &mut through)
    // (`k` has one more space than when it was recorded, so no record matches it)
    // (`Nat` a second time and a bad name are refused before `not`, which stays `Bool`'s)
    // (`w` has one more space than when it was recorded, so no record matches it)
    // (`w` names a constructor with no candidate: the entry refuses the group as malformed)
    // (a field's or constructor's row names its type's row by index among the record's rows:
    // (a goal writes no refused name or path)
    // (a module that is filled below `L` by name stands below it)
    // (a record's places are counted from its group's first byte)
    // (a tactic has the list, whatever else the term leaves out)
    // (as a table is that a host made: [`crate::names::NameTable::new`])
    // (behind a bracket it is the value's own field, a type; the lent one is a pair)
    // (both terms are read before either group is submitted)
    // (but for a group with which it has left a refusal, which is in the key)
    // (each declaration's name, and whether it was installed from a record)
    // (each line above `t` keeps its length in bytes, so that `t` stays where it is)
    // (for a print, the entry is told the text's header as a built module's is told: as data)
    // (from a third module, the second's)
    // (ids go by who did the work)
    // (it is declared all the same, and exported: an importer that mentions it is told that it
    // (It was told "internal error: … This is a bug in antt", which it is not.)
    // (lexing, parsing and scope checking on a large stack, and the long keys once there; then
    // (no check of antt's own broke)
    // (nor does what is said of a blank that is left open)
    // (nor where one text, `_`, is read under both scopes)
    // (nothing after `add` mentions it: a group whose name is no name of the table leaves none
    // (nothing is fetched for a host's term, so after `unfold` the refusal has no advice on paths)
    // (of a group that a front end built no line is printed)
    // (one line: `Lib.Nat.Deep` is loaded because `Lib.Nat` imports it)
    // (parenthesized: written bare after `(i : 𝕀) →` the outermost restriction becomes the
    // (read and never used)
    // (recording, so that each group is keyed and its report held to its extent)
    // (the builder takes whatever id it is given: what is no definition is told so)
    // (the control: in a file's text, with the same two lines, the path is read)
    // (the example is one: the two orders do cost `uses` other steps)
    // (the kernel holds `M.one` once, and checked: what the record brought on trust has gone)
    // (the kernel holds each of the record's items once, and checked)
    // (the real session's lists, said once in words that do not depend on the fake)
    // (the scope checker's own groups leave the same bytes)
    // (the two refused blocks' bodies reach no group)
    // (the walk's frames at a level and at a cofibration are small)
    // (the whole name and the module, which no word prints)
    // (tickets enough for every place of the text, the least last)
    // (what `Main` names of it is marked `pub`)
    // (what rested on the hole IS installed from its record: the kernel term named `h` and unfolded nothing, so
    // (what unfolds everywhere is kept from nobody's line)
    // (where no group is built again, nothing else tells the entry of the `mod … where` line)
    // (where the name that the line would bring the module under means something else)
    // (with only their record files left in the cache, each import's groups are installed)
    // `(let instance o = any N in tag N, let o = any N in tag N)`, and with `instance` twice
    // `b`'s term is read before `a` is submitted
    // `c : ⦃o : C Box⦄ → N`, `c = go ⦃o = any N⦄ where go : ⦃o : C N⦄ → N; go = tag Box`
    // `d (box ⦃o = _⦄) (box ⦃o = _⦄) = tag N`: two fit
    // `NAME : (T R : Type 0) (S : Type 0 × Type 0) → Type 0`, `NAME = λ T R S. TERM`
    // `package.` is read there too, and leads only where a whole path leads: into a module that a line of the scope names
    // `λ o. tag N` beside a `let instance o` that was made and dropped
    // a `mutual` block's mark stands on the block and speaks for its members
    // a Declared whose name another table minted
    // a group submitted twice meets its record again: the one handed over, or, in a run that was
    // a group with no such word has no note, and the term that was never used has left none behind for it
    // a record that does not fit its group is declined, and the group elaborated
    // a tail, and a declaration and a comment put in front: every place in the text moves
    // A's text is another: no record matches it, of the six that were given; x, which unfolds A,
    // added after the one row of `g`, the type's row is at index 1)
    // an abstract type `name`, under `blocks`
    // an instance under a generated name does not fill what a `pub` signature leaves out
    // and compare the two files sorted (the third and fourth fields, both digests, for a change that
    // and twice more, rebuilt, keeping records (`Entry::open_recording`), with none and then with the
    // and, for the library's modules, once more recording under `allow_holes`: with no hole in
    // another body for `add`, with the same values: `computes` unfolded it
    // B has one more constructor; three groups, so three records, though the pack is handed over twice
    // behind for a later group to mention)
    // both runs' packs in one pool. `computes` has one key in both texts and a record in each
    // change to the scope checker is held against trunk's own output: run the replay tests with it
    // depends on an unadmitted declaration, as for a group antt's own scope checker refused)
    // extension type's own system and the run is one shorter)
    // first run's: both report what the plain run does, the second installs every record the first
    // handed none, the one that this run made. (Its name is taken, so the record is declined.)
    // has a record whose read of A's body is stale; the rest are installed
    // installed, whatever else is handed over
    // it stands for any body of that type, and the kernel checks it again on the way in)
    // k's type is another: a scope read covers the type too (crate::incr::key::rhash)
    // limits name none, and else what they name. So a pack made under another arena serves nothing here
    // made, holds the same kernel items and leaves the same bytes
    // must move nothing; the fourth alone for one that only reorders the arena or drops unreachable
    // no records are taken: nothing is asked
    // nodes). The path is written relative to antt's root, so two checkouts compare.
    // none were handed over: the count stays 0, though the run makes records as it goes
    // one submit per group, each returning that group's own reports
    // one whose install fails after its items went in is declined too, and the group elaborated
    // only the two walks on the small one)
    // pack, which differ in what they read of `add`: the pack handed over first is the one asked
    // set, to a file that does not exist yet (lines are appended), on the base and on the change,
    // sight the option moves every record's key and nothing else (`CheckOptions::allow_holes`)
    // so is the room of the arena's other tables, which a host can size by hand: as many nodes and other room there is another key
    // so is whether the host wants heads
    // submit the whole file, then its last group once more
    // the goal of a hole whose type the closure builds, where `lent` is lent and the leaves are read
    // the goal's computed type, where the type `G` and the body `?` are read with these leaves, `k` is lent as `lent` and a variable is lent under the names `local`
    // the hole filled, the same records handed back: nothing says a hole
    // the LAST field's row names a projection that is not there
    // the lines of the one goal of `name`: the variable, its type, the note
    // the module first: the type is rejected, its names are declared and unadmitted
    // the module's path, the group's first name and its two digests ([`group_digests`]). It is how a
    // the parts of a goal that a host wants are in the key, row by row
    // the records of a run under the flag, handed to a run without it
    // the room of the session's term arena is in every key as well: what the process gives where the
    // the type first: the module is not begun
    // the word stands in a `where` block alone
    // two such words in one group: it is told once, of the group's own term before its `where` block's
    // Under `ANTT_SCOPED_DIGESTS=<file>` the first run also appends a line per group to that file:
    // under the text's one name nothing is shared: the names differ
    // where the first group under a block has such a word of its own, that one is told, and the telescope's with the next group
    // whether it is admitted, and how many nodes the term has
    /// [`Admit::fields_of_the_open`]
    /// [`at_tickets`] takes the driven text's IMPORTS from the checked files in this folder, and writes them there
    /// [`crate::session::entry::Submitted::refused`] of the real session, and of the recording one
    /// [`driven`] has each group built again at tickets, so ([`at_tickets`])
    /// [`Driver::modules_at`] for the drivers made on this thread (set and reset by [`in_modules`]).
    /// [`Entry::submit`], timed, its `installed` held to the entry's list and to the group's reports,
    /// `submit_refused`.
    /// `unfolding g`, for the definition `g` that the group's body mentions last.
    /// A group the scope checker (here: the front end) refused goes in through
    /// a record's or a data type's type given as a node outside the arena
    /// An error's matter, as the report writes it.
    /// auxiliaries, and what it rests on
    /// before the group that declares the first name is submitted, the second is begun as the
    /// each declaration's name and status
    /// each error's words
    /// each error, with the name of its declaration
    /// every level parameter's token moved to the text's first `⊔`
    /// group the scope checker hands over: its first name and two digests of it.
    /// how many groups the recording session then holds as `refused`, and as `submitted`
    /// how many groups the text has, and how many of them were built again (the builder cannot say the others)
    /// how many places were given as tickets
    /// may (antt's own scope checker refuses the second).
    /// next module ([`Entry::next_module`])
    /// no record dropped, and no refusal but of the group that the driver spoils.
    /// number there. Returns whether one of them is a nested action's.
    /// of each declaration all that its report says but for its status: its name, kind, place, steps, errors, goals, obligations, notes,
    /// of the text's own module: how many records the run made, and how many groups it installed from `earlier`
    /// scope checker made
    /// scope checker made, and the REBUILT group is what is submitted
    /// submit itself said (`Submitted::installed`).
    /// The drivers made on this thread rebuild each group with generated binders ([`Driver::twin`]).
    /// The drivers on this thread submit the group that declares this name twice, as a front end
    /// the first name that the group declares
    /// the group of this name is spoiled this way before it is submitted
    /// the group's tree with no place in it ([`crate::incr::key::GroupKey::tree`]), less the names that `open` lines above it bring
    /// the kernel's items, each with its hashes
    /// the packs that it finished with
    /// The print of that text's groups.
    /// The resolution table of the last text that was driven on this thread while `TREES` was set.
    /// the same tree, less what hangs on who made its names ([`crate::incr::key::GroupKey::likeness`])
    /// the scope checker's resolution table of the text
    /// the statuses the real session reported for it
    /// The table is a copy of the text's tokens. What the scope checker has made since, a name for the value of an `open` or the label of `r.f`, is copied into it, and gets the same
    /// the text's own module, and the modules that it reached
    /// The time spent inside [`Entry::submit`] on this thread since it was last reset.
    /// the types that were recorded
    /// The types that were recorded of them.
    /// what has been declared under generated names
    /// what the entry then lists as installed ([`Entry::elaboration_from_records`]), and what the
    /// what the patterns of each group bind, group by group
    /// What the patterns of that text's groups bind.
    /// When set (by [`printed`]): a [`Tree`] for each group that the scope checker hands over.
    /// When set (only by [`replayed_through_the_builder`] under `ANTT_SCOPED_DIGESTS`), a line per
    /// when set, each group is built again through the surface builder, held against what the
    /// when set, the groups are rebuilt with generated binders in the place of written ones, and not held against what the
    /// When set: after each group that a driver on this thread submits, the group's first name,
    /// where the refusals stand that the scope checker has told of ([`Admit::unscoped`])
    /// whether a note says that some text stands in a dead position, and was passed over
    /// whether the group is held to its likeness alone: it holds a nested action `(← t)`, say
    /// whether the scope checker has generated a name in it for the value of an `open` line
    /// Why each [`Entry::next_module`] a driver on this thread called was refused.
    ] = k[..]
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    ];
    a.clause(
    a.clause(crate::build::Lhs::Alias, a_body, Vec::new(), place(text));
    a.clause(crate::build::Lhs::Alias, body, Vec::new(), text);
    Admit, FileId, GlobalEntry, GlobalKind, GlobalTable, ScopeError, Scoped, Scoper, Toks,
    all
    all(&bare, RecordUse::NotAsked);
    all(&cold, RecordUse::NotFound { given: 0 });
    all(&recorded("M", text, &[&first]), installed());
    all(&recorded("M", text, &[&other, &first, &first]), installed());
    all.sort_by_cached_key(|r| format!("{r:?}"));
    alone.paths.push(path(None, "Q", Local(s), ""));
    antt_terms::with_large_stack(move |_| {
    antt_terms::with_large_stack(move |_| {
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(!admitted("d", "(λ (T : Type 0). T.row) T"));
    assert!(!admitted("e", "T.other"));
    assert!(!admitted("g", "(λ (N : Type 0). N.row) T"));
    assert!(!crate::session::kernel::is_clean(
    assert!(!edited.elaboration_from_records().contains(&"k"));
    assert!(!edited.is_clean());
    assert!(!read("a", "tag g.K", &bare).0);
    assert!(!read("d", "g.run", &listed).0);
    assert!(!read("f", "tag N", &bare).0);
    assert!(!read("u", derived, &bare).0);
    assert!(!refused.contains("of the names"), "{refused}");
    assert!(!reused(&run).contains(&"add") && !reused(&run).contains(&"computes"));
    assert!(!reused(&run).contains(&"one"));
    assert!(!reused(&run).contains(&"one"));
    assert!(!warm.is_clean());
    assert!((entry.term(&mut names, &mut g, place("T.row"), &alone)).is_err());
    assert!((entry.term(&mut names, &mut g, place("λ y. y"), &scope)).is_err());
    assert!((entry.term(&mut names, &mut g, place("λ y. y"), &scope)).is_err());
    assert!((marked.report.decls.iter()).all(|it| it.status != Status::Skipped));
    assert!((scratch.report.decls.iter()).all(|d| d.status == Status::Admitted));
    assert!(add.errors.iter().any(|e| {
    assert!(admitted("a", "T.row"));
    assert!(admitted("b", "T.row.in.0"));
    assert!(admitted("c", "U.row"));
    assert!(admitted("f", "N.row"));
    assert!(admitted("h", "N.row.deep.1"));
    assert!(admitted("k", "T.no.way.0"));
    assert!(bare.contains(&format!(" arena_nodes={room} ")), "{bare}");
    assert!(bare.globals.lookup("Bool.not").is_some());
    assert!(bare.records.is_empty());
    assert!(bit(&fin.exports.outside(), "ab"));
    assert!(both.contains("`D.row` is ambiguous"), "{both}");
    assert!(built.all(|a| a.ty.starts_with("(not printed") && !a.body.contains("elim ")));
    assert!(built.scoped().holes(names.toks()).is_empty());
    assert!(c.accepted(), "{:?} {:?}", c.stopped, c.decls);
    assert!(c.stopped.is_none(), "the file goes on: {:?}", c.stopped);
    assert!(cold.elaboration_from_cache().is_empty() && cold.is_clean());
    assert!(crate::session::kernel::is_clean(
    assert!(declined(&late, "w").starts_with("its items were admitted but"));
    assert!(declined(&run, "k").starts_with("its items were admitted but"));
    assert!(derived.starts_with("B."), "{derived}");
    assert!(entry.global(GlobalId(u32::MAX)).is_none());
    assert!(entry.is_an_instance(at_n));
    assert!(entry.next_module("not a name").is_err());
    assert!(exports.names.iter().any(|i| i.spelling == "two"));
    assert!(fin.globals.lookup("A.after").is_some());
    assert!(fin.imported.is_empty());
    assert!(first.contains("`A`") && !first.contains("lib."), "{first}");
    assert!(helped[0].unfolding_help.is_some(), "PREMISE");
    assert!(holed.elaboration_from_records().is_empty());
    assert!(installed(&run("faulted", "plain")).is_empty());
    assert!(installed(&run("sound", NONE)).is_empty());
    assert!(keys[0] != keys[1] && keys[0] != keys[2] && keys[0] != bare);
    assert!(missing.is_err(), "{missing:?}");
    assert!(opened("Lib", "Lib").contains("import lines reach"));
    assert!(opened("Lib", "Over").contains("import lines reach"));
    assert!(out.minted.is_empty());
    assert!(out.minted.is_empty(), "the foreign name is left out");
    assert!(out.refused.is_none(), "a rejection, not a malformed group");
    assert!(packs(&warm) == first, "{}: other bytes", path.display());
    assert!(plain.report.decls.iter().all(|d| d.errors.is_empty()));
    assert!(read("b", "tag g.K", &listed).0);
    assert!(read("D.other").is_ok() && read("T.con").is_ok());
    assert!(read("e", "g.run", &always).0);
    assert!(read("h", "tag N", &named_and_listed).0);
    assert!(read("m", "twice ⦃c = at_n⦄ (g.c.tag)", &named_and_listed).0);
    assert!(read("p", "alone", &named_always).0);
    assert!(read("q", calls, &bare).1 < read("r", calls, &listed).1);
    assert!(read("s", probe, &bare).1 < read("t", probe, &listed).1);
    assert!(read("T.ty.row").is_err() && read("Unit {0}").is_err());
    assert!(read("Unit.x").is_ok() && read("Prim.Unit {0}").is_ok());
    assert!(read("v", derived, &named_and_listed).0);
    assert!(read(&mut g, "Type a").is_err());
    assert!(read.is_err());
    assert!(reused(&plain).is_empty(), "{:?}", reused(&plain));
    assert!(reused(&run).contains(&"ℕ") && reused(&run).contains(&"apart"));
    assert!(reused(&warm).contains(&"ℕ-isSet"), "{:?}", reused(&warm));
    assert!(rows(&plain).iter().all(|r| !r.2 && r.3.is_empty()));
    assert!(said.contains("calls a tactic"), "{said}");
    assert!(said.contains("two instances fit"), "{said}");
    assert!(said.contains("whose name was generated"), "{said}");
    assert!(said[..2].iter().all(told), "{said:?}");
    assert!(twice.is_err());
    assert!(under_less.contains(" arena_nodes=65536 "), "{under_less}");
    assert!(unhelped[0].unfolding_help.is_none() && unhelped[0].notes.is_empty());
    assert!(warm.imported.iter().all(|m| m.group_records.is_empty()));
    assert!(words.contains("`half` is declared twice"), "{words}");
    assert!(words.contains("`M.@{one}` is already taken"), "{words}");
    assert!(words.contains("L.S m") && !words.contains("U.s"), "{words}");
    assert!(words.contains("put `pick` in the list"), "{words}");
    assert!(wrong.is_empty(), "{wrong:#?}");
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!((a.status, a.reused), (Status::Admitted, false));
    assert_eq!((add.steps.elaboration, add.steps.kernel), (0, 0));
    assert_eq!((b.name.as_str(), b.status), ("B", Status::Rejected));
    assert_eq!((refused("first"), refused("second")), (false, true));
    assert_eq!((rep.name.as_str(), rep.status), ("", Status::Rejected));
    assert_eq!((said(0), said(1)), (("B", "B"), ("k", "B")));
    assert_eq!((warm.records[0].installed, warm.records[0].made), (3, 0));
    assert_eq!(add.status, Status::Rejected);
    assert_eq!(add.status, Status::Rejected);
    assert_eq!(add.status, Status::Rejected);
    assert_eq!(alone.records.len(), 1);
    assert_eq!(both.len(), 2);
    assert_eq!(both[0].status, Status::Admitted);
    assert_eq!(both[1].errors[0].kind.name(), "DuplicateDefinition");
    assert_eq!(both[1].status, Status::Rejected);
    assert_eq!(by_name("two").depends_on_unadmitted, ["add"]);
    assert_eq!(by_name("two").status, Status::Skipped);
    assert_eq!(by_name("ℕ").status, Status::Admitted);
    assert_eq!(cold.records.len(), 1);
    assert_eq!(context(&fin, "h1"), [line("mid", "A", "")]);
    assert_eq!(entry.global(two).map(|e| e.name.as_str()), Some("two"));
    assert_eq!(entry.implicit_arguments(GlobalId(u32::MAX)), None);
    assert_eq!(entry.level_names(f), Some(&["a".into(), "b".into()][..]));
    assert_eq!(entry.submit(&names, &a).reports[0].notes.len(), 1);
    assert_eq!(entry.submit(&names, &b).reports[0].notes.len(), 1);
    assert_eq!(exported(&bare), exported(&cold));
    assert_eq!(exported(&run), exported(&scratch));
    assert_eq!(exported(&run), exported(&scratch));
    assert_eq!(exported(&warm), exported(&bare));
    assert_eq!(exported(&warm), exported(&cold));
    assert_eq!(fin.axioms().len(), 3);
    assert_eq!(fin.exports.module, "M");
    assert_eq!(fin.exports.namespaces.len(), 3, "ℕ, 𝔹 and Pt own names");
    assert_eq!(fin.report.decls.len(), 1);
    assert_eq!(fin.report.decls.len(), 2);
    assert_eq!(fin.report.name, "M");
    assert_eq!(first_names, ["ℕ", "add", "two", "bad", "uses"]);
    assert_eq!(found(&unhelped[0]), found(&helped[0]));
    assert_eq!(from_of(&cold[1].0), Some(RecordFrom::ThisRun));
    assert_eq!(from_of(&warm[1].0), Some(from));
    assert_eq!(goal!(&[&block], leaves, lent, here), "Second.b y");
    assert_eq!(goal!(&[&block], leaves, lent, outside), "Second.b N");
    assert_eq!(goal!(none, "lib.Low.{N}", [("e", field)], own), "Second.e");
    assert_eq!(goal!(none, "lib.Low.{N}", [("only", alone)], it), "only");
    assert_eq!(goal!(none, "lib.Low.{P, z}", [("D", d)], at_c), "P D D.z");
    assert_eq!(goal.glued, "P package.L.a package.L.g");
    assert_eq!(got, want);
    assert_eq!(groups.len(), 10);
    assert_eq!(groups.len(), 4);
    assert_eq!(groups.len(), 4);
    assert_eq!(groups.len(), 8);
    assert_eq!(groups[1].names(), ["lub"]);
    assert_eq!(groups[2].names(), ["R", "f", "g"]);
    assert_eq!(groups[2].names(), ["R"]);
    assert_eq!(groups[2].names(), ["R"]);
    assert_eq!(groups[3].names(), ["B", "t"]);
    assert_eq!(groups[3].names(), ["D", "d"]);
    assert_eq!(groups[3].names(), ["E", "ez", "es", "O", "os"]);
    assert_eq!(groups[3].names(), ["E", "ez", "es", "O", "os"]);
    assert_eq!(groups[4].names(), ["E", "ez", "es", "O", "os"]);
    assert_eq!(groups[4].names(), ["R", "f", "g"]);
    assert_eq!(groups[5].names(), ["E", "ez", "es", "O", "os"]);
    assert_eq!(groups[6].names(), ["Up", "up", "Dn", "dn"]);
    assert_eq!(groups[6].names(), ["X", "x0", "x1", "Y", "y1"]);
    assert_eq!(groups[7].names(), ["evenE", "oddO"]);
    assert_eq!(groups[7].names(), ["M1", "m1", "mf", "M2", "m2"]);
    assert_eq!(groups[8].names(), ["S", "h"]);
    assert_eq!(hit, 1);
    assert_eq!(holed.count(), 2);
    assert_eq!(holes(&in_modules(&[("last", "C")], run)), named("h", "h"));
    assert_eq!(holes(&run()), named("h", "h"));
    assert_eq!(installed(&run("faulted", NONE)), ["N", "unread"]);
    assert_eq!(installed(&run("sound", NONE)), ["N", "unread", "plain"]);
    assert_eq!(kernel_items(&bare), kernel_items(&cold));
    assert_eq!(kernel_items(&cold), kernel_items(&bare));
    assert_eq!(kernel_items(&late), kernel_items(&scratch));
    assert_eq!(kernel_items(&next), kernel_items(&scratch));
    assert_eq!(kernel_items(&next), kernel_items(&scratch));
    assert_eq!(kernel_items(&run), kernel_items(&scratch));
    assert_eq!(kernel_items(&run), kernel_items(&scratch));
    assert_eq!(kernel_items(&run), kernel_items(&scratch));
    assert_eq!(kernel_items(&run), kernel_items(&scratch));
    assert_eq!(kernel_items(&run), kernel_items(&scratch));
    assert_eq!(kernel_items(&run), kernel_items(&scratch));
    assert_eq!(kernel_items(&second), kernel_items(&scratch));
    assert_eq!(kernel_items(&warm), kernel_items(&bare));
    assert_eq!(kernel_items(&warm), kernel_items(&cold));
    assert_eq!(kernel_items(&warm), kernel_items(&cold));
    assert_eq!(kernel_items(&warm), kernel_items(&recorded("M", NAT, &[])));
    assert_eq!(kernel_items(&warm), kernel_items(&scratch));
    assert_eq!(late.records[0].dropped, 0);
    assert_eq!(lent, [true, false]);
    assert_eq!(misread[1]["telescope"], json!([null, "a", null, null]));
    assert_eq!(MODULES_REFUSED.take().len(), 2);
    assert_eq!(names(&fin.axioms_rested_on()), ["L.ax", "M.own"]);
    assert_eq!(names(&fin.report.rests_on), ["L.ax"]);
    assert_eq!(names, ["B", "E", "O", "evenE", "oddO"]);
    assert_eq!(names, ["deep", "named", "level"], "{said:?}");
    assert_eq!(notes(&entry.submit(&names, &a)), [note("?12")]);
    assert_eq!(notes(&entry.submit(&names, &b)), [note("?13")]);
    assert_eq!(notes(&entry.submit(&names, &c)), Vec::<String>::new());
    assert_eq!(notes(&entry.submit(&names, &d)), [note("?15")]);
    assert_eq!(notes(&entry.submit(&names, &e)), [note("?17")]);
    assert_eq!(notes, Vec::<String>::new());
    assert_eq!(notes.len(), 1, "{notes:?}");
    assert_eq!(nothing.ok(), Some(vec![false, true]));
    assert_eq!(of("inner"), None, "{blocks:?}");
    assert_eq!(of("one"), Some(vec![0]), "{blocks:?}");
    assert_eq!(of("three"), Some(vec![3]), "{blocks:?}");
    assert_eq!(of("two"), None, "{blocks:?}");
    assert_eq!(of("ℕ"), Some(vec![]), "{blocks:?}");
    assert_eq!(of(&body, "A"), RecordUse::NotFound { given: 6 });
    assert_eq!(of(&body, "x"), stale(ReadKind::Body, "M.A"));
    assert_eq!(of(&body, "x").word(), "stale-body");
    assert_eq!(of(&declined, "A").sentence(), Some(why));
    assert_eq!(of(&late, "A").word(), "declined");
    assert_eq!(of(&scope, "y"), stale(ReadKind::Scope, "M.k"));
    assert_eq!(of_plain("h").1, Status::HasHoles);
    assert_eq!(of_r, Vec::<String>::new());
    assert_eq!(on_trust(&run), ["M.uses"]);
    assert_eq!(opened("A", "Over"), "opened");
    assert_eq!(out.minted.len(), 1);
    assert_eq!(out.reports[0].status, Admitted);
    assert_eq!(out.reports[0].status, Admitted);
    assert_eq!(owner("a"), of("Lib.Nat", "ℕ"));
    assert_eq!(owner("b"), of("Lib.Nat.Deep", "𝔹"));
    assert_eq!(owner("c"), of("Main", "Own"));
    assert_eq!(p.status, Status::Rejected);
    assert_eq!(packs(&run), packs(&scratch));
    assert_eq!(packs(&run), packs(&scratch));
    assert_eq!(packs(&second), packs(&scratch));
    assert_eq!(packs(&warm), first);
    assert_eq!(packs(&warm), first);
    assert_eq!(packs(&warm), first);
    assert_eq!(packs(&warm), packs(&scratch));
    assert_eq!(read("c", "g.c.tag", &listed), (true, 3));
    assert_eq!(read("k", written, &listed), (true, 7));
    assert_eq!(read("n", "alone", &named_and_listed), (false, 1));
    assert_eq!(read, [true, false]);
    assert_eq!(recorded(None), ["N", "T", "plain"]);
    assert_eq!(recorded(Some("T")), ["N", "plain"]);
    assert_eq!(refused(&plain), []);
    assert_eq!(refused(&run(false, &[&of_marked])), []);
    assert_eq!(refused(&run(true, &[&of_marked])), said);
    assert_eq!(refused(&run(true, &[&of_plain])), said);
    assert_eq!(refused.len(), 1);
    assert_eq!(refused.message.to_string(), "`lib.Low.two` is not in scope");
    assert_eq!(report_lines(&bare), report_lines(&cold));
    assert_eq!(report_lines(&cold), report_lines(&bare));
    assert_eq!(report_lines(&late), report_lines(&scratch));
    assert_eq!(report_lines(&next), report_lines(&scratch));
    assert_eq!(report_lines(&run), report_lines(&scratch));
    assert_eq!(report_lines(&run), report_lines(&scratch));
    assert_eq!(report_lines(&run), report_lines(&scratch));
    assert_eq!(report_lines(&run), report_lines(&scratch));
    assert_eq!(report_lines(&run), report_lines(&scratch));
    assert_eq!(report_lines(&run), report_lines(&scratch));
    assert_eq!(report_lines(&second), report_lines(&scratch));
    assert_eq!(report_lines(&warm), report_lines(&bare));
    assert_eq!(report_lines(&warm), report_lines(&cold));
    assert_eq!(report_lines(&warm), report_lines(&scratch));
    assert_eq!(report_lines(&warm), report_lines(&scratch));
    assert_eq!(report_lines(&warm), report_lines(&scratch));
    assert_eq!(reused(&after), ["b", "c", "free", "d"]);
    assert_eq!(reused(&again), ["a", "b", "c", "e"]);
    assert_eq!(reused(&alone), ["ℕ", "add"]);
    assert_eq!(reused(&cold), Vec::<&str>::new());
    assert_eq!(reused(&flat), Vec::<&str>::new());
    assert_eq!(reused(&next), ["B", "R", "mk", "uses", "via"]);
    assert_eq!(reused(&next), ["one", "uses"]);
    assert_eq!(reused(&recorded("M", &edited, &both)).len(), 5);
    assert_eq!(reused(&recorded("M", SUMS, &both)).len(), 5);
    assert_eq!(reused(&run), ["uses"]);
    assert_eq!(reused(&run), ["ℕ", "add", "two", "computes", "apart"]);
    assert_eq!(reused(&run), ["ℕ", "apart"]);
    assert_eq!(reused(&second), ["𝔹", "not", "ℕ", "add"]);
    assert_eq!(reused(&warm), ["E", "k", "F", "u"]);
    assert_eq!(reused(&warm), ["h", "b", "c", "free", "d"]);
    assert_eq!(reused(&warm), ["ℕ", "add", "two"]);
    assert_eq!(reused(&warm), ["ℕ", "add", "two"]);
    assert_eq!(reused(&warm), ["ℕ", "b", "a", "pick"]);
    assert_eq!(reused(&warm), ["ℕ", "Pair", "swap"]);
    assert_eq!(reused(&warm).len(), 4);
    assert_eq!(rows(&warm), rows(&cold));
    assert_eq!(rows.len(), 2);
    assert_eq!(run("L.Below", "shut-one"), admitted);
    assert_eq!(run("M", "open-one"), admitted);
    assert_eq!(run(&[&good]).elaboration_from_records(), ["B", "h", "k"]);
    assert_eq!(run.elaboration_from_records(), ["B", "y"]);
    assert_eq!(run.records[0].dropped, 0);
    assert_eq!(said("?", "lib.Low.{N, P}", false), "P (f n)");
    assert_eq!(said("?", taken, false), "P (Host.f n)");
    assert_eq!(said("?", taken, true), "P (f n)");
    assert_eq!(said, [false; 5]);
    assert_eq!(said, [true, true, false, true, true]);
    assert_eq!(said, [true; 5]);
    assert_eq!(said[..3], [true, true, false]);
    assert_eq!(said[..3], [true, true, false]);
    assert_eq!(seen(&run(None)), (0, 0, Vec::new()));
    assert_eq!(seen(&run(Some("add"))), (0, 1, of("Lib.Nat", "add")));
    assert_eq!(seen(&run(Some("four"))), (1, 0, of("Main", "four")));
    assert_eq!(set.status, Status::Rejected);
    assert_eq!(spellings(&warm), ["B", "Below", "b"]);
    assert_eq!(spellings(&warm), spellings(&scratch));
    assert_eq!(spoiling(text, None, None).1, [false; 5]);
    assert_eq!(status("R"), (Status::Admitted, false));
    assert_eq!(status(&cold, "c"), Some(Status::Admitted));
    assert_eq!(status, Status::Rejected);
    assert_eq!(submitted.reports[0].status, Status::Admitted);
    assert_eq!(submitted.reports[0].status, Status::Admitted);
    assert_eq!(told("a", "x.old.0 → x.entry.now.0", "λ y. y"), "");
    assert_eq!(told("e", "x.old.0 → (x).old", "λ y. ?"), "x.old");
    assert_eq!(told("f", "x.old.0 → (x).old", "λ x. ?"), "");
    assert_eq!(told("g", "(x).old → (x).old", "λ y. y"), "");
    assert_eq!(told(&run(false, &slices(&kept))), (false, true));
    assert_eq!(told(&run(true, &slices(&kept))), (true, false));
    assert_eq!(types, ["‹private lib.First.A›", "lib.First.O"]);
    assert_eq!(unhelped[1].unfolding_help, helped[1].unfolding_help);
    assert_eq!(want("b").3, ["h"]);
    assert_eq!(want("c").3, ["h"]);
    assert_eq!(want("d").3, ["A.h"]);
    assert_eq!(want("free").3, Vec::<String>::new());
    assert_eq!(want("h"), ("h".into(), Status::HasHoles, true, vec![]));
    assert_eq!(warm.elaboration_from_records(), ["B", "k", "y"]);
    assert_eq!(warm.globals.admitted_on_trust(), report.on_trust.len());
    assert_eq!(warm.report.decls.len(), 4, "the `open` has no report");
    assert_eq!(words(&entry.submit(&names, &a)), [vec!["`?12`"]]);
    assert_eq!(words(&entry.submit(&names, &b)), [Vec::<String>::new()]);
    assert_eq!(words(&entry.submit(&names, &both))[0], ["`?13`"]);
    assert_eq!(words(&entry.submit(&names, &e)), [vec!["`?15`"]]);
    assert_eq!(words(&entry.submit(&names, &f)), [vec!["`?14`"]]);
    assert_ne!(before, after);
    assert_ne!(edited, SUMS);
    assert_ne!(forged, good);
    assert_ne!(misbound, good);
    assert_ne!(misbound, good);
    assert_ne!(noted(&warm), noted(&first));
    assert_ne!(out.reports[0].status, Admitted);
    assert_ne!(prefix(with_heads), bare);
    assert_ne!(steps_of_uses(&first), steps_of_uses(&scratch));
    assert_ne!(told("h", "x.old → x.old", "λ y. y"), "");
    AT_TICKETS.set(how);
    AT_TICKETS.set(None);
    b.clause(
    b.clause(crate::build::Lhs::Alias, b_body, Vec::new(), place(text));
    behind: Option<crate::session::entry::Lent<'t>>,
    behind_another_name[0]["kernel"] = json!({"data": "M.nothing", "record": "M.R"});
    blocks: super::build::Blocks,
    both.taken
    builder: Option<crate::build::Builder<'static>>,
    bytes: &[u8],
    c.clause(Lhs::Alias, body, Vec::new(), place("Type 0"));
    cache: Option<&std::path::Path>,
    cache: Option<std::path::PathBuf>,
    const LOW: &str = "pub data N : Type 0 where\n  z : N\n\ninfixl 6 ◌+◌\npub ◌+◌ : N → N → N\na + b = a\n\npub data P : N → Type 0 where\n\n\
    const NONE: &str = "nothing of this name";
    const ONLY_IF: &str = "if `lib.Low` is a module, or a record or data type in one, its whole path can stand in a term only if a `use` line of this file names the module";
    const STACK: usize = 2 * antt_terms::StackBudget::MARGIN;
    const TEXT: &str = "data B : Type 0 where
    crate::records::Pack::decode(pack).expect("a pack").0
    crate::session::entry::Finished,
    crate::session::entry::Finished,
    crate::session::entry::LentPath {
    d.clause(Lhs::Alias, body, vec![w], place("Type 0"));
    declared: &[String],
    defs.sort_by_key(|d| d.unfold_rank);
    dn : Dn
    driven(
    driven(
    drop(dropped);
    drop(g.let_(parts_of, at));
    drop(g.unfold_in(vec![(at, crate::ast::GlobalId(0))], hole, at));
    e.clause(Lhs::Alias, body, vec![v], place(text));
    earlier: &[&[u8]],
    else {
    else {
    entry.next_module("B").expect("a new name");
    entry.next_module("Second").expect("begins");
    entry: Entry<'static>,
    es : O → E
    es : O → E
    es : O → E
    ez : E
    ez : E
    ez : E
    f(
    f: impl FnOnce(
    fake: Minted,
    fake_kept: (usize, usize),
    fake_refused: bool,
    field_first[0]["kind"]["field"] = json!(2);
    fields: &str,
    fields_opened: Option<crate::scope::FieldsOpened>,
    fin: &Finished,
    fn admit(
    fn agree(&self, k: usize) {
    fn another_field(g: &mut Scoped) {
    fn copies_what_grew(&self, tk: Toks<'_>) -> bool {
    fn fields_ahead(
    fn fields_of_the_open(&mut self) -> Option<crate::scope::FieldsOpened> {
    fn matter_of(e: &crate::elab::error::ElabError) -> Value {
    fn names(&self) -> Vec<&str> {
    fn outside(_tk: Toks<'_>, g: &mut Scoped) {
    fn sign(tk: Toks<'_>, g: &mut Scoped) {
    fn submit(
    fn unfold_the_last_mentioned(g: &mut Scoped) {
    fn unscoped(
    for (accepted, lacks) in [("lib.First.b", true), ("lib.Second.b", false)] {
    for (body, part) in [
    for (edited, kept) in [
    for (edited, kept, status) in [
    for (end, _) in src.char_indices() {
    for (host, leaves, term, read) in [
    for (how, words) in cases {
    for (i, (declined, forgery)) in forgeries.into_iter().enumerate() {
    for (k, (ty_text, body, admitted)) in terms.into_iter().enumerate() {
    for (k, g) in groups.iter().enumerate() {
    for (k, g) in groups.iter().enumerate() {
    for (k, g) in groups.iter().enumerate() {
    for (k, g) in groups.iter().enumerate() {
    for (leaf, shown, from_the_record) in [
    for (leaves, names, shown) in [
    for (leaves, shown, from_the_record) in [
    for (lent, advised) in own.into_iter().zip([true, false]) {
    for (line, applied) in [
    for (list, extra, held) in [
    for (mark, may) in [("unfoldable ", true), ("", false)] {
    for (n, (ty, body, said)) in cases.into_iter().enumerate() {
    for (name, body, said) in [
    for (name, code) in [
    for (name, lends, said) in [("f", true, "`U.k "), ("g", false, "`L.K ")] {
    for (name, lends, said) in [("h", true, "U.k "), ("i", false, "L.K ")] {
    for (name, lent, shown) in [
    for (name, module) in [("Bb", "A.Bb"), ("a_b", "A.a_b")] {
    for (name, r) in said(&cold) {
    for (name, r) in said(&recorded("M", &edited, &[&first, &first])) {
    for (name, r) in said(&recorded("M", text, &[&first])) {
    for (name, second, refused) in [
    for (name, ty, body, said) in [
    for (opens, closes) in [
    for (row, told) in [
    for (scope, shown) in [
    for (src, listed, shown) in [
    for (term, wanted) in terms {
    for (what, fin) in [("recording", &cold), ("from its records", &warm)] {
    for (what, how, words) in cases {
    for at in [Span::new(6, 15), Span::new(16, 33)] {
    for by_hand in [
    for bytes in [&made, &installed] {
    for con in [c, e] {
    for cut_off in ["λ {y}. tag g.K", "{y : N} → Id N (tag N) y"] {
    for f in files.split(':') {
    for f in std::fs::read_dir(&dir).expect("the cache").flatten() {
    for fin in [&bare, &cold] {
    for fin in [&warm, &from_records] {
    for k in 0..n {
    for k in [2, 4] {
    for line in ["pub mod lim", "mod lim"] {
    for line in lines {
    for n in ["b", "c", "d"] {
    for name in ["B", "C", "k", "y"] {
    for name in ["B", "mk", "uses", "via"] {
    for name in ["M.ℕ", "M.add", "M.two"] {
    for name in ["Nat.add", "Bool.not", "One.uses"] {
    for name in ["Nat.add", "Bool.not"] {
    for numeral in ["0", "1", "2", "(p 0)"] {
    for r in pack.records() {
    for src in ["s.len()", "(x : s) → s.len()"] {
    for under in ["Lib.D", "Lib.D.Sub"] {
    for unhelped in [false, true] {
    for unhelped in [true, false] {
    for w in ["a", "longer", "text"] {
    forged.encode()
    format!("abbrev {n} : Type 1\n{n} = {v}\n\n")
    found.collect()
    g.clause(crate::build::Lhs::Alias, body, Vec::new(), Span::new(0, 1));
    g.clause(Lhs::Alias, body, vec![inner], at);
    g.clause(Lhs::Alias, body, Vec::new(), at);
    g.clause(Lhs::Alias, body, Vec::new(), at);
    g.clause(Lhs::Alias, body, Vec::new(), at);
    g.clause(Lhs::Alias, body, Vec::new(), at);
    g.clause(Lhs::Alias, body, Vec::new(), at);
    g.clause(Lhs::Alias, body, Vec::new(), at);
    g.clause(Lhs::Alias, body, Vec::new(), at);
    g.clause(Lhs::Alias, body, Vec::new(), place("a"));
    g.clause(Lhs::Alias, body, Vec::new(), place("j"));
    g.clause(Lhs::Alias, body, Vec::new(), place("p"));
    g.clause(Lhs::Patterns { pats, head_parts }, body, Vec::new(), at);
    g.constructor_decl(&[c], end);
    g.field_decl(field, ty, None);
    g.set_abstract();
    g.set_instance();
    go : P A → P A
    go q = record { fst = q.snd ; snd = a }
    how: &dyn Fn(&mut crate::records::Record),
    how: Option<super::build::AtTickets>,
    if digest_file.is_some() {
    if let (None, Some(crate::cst::Decl::Module { levels, .. })) =
    if let (Some(file), Some(lines)) = (&digest_file, GROUP_DIGESTS.take()) {
    if let Some(how) = AT_TICKETS
    if let Some(pool) = &pool {
    if path.starts_with(lib) && plain.report.decls.iter().all(|d| d.goals.is_empty()) {
    if TREES.with_borrow(|sink| sink.is_some()) {
    if TREES.with_borrow(|sink| sink.is_some()) {
    impl Admit for Again<'_, '_> {
    impl Admit for Both<'_, '_> {
    impl Admit for Through<'_, '_> {
    impl Admit for Through<'_, '_> {
    imports: &[ImportLine],
    imports: &[ImportLine],
    imports: &[ImportLine],
    imports: Option<&[ImportLine]>,
    inner.clause(Lhs::Alias, body, Vec::new(), at);
    INSTALLED_SO_FAR.set(Some(Vec::new()));
    l: &crate::cst::Level,
    let (_, said) = spoiling(&text.replace("f = t", "f =  t"), Some(&[&first]), None);
    let (_, said) = spoiling(text, Some(&[&first]), Some(("w", no_candidate)));
    let (a, b) = (
    let (a, b) = (d("a", "Type 0"), d("b", "Type 0"));
    let (abc, bac) = (format!("{a}{b}{below}"), format!("{b}{a}{below}"));
    let (all, few) = ("lib.Low.{P, z, ◌+◌}", "lib.Low.{z}");
    let (at, g) = (Span::new(0, 1), entry.named("L", &nm("g"))[0].global);
    let (at, mut g) = (place("c"), builder.group(&[], &[]));
    let (at, mut g) = (place("d"), builder.group(&[], &[]));
    let (at, mut g) = (place("e"), builder.group(&[], &[]));
    let (at, mut g) = (place("f"), builder.group(&[], &[]));
    let (at, mut inner) = (place("go"), builder.group(&[], &[]));
    let (at, mut names) = (Span::new(0, 1), NameTable::unbranded("a"));
    let (at, y_at) = (Span::new(0, 1), Span::new(2, 3));
    let (bare, _) = through_the_entry("M", NAT, &[], &mut NoModules);
    let (bare, _) = through_the_entry("M", text, &[], &mut NoModules);
    let (bare, _) = through_the_entry("M", text, &[], &mut NoModules);
    let (body, ty) = (
    let (built, _, _, n) = run(rebuilding()).expect("what drove once drives again");
    let (built, _, _, n) = run(Some(antt_terms::StackBudget::UNLIMITED));
    let (c, d) = (
    let (cold, _, _, _) = run_with(false, rebuilding(), Some(Default::default()))
    let (cold, said) = spoiling(text, Some(&[]), None);
    let (d, c) = (minted[0].1, minted[1].1);
    let (d, c, sort) = (given!("D"), given!("z"), g.universe(Level::num(0), at));
    let (e, f) = (
    let (f, x) = (g.global_from_outside(d, at), g.constructor_ref(vec![z], at));
    let (fin, _) = through_the_entry(
    let (fin, _) = through_the_entry("M", src, &[], &mut NoModules);
    let (fin, _) = through_the_entry("M", src, &[], &mut NoModules);
    let (fin, _) = through_the_entry("M", src, &line, &mut lib);
    let (fin, _) = through_the_entry("M", src, &line, &mut lib);
    let (fin, _) = through_the_entry("Main", src, &lines, &mut lib);
    let (fin, _) = through_the_entry("Main", src, &lines, &mut lib);
    let (fin, _) = through_the_entry_spoiling("M", &src, &[], &mut NoModules, Some(("S", spoil)));
    let (fin, _) = through_the_entry_spoiling("M", lone, &[], &mut NoModules, Some(("add", spoil)));
    let (fin, _) = through_the_entry_spoiling("M", NAT, &[], &mut NoModules, Some(("add", cyclic)));
    let (fin, _) = through_the_entry_spoiling("M", src, &[], &mut NoModules, spoil);
    let (fin, _) = through_the_entry_spoiling("M", src, &line, &mut lib(), spoil);
    let (fin, _) = {
    let (fin, _, scoped) = through_the_entry_with_exports("M", src, &[], &mut NoModules, None);
    let (fin, submitted) = through_the_entry("M", NAT, &[], &mut NoModules);
    let (fin, submitted, _) = through_the_entry_with_exports(module, src, imports, modules, spoil);
    let (fin, submitted, exports, _) = driven(
    let (finished, ..) = ran?;
    let (finished, ..) = ran?;
    let (finished, submitted, _, rebuilt) = ran?;
    let (good, _) = crate::records::Pack::decode(&packs(&scratch)[0]).expect("a pack");
    let (helped, unhelped) = (run(false, &[]), run(true, &[]));
    let (its, cod, body) = (
    let (its, cod, given) = (term!(g, "C Box"), term!(g, "N"), term!(g, "any N"));
    let (kind, ty) = (
    let (kind, ty) = (Explicit, header.global(n_ty, at));
    let (late, said) = spoiling(text, Some(&[&misbound]), None);
    let (leaves, lent) = ("lib.Low.{N, z as b}", [("D", d)]);
    let (long_r, long_o) = (restrictions(25_000), operators(25_000));
    let (module, mut modules) = match crate::session::resolver_for(path, stack) {
    let (module, mut modules) = match crate::session::resolver_for(path, stack) {
    let (mut builder, mut from) = (entry.builder(), 4);
    let (mut misread, mut sort_and_con) = (of("R", "globals"), of("B", "globals"));
    let (mut names, at) = (NameTable::unbranded(src), Span::new(0, 1));
    let (mut names, at) = (NameTable::unbranded(src), Span::new(0, src.len()));
    let (mut names, bar) = (NameTable::unbranded(src), src.find('|').expect("a bar"));
    let (mut names, mut b, at) = (NameTable::unbranded(&src), entry.builder(), Span::new(0, 1));
    let (mut names, mut builder) = (NameTable::unbranded("? y"), entry.builder());
    let (mut names, mut builder) = (NameTable::unbranded("app.Host.e"), entry.builder());
    let (mut names, mut builder) = (NameTable::unbranded(&src), entry.builder());
    let (mut names, mut builder) = (NameTable::unbranded(&src), entry.builder());
    let (mut names, mut builder) = (NameTable::unbranded(&src), entry.builder());
    let (mut names, mut builder) = (NameTable::unbranded(src), entry.builder());
    let (mut names, mut builder) = (NameTable::unbranded(src), entry.builder());
    let (mut names, mut builder) = (NameTable::unbranded(src), entry.builder());
    let (mut names, mut builder) = (NameTable::unbranded(src), entry.builder());
    let (mut names, mut builder) = (NameTable::unbranded(src), entry.builder());
    let (mut names, mut builder) = (NameTable::unbranded(src), entry.builder());
    let (mut names, mut builder) = (NameTable::unbranded(src), entry.builder());
    let (name, key) = keys.last().expect("the key of `h`");
    let (nothing, c) = (check(""), check(text));
    let (open, kept): (Vec<_>, Vec<_>) = fin.exports.names.iter().partition(|i| i.public);
    let (own, _, _, _) =
    let (pack, _) = crate::records::Pack::decode(bytes).expect("a pack");
    let (plain, _, _, _) = run(None);
    let (plain, marked) = (run(false, &[]), run(true, &[]));
    let (r, d) = (low.named("R")[0].global, low.named("D")[0].global);
    let (scope, text) = (
    let (sort, ty) = (g.universe(Level::num(0), at), g.global(n, at));
    let (src, other_src) = (
    let (status, why, matter) = run("M", "shut-one");
    let (toks, cst) = crate::parse_file(&lines, stack).expect("each line parses");
    let (trees, bound) = (TREES.take().expect("set above"), BOUND.take());
    let (ty, body) = (g.universe(Level::num(1), at), g.universe(Level::num(0), at));
    let (ty, body) = (term!(g, "Box → Box → N"), term!(g, "tag N"));
    let (ty, body) = (term!(g, "C N → N"), term!(g, "tag N"));
    let (ty, body) = (term!(g, "C N"), term!(g, "any N"));
    let (ty, body) = (term!(g, "Id N (tag N) z → N"), term!(g, "λ p. z"));
    let (ty, body) = (term(), term());
    let (ty, head) = (g.pi(over(its), cod, at), g.where_ref(go, at));
    let (value, body, ty, pat) = (term!(g, "any N"), term!(g, "N"), None, LetBind::Instance(o));
    let (warm, _, _, _) = run_with(
    let (warm, said) = spoiling(text, Some(&[&first]), None);
    let [
    let [(_, found), (_, missing), (_, unshipped)] = entry.imports() else {
    let [(n, id)] = out.minted.as_slice() else {
    let [a, b, f] = ["a", "b", "f"].map(|it| names.given(&nm(it), "the host", at).expect("a name"));
    let [a, k, both] = ["A", "K", "both"].map(|name| entry.named("L", &nm(name))[0].global);
    let [d, c, e, dz, w, s] =
    let [d, c, e] = [0, 1, 2].map(|k| made.minted[k].1);
    let [earlier, alone] = [shut!("e", none), shut!("only", none)];
    let [k, r] =
    let [n, p] = ["N", "P"].map(|it| entry.named("lib.Low", &nm(it))[0].global);
    let [n_ty, z] = ["N", "z"].map(|it| entry.named("L", &nm(it))[0].global);
    let [of_plain, of_marked] = [&plain, &marked].map(|it| packs(it).remove(0));
    let [r, data, d] = ["R", "D", "d"].map(|x| low.named(x)[0].global);
    let [rep] = out.reports.as_slice() else {
    let [rep] = out.reports.as_slice() else {
    let [second] = out.reports.as_slice() else {
    let [t, b] = [("T", 0), ("b", 2)]
    let [t, r, s] =
    let [t, u] =
    let [ty, body] = ["T.row → T", "λ x. x"]
    let [ty, body] = ["Type b", "A → A"].map(|word| read(&mut g, word).expect(word));
    let [ty, body] = terms.map(|term| {
    let [ty, hole] = ["P", "?"].map(|it| {
    let [ty, one, other] = [("A", false), ("_", true), ("_", false)]
    let [value, row, d, con] = ["value", "its-row", "D", "row"].map(|x| table.named(x)[0].global);
    let [x, t] = [("x", 0), ("T", 2)]
    let _ =
    let _ = (entry.term(
    let _ = (entry.term(
    let _ = (entry.term(&mut names, &mut g, Span::new(16, 33), &both))
    let _ = (entry.term(&mut names, &mut g, Span::new(6, 15), &both))
    let _ = std::fs::remove_dir_all(&cache);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let a = "abbrev a : ℕ → ℕ\na n = n\n\n";
    let a = a
    let a = a
    let a = a
    let a = late.report.decls.iter().find(|d| d.name == "A").unwrap();
    let a_body = (entry.term(&mut names, &mut a, place(text), &scope)).expect("a term");
    let a_ty = (entry.term(&mut names, &mut a, place("Type 1"), &scope)).expect("a type");
    let add = (fin.report.decls.iter().find(|d| d.name == "add")).expect("add is reported");
    let add = (fin.report.decls.iter().find(|d| d.name == "add")).expect("add is reported");
    let add = by_name("add");
    let admitted = (Status::Admitted, String::new(), Value::Null);
    let after = before.replace(
    let after = in_modules(at, || run(&filled, &slices(&handed), true));
    let again = fin.report.decls.last().expect("the second");
    let again = recorded("M", &abc, &slices(&made));
    let Again(mut driver, last) = again;
    let all = |fin: &Finished, want: RecordUse| {
    let alone = packs(&recorded("A", data, &[]));
    let alone = recorded("Nat", FILE_N, &slices(&handed));
    let always = GuestScope {
    let applied = (cst.uses_in_the_body().into_iter())
    let at = place("a");
    let at = Span::new(0, 10);
    let at = Span::new(0, src.len());
    let at = Span::new(4, 11);
    let at = Span::new(4, 11);
    let at = |what: &str| {
    let at: &'static [(&'static str, &'static str)] = &[("b", "B"), ("a", "A"), ("pick", "Uses")];
    let at: &'static [(&'static str, &'static str)] = &[("computes", "Uses")];
    let at: &'static [(&'static str, &'static str)] = &[("d", "B")];
    let at: &'static [(&'static str, &'static str)] = &[("𝔹", "Bool"), ("not", "Nat")];
    let at: &'static [(&'static str, &'static str)] = &[("𝔹", "Bool")];
    let at_c = |g: G<'_>| {
    let at_n = entry.named("M", &nm("at_n"))[0].global;
    let at_one = antt_text::show::Step::Levels(vec![Some(antt_terms::level::Level::constant(1))]);
    let at_the_last = taken(
    let available = std::sync::Arc::new(available);
    let available: crate::scope::Available = (entry.imports().iter())
    let b = "abbrev b : ℕ → ℕ\nb n = n\n\n";
    let b = &scratch.report.decls[1];
    let b = b
    let b = b
    let b = shut!("b", &[&block]);
    let b_body = (entry.term(
    let b_body = (entry.term(&mut names, &mut b, place(text), &scope)).expect("a term");
    let b_ty = (entry.term(&mut names, &mut b, place("Type 1"), &scope)).expect("a type");
    let b_ty = (entry.term(&mut names, &mut b, place("Type 1"), &scope)).expect("a type");
    let bare = GuestScope {
    let bare = in_modules(at, || {
    let bare = prefix(CheckOptions::on(UNLIMITED));
    let before = format!("{FILE_N}\n{tail}");
    let behind = |owner, x: &str| path(Some(Global(owner)), x, Global(row), "");
    let below = format!("{}abbrev e : Id (Type 1) a b\ne = refl\n", d("c", "a"));
    let binds = vec![Bind::Named {
    let bit = |view: &crate::scope::ModuleExports, name: &str| view.named(name)[0].unfold;
    let block = (header.module_header(params.into(), place("R"))).expect("a header");
    let block = (header.module_header(vec![Bind::Named { name, kind, ty }], at)).expect("a header");
    let block = (header.module_header(vec![param], place("x"))).expect("a header");
    let block = header
    let block = header
    let block = header
    let block = header.module_header(binds, at).expect("closes");
    let block = header.module_header(params.into(), at).expect("a header");
    let blocks = [outer, inner].map(|it| it.expect("closes"));
    let blocks: Vec<(String, Vec<u32>)> = with_scoped_groups_of(text, |names, _, groups| {
    let body = (entry.term(
    let body = (entry.term(&mut names, &mut a, text, &scope)).expect("a term");
    let body = (entry.term(&mut names, &mut c, place("Type 0"), &scope)).expect("a term");
    let body = (entry.term(&mut names, &mut d, place("Type 0"), &scope)).expect("a term");
    let body = (entry.term(&mut names, &mut e, place(text), &scope)).expect("a term");
    let body = [one, other].into_iter().fold(head, |f, it| {
    let body = g.app(head, Argument::Instance(label, given), at);
    let body = g.constructor_ref(vec![e], at);
    let body = g.lam(vec![LamBind::Name(o)], body, at);
    let body = recorded("M", &text.replace("A = B", "A = C"), &[&other, &first]);
    let both = crate::build::mutual(&[], vec![c, d], false).expect("a block");
    let both = GuestScope {
    let both = read("D.row").expect_err("a member too").message.to_string();
    let both: Vec<&[u8]> = slices(&first).into_iter().chain(slices(&second)).collect();
    let both: Vec<&[u8]> = slices(&second).into_iter().chain(slices(&first)).collect();
    let both: Vec<_> = (fin.report.decls.iter())
    let bound = Var::generated(&mut names, &nm("g"), "the host", at).expect("a name");
    let broken = names.name(&nm("broken"), at("broken")).expect("a name");
    let builder =
    let builder = twin.then_some(opts.limits.stack);
    let builder = twin.then_some(stack);
    let built = g.function(name, ty).expect("closes");
    let built = g.function(name, ty).expect("closes");
    let built = recorded("A", super::faults::SRC, &[]);
    let by_name = |n: &str| {
    let c = "abbrev pick : {m : ℕ} → Id ℕ (a m) (b zero) → ℕ\npick p = zero\n\nabbrev uses : ℕ\nuses = pick refl\n";
    let c = c
    let c = check_with(
    let c = check_with_fault(
    let cache = std::env::temp_dir().join(format!("antt-records-timing-{}", std::process::id()));
    let calls = "tag g.K ⦃c = assumption⦄";
    let cases = [
    let cases: [Case; 10] = [
    let cases: [Case; 2] = [
    let check = |text| {
    let cold = in_modules(&[("F", "B")], || recorded("A", src, &[]));
    let cold = in_modules(at, || recorded("Nat", &text, &[]));
    let cold = in_modules(at, || run(holed, &[], true));
    let cold = k_twice(&[]);
    let cold = recorded("M", &first, &[]);
    let cold = recorded("M", &text("N", "Type 0"), &[]);
    let cold = recorded("M", NAT, &[]);
    let cold = recorded("M", NAT, &[]);
    let cold = recorded("M", text, &[]);
    let cold = recorded("M", text, &[]);
    let cold = recorded("M", text, &[]);
    let cold = recorded("M", text, &[]);
    let cold = run();
    let con = entry.named("M", &nm("box"))[0].global;
    let context = |fin: &Finished, name: &str| -> Vec<(String, String, String)> {
    let cst = crate::parse::parse(NAT, &toks, antt_terms::StackBudget::UNLIMITED).expect("parses");
    let cst = crate::parse::parse(src, &toks, antt_terms::StackBudget::UNLIMITED).expect("parses");
    let cst = crate::parse::parse(src, &toks, antt_terms::StackBudget::UNLIMITED).expect("parses");
    let cst = crate::parse::parse(src, &toks, opts.limits.stack).ok()?;
    let cst = crate::parse::parse(text, &toks, antt_terms::StackBudget::UNLIMITED).expect("parses");
    let cyclic: fn(&mut Scoped) = |g| {
    let d = (fin.report.decls.iter().find(|d| d.name == "h")).expect("reported");
    let d = d
    let d = fin.report.decls.iter().find(|d| d.name == name);
    let d = universe;
    let data = "pub data B : Type 0 where\n  b : B\n";
    let declined = recorded("M", text, &[&rowless]);
    let decls = &finished.report.decls;
    let deeper = |open: &str, inner: &str, close: &str| nest_to(200_000, open, inner, close);
    let derived = "let w = D.set_by_fields in g.c.tag";
    let derived = (scratch.globals.defs().iter().flatten())
    let digest_file = std::env::var_os("ANTT_SCOPED_DIGESTS");
    let dir = std::env::temp_dir().join(format!("antt-entry-taken-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-no-key-for-depth-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-unrecorded-read-{}", std::process::id()));
    let dotted = (0..toks.toks.len() as u32)
    let e = e
    let e = shut!("e", none);
    let earlier = goal(["e", "lib.Low.{N}", ""], &[]).1;
    let earlier = goal([all, all], ["c", "x"], &[], "?").1;
    let edited = recorded("M", &text.replace("k = t", "k =  t"), &[&first]);
    let edited = SUMS.replace(
    let edited = text.replace("  t : B\n", "  t : B\n  t2 : B\n");
    let edited = text.replace("  t : B\n", "  t : B\n  u : B\n");
    let end = g.sibling(d, at);
    let entry =
    let entry =
    let entry = Entry::open(
    let entry = Entry::open(
    let entry = match records {
    let err = ScopeError {
    let err = ScopeError {
    let Err(NoRecord::NotReadBack(why)) = made else {
    let errors = (finished.report.decls.iter()).flat_map(|d| {
    let exports = found.as_ref().expect("Lib.Nat loaded");
    let f = entry.exports().named("f")[0].global;
    let field = entry.field(record, &nm("e")).expect("a field");
    let field = Var::given(&mut names, &nm("e"), "the host", at).expect("a field");
    let field = |name: &str| entry.field(id("R"), &nm(name)).expect("a field");
    let file = "use lib.A as Q\nuse lib.A.B\n\nabbrev t : Type 1\nt = Q.B.x\n";
    let file = check_with(
    let files = [
    let files = [
    let files = [(
    let files = [("lib.Low".to_string(), low.to_string())];
    let files = [("lib.Low".to_string(), low.to_string())];
    let files = [("lib.Low".to_string(), low.to_string())];
    let files = [("lib.Low".to_string(), low.to_string())];
    let files = [("lib.Low".to_string(), low.to_string())];
    let files = [("lib.Low".to_string(), low.to_string())];
    let files = std::env::var("ANTT_RECORDS_TIMING").expect("ANTT_RECORDS_TIMING");
    let filled = holed.replace("h = ?", "h = Type 0");
    let fin = driver.entry.finish(&names);
    let fin = entry.finish(&names);
    let fin = in_modules(&[("after", "A.B.C")], || {
    let fin = in_modules(&[("B", "lib.Second"), ("C", "lib.Third")], || {
    let fin = in_modules(&[("B", "lib.Second")], || recorded("lib.First", src, &[]));
    let fin = in_modules(&[("B", "lib.Second")], || recorded("lib.First", src, &[]));
    let fin = in_modules(&[("B", "mid.Second"), ("C", "one.Third")], || {
    let fin = in_modules(&[("second", "lib.Second")], || {
    let fin = recorded(
    let fin = recorded("M", &edited, &[&first]);
    let fin = recorded("M", text, &[]);
    let fin = recorded("M", text, &[]);
    let first = antt_text::show::first_name;
    let first = in_modules(&[("a", "A"), ("b", "B"), ("pick", "Uses")], || {
    let first = in_modules(&[("𝔹", "Bool"), ("uses", "One")], || {
    let first = packs(&cold).remove(0);
    let first = packs(&cold).remove(0);
    let first = packs(&cold).remove(0);
    let first = packs(&cold).remove(0);
    let first = packs(&cold);
    let first = packs(&cold);
    let first = packs(&cold);
    let first = packs(&cold);
    let first = packs(&in_modules(at, || recorded("Nat", &before, &[])));
    let first = packs(&recorded("M", SUMS, &[]));
    let first = packs(&recorded("M", text, &[])).remove(0);
    let first = recorded("M", text, &[]);
    let first = said("badA");
    let first = text("n", "no", "n", "");
    let first_names: Vec<String> = (through.0.submitted.iter())
    let first_run = run(None);
    let flat = recorded("Other", &other, &slices(&handed));
    let foreign = other.name(&nm("y"), Span::new(s, s + 1)).expect("a name");
    let forged = with_record_rewritten(&good, "h", &|r| {
    let forgeries: [(&str, Forgery<'_>); 6] = [
    let found = named.into_iter().filter_map(|line| {
    let found = super::internal::in_modules(modules).into_iter();
    let found = |d: &crate::session::DeclReport| {
    let from = RecordFrom::CacheDirectory;
    let from = RecordFrom::CacheDirectory;
    let from_of = |r: &RecordUse| match r {
    let from_records = run();
    let g = &fin.globals;
    let globals =
    let globals = vec![crate::scope::Import::lent(&nm("a"), g, None)];
    let go = names.name(&nm("go"), at).expect("a name");
    let goal = out.reports[0].goals[0].goal.as_ref().expect("a type");
    let goal = |[of_the_type, of_the_body]: [&str; 2],
    let goal = |[own, leaf, lent]: [&str; 3], earlier: &[&[u8]]| {
    let good = packs(&recorded("M", text, &[])).remove(0);
    let good = packs(&scratch).remove(0);
    let good = packs(&scratch).remove(0);
    let good = packs(&scratch).remove(0);
    let got: Vec<(&str, &str)> = keys.iter().map(|(n, k)| (n.as_str(), k.as_str())).collect();
    let got: Vec<(&str, &str)> = keys.iter().map(|(n, k)| (n.as_str(), k.as_str())).collect();
    let got: Vec<(&str, &str)> = keys.iter().map(|(n, k)| (n.as_str(), k.as_str())).collect();
    let groups = both_sessions(
    let groups = both_sessions(
    let groups = both_sessions(TEXT, Some(outside));
    let groups = both_sessions(TEXT, Some(sign));
    let h = p.unfolding_help.as_deref().expect("help");
    let handed = packs(&cold);
    let handed = packs(&first);
    let handed = packs(&first);
    let handed = packs(&in_modules(at, || recorded("Nat", &text, &[])));
    let head = "data N : Type 0 where\n  z : N\n  s : N → N\n\ndata Tr : N → Type 0 where\n  st : {b : N} → Tr (s b) → Tr b\n\n\
    let head = g.global(both, place("j"));
    let head_parts = vec![at];
    let held = on_trust(&run);
    let helped = run(None);
    let here = |g: G<'_>| g.global(b, at);
    let hex = |s: String| antt_text::hash::Sha256::digest(s.as_bytes()).to_hex();
    let hole = g.hole(None, None, at);
    let holed = "abbrev h : Type 1\nh = ?\n";
    let holed = "abbrev h : Type 1\nh = ?\n\nabbrev b : Type 1\nb = h\n\nabbrev c : Type 1\nc = b\n\nabbrev free : Type 1\nfree = Type 0\n\nabbrev d : Type 1\nd = c\n";
    let holed = (fin.report.decls.iter()).filter(|d| d.status == Status::HasHoles);
    let holed = driven(
    let holed = holed.expect("drives").0;
    let holes = |f: &Finished| -> Vec<(String, Vec<String>)> {
    let id = entry.imports()[0].1.as_ref().expect("lib.Low").named("Id")[0].global;
    let id = |name: &str| entry.named("L", &nm(name))[0].global;
    let id = |name: &str| entry.named("M", &nm(name))[0].global;
    let imports = match imports {
    let inner = header.module_header(vec![Bind::Named { name, kind, ty }], at);
    let inner = inner.where_function(go, ty).expect("closes");
    let installed = packs(&again);
    let installed = |of: &[(String, bool)]| -> Vec<String> {
    let installed = || RecordUse::Installed { from };
    let it = |g: G<'_>| g.global(alone, at);
    let item = GuestBrings::Item { rename: None };
    let item = GuestBrings::Item { rename: None };
    let joined = format!("abbrev pub Below : Type 1\nBelow = Type 0\n\n{data}");
    let k: Vec<&RecordUse> = (fin.report.decls.iter())
    let k_from = |group: &str| {
    let k_twice = |earlier: &[&[u8]]| -> Vec<(RecordUse, &'static str)> {
    let kept = packs(&plain);
    let kept = packs(&run(true, &[]));
    let kept = packs(&unhelped);
    let key = crate::records::RecordKey([0; 32]);
    let key_of = |text: &str, name: &str| -> String {
    let keys = [FromTheStart(0), FromTheStart(1), FromTheEnd(0)].map(wanting);
    let keys = keys_of(
    let keys = keys_of(
    let keys = keys_of("data ℕ : Type 0 where\n  zero : ℕ\n\nh : ℕ\nh = ?q\n");
    let keys = keys_of(KEYED);
    let label = names.name(&nm("o"), place("o")).expect("a name");
    let last = Built::from_scoper(last.expect("the file has groups"), driver.entry.identity());
    let late = recorded("M", text, &[&other, &misbound]);
    let late = with_holes(text, &[&forged]);
    let leaf = |x: &str| GuestUse::new(vec![nm("M"), nm(x)], false, item.clone());
    let leaf = |x: &str| GuestUse::new(vec![nm("M"), nm(x)], false, item.clone());
    let leaves = [cst.uses(), cst.uses_in_the_body()].concat();
    let left = (path.file_stem()).is_some_and(|it| it.to_string_lossy().starts_with("AFormAtA"));
    let lent = [
    let lent = id("S");
    let lent = |x: &str, g| crate::scope::Import::lent(&nm(x), g, None);
    let lent = |x: &str, g| crate::scope::Import::lent(&nm(x), g, None);
    let lent: Vec<bool> = (types.map(|it| format!("{:?}", it.ty).contains("U.k"))).collect();
    let lent_too = GuestScope { globals, ..scope };
    let lib = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib/src");
    let lib = || {
    let line =
    let line = [ImportLine {
    let line = [ImportLine {
    let line = [ImportLine {
    let line = [ImportLine {
    let line = [ImportLine {
    let line = ImportLine {
    let line = |d: &crate::session::DeclReport| {
    let line = |d: &crate::session::DeclReport| {
    let line = |d: &crate::session::DeclReport| {
    let line = |i: &crate::scope::Import| (i.spelling.clone(), i.fixity.map(|f| f.level));
    let lines = [
    let lines = ["lib.A", "lib.A.B"].map(|module| ImportLine {
    let lines = [ImportLine {
    let lines = [ImportLine {
    let lines = [ImportLine {
    let lines = [ImportLine {
    let lines = [ImportLine {
    let lines = [ImportLine {
    let lines = [ImportLine::new("L", Span::default())];
    let lines = [ImportLine::new("L", Span::default())];
    let lines = [ImportLine::new("L", Span::default())];
    let lines = [ImportLine::new("L", Span::default())];
    let lines = [ImportLine::new("lib.Low", Span::default())];
    let lines = [ImportLine::new("lib.Low", Span::default())];
    let lines = [ImportLine::new("lib.Low", Span::default())];
    let lines = [ImportLine::new("lib.Low", Span::default())];
    let lines = [ImportLine::new("M", Span::default())];
    let lines = [ImportLine::new("M", Span::default())];
    let lines = [ImportLine::new("M", Span::default())];
    let lines: Vec<String> = antt_terms::with_large_stack(|stack| {
    let list = (entry.term(&mut names, &mut g, place("c"), &scope)).expect("a member");
    let listed = built.scoped().opened.iter().map(|o| o.name.as_str());
    let listed = GuestScope {
    let lone = (NAT.split("abbrev two :").next()).expect("the text before `two`");
    let lone = (NAT.split("abbrev two :").next()).expect("the text before `two`");
    let longer = format!(
    let low = "abbrev pub K : Type 0 → Type 1\nK B = (U : Type 0) → U → B\n\n\
    let low = "pub data A : Type 0 where\n  a : A\n\npub data N : Type 0 where\n  zero : N\n  suc : N → N\n\nabbrev pub S : N → Type 0\nS zero = A\nS (suc n) = A\n\npub s : (m : N) → S m\ns zero = a\ns (suc n) = a\n\npub c : A\nc = a\n\npub both : {F : N → Type 0} → F zero → ((n : N) → F n) → A\nboth t f = a\n";
    let low = "pub data A : Type 0 where\n\npub K : Type 0 → Type 0\nK B = B\n\npub both : K A → K A → A\nunfolding K\nboth x y = x\n";
    let low = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\npub data P : N → N → Type 0 where\n\nunfoldable pub a : N\na = z\n\npub g : N\ng = z\n\ninfixl 6 ◌+◌\npub ◌+◌ : N → N → N\nm + n = m\n\ninfixl 5 ◌by◌\npub ◌by◌ : N → N → N\nm by n = m\n";
    let low = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\npub data P : N → Type 0 where\n\nabbrev pub Endo : Type 0\nEndo = N → N\n\npub g : N → N\ng n = n\n\npub takes : (n : N) → P n → N\ntakes n p = n\n";
    let low = "pub data N : Type 0 where\n  z : N\n\npub data P (A : Type 0) : A → Type 0 where\n";
    let low = "pub data N : Type 0 where\n  z : N\n\npub drop : {A : Type 0} → A → N\ndrop x = z\n";
    let low = "pub data Unit : Type 0 where\n\npub data Id : Type 0 where\n\nabbrev pub J◌ : Id → Id\nJ◌ = λ x. x\n";
    let low = "pub record R : Type 1 where\n  pub f : Type 0\n\npub data D : Type 0 where\n";
    let low = "pub record R : Type 1 where\n  pub m : Type 0 × Type 0\n  pub up : record { k : Type 0 }\n  pub own : Type 0\n\npub data D : Type 0 where\n\npub d : R\nd = record { m = (D, D); up = record { k = D }; own = D }\n";
    let low = "pub value : Type 1\nvalue = Type 0\n\npub its-row : Type 1\nits-row = Type 0\n\npub data D : Type 0 where\n  row : D\n";
    let low = crate::build::Var::named(&mut names, &nm("Low"), Span::new(4, 7)).expect("a name");
    let low = std::sync::Arc::clone(entry.imports()[0].1.as_ref().expect("lib.Low"));
    let low = std::sync::Arc::clone(entry.imports()[0].1.as_ref().expect("lib.Low"));
    let made = entry.submit(&names, &g.data(d, Vec::new(), u).expect("closes"));
    let made = entry.submit(&names, &g.function(dz, ty).expect("closes"));
    let made = entry.submit(&names, &g.function(w, ty).expect("closes"));
    let made = entry.submit(&names, &g.ruleset(s, list).expect("closes"));
    let made = make_record(
    let made = name.ends_with(GENERATED);
    let made = names.generated(&nm("it"), "this test", at).expect("a name");
    let made = packs(&recorded("M", &abc, &[]));
    let map = || (files.iter().map(|(n, s)| (n.to_string(), s.to_string()))).collect();
    let minted = (entry.submit(&names, &g.data(d, Vec::new(), sort).expect("closes"))).minted;
    let misbound = with_rows_rewritten(&first, "A", &|rows| rows.replace("M.A", "M.absent"));
    let misbound = with_rows_rewritten(&first, "k", &|rows| rows.replace("M.k", "M.absent"));
    let misbound = with_rows_rewritten(&first, "w", &|rows| rows.replace("M.w", "M.absent"));
    let misbound = with_rows_rewritten(&good, "one", &|rows| rows.replace("M.one", "M.absent"));
    let misbound = with_rows_rewritten(&good, "R", &|rows| rows.replace("M.R.g", "M.R.absent"));
    let modules = std::iter::once(&finished.report).chain(&finished.imported);
    let modules = |f: &Finished| -> Vec<(String, usize, usize)> {
    let moved = format!("abbrev front : Type 1\nfront = Type 0\n\n{text}");
    let mut a = builder.group(&[], &[]);
    let mut a = builder.group(&[], &[]);
    let mut a = entry.builder().group(&[], &[]);
    let mut admitted = |name: &str, term: &str| {
    let mut again = Again(
    let mut all: Vec<_> = (pack.records().iter())
    let mut alone = scope.clone();
    let mut b = builder.group(&[], &[]);
    let mut b = builder.group(&[], &[]);
    let mut behind_another_name = of("R", "globals")[..1].to_vec();
    let mut both = Both {
    let mut builder = entry.builder();
    let mut builder = entry.builder();
    let mut builder = entry.builder();
    let mut builder = entry.builder();
    let mut builder = entry.builder();
    let mut builder = entry.builder();
    let mut builder = entry.builder();
    let mut builder = entry.builder();
    let mut builder = entry.builder();
    let mut built = built.report.decls.iter().flat_map(|d| &d.auxiliary);
    let mut c = builder.group(&[], &[]);
    let mut d = builder.group(&[], &[]);
    let mut defs = Vec::from_iter(g.defs().iter().flatten());
    let mut driver = Driver {
    let mut dropped = builder.group(&[], &[]);
    let mut e = builder.group(&[], &[]);
    let mut entry =
    let mut entry =
    let mut entry =
    let mut entry =
    let mut entry =
    let mut entry =
    let mut entry =
    let mut entry =
    let mut entry =
    let mut entry =
    let mut entry =
    let mut entry =
    let mut entry =
    let mut entry =
    let mut entry =
    let mut entry =
    let mut entry =
    let mut entry =
    let mut entry =
    let mut entry =
    let mut entry =
    let mut entry =
    let mut entry = Entry::open(
    let mut entry = Entry::open(
    let mut entry = Entry::open(
    let mut entry = Entry::open(
    let mut entry = Entry::open(
    let mut entry = Entry::open("app.Host", &[], &mut resolve, opts).expect("opens");
    let mut entry = Entry::open("First", &lines, &mut resolve, opts).expect("opens");
    let mut entry = Entry::open("Host", &lines, &mut resolve, opts).expect("opens");
    let mut entry = Entry::open("Host", &lines, &mut resolve, opts).expect("opens");
    let mut entry = entry;
    let mut field_first = vec![misread[1].clone(), misread[0].clone()];
    let mut forged = pack.emptied();
    let mut g = b.group(&[], &[&block]);
    let mut g = b.group(&[], &[&block]);
    let mut g = b.group(&[], &[&block]);
    let mut g = b.group(&[], &[&block]);
    let mut g = builder.group(&[], &[&block]);
    let mut g = builder.group(&[], &[&block]);
    let mut g = builder.group(&[], &[]);
    let mut g = builder.group(&[], &[]);
    let mut g = builder.group(&[], &[]);
    let mut g = builder.group(&[], &[]);
    let mut g = builder.group(&[], &[]);
    let mut g = builder.group(&[], &[]);
    let mut g = builder.group(&[], &[]);
    let mut g = builder.group(&[], &[]);
    let mut g = builder.group(&[], &[]);
    let mut g = builder.group(&[], &[]);
    let mut g = builder.group(&[], &[]);
    let mut g = builder.group(&[], &[]);
    let mut g = builder.group(&[], &[]);
    let mut g = builder.group(&[], &[]);
    let mut g = builder.group(&[], &[]);
    let mut g = builder.group(&[], none);
    let mut g = builder.group(&[], none);
    let mut g = builder.group(&[a, b], &blocks.each_ref());
    let mut g = entry.builder().group(&[], &[]);
    let mut g = entry.builder().group(&[], &[]);
    let mut header = b.module_group(&[]);
    let mut header = builder.module_group(&[]);
    let mut header = builder.module_group(&[]);
    let mut header = builder.module_group(&[]);
    let mut header = builder.module_group(&[]);
    let mut header = builder.module_group(&[]);
    let mut header = builder.module_group(&[]);
    let mut header = builder.module_group(&[]);
    let mut header = builder.module_group(&[b]);
    let mut hit = 0;
    let mut lib = MemoryModules(
    let mut lib = MemoryModules(
    let mut lib = MemoryModules([("L".to_string(), text.to_string())].into_iter().collect());
    let mut lib = MemoryModules([("L".to_string(), text.to_string())].into_iter().collect());
    let mut lib = MemoryModules([("Lib.Nat".to_string(), nat)].into_iter().collect());
    let mut lines = String::from_iter(cst.mods().iter().map(|it| format!("mod {}\n", text(it.0))));
    let mut modules = MemoryModules(
    let mut modules = MemoryModules([("M".to_string(), text.to_string())].into_iter().collect());
    let mut modules = MemoryModules([("M".to_string(), text.to_string())].into_iter().collect());
    let mut modules = MemoryModules([("M".to_string(), text.to_string())].into_iter().collect());
    let mut names = NameTable::from_toks(Toks::new(src, &toks));
    let mut names = NameTable::unbranded(&src);
    let mut names = NameTable::unbranded(src);
    let mut names = NameTable::unbranded(src);
    let mut names = NameTable::unbranded(src);
    let mut names = NameTable::unbranded(src);
    let mut names = NameTable::unbranded(src);
    let mut names = NameTable::unbranded(src);
    let mut names = NameTable::unbranded(src);
    let mut names = NameTable::unbranded(src);
    let mut names = NameTable::unbranded(src);
    let mut names = NameTable::unbranded(src);
    let mut names = NameTable::unbranded(src);
    let mut nth = 0;
    let mut other = NameTable::unbranded(other_src);
    let mut pats = Vec::new();
    let mut read = |g: &mut _, word| entry.term(&mut names, g, place(word), &scope);
    let mut read = |name: &str, term: &str, scope: &GuestScope<'static>| {
    let mut read = |term| {
    let mut resolve = MemoryModules([("L".to_string(), low.to_string())].into_iter().collect());
    let mut resolve = MemoryModules([("L".to_string(), low.to_string())].into_iter().collect());
    let mut resolve = MemoryModules([("L".to_string(), low.to_string())].into_iter().collect());
    let mut resolve = MemoryModules([("L".to_string(), low.to_string())].into_iter().collect());
    let mut resolve = MemoryModules(Default::default());
    let mut resolve = MemoryModules(Default::default());
    let mut resolve = MemoryModules(files.into_iter().collect());
    let mut resolve = MemoryModules(files.into_iter().collect());
    let mut resolve = MemoryModules(files.into_iter().collect());
    let mut resolve = MemoryModules(files.into_iter().collect());
    let mut resolve = MemoryModules(files.into_iter().collect());
    let mut resolve = MemoryModules(files.into_iter().collect());
    let mut resolve = MemoryModules(files.into_iter().collect());
    let mut resolve = MemoryModules(map());
    let mut scope = GuestScope {
    let mut scope = GuestScope {
    let mut scope = GuestScope {
    let mut scope = GuestScope {
    let mut table = entry.scope_table().clone();
    let mut table = entry.scope_table().clone();
    let mut table = GlobalTable::default();
    let mut table = GlobalTable::default();
    let mut table = real.scope_table().clone();
    let mut term = || (entry.term(&mut names, &mut g, Span::new(2, 8), &scope)).expect("read");
    let mut through = Through(
    let mut through = Through(
    let mut toks = crate::layout::layout(src, raw).ok()?;
    let mut told = |name: &str, ty: &str, body: &str| {
    let mut told = |name: &str, ty: (&str, &str), body: &str| {
    let mut unused = builder.group(&[], &[]);
    let mut with_a_hole = builder.group(&[], &[]);
    let mut wrong = Vec::new();
    let n = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";
    let n = g.ast.len() as u32;
    let name = names.given(&nm("f"), "the host", at).expect("a name");
    let name = names.name(&nm("a"), at).expect("a name");
    let name = names.name(&nm("a"), place("a")).expect("a name");
    let name = names.name(&nm("c"), at).expect("a name");
    let name = names.name(&nm("d"), at).expect("a name");
    let name = names.name(&nm("e"), at).expect("a name");
    let name = names.name(&nm("f"), at).expect("a name");
    let name = names.name(&nm("f"), Span::new(0, 1)).expect("a name");
    let name = names.name(&nm("j"), place("j")).expect("a name");
    let name = names.name(&nm("p"), place("p")).expect("a name");
    let name = Var::given(&mut names, &nm("n"), "host", at).expect("a name");
    let name = Var::named(&mut names, &nm("A"), at).expect("a name");
    let name_of = |g: GlobalId| -> std::sync::Arc<str> {
    let named = crate::session::named_by_the_use_lines(&lines, &toks, &cst, module, modules, stack);
    let named = GuestScope {
    let named = |name: &str| Some(crate::ast::ImplicitBinder::in_braces(name));
    let named = |near: &str, far: &str| -> Vec<(String, Vec<String>)> {
    let named_always = GuestScope {
    let named_and_listed = GuestScope {
    let names = names;
    let names = NameTable::from_toks(Toks::new(NAT, &toks));
    let names = NameTable::from_toks(Toks::new(src, &toks));
    let names = NameTable::from_toks(Toks::new(src, &toks));
    let names = NameTable::from_toks(Toks::new(text, &toks));
    let names = NameTable::unbranded(src);
    let names = NameTable::unbranded(src);
    let names = Vec::from_iter(said.iter().map(|it| &*it.0));
    let names = |list: &[crate::session::RestedOn]| -> Vec<String> {
    let names: Vec<String> = said(&cold).into_iter().map(|(n, _)| n).collect();
    let nat = (NAT.split("abbrev bad :").next().unwrap())
    let nat = (NAT.split("abbrev bad :").next().unwrap())
    let nest = |open: &str, inner: &str, close: &str| nest_to(50_000, open, inner, close);
    let nest_to = |deep: usize, open: &str, inner: &str, close: &str| {
    let next = recorded("M", text, &slices(&packs(&run)));
    let next = recorded("M", text, &slices(&packs(&run)));
    let no_candidate: fn(&mut Scoped) = |g| {
    let none: &[&crate::build::Module<'static>] = &[];
    let note = |word: &str| {
    let noted = |f: &Finished| {
    let notes = hosts_declaration!(
    let notes = hosts_declaration!(
    let notes = |s: &crate::session::entry::Submitted<'_>| {
    let nothing = entry.mean_nothing(&mut names, at, &scope, &spellings);
    let numbered = |a: &crate::session::AuxReport| antt_text::names::numbered_by_antt(&a.name);
    let o = Var::of(&names, label);
    let of = |fin: &Finished, name: &str| {
    let of = |m: &str, d: &str| vec![(m.to_string(), d.to_string())];
    let of = |module: &str, name: &str| (format!("{module}.{name}"), Some(module.to_string()));
    let of = |n: &str| {
    let of = |name: &str, list: &str| -> Vec<Value> {
    let of_a_line = |t: &TokIx| (leaves.iter()).any(|it| it.path == *t || it.groups.contains(t));
    let of_plain = |n: &str| {
    let of_r: Vec<String> = (on_trust(&run).into_iter())
    let of_x = "record { entry : record { now : Type 0 × Type 0 }; old : Type 0 }";
    let one = &run.report.group_records[0];
    let one = format!("{FILE_N}\n{FILE_B}\nabbrev uses : ℕ\nuses = add (suc zero) zero\n");
    let opened = |module: &str, line: &str| {
    let operators = |n: usize| {
    let opts = CheckOptions {
    let opts = CheckOptions {
    let opts = CheckOptions {
    let opts = CheckOptions {
    let opts = CheckOptions {
    let opts = CheckOptions {
    let opts = CheckOptions::on(UNLIMITED);
    let opts = CheckOptions::on(UNLIMITED);
    let opts = |allow_holes| CheckOptions {
    let other = format!("{FILE_B}\n{FILE_N}\nabbrev flips : 𝔹\nflips = not tt\n");
    let other = format!("{n}{b}{a}{c}");
    let other = packs(&recorded("N", "abbrev z : Type 1\nz = Type 0\n", &[])).remove(0);
    let out = driver.entry.submit(&names, &last);
    let out = entry.submit(&names, &g.function(made, ty).expect("closes"));
    let out = entry.submit(&names, &g.function(name, ty).expect("closes"));
    let out = entry.submit(&names, &g.function(name, ty).expect("closes"));
    let out = entry.submit(&names, &g.function(name, ty).expect("closes"));
    let out = entry.submit(&names, &g.function(name, ty).expect("closes"));
    let out = entry.submit(&names, &g.function(name, ty).expect("closes"));
    let out = entry.submit(&names, &g.function(name, ty).expect("closes"));
    let out = entry.submit(&names, &g.function(name, ty).expect("closes"));
    let out = entry.submit(&names, &with_a_hole.function(name, ty).expect("closes"));
    let out = entry.submit_refused(
    let out = entry.submit_refused(
    let out = entry.submit_refused(
    let out = entry.submit_refused(&names, &[], err);
    let outer = builder.module_group(&[a]).module_header(Vec::new(), at);
    let outside = fin.exports.outside();
    let outside = |g: G<'_>| {
    let over = Var::named(&mut names, &nm("g"), place("g")).expect("a name");
    let over = |l| level_over(l, declared, text);
    let over = |ty| {
    let own = ["e", "d"].map(|it| {
    let own = |g: G<'_>| g.global(e, at);
    let owner = |declaration: &str| -> (String, Option<String>) {
    let owner = |name: &str| -> (String, Option<String>) {
    let p = (fin.report.decls.iter().find(|d| d.name == "p")).expect("a report");
    let p = fin
    let param = Bind::Named {
    let param = Bind::Named {
    let param = Bind::Named {
    let params = [
    let params = [(t, "Type 0"), (b, "R")].map(|(name, ty)| Bind::Named {
    let params = [t, u].map(|name| Bind::Named {
    let params = params.map(|(name, ty)| Bind::Named {
    let parts_of = Let {
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
    let place = |it: &str| {
    let place = |word: &str| {
    let place = |word: &str| {
    let place = |word: &str| {
    let place = |word: &str| {
    let place = |word: &str| {
    let place = |word: &str| {
    let place = |word: &str| {
    let place = |word: &str| {
    let place = |word: &str| {
    let place = |word: &str| {
    let place = |word: &str| {
    let place = |word: &str| {
    let place = |word: &str| {
    let place = |word: &str| {
    let place = |word: &str| {
    let place = |x: &str| {
    let place = |x: &str| {
    let plain = in_modules(at, || run(holed, &slices(&handed), false));
    let plain = run(None, &[]);
    let pool = super::build::TICKETS.take();
    let prefix = |opts| {
    let prelude = std::sync::Arc::new(entry.prelude().clone());
    let prelude = std::sync::Arc::new(entry.prelude().clone());
    let prelude = std::sync::Arc::new(real.prelude().clone());
    let probe = "{! assumption !}";
    let r = f();
    let ran = driven(
    let ran = driven(&module, src, None, &mut *modules, None, builder, opts, None);
    let ran = driven(module, src, None, modules, None, builder, opts, None);
    let raw = crate::token::lex(NAT).expect("lexes");
    let raw = crate::token::lex(src).expect("lexes");
    let raw = crate::token::lex(src).expect("lexes");
    let raw = crate::token::lex(src).ok()?;
    let raw = crate::token::lex(text).expect("lexes");
    let read = [Span::new(0, bar), Span::new(bar + 1, src.len())]
    let read = entry.term(&mut names, &mut builder.group(&[], &[]), at, &lent_too);
    let read_off: Vec<ImportLine>;
    let real = Entry::open(
    let rebuilding = || Some(stack);
    let rebuilt = driver.rebuilt;
    let record = entry.submit(&names, &record).minted[0].1;
    let record = g.record(given!("R"), Vec::new(), sort).expect("closes");
    let recorded = |fault: Option<&str>| -> Vec<String> {
    let records = &run.records[0];
    let records = &run.records[0];
    let records = Some(crate::session::entry::Records { earlier });
    let records = Some(crate::session::entry::Records { earlier });
    let RecordUse::NotInstalled {
    let refused =
    let refused = (entry.term(&mut names, &mut g, at, &GuestScope::default()))
    let refused = (entry.term(&mut names, &mut g, at, &GuestScope::default()))
    let refused = (entry.term(&mut names, &mut g, at, &taken)).expect_err("as before");
    let refused = (refused.into_iter().zip(0..))
    let refused = [
    let refused = entry.term(&mut names, &mut g, place("λ {w}. assumption"), &listed);
    let refused = MODULES_REFUSED.take();
    let refused = out.refused.expect("the front end is told of its bug");
    let refused = out.refused.expect("told").message.finding();
    let refused = said("n", taken, false);
    let refused = |it: &crate::session::entry::Finished| {
    let refused = |name: &str| {
    let report = crate::session::trust_but_for_idle_axioms(&fin.globals);
    let report = crate::session::trust_but_for_idle_axioms(&trusted.globals);
    let report = crate::session::trust_but_for_idle_axioms(&warm.globals);
    let reportless = with_record_rewritten(&good, "one", &|r| {
    let restrictions = |n: usize| {
    let room = antt_terms::syntax::ArenaCapacity::for_this_process().nodes;
    let row = Var::generated(&mut names, &nm("U"), "the host", at).expect("a name");
    let rowless = with_rows_rewritten(&first, "A", &|rows| {
    let rowless = with_rows_rewritten(&good, "one", &|rows| {
    let rows = c.table.entered_since(nothing.table.mark());
    let rows = |f: &Finished| -> Vec<(String, Status, bool, Vec<String>)> {
    let run = in_modules(at, || recorded("Nat", &after, &slices(&first)));
    let run = recorded("M", &edited, &slices(&first));
    let run = recorded("M", &longer, &slices(&first));
    let run = recorded("M", text, &[&misbound]);
    let run = recorded("M", text, &[&misbound]);
    let run = recorded("M", text, &[&misbound]);
    let run = recorded("M", text, &[&reportless]);
    let run = recorded("M", text, &[&rowless]);
    let run = |builder: Option<antt_terms::StackBudget>| {
    let run = |builder| run_with(false, builder, None);
    let run = |cache: &str, fault: &str| -> Vec<(String, bool)> {
    let run = |declaration: Option<&str>| {
    let run = |earlier: &[&[u8]]| {
    let run = |marked: bool, earlier: &[&[u8]]| {
    let run = |module: &str, name: &str| {
    let run = |spoil: Spoil, earlier: &[&[u8]]| {
    let run = |spoil: Spoil| {
    let run = |src: &str, earlier: &[&[u8]], allow_holes: bool| {
    let run = |unhelped: bool, earlier: &[&[u8]]| {
    let run = |unhelped: bool, earlier: &[&[u8]]| {
    let run = || {
    let run = || {
    let run_with = |allow_holes: bool,
    let s = other_src.find("y").unwrap();
    let said = of(&scope, "y").sentence().unwrap();
    let said = out.reports[0].errors[0].message.to_string();
    let said = out.reports[0].errors[0].message.to_string();
    let said = out.reports[0].errors[0].words();
    let said = refused(&marked);
    let said = refused.expect_err("refused").message.to_string();
    let said = said(&[("B", "mid.Second"), ("C", "one.Third")]);
    let said = |fin: &Finished| -> Vec<(String, RecordUse)> {
    let said = |fin: &Finished| {
    let said = |i: usize| (so_far[i].0.as_str(), so_far[i].1.as_str());
    let said = |name: &str| {
    let said = |second: &'static [(&'static str, &'static str)]| {
    let said = |text: &'static str, leaf: &str, nested: bool| {
    let scope = crate::session::entry::GuestScope {
    let scope = GuestScope {
    let scope = GuestScope {
    let scope = GuestScope {
    let scope = GuestScope {
    let scope = GuestScope::default();
    let scope = GuestScope::default();
    let scope = GuestScope::default();
    let scope = GuestScope::default();
    let scope = GuestScope::default();
    let scope = recorded(
    let scope = |lends: bool| GuestScope {
    let scope = |name: &str| GuestScope {
    let scoped_exports;
    let scratch = in_modules(&[("B", "A")], || recorded("A.B", &joined, &[]));
    let scratch = in_modules(&[("ℕ", "Nat"), ("flips", "Other")], || {
    let scratch = in_modules(at, || recorded("N", &other, &[]));
    let scratch = in_modules(at, || recorded("Nat", &after, &[]));
    let scratch = recorded("M", &bac, &[]);
    let scratch = recorded("M", &edited, &[]);
    let scratch = recorded("M", &moved, &[]);
    let scratch = recorded("M", text, &[]);
    let scratch = recorded("M", text, &[]);
    let scratch = recorded("M", text, &[]);
    let scratch = run(&[]);
    let scratch = with_holes(text, &[]);
    let second = in_modules(&[("ℕ", "Nat"), ("flips", "Other")], || {
    let second = packs(&run);
    let second = said("badB");
    let seen = |fin: &crate::session::entry::Finished| {
    let session = &through.0;
    let set = (fin.report.decls.iter().find(|d| d.name == "S")).expect("S is reported");
    let sized = antt_terms::syntax::ArenaCapacity::with_nodes(1 << 16);
    let small = antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED)
    let so_far = INSTALLED_SO_FAR.take().expect("set above");
    let Some((plain, _, _, _)) = first_run else {
    let spellings = [nm("a"), nm("free")];
    let spellings = |f: &Finished| -> Vec<String> {
    let spoil = Some(("p", unfold_the_last_mentioned as fn(&mut Scoped)));
    let spoil: fn(&mut Scoped) = |g| {
    let spoil: fn(&mut Scoped) = |g| {
    let spoil: Spoil = Some(("p", |g| g.sealing.no_help = true));
    let spoiling = |text: &str, earlier: Option<&[&[u8]]>, spoil: Spoil| {
    let src =
    let src =
    let src = "a b c d e f g h k|T R S|T.no.way.0|N.row|N.row.deep.1|(λ (N : Type 0). N.row) T|T.row|T.row.in.0|U.row|(λ (T : Type 0). T.row) T|T.other|Type 0 → Type 0 → Type 0 × Type 0 → Type 0";
    let src = "a b c d e f g h|A.k A → A|Type 0 × Type 0|Type 0|U.row.0 → A|A.tr → A|λ x. x|λ U. U|λ A. A|λ x. ?|B → B × B|K U.row.0 → A|λ x. x.0|R U.row.0 → A";
    let src = "a b c d e f x y|Type 1|Type 0|let T : ?12 = Type 1 in T|let U : ?13 = Type 0 in U|let R : ?14 = Type 1 in R|let Q : ?15 = Type 0 in Q";
    let src = "a b c d e w v|Type 1|let T : ?12 = Type 0 in T|let U : ?13 = Type 0 in U|Type 0|let X : ?14 = Type 0 in X|let Y : ?15 = Type 0 in Y|let Z : ?16 = Type 0 in Z|let S : ?17 = Type 0 in S";
    let src = "a b c d e|R|(T).f → (T).f|λ x. ?";
    let src = "a b|Type 1|let T : ?12 = Type 0 in T";
    let src = "abbrev broken : Oops\nbroken = nope\n\nabbrev uses : Oops\nuses = broken\n";
    let src = "abbrev h : Type 1\nh = ?\n\nabbrev near : Type 1\nnear = h\n\nabbrev far : Type 1\nfar = h\n\nabbrev last : Type 1\nlast = Type 0\n";
    let src = "abbrev x : Nope\n";
    let src = "axiom a : Unit {0}\n\naxiom b : Unit {0}\n";
    let src = "a|let U : ?12 = Type 1 in U|let T : ?12 = Type 0 in T";
    let src = "a|T.row → T|λ x. x|D.row|D.other|T.ty.row|T.con|Unit.x|Unit {0}|Prim.Unit {0}";
    let src = "a|Type 1|let T : (?12).carrier = Type 0 in T";
    let src = "a|Type 1|let T : ?12 = Type 0 in T|Type 0";
    let src = "A|Type a|Type b|A → A";
    let src = "data A : Type 0 where\n  a : A\n\nabbrev badA : A\nbadA = A\n\n\
    let src = "data A : Type 0 where\n  a : A\n\ninstance it : A\nit = a\n\nf : ⦃x : A⦄ → A\nf = a\n\n\
    let src = "data A : Type 0 where\n  a : A\n\npub data O : Type 0 where\n  o : O\n\n\
    let src = "data D : Type 0 where\n  c : (D → D) → D\n\ndata E : Type 0 where\n  e : E\n\nabbrev k : E\nk = e\n\ndata F : Type 0 where\n  c : F\n\nabbrev u : F\nu = c\n";
    let src = "data N : Type 0 where\n  z : N\n  s : N → N\n\naxiom P : N → Type 0\naxiom f : N → N\n\nabbrev pick : N → N → N\npick n z = f n\npick n (s k) = k\n\np : (n m : N) → Path N (f n) n → P m → P (pick n m)\np n m e x = rw e x\n";
    let src = "data N : Type 0 where\n  z : N\n\nabbrev Path : N → N → Type 0\nPath a b = (i : 𝕀) → N [ i = 0 ↦ a | i = 1 ↦ b ]\n\none : N\none = z\n\np : Path one z\np = search\n";
    let src = "data N : Type 0 where\n  z : N\n\ninfix 4 ◌≡◌\nabbrev ◌≡◌ : N → N → Type 0\na ≡ b = (i : 𝕀) → N [ i = 0 ↦ a | i = 1 ↦ b ]\n\naxiom Q : Type 0\naxiom P : N → Type 0\naxiom f : N → N\naxiom f-is : (a : N) → P a → f a ≡ z\n\nrecord R (a : N) : Type 0 where\n  one : Q\n  two : P (f a)\n\np : (a : N) → R a\np a = search (f-is)\n";
    let src = "data N : Type 0 where\n  z : N\n\nrecord L : Type 0 where\n  infixl 6 ◌∙◌\n  ◌∙◌ : N → N → N\n\n\
    let src = "data N : Type 0 where\n  zero : N\n\nabbrev unread : N\nunread = zero\n\n\
    let src = "data N : Type 0 where\n  zero : N\n\ndata T : Type 0 where\n  a b : T\n\n\
    let src = "data ℕ : Type 0 where\n  zero : ℕ\n\nabbrev one : ℕ\none = zero\n";
    let src = "f g h i j|U.k A → A|λ x. x|(U.k A → A) → A|λ y. y _";
    let src = "from L use t\n\naxiom own : Type 0\n\npub u : Type 0\nu = t\n";
    let src = "from L use ℕ, zero, P, mk, open-one as one\n\np : P one\np = mk zero\n";
    let src = "from L use ℕ, zero, P, one\n\np : P zero → P one\np h = assumption\n";
    let src = "from L use ℕ\n\np : Type 0\np = ℕ\n";
    let src = "from Lib.Nat use ℕ, add, two\n\nabbrev pub four : ℕ\nfour = add two two\n";
    let src = "from Lib.Nat use ℕ, add, two\n\nabbrev pub four : ℕ\nfour = add two two\n";
    let src = "from Lib.Nat use ℕ, zero, 𝔹, true\n\ndata Own : Type 0 where\n  own : Own\n\na : 𝔹\na = zero\n\nb : ℕ\nb = true\n\nc : ℕ\nc = own\n";
    let src = "f|Type 0";
    let src = "g a b c d e f h k m n p q r s t u v ; tag g.K ⦃c = assumption⦄ ; λ {w}. assumption ; {! assumption !} ; Over → N ; tag g.K ; g.c.tag ; g.run ; tag N ; tag (g.K) ⦃c = g.c⦄ ; λ {y}. tag g.K ; {y : N} → Id N (tag N) y ; twice ⦃c = at_n⦄ (g.c.tag) ; alone ; let w = D.set_by_fields in g.c.tag ;";
    let src = "let : Nope\n";
    let src = "lib.Low.two";
    let src = "o _ _ a b c d e f go ; C N → N ; N × N ; any N ; tag N ; tag Box ; C N ; C Box ; Box → Box → N ; Id N (tag N) z → N ; λ p. z ; N ;";
    let src = "Prim.Derive.Or ⊥ ⊥|Prim.Axiom.Lem";
    let src = "pub data A : Type 0 where\n  a : A\n\n\
    let src = "pub data A : Type 0 where\n  a : A\n\nabbrev h1 : A → A\nh1 mid = ?\n\n\
    let src = "pub data A : Type 0 where\n  a : A\n\npub data P : A → Type 0 where\n  p : (x : A) → P x\n\n\
    let src = "pub data ℕ : Type 0 where
    let src = "pub shut : Type 1\nshut = Type 0\n\nunfoldable pub clear : Type 1\nclear = Type 0\n";
    let src = "Q.B.x lib.A.B.x package.lib.A.B.x";
    let src = "unfold lib.Low.two in Type 0";
    let src = "λ (a, b) {x = y}. let c : (i : 𝕀) → A [ i = 0 ↦ a | ∀ j. j = 1 ↦ b ] = hcom 0 1 tt [ i = 0 ↦ j. a ] in \
    let src = format!(
    let src = format!(
    let src = format!("@|{}|", terms.map(|it| [it.0, it.1].join("|")).join("|"));
    let src = format!("p|{}", terms.join("|"));
    let src = format!("T b|Type 0|R|{}", written.collect::<Vec<_>>().join("|"));
    let src = format!("x T|{src}|P L.a package.L.g|?");
    let src = format!("{NAT}\nruleset S = (add, two)\n");
    let src = std::fs::read_to_string(&path).expect("readable");
    let src = terms.map(|it| it.0).join("|");
    let stale = |read, name: &str| RecordUse::NotInstalled {
    let status =
    let status = |name: &str| {
    let statuses = (finished.report.decls.iter()).map(|d| (less_its_hint(&d.name), d.status));
    let statuses: Vec<(&str, Status)> =
    let submitted = entry.submit(&names, &a);
    let submitted = entry.submit(&names, &g.function(f, ty).expect("closes"));
    let table = entry.imports()[0].1.as_ref().expect("lib.Low");
    let tail = "abbrev computes : Id ℕ (add (suc zero) zero) (suc zero)\ncomputes = refl\n\nabbrev apart : ℕ → ℕ\napart n = suc n\n";
    let taken =
    let taken = "lib.Low.{N, P, g as f}";
    let taken = GuestScope {
    let terms = [
    let terms = [
    let terms = ["(m : N) → U.s m → A", "λ m y. both c (λ n. s m)"];
    let text = "abbrev a : Type 1\na = Type 0\n\nabbrev b : Type 1\nb = Type 0\n";
    let text = "abbrev h : Type 1\nh = ?\n\nabbrev k : Type 1\nk = h\n";
    let text = "abbrev one : Type 1\none = Type 0\n\nabbrev uses : Type 1\nuses = one\n";
    let text = "axiom pub ax : Type 0\n\naxiom pub idle : Type 0\n\npub t : Type 0\nt = ax\n";
    let text = "data B : Type 0 where\n  t : B\n\nabbrev h : B\nh = ?\n\nabbrev k : B\nk = t\n";
    let text = "data B : Type 0 where\n  t : B\n\nabbrev k : B\nk = t\n";
    let text = "data B : Type 0 where\n  t : B\n\nabbrev k : B\nk = t\n\nabbrev y : B\ny = k\n";
    let text = "data B : Type 0 where\n  t : B\n\ndata C : Type 0 where\n  u : C\n\nabbrev A : Type 0\nA = B\n\nabbrev x : A\nx = t\n\nabbrev k : B\nk = t\n\nabbrev y : B\ny = k\n";
    let text = "data B : Type 0 where\n  t : B\n\nmutual\n  data E : Type 0 where\n    ez : E\n    es : O → E\n  data O : Type 0 where\n    os : E → O\n    ob : B → O\n\nabbrev mutual\n  evenE : E → B\n  evenE ez = t\n  evenE (es y) = oddO y\n  oddO : O → B\n  oddO (os x) = evenE x\n  oddO (ob b) = b\n";
    let text = "data B : Type 0 where\n  t : B\n\nrecord R : Type 0 where\n  f : B\n  g : B\n\nabbrev mk : R\nmk = record { f = t ; g = t }\n\nabbrev uses : B\nuses = mk.g\n\nabbrev via : B\nvia = R.g mk\n";
    let text = "data B : Type 0 where\n  t : B\n\nrecord R : Type 0 where\n  f : {a : B} → (b : B) → Id B a t → B\n\nabbrev k : B\nk = t\n\nabbrev g : Type 1\ng = Type 0\n\nabbrev w : R → B\nw r = r.f t refl\n";
    let text = "data B : Type 0 where\n  t : B\n\nrecord W : Type 0 where\n  f : B\n\nabbrev w : W\nw = record { f = t }\n\nopen w use f\n\nabbrev y : B\ny = f\n";
    let text = "data N : Type 0 where\n  z : N\n  s : N → N\n\n\
    let text = "data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev half : N → N\nhalf z = z\nhalf (s z) = z\nhalf (s (s n)) = s (half n)\n";
    let text = "data N : Type 0 where\n  z : N\n  s : N → N\n\ndata Is : N → Type 0 where\n\n\
    let text = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev idle : Type 1\nidle = Type 0\n\nℕ-isSet : IsSet ℕ\nunfolding idle\nℕ-isSet = hlevel\n";
    let text = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nrecord Pair : Type 0 where\n  fst : ℕ\n  snd : ℕ\n\nabbrev swap : Pair → Pair\nswap p = record { fst = p.snd; snd = p.fst }\n";
    let text = "data ℕ : Type 0 where\n  zero : ℕ\n\nmod _ (a : ℕ) where\n  abbrev one : ℕ\n  one = a\n\n  mod _ (a : ℕ) where\n    abbrev inner : ℕ\n    inner = a\n\nmod _ (b : Nope) where\n  abbrev two : ℕ\n  two = zero\n\nmod _ (c : ℕ) where\n  abbrev three : ℕ\n  three = c\n";
    let text = "let R : ?14 = Type 1 in R";
    let text = "let S : ?17 = Type 0 in S";
    let text = "let T : ?12 = Type 0 in T";
    let text = "let T : ?12 = Type 1 in T";
    let text = "pub data N : Type 0 where\n  z : N\n\npub record C (A : Type 0) : Type 0 where\n  pub tag : N\n\n\
    let text = "pub data N : Type 0 where\n  z : N\n\npub record C (A : Type 0) : Type 0 where\n  pub tag : N\n\n\
    let text = "pub data N : Type 0 where\n  z : N\n\npub record C : Type 0 where\n  pub tag : N\n\npub data P : N → Type 0 where\n\n\
    let text = "pub data ℕ : Type 0 where\n  zero : ℕ\n\npub data P : ℕ → Type 0 where\n  mk : (n : ℕ) → P n\n\nunfoldable pub one : ℕ\none = zero\n";
    let text = "pub data ℕ : Type 0 where\n  zero : ℕ\n\npub data P : ℕ → Type 0 where\n  mk : (n : ℕ) → P n\n\nunfoldable pub one : ℕ\none = zero\n";
    let text = "pub data ℕ : Type 0 where\n  zero : ℕ\n\npub data P : ℕ → Type 0 where\n  mk : (n : ℕ) → P n\n\nunfoldable pub open-one : ℕ\nopen-one = zero\n";
    let text = "pub record R (A : Type 0) (a : A) : Type 1 where\n  pub plain : A → A\n  pub mixed : {B : Type 0} → B → {C : Type 0} → C → A\n  pub found : ⦃b : A⦄ → A\n\n\
    let text = format!("{FILE_N}\n{FILE_B}");
    let text = format!("{FILE_N}\n{FILE_B}");
    let text = |f: &str, set: &str, lemma: &str, below: &str| {
    let text = |t: &str, first: &str| {
    let text = |t: TokIx| toks.text(src, t);
    let texts = [
    let toks = crate::layout::layout(NAT, raw).expect("lays out");
    let toks = crate::layout::layout(src, raw).expect("lays out");
    let toks = crate::layout::layout(src, raw).expect("lays out");
    let toks = crate::layout::layout(text, raw).expect("lays out");
    let toks = toks;
    let told = |fin: &Finished| {
    let told = |it: &(String, String)| it.1.contains("asked for no derived definitions");
    let trusted = in_modules(at, || recorded("Nat", &text, &slices(&handed)));
    let twice = entry.term(&mut names, &mut g, place("T.row"), &scope);
    let two = exports
    let ty = (entry.term(&mut names, &mut a, place("Type 1"), &scope)).expect("a type");
    let ty = (entry.term(&mut names, &mut a, place("Type 1"), &scope)).expect("a type");
    let ty = (entry.term(&mut names, &mut c, place("Type 1"), &scope)).expect("a type");
    let ty = (entry.term(&mut names, &mut d, place("Type 1"), &scope)).expect("a type");
    let ty = (entry.term(&mut names, &mut e, place("Type 1"), &scope)).expect("a type");
    let ty = (entry.term(&mut names, &mut g, place("Dz"), &scope)).expect("a type");
    let ty = (entry.term(&mut names, &mut header, place(text), &scope)).expect("a type");
    let ty = (entry.term(&mut names, &mut header, place(text), &scope)).expect("a type");
    let ty = entry.term(&mut names, &mut header, place(of_x), &GuestScope::default());
    let ty = header.universe(Level::num(0), at);
    let ty = inner.pi(over(its), cod, at);
    let types = out.reports[0].obligations.iter();
    let types: Vec<&str> = (d.goals[0].context.iter())
    let u = g.universe(Level::num(0), at);
    let under_less = prefix(CheckOptions::under(small));
    let unhelped = run(Some(("p", |g| g.sealing.no_help = true)));
    let upper_alone = GuestScope {
    let uses = (f.report.decls.iter().find(|d| d.name == "uses")).expect("uses");
    let v = helper!("v", "let Z : ?16 = Type 0 in Z");
    let value = Var::given(&mut names, &nm("X1"), "the host", at).expect("a name");
    let w = helper!("w", "let Y : ?15 = Type 0 in Y");
    let want = [
    let want = [
    let want = |n: &str| {
    let want: &[(&str, &str)] = &[
    let wanting = |place| {
    let warm = in_modules(&[("B", "A")], || recorded("A.B", &joined, &slices(&alone)));
    let warm = in_modules(&[("F", "B")], || recorded("A", src, &slices(&first)));
    let warm = in_modules(at, || recorded("N", &other, &slices(&handed)));
    let warm = in_modules(at, || recorded("Nat", &text, &slices(&packs(&cold))));
    let warm = in_modules(at, || run(holed, &slices(&handed), true));
    let warm = k_twice(&[&first]);
    let warm = recorded("M", &moved, &slices(&packs(&first)));
    let warm = recorded("M", NAT, &slices(&first));
    let warm = recorded("M", NAT, &slices(&first));
    let warm = recorded("M", text, &[&first]);
    let warm = recorded("M", text, &slices(&packs(&cold)));
    let warm = run();
    let why = declined(&run, "R");
    let why = p
    let why = unshipped.as_ref().expect_err("no extension ships it");
    let with_heads = CheckOptions {
    let with_one = "f|⦃x : C⦄ → P (tag ⦃c = x⦄)|λ ⦃x⦄. ?";
    let with_r = GuestScope {
    let words = &both[1].errors[0].message.finding();
    let words = again.errors[0].message.finding();
    let words = fin.report.decls.last().expect("reported").errors[0].words();
    let words = out.reports[0].errors[0].words().into_owned();
    let words = |s: &crate::session::entry::Submitted<'_>| {
    let written = "tag (g.K) ⦃c = g.c⦄";
    let written = cases.iter().map(|(ty, body, _)| format!("{ty}|{body}"));
    let x = names.name(&nm("x"), Span::new(7, 8)).expect("a name");
    let x = Var::named(&mut names, &nm("x"), place("x")).expect("a name");
    let x = Var::named(&mut names, &nm("x"), place("x")).expect("a name");
    let y = Var::named(&mut names, &nm("y"), place("y")).expect("a name");
    let y = Var::named(&mut names, &nm("y"), y_at).expect("a variable");
    lines.extend((dotted.chain(applied)).filter(|line| crate::parse_file(line, stack).is_ok()));
    m1 : M1
    m2 : M2
    macro_rules! given {
    macro_rules! goal {
    macro_rules! helper {
    macro_rules! shut {
    macro_rules! term {
    macro_rules! under_the_block {
    made: Vec<GlobalId>,
    match &d.unwrap_or_else(|| panic!("no report of {name}")).record {
    match &group.kind {
    match l {
    means: crate::session::entry::Lent<'t>,
    misread[1]["kind"]["field"] = json!(1);
    misread[1]["telescope"] = json!([null, null, "b", null]);
    module: &str,
    module: &str,
    module: &str,
    module: &str,
    module: &str,
    module: &str,
    modules: &mut crate::session::Resolve<'_>,
    modules: &mut crate::session::Resolve<'_>,
    modules: &mut crate::session::Resolve<'_>,
    modules: &mut crate::session::Resolve<'_>,
    modules: &mut crate::session::Resolve<'_>,
    modules: &mut crate::session::Resolve<'_>,
    MODULES_AT.set(&[]);
    MODULES_AT.set(at);
    modules_at: &'n [(&'n str, &'n str)],
    MODULES_REFUSED.set(Vec::new());
    MODULES_REFUSED.set(Vec::new());
    MODULES_REFUSED.set(Vec::new());
    n
    name: &str,
    names: &'n NameTable<'s, 'static>,
    names: &str,
    opts: CheckOptions,
    opts: CheckOptions,
    os : E → O
    os : E → O
    os : t → O
    packs.iter().map(Vec::as_slice).collect()
    panic!("the group has such a node");
    path: &std::path::Path,
    path: &std::path::Path,
    path: &std::path::Path,
    pub bound: Vec<PatternVariable>,
    pub by_likeness: bool,
    pub errors: Vec<(String, String)>,
    pub errors: Vec<String>,
    pub groups: (usize, usize),
    pub imported: Vec<String>,
    pub kernel: Vec<(String, String, String)>,
    pub likeness: Option<Vec<u8>>,
    pub module: String,
    pub moved: usize,
    pub name: String,
    pub opens_a_term: bool,
    pub packs: Vec<Vec<u8>>,
    pub passes_over: bool,
    pub print: crate::print::Printed,
    pub recorded: Vec<crate::elab::Info>,
    pub records: (usize, usize),
    pub resolved: Vec<crate::scope::Resolution>,
    pub said: Vec<String>,
    pub statuses: Vec<(String, Status)>,
    pub statuses: Vec<(String, Status)>,
    pub tree: Vec<u8>,
    pub trees: Trees,
    pub(super) static IMPORTS_FROM: std::cell::RefCell<Option<std::path::PathBuf>> = const { std::cell::RefCell::new(None) };
    r
    real: Minted,
    rebuilt: usize,
    rebuilt_under: Option<antt_terms::StackBudget>,
    records: Option<crate::session::entry::Records<'_>>,
    refused: bool,
    refused_at: Vec<Span>,
    report.on_trust.iter().map(|n| n.to_string()).collect()
    reported: Vec<Status>,
    scope.locals = vec![(nm("T"), t), (nm("b"), b)];
    scope.paths = vec![
    scope.paths.push(path(Some(Local(t)), "m", Local(b), "up"));
    scope.paths.push(path(Some(Local(t)), "row", Local(s), ""));
    scope.paths.push(path(Some(Local(x)), "old", Local(x), ""));
    Scoper::new(
    Scoper::new(
    Some((fin, driver.submitted, scoped_exports, rebuilt))
    Some(AtTickets {
    Some(Driven {
    Some(finished.report.decls)
    sort_and_con[1]["kind"]["con"] = json!(1);
    Span,
    spoil: Spoil,
    spoil: Spoil,
    spoil: Spoil,
    spoil: Spoil,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    static AT_TICKETS: std::cell::Cell<Option<super::build::AtTickets>> = const { std::cell::Cell::new(None) };
    static BOUND: std::cell::RefCell<Vec<PatternVariable>> = const { std::cell::RefCell::new(Vec::new()) };
    static GROUP_DIGESTS: std::cell::RefCell<Option<Vec<String>>> = const { std::cell::RefCell::new(None) };
    static INSTALLED_SO_FAR: std::cell::RefCell<Option<Vec<(String, String, bool)>>> = const { std::cell::RefCell::new(None) };
    static MODULES_AT: std::cell::Cell<&'static [(&'static str, &'static str)]> = const { std::cell::Cell::new(&[]) };
    static MODULES_REFUSED: std::cell::RefCell<Vec<String>> = const { std::cell::RefCell::new(Vec::new()) };
    static PRINTED: std::cell::RefCell<crate::print::Printed> = std::cell::RefCell::new(Default::default());
    static RECORDED: std::cell::RefCell<Vec<crate::elab::Info>> = const { std::cell::RefCell::new(Vec::new()) };
    static RESOLVED: std::cell::RefCell<Vec<crate::scope::Resolution>> = const { std::cell::RefCell::new(Vec::new()) };
    static SUBMIT_TIME: std::cell::Cell<std::time::Duration> = const { std::cell::Cell::new(std::time::Duration::ZERO) };
    static TREES: std::cell::RefCell<Option<Trees>> = const { std::cell::RefCell::new(None) };
    static TWICE: std::cell::Cell<Option<&'static str>> = const { std::cell::Cell::new(None) };
    static TWIN: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    Status,
    String,
    struct Again<'n, 's>(Driver<'n, 's>, Option<Scoped>);
    struct Both<'n, 's> {
    struct Through<'n, 's>(RecordingSession<'static>, &'n NameTable<'s, 'static>);
    struct Through<'n, 's>(RecordingSession<'static>, &'n NameTable<'s, 'static>);
    submitted: Vec<(String, usize)>,
    super::internal::none(found.map(|f| format!("{}: {f}", path.display())).collect());
    text: &dyn Fn(TokIx) -> String,
    text: &str,
    through_the_entry_spoiling(module, src, imports, modules, None)
    toks.minted = AT_TICKETS.get() == Some(super::build::AtTickets::Ranges);
    TREES.set(Some(Vec::new()));
    TREES.set(Some(Vec::new()));
    TWICE.set(None);
    TWICE.set(None);
    TWICE.set(None);
    TWICE.set(Some("half"));
    TWICE.set(Some("k"));
    TWICE.set(Some("one"));
    TWIN.set(false);
    TWIN.set(false);
    TWIN.set(twin);
    TWIN.set(twin);
    twin: bool,
    twin: bool,
    twin: Option<super::build::Twin>,
    type Case = (&'static str, fn(&mut Scoped), &'static str);
    type Case = (fn(&mut Scoped), &'static str);
    type Forgery<'a> = &'a dyn Fn(&mut crate::records::Record);
    type G<'g> = &'g mut crate::build::Group<'static>;
    u64,
    u64,
    up : Up
    use antt_terms::level::{Level, LevelParam};
    use crate::ast::BinderKind::Explicit;
    use crate::ast::BinderKind::Explicit;
    use crate::ast::BinderKind::Instance;
    use crate::ast::{Arg, Tm, TmRef};
    use crate::ast::{GlobalId, Head, Level, Tm};
    use crate::ast::{GlobalId, Head, Tm};
    use crate::build::Lhs;
    use crate::build::Lhs;
    use crate::build::Lhs;
    use crate::build::Lhs;
    use crate::build::Lhs;
    use crate::build::Lhs;
    use crate::build::Lhs;
    use crate::build::Var;
    use crate::build::{
    use crate::build::{ArgPat, Argument, Lhs, Pat, PatHead, Var};
    use crate::build::{Argument, Bind, Level, Lhs, Var};
    use crate::build::{Argument, Bind, Level, Lhs, Var};
    use crate::build::{Bind, Lhs, Var};
    use crate::build::{Bind, Lhs, Var};
    use crate::build::{Bind, Lhs, Var};
    use crate::build::{Bind, Lhs, Var};
    use crate::build::{Bind, Lhs, Var};
    use crate::build::{Bind, Lhs, Var};
    use crate::build::{LamBind, Lhs, Var};
    use crate::build::{LamBind, Lhs, Var};
    use crate::build::{LamBind, Lhs, Var};
    use crate::build::{Level, Lhs};
    use crate::cst::Level::{Max, Num, Paren, Plus, Var};
    use crate::elab::error::Related;
    use crate::incr::key::{GroupKey, NoKey};
    use crate::incr::reuse::{Before, NoRecord, make_record};
    use crate::matter::scope::{Finding, Unbound};
    use crate::records::ReadKind;
    use crate::records::ReadKind;
    use crate::report::CaughtDuring::ItsOwnRun;
    use crate::scope::Import;
    use crate::scope::ROWS_WALKED;
    use crate::scope::ScopedKind;
    use crate::scope::{OpenedName, ScopedKind};
    use crate::session::ArgumentPlace::{FromTheEnd, FromTheStart};
    use crate::session::entry::GuestScope;
    use crate::session::entry::GuestScope;
    use crate::session::entry::GuestScope;
    use crate::session::entry::GuestScope;
    use crate::session::entry::GuestScope;
    use crate::session::entry::GuestScope;
    use crate::session::entry::GuestScope;
    use crate::session::entry::GuestScope;
    use crate::session::entry::GuestScope;
    use crate::session::entry::GuestScope;
    use crate::session::entry::GuestScope;
    use crate::session::entry::GuestScope;
    use crate::session::entry::GuestScope;
    use crate::session::entry::GuestScope;
    use crate::session::entry::GuestScope;
    use crate::session::entry::GuestScope;
    use crate::session::entry::GuestScope;
    use crate::session::entry::GuestScope;
    use crate::session::entry::Lent::{Global, Local};
    use crate::session::entry::Lent::{Local, Refused};
    use crate::session::entry::Records;
    use crate::session::entry::Session;
    use crate::session::entry::Session;
    use crate::session::entry::Session;
    use crate::session::entry::testing::RecordingSession;
    use crate::session::entry::testing::RecordingSession;
    use crate::session::entry::testing::RecordingSession;
    use crate::session::entry::{Declared, DeclaredKind};
    use crate::session::entry::{Declared, DeclaredKind};
    use crate::session::entry::{Declared, DeclaredKind};
    use crate::session::entry::{GuestBrings, GuestScope, GuestUse};
    use crate::session::entry::{GuestBrings, GuestScope, GuestUse};
    use crate::session::entry::{GuestScope, Lent::Global, Lent::Local};
    use crate::session::entry::{GuestScope, Lent::Global, Lent::Local};
    use crate::session::entry::{GuestScope, Lent::Global, Lent::Local};
    use crate::session::entry::{GuestScope, Lent::Global};
    use crate::session::entry::{GuestScope, Lent::Global};
    use crate::session::entry::{GuestScope, Lent::Global};
    use crate::session::entry::{GuestScope, Lent::Global};
    use crate::session::entry::{GuestScope, Lent::Global};
    use crate::session::entry::{GuestScope, Lent::Local};
    use crate::session::entry::{GuestScope, Lent::Local};
    use crate::session::entry::{GuestScope, Records};
    use crate::session::entry::{GuestScope, Records};
    use crate::session::Status::Admitted;
    use crate::session::{Cache, Fault, FaultAt, check_with_fault};
    use crate::session::{Cache, Fault, FaultAt, check_with_fault};
    use crate::session::{Fault, FaultAt, check_with_fault};
    use crate::session::{Fault, FaultAt, with_planted_fault};
    use crate::session::{NotUsed, RecordFrom, RecordUse};
    use crate::session::{NotUsed, RecordFrom, RecordUse};
    use crate::session::{NotUsed, RecordFrom, RecordUse};
    use crate::session::{NotUsed, RecordFrom, RecordUse};
    use serde_json::json;
    use serde_json::{Value, json};
    use serde_json::{Value, json};
    use Status::{Admitted, HasHoles, Rejected, Skipped};
    usize,
    Vec<(Span, String)>,
    Vec<(Span, String)>,
    Vec<(String, usize)>,
    Vec<(String, usize)>,
    Vec<crate::scope::Import>,
    Vec<crate::scope::Import>,
    Vec<String>,
    with_a_hole.clause(crate::build::Lhs::Alias, hole, Vec::new(), at);
    with_record_rewritten(bytes, name, &|r| {
    with_scoped_groups_of(text, |names, name_of, groups| {
    x0 : X
    x1 : Y → X
    y1 : X → Y
    {
    {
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
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    } = of(&declined, "A")
    })
    })
    })
    })
    })
    }));
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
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
    }];
    }];
    }];
    }];
    }];
    }];
    }];
    }];
    }];
    }];
    }];
    }];
    }};
  abbrev pub again : B → B
  abbrev pub keep : (B C : Type 0) (f : B → C) → B → C
  abbrev pub twice : P A → P A
  abbrev pub under : (r s : (c d : Q x y) → Q c x) → ℕ
  again b = b
  d : t → D
  data Dn : Type 0 where
  data E : Type 0 where
  data E : Type 0 where
  data E {ℓ} : Type ℓ where
  data M1 : Type 0 where
  data M2 : Type 0 where
  data O : Type 0 where
  data O : Type 0 where
  data O {ℓ} : Type ℓ where
  data Up {ℓ} : Type ℓ where
  data X : Type 0 where
  data Y : Type 0 where
  evenE (es y) = oddO y
  evenE : E → B
  evenE ez = t
  f : B
  f : B
  f : B
  ff : 𝔹
  g : B
  g : B
  g : t
  h : R
  infixl 6 ◌+◌
  infixl 7 ◌⊗◌
  infixl 7 ◌⊛◌
  keep B C f = λ b. let c = f b in c
  m ⊛ n = m ⊗ n
  mf : B
  mf = t
  oddO (os x) = evenE x
  oddO : O → B
  one : 𝔹
  p : B → B
  p x = q x
  pub fst : X
  pub px : ℕ
  pub py : ℕ
  pub snd : X
  pub ◌⊗◌ : ℕ → ℕ → ℕ
  pub ◌⊛◌ : ℕ → ℕ → ℕ
  px : ℕ
  q : B → B
  q x = B
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc m ⊗ n = n + (m ⊛ n)
  t : B
  t : B
  t : B
  tt : 𝔹
  twice p = go p where
  under r s = x
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : 𝔹
  zero ⊗ n = zero
  ◌+◌ : ℕ → ℕ → ℕ
",
",
",
";
";
";
";
";
";
";
#[expect(clippy::type_complexity, reason = "a test driver's one return")]
#[expect(clippy::type_complexity, reason = "a test's one comparison")]
#[ignore = "a measurement"]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
) -> (
) -> (crate::session::entry::Finished, Vec<(String, usize)>) {
) -> (crate::session::entry::Finished, Vec<(String, usize)>) {
) -> (usize, bool) {
) -> crate::session::entry::LentPath<'t> {
) -> Option<(
) -> Option<antt_terms::level::Level> {
) -> Option<AtTickets> {
) -> Option<Driven> {
) -> Option<Vec<crate::session::DeclReport>> {
) -> R {
) -> Vec<(
) -> Vec<String> {
) -> Vec<u8> {
) {
)> {
)> {
// ------------------------------------------------------------------ records through the entry
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! checker one group at a time, so that what it returns can be held against a file check of the
//! same text.
//! The session's entry below the parser (src/session/entry.rs), driven here by antt's own scope
///
/// ([`crate::build::Builder::module_group`]).
/// ([`Driver::builder`]).
/// (`tests/build.rs` `canon`: arena order aside and unreachable nodes dropped, spans and block
/// (With no hole in the run: [`replayed_through_the_builder`].) The packs that the run
/// [`Finished::all_caught`]: crate::session::entry::Finished::all_caught
/// [`Finished::report`]: crate::session::entry::Finished::report
/// [`replayed_through_the_builder`] for a text that imports nothing but the prelude: how many of
/// [`through_the_entry_spoiling`], with what antt's own scope checker would export for the text.
/// [`through_the_entry`], one group spoiled on the way.
/// `a + b + a + b …`. Both walks take each as a loop that writes what the recursive walk it
/// `bytes` with the record that declares `name` changed by `how`.
/// `bytes` with the rows of the record that declares `name` rewritten by `how`.
/// `Id.refl`, the constructor of the prelude's `Id` behind its type's name, which the loader takes for the module `Id.refl`.
/// `next_module` changes nothing, with records or without.
/// `open` holds the name of the module that it opens to what `next_module` holds one to: not the name of a
/// `rebuilt_under`, each group is built again by a builder of the entry that has this stack budget
/// `src`, which imports nothing, driven through an entry opened under `module` with `earlier`.
/// `src`, which scopes, submitted group by group to the real session and to a recording one. Each group
/// `text` driven as module `M` under `allow_holes`, with the packs `earlier`.
/// `twin`: each group is built again with generated binders in the place of written ones. `None` if it cannot be driven.
/// A `mod _` block takes its number when it is ENTERED, whether or not its header is then made:
/// A binder INSIDE a printed type may be spelled like the first segment of a whole name that the type prints: under a binder `mid` the
/// A block over the sorts of a `mutual` signature has each method and each eliminator admitted apart (the matches specification, 11.9.6 (ii)), so in an eliminator's line of the report each
/// a coe line, hcom tubes; not `∀` in a cofibration, which no fixture or library writes either),
/// a compiled match): the second is rejected in words, in a debug build too.
/// A dear header counts alike for each definition under it, whichever of them it was read for.
/// A definition `n : Type 1` with the value `v`.
/// A field that a host names behind a variable is read as the projections that it stands for, before a field of that name, and is printed so. A binder of the text hides it.
/// A FILE check goes through the same checks, and a group they refuse costs that file one
/// a front end does for what it generates. A term of the user's text names `lib.Low.two` by its whole path: that is refused unless
/// A goal in a term that is not read under the host's instances leaves none out: what is pasted may be read under them.
/// A group the front end itself rejected leaves its names behind, unadmitted and exported, and is
/// A group the front end refused before it had a name for it (the name itself was what it
/// A group too deep for the stack that is left has no key, and `scoping_fault` says so too. (The
/// A group whose elaboration looked at a table row and recorded no read of it is admitted all the
/// A group whose key's walk ran out of stack is admitted all the same, and leaves no record. The groups
/// A host goes by the note at `()` to word its own help, so a term that it hands over keeps that note.
/// A host is told which leading arguments of a row are implicit, and of a field those of its own type.
/// A host may have data types declared with nothing derived. What needs no derived definition passes, and a record of one way does not serve the other.
/// A host that wants no advice on a group's `unfolding` line gets the same refusal with no trial run, and the group beside it keeps its advice.
/// A host's groups have no header that antt has read. The unfolding help gives another module's definition as it was declared, here not as
/// A host's list fills an omitted `⦃x⦄`, and leaves every other term as it is.
/// A host's own module lists what it declares and what it rests on, and not what its import leaves idle.
/// A host's term may end anywhere: what is cut short is refused, with no panic.
/// A host's term names `Prim.Derive` by its path with no line, since antt's prints do; `Prim.Axiom` wants its line.
/// A host's term names the level parameters that the host lends it, in a block's header too, and no other.
/// A host's text is read as a file's is: a printed blank under a projection is the blank.
/// A key takes the token of a named hole as it is written. Only a likeness drops the token's `?` (`incr/key.rs`, `Head::Hole`).
/// A level that a header's line gives to a module, over the levels that the `mod … where` line has `declared`.
/// A measurement, not a test: the files named in `ANTT_RECORDS_TIMING` (separated by `:`), each driven
/// A module submitted group by group ends in the same declarations, each with the status and the
/// A module that an import of the entry only seems to mention is not among what the entry reports. `Id.App` writes
/// A name or a path that a host refuses is refused with no advice, whatever an import has under its spelling. A variable hides it, a case binds it unless it hides a constructor, and it can't be lent too.
/// A name the session already holds cannot be declared again: the kernel refuses the second
/// A pack's records, the key of each overwritten.
/// A path that a host lends for fields of another thing is read as those projections and printed back, behind a parameter, a declaration or names alone. A binder hides it in the text and in a print.
/// A path that a host lends, with dots between its names and between its fields.
/// A place past the text and a token past the table are refused too, and reported at the start
/// A print in one term of a group does not use what a host has lent to another term.
/// a private name by a row that is not `pub`, which the modules below alone can name, a record's fields
/// A probe in a header is a hole for each definition, also after the probe was judged for the first.
/// A read of another module of the same entry goes stale like any other.
/// A record handed over that has gone stale is replaced by the one that this run makes. Met again,
/// A record that also holds rows, or a table of derived definitions, for an earlier group's items is
/// A record that was made under another scope is not reused.
/// A record with a place outside its group's own text is declined, and its group is elaborated. The
/// A recursive call is shown by the function's whole name where the host's term means something else by its own name, in a goal and in a refusal. A `where` function has no such name.
/// A refusal that was recorded with no unfolding help is taken again by such a group, and not by one that wants the help.
/// A row the kernel did not admit is named after its own module whichever group first mentions
/// A run that installs nothing is as clean as the kernel's own report: a hole spoils both. Under
/// A run that records reports what a run that does not reports. A second run handed the first's
/// A sealed definition submitted twice is refused for its own symbol, not for its module.
/// A tactic's refusal in a built group has a record. It is taken while nothing that the group read has moved, and says what a run from nothing says.
/// A term does not go through the rows of a module that its scope brings, taken at levels or not, and what is shown of it is written behind the module's name:
/// A term that is part of itself is refused, and the check comes back: nothing that walks a term
/// A type and a module of its characters in one entry are refused in either order, whether or not the type's name stands in the marks of an escape: the type, where the
/// added for a definition that the record does bring; then the text's first byte.
/// After [`Entry::next_module`] a name of the elaborator's has the module that declares the item: the earlier module for an earlier module's item, the new one for its own.
/// After [`Entry::next_module`] the instances of the module before are no candidates.
/// after [`Entry::next_module`] the new module's own items are bare, and those of the module
/// after all its members' own.
/// After an edit the edited group and those that read what it changed are elaborated, and no
/// after the index was gone.
/// afterward, as a host's builder would put it ([`crate::build::Group::unfold`]), past the scope checker's own test.
/// alone, its `where` blocks among them.
/// also where the two terms of a group have other scopes.
/// An admitted declaration's note comes back where the declaration now stands.
/// an entry an earlier module's private item is marked, though the group can mention it. One that is `pub` is whole.
/// An import that was loaded from the cache directory is listed, and the run is not clean.
/// An item of the host's own module is shown in a term's goal by the name under which it is lent, and whole where the term means something else by its name.
/// An own item's name is also taken by an earlier module's item and by an own record's field, each lent under its own name. An own constructor whose name is taken stands behind its type,
/// and `a_module_submitted_group_by_group_is_reported_as_the_file_check_reports_it`.)
/// and an item of a `mod _` block is written whole, with the block's variable.
/// antt's scope checker as the front end: each group it finishes is submitted to the entry, and
/// are still taken, and no row says a hole. A run without the flag takes none of them.
/// arena): each declaration's own names, and no fields for a record. It keeps such a group among `refused`, not among `submitted`. antt's scope
/// as one group's, and the definition `a` as admitted before that group.
/// Before a dot a definition's name means the child of that name. A host's term cannot go down to it, and does not read the field in its place.
/// before it became a loop.)
/// before it, which it can name, are whole.
/// before the added row fails. The record is declined, and nothing that it wrote is left: the run
/// Behind a declaration too. A refusal writes what is lent as the text does, and a name that is also a member of the type is refused.
/// Behind a row a host's term below `lib.P` has the view from outside, where a file has its own. If `lib.P` has a private row beside a `pub` one of that spelling, the path is refused, and not read by
/// Below a hole and a definition that rests on it, groups of every kind that look at neither are
/// bug, nothing of it runs, its name is entered, what mentions it is skipped, and what follows is
/// Builds and submits `name : ty = body`, both read by `Entry::term` in `scope`; gives the notes of its report.
/// by its parts is then asked to.
/// carried one. These are the keys of the groups of a fixed text (module parameters, repeated Π and
/// changes each group before it is submitted.
/// checked.
/// checker makes neither group, so each is made of a good one by hand.
/// checker stops on the file as a whole. With `imports` left out they are read off the text. With
/// comes to what a run without records comes to.
/// comes with the term names both modules: `Q.B.x` is refused there as it always was, and `lib.A.B.x` is how the lower module's item
/// copy of the table, brought up to date after each group.
/// declaration at its front door, as it does for a file.
/// declaration has its file's name in the kernel, and the second text's run installs both files
/// declaration, not the rest of it: the group is reported rejected in the words for antt's own
/// declares the named name ([`Driver::modules_at`]).
/// declined before anything enters. One whose items enter and whose rows then do not is declined
/// declined, and its group is elaborated. Each time the record of `g` brings them, and `R` and `w` have
/// definition of another module only if that is marked `unfoldable` where it is declared. The test is the elaborator's,
/// definition that is not marked `unfoldable` cannot be unfolded.
/// definition the elaborator rejected are exported too, unadmitted, as the scope checker's are.
/// does not hide.
/// Each definition under a header is held to what the header reads, and takes the same steps whichever of them came from a record.
/// Each module's pack.
/// each operator with its declared fixity; and the names of a group that did not scope and of a
/// Each submit says whether its own group was installed. So does that of an `open`, which has no
/// elaborated, and is not listed, though the record's items had gone into the kernel.
/// elaborates has such a row, so the test fills in `Before` by hand: it gives the rows of `a` and `b`
/// entry, whichever comes first: the later is refused in words, with and without records.
/// Every kind of declaration that declares more than one name is installed: a record with its
/// Every report of a group that gives several says the same of the group's record: a mutual block's
/// Everything the kernel holds after a run: each item's name and hashes, in admission order by kind.
/// existed), for a short run whose parts differ, so that a wrong order shows, and for a long one
/// field's with its record's name and its fixity.
/// fields, a data type with its constructors.
/// first and the fourth are blocks 0 and 3 (their groups say so, and a cache key hashes it). The
/// first group, its export set handed out by spelling, and an import that names nothing keeps its
/// from the first's records and leaves the bytes a run that elaborates them leaves.
/// group before it said.
/// Groups of repeated binders within the types of groups of repeated binders: Π in Π, a λ with typed
/// has the names, the kinds and the order of an admitted one. A `mutual` block that it turns away on
/// Imports are given as data at `open`: the module they name is loaded and admitted before the
/// in `u`'s key: the run from records finds `u`'s record under the key the first run gave it.
/// In a group that wants no advice, `rw` still names the call that hides its endpoint.
/// In a host's entry too a name of the elaborator's says which module declares the item: one that an import line loaded, one that such a module imports in its turn, and the entry's own.
/// In a later module of an entry, a variable of a goal's context that is spelled like the first segment of an earlier
/// In a term that a host hands over no path goes down from a qualifier to a module below it, not even where the scope that
/// In its block a constructor that a snippet or a set names has the block's parameters, as in a file; one that a lent path names has none.
/// In module `A` a data type `B` owns the names `A.B.…`, so it and a module `A.B` do not stand in one
/// installed from a record or elaborated again. Once the hole is filled, the records of what rested on it
/// into the kernel. So does one that is turned away before anything is looked up, whatever the
/// is reported rejected with words that say what is wrong, nothing of it reaches the kernel, its
/// is written. A file's own text reads the same path. So a front end's users gain no spelling that the front end has not seen.
/// it, or at tickets as `how` says; recording, with the packs `earlier` at hand. `None` if it cannot be driven.
/// it. Here the rejected `D`'s constructor `c` is a candidate for the `c` that `u` writes, so it is
/// item is written `package.mid.Second.B`, which the binder does not hide. (Guards against a primed binder.)
/// its body does not bring. The first row enters, and the table notes that its definition has no body,
/// its enclosing block's) and the third's at its last (its telescope names nothing in scope), the
/// its groups were rebuilt. Panics if the text cannot be driven.
/// its level parameters are named `⊔`) or refuses (here: a declaration's type is no node of its
/// its syntax has the other order, each member's clauses' names with the member: here one whose
/// key also pins the block's NUMBER, which a key hashes; that key was read off the scope checker
/// left out, constructors that share a spelling separately,
/// made up there, `h`, was held against the module's items like any binder of a pattern, so that a module that came to declare an `h` made every such group stale.
/// meets a recording session of its own, seeded with the real one's rows so far: the real one enters
/// member of a `mutual` block is told with the block.
/// members do not spell the same list of level parameters, and one of mixed kinds.
/// members, elaborated, installed, and elaborated over a stale
/// message, the one that mentions it skipped for depending on it.
/// method is a definition's bare name. A case's pattern names every field and hypothesis: it names them as that definition's own λs do, which is as the author did. A name that the printer
/// module that its import lines reach, by a line or through another module, and not a name that is,
/// module was begun first; the module, where the type is held already.
/// module with that module's name, whatever module the entry ends in.
/// module's name keeps its name. An item of that module is printed beside it behind `package.`, which the variable
/// module's report, and [`Finished::all_caught`] has both, each with its module's name.
/// module's variables, a record's fields, an elim's case variables, an extension type's dimension,
/// Modules without records: the kernel names are the recording run's, and a refused
/// name is entered all the same, and `two`, which mentions it, is skipped for depending on it.
/// no kernel behind it: what a front end's lowering is tested against.
/// no record. In the first case the rows make another argument of the field `f` implicit.
/// NOT admitted. One that the real session goes on to elaborate (rejected, skipped, or with a hole)
/// numbers kept: what must never move).
/// numbers, arena order, block numbers: ANY difference shows), and of its canonical form
/// of four blocks of which the second's header is refused at its FIRST check (its parameter repeats
/// of stack, where a frame per link overflows.
/// of the text, since the place itself is what is wrong.
/// on trust in every module of the entry.
/// One [`Tree`] for each group of a text.
/// One `Var` or label used twice does not change what an omitted instance means. And a function under a generated name counts as private to the look-up, as its print is.
/// One group as both sessions took it ([`both_sessions`]).
/// One group submitted twice, whose declaration has a NUMBERED auxiliary (`<decl>.@<k>`, a shared part of
/// One group, by the first name it declares, and how it is spoiled before it is submitted.
/// One stretch of the host's text read into two groups: each group holds the word, and each is told.
/// one's place in its bytes.
/// or lies under, that of a type which they brought.
/// other: wherever the groups now stand in the text.
/// place is the name of `k`, for each kind of place that a report holds and for the site of a row
/// reason for the front end to report at its own line.
/// record that went by their order is not used, and the run ends as one from nothing does.
/// record's fields after the record and before its clauses' names; a `mutual` block's clauses' names
/// record.
/// records installs every group that was admitted and elaborates the rest again, ends with the
/// records that antt wrote it lists each installed group and is not clean, though the kernel's
/// records: the reports agree declaration by declaration. How many groups were rebuilt, and
/// refused group's declared name minted by another table.
/// refused in words and never indexed: a group whose fixity names a token past the table, and a
/// refused in words, before the session looks the row up.
/// refused) is reported all the same, under no name, and the module does not finish clean.
/// repeats in Π, three deep, and in a `mod _` block's telescope.
/// replaced wrote: the keys below are that walk's (read on a large stack before the loops
/// report is. The entry lists them from the first on. A group whose record was declined is
/// report to say it. A group whose record was declined says no, though the record's items had gone
/// reported and recorded as without `allow_holes`, but for the key.
/// reported rejected with the front end's own error. (That a later group which mentions one of
/// rest did not: the rows that entered are taken out again, and the group is elaborated. What
/// restrictions `A [φ ↦ u] [ψ ↦ v] …` and a chain of a left-associative operator
/// round it are recorded as ever.
/// rows of its own, and the group's ids are the real one's. `alter`
/// Run `f` with every driver made on this thread beginning the named module before the group that
/// run that was handed no records ends. The record that it makes of the group stands in the wrong
/// SAME ORDER, and both refuse a group or neither does. Here for groups that are admitted: a
/// same reports and the same kernel items, and leaves the same bytes.
/// same, and leaves no record: the next run elaborates it again and installs the groups round it.
/// scope checker counts that way and so does the builder it builds through
/// scratch says: which holes stand under it, at any remove, across modules, whether its group was
/// so it holds whoever made the group: here the group of `p` is antt's own scope checker's, and the line is put on it
/// So too a comparison that waited and is refused when the declaration ends, with what its sides compute to.
/// some term of the group, or that the module declares. What is shown is read in that scope. A record is taken only under the leaves that it was made under.
/// spoils one thing in the group of `add` that antt's own scope checker made, and each time `add`
/// stands below it is installed over it as over an installed group, a mention of a field by name
/// step counts a file check of the same text gives it: the rejected one rejected with the same
/// Submit `src` group by group as module `module` with `imports`, and finish.
/// Submit `src` group by group; `None` if it does not lex, lay out or parse, or if the scope
/// taken with no context while the index still existed: the walk alone reproduces them. (A key in
/// test run.)
/// that `?12` was read as a blank and not as a hole. It is told once for a group, of the terms that were read into that group
/// that alone.
/// that decides how many steps it takes to solve the implicit `m`. So when two earlier modules change places the
/// that does not read the same backward; and the long ones are walked on a thread with 256 KiB
/// that one is this run's.
/// The declarations' reports of the text `src`, driven through an entry as the module `module`: what a host that builds the module is told. `twin`: as for [`printed`].
/// The file at `path` driven through the entry as the scope checker makes its groups, and then
/// The first node of `g`'s arena that `pick` takes, rewritten by it.
/// the ids the entry minted are what the scope checker declares. The scope checker reads its own
/// the inner ones where they stand. (The keys were taken from the recursion that pushed them
/// The installed items are not checked again, and the run says so three
/// The kernel names of what a run's kernel holds on trust.
/// The key of each group of `text`, taken with no context, beside the group's first name.
/// The key's walk does not double at each level of a nest of groups.
/// The last group, `again`, stands in a second `mod _` block after groups outside any, so its
/// The mark for another module's private item goes by the rows and the modules' names alone. So in a later module of
/// The modules to which the dotted names in the terms of `src` and its `use` lines among declarations lead, which a loader fetches too.
/// the names is skipped for depending on it: `a_finished_module_exports_what_the_scope_checker_does`
/// The names of the declarations a run installed.
/// the one that is shown. By the module's own path, and from outside, it is read.
/// The pack of a module the run never begins is neither used nor given back; what is installed is
/// The part of the goal beside a refusal is that of the innermost term, also where an argument is inferred.
/// The recording session mints a row per declared name in order and keeps what it was given, with
/// The recording session mints what the real one mints for a group that `submit` rejects whole (here:
/// The recording session mints what the real one mints for groups that get past the checks and are
/// The recording session mints what the real one mints: the same names with the same kinds IN THE
/// The refusal of the own module's path does not advise a name under which another item is lent.
/// The rows of a module that is made of handed-over groups say who may unfold what, as a text's do: from outside, a
/// The same of a `ruleset`: its list is held as every other group's terms are. A member past the session's rows is
/// The same where the group declared several names and some of their rows had entered when the
/// the scope that the host gives with the term names the module. A front end leans on this to keep a user's text from what it generates.
/// The scoped groups of `text`, as a session that checks nothing receives them one by one, handed
/// The text `src`, which stands at `path`, driven through an entry with each group built again through the surface builder: where the text has
/// The text `src`, which stands at `path`, driven through an entry; its imports are taken from and left in `cache`, if there is one.
/// The text below an `open` line is read by what the session says of the line ahead. A declaration whose own check finds another field there is refused, also
/// the text has it, and says that nothing has tested how the host can name it.
/// the use to its binder, and that distance is the number the use's de Bruijn index was when a use
/// the walk. It will fail on any change to what a key is made of: then say so and pin anew.)
/// The writer makes no record with a row for an item admitted before its group. No group that antt
/// There too a call's refusal names what is sealed in a line.
/// through the entry with no records, recording, and then from its records.
/// to `f` with the text's names and the name each global of the text has.
/// told as not in scope.
/// too, and the kernel withdraws the items. Each time the group is elaborated, and the run ends as a
/// too.
/// Tuple patterns in tuple patterns, under a λ and in a `let`: the key takes their binders from left to right,
/// Two definitions that change places cost the group below them that compared them, and no other.
/// Two digests of a group as the scope checker made it: of the group exactly as made (spans, token
/// Two forms are nested by a LOOP in the operator resolver, so that nothing has gone down them
/// Two texts that join the same two files, in either order, each before a file of its own: every
/// Under `allow_holes` a declaration names a hole of its own module as declared, and one of another
/// Under `allow_holes`, a run handed an earlier run's records says of each declaration what a run from
/// Under `allow_holes`: the record of a definition with a hole is given one more row, for a definition that
/// use also holds this build's stamp, so a user's keys change with every build; what this pins is
/// walk runs outside any task. Without its stack check it overflows this thread, which aborts the
/// ways: each declaration's report, the kernel's count, the kernel's trust report by name.
/// What `next_module` refuses, each leaving the entry as it was.
/// What a cache key hashes for a use of a local variable is the distance its own walk counts from
/// What a finished module exports is what antt's own scope checker exports for the same text:
/// What a front end holds after a run: the export set by spelling, id and fixity.
/// What a group that is handed over as data may unfold is what a text in its place might: a
/// What a host has at hand for its own ends is not thereby something that the text which it hands over may name. The entry imports `lib.Low`, as
/// What a host lends as `T.f`, be it a data type or what has a name of its own, is read before the field `f` of `T`. So that field is printed `(T).f`, and every other bare.
/// What a host lends behind a thing is read behind whatever name means that thing, step by step, before a projection; a binder of the text hides it.
/// What a host lends or brings for a term under a name of the prelude's hides that, though no line of the module has it: the list that the prints ask has the name.
/// What a run reports of each declaration, but for whether it was installed.
/// What antt says of a host's term names a variable as that term's scope does, in a refusal and in a goal. Where the text binds the first name of a path, the variable is
/// What antt shows of a host's term writes items as the term's scope does: by its leaves and by what it lends, and not by a name that means something else in
/// What came of a text that was driven by [`at_tickets`].
/// What came of a text that was driven through an entry ([`printed`]).
/// What each report says of its group's record ([`crate::session::DeclReport::record`]), case by case.
/// What every key of a record begins with: the build, the options that move words, and the room of the arena.
/// What is noted in the telescope of a `mod _` block is told with the first group under the block, and not again with the second. What is noted in a
/// What is printed while a module of an entry is submitted is printed for a reader of THAT module:
/// What one submit minted: each name with its kind, a constructor's with its data type's name, a
/// What reaches the session with a name of another table, or a place outside the text, is
/// What stands in two terms of one group is told once, as in a file's group. (The note is that `?12` is read as a blank.)
/// What the scope checker notes in a term that a host hands over is told with the group that the term comes to stand in, as a file's group is told: here
/// What the session caught is handed out for a host's entry too: its own in [`Finished::report`], an imported module's in that
/// What the session refuses in a group before it admits it, whoever made the group: each of these
/// What two readings of one group are compared by.
/// What was noted in a term goes with the group that the term was read into. If that group is dropped, no later group is told.
/// Where a host wants no advice, a tactic that found no proof tries nothing more to add some. The record of that refusal does not serve a group that wants the advice.
/// where a record of it was kept.
/// Whether an `open` line stands in a `where` block of `group`.
/// whether the file could be driven at all.
/// Which of two definitions conversion unfolds first goes by which was admitted later, and here
/// Why the record of `name`'s group, which an earlier run made, was declined.
/// with a stack probe before the key's walk and the check that every use is bound: a run of
/// with every group built again through the surface builder (`tests/build.rs`), with and without
/// With every name good and only the error's place outside the text, the front end is told of
/// with the hole leaves serve a run of the filled text, which then fares as one from scratch.
/// Wrong bytes. A record with no row for a name its group declares, or with no report at all, is
/// λ binders, λ, a tuple λ, let, a tuple let, a where-function that uses its clause's and its
abbrev add : ℕ → ℕ → ℕ
abbrev add : ℕ → ℕ → ℕ
abbrev add : ℕ → ℕ → ℕ
abbrev apart : ℕ → ℕ
abbrev bad : B
abbrev bad : ℕ
abbrev computes : Id ℕ two (suc (suc zero))
abbrev hidden : ℕ
abbrev hole : B
abbrev lub {a b} : Type (a ⊔ b) → Type (a ⊔ b)
abbrev mutual
abbrev mutual
abbrev mutual
abbrev mutual
abbrev not : 𝔹 → 𝔹
abbrev one : ℕ
abbrev pub cmp : (A : Type 0) (a b c : A) → Line A a b → Line A b c → Line A a c
abbrev pub k2 : ℕ → ℕ → ℕ
abbrev pub lam : (x y : ℕ) (f g : Q x ((λ (a b : ℕ) (c d : Q a y). b) x y x y)) → ℕ
abbrev pub Line : (A : Type 0) (a b : A) → Type 0
abbrev pub nest : (x y : ℕ) (p q : (a b : ℕ) (c d : Q a x) → Q b y) → Q x y
abbrev pub pair : ℕ × ℕ → ℕ
abbrev pub pred : ℕ → ℕ
abbrev pub Q : ℕ → ℕ → Type 0
abbrev pub rejected : ℕ
abbrev pub three : (x y : ℕ) (p q : (a b : Q x y) (r s : (c d : Q a y) → Q b c) → Q x b) → ℕ
abbrev pub tr : (A B : Type 0) (p : Line A A B) → A → B
abbrev pub unscoped : Nope
abbrev pub ◌+◌ : ℕ → ℕ → ℕ
abbrev two : ℕ
abbrev two : ℕ
abbrev uses : ℕ
add (suc m) n = suc (add m n)
add (suc m) n = suc (add m n)
add (suc m) n = suc (add m n)
add zero n = n
add zero n = n
add zero n = n
apart n = suc n
bad = B
bad = suc
cmp A a b c p q = λ i. hcom 0 1 (p i) [ i = 0 ↦ _. a | i = 1 ↦ j. q j ]
computes = refl
const FILE_B: &str = "data 𝔹 : Type 0 where
const FILE_N: &str = "data ℕ : Type 0 where
const GENERATED: &str = ".@generated";
const KEYED: &str = "pub data ℕ : Type 0 where
const NAT: &str = "data ℕ : Type 0 where
const SUMS: &str = "data ℕ : Type 0 where
const UNLIMITED: antt_terms::StackBudget = antt_terms::StackBudget::UNLIMITED;
data B : Type 0 where
data D : Type 0 where
fn a_binder_inside_a_printed_type_may_be_spelled_like_the_library_of_a_type_that_it_prints() {
fn a_dear_header_counts_alike_for_each_definition() {
fn a_field_that_is_spelled_like_a_lent_name_is_printed_behind_a_bracket() {
fn a_file_check_refuses_a_malformed_group_of_its_own_and_goes_on() {
fn a_finished_module_exports_what_the_scope_checker_does() {
fn a_function_that_is_being_declared_gives_way_to_what_a_hosts_term_brings() {
fn a_goal_beside_a_hosts_list_writes_its_instances() {
fn a_goal_in_a_hosts_term_is_written_by_the_names_of_its_scope() {
fn a_group_lists_the_names_of_the_prelude_that_a_hosts_scope_covers() {
fn a_group_put_together_wrongly_is_refused_before_it_is_admitted() {
fn a_group_that_wants_no_unfolding_help_is_refused_alike_and_not_run_again() {
fn a_group_that_wants_no_unfolding_help_is_told_what_is_sealed() {
fn a_group_the_front_end_rejected_leaves_its_names_unadmitted() {
fn a_group_too_deep_for_the_stack_has_no_key() {
fn a_group_with_a_numbered_auxiliary_submitted_twice_is_rejected_in_words() {
fn a_group_with_an_unrecorded_read_is_admitted_and_leaves_no_record() {
fn a_group_without_a_key_for_its_depth_is_admitted_and_leaves_no_records() {
fn a_handed_over_group_unfolds_what_a_text_in_its_place_might() {
fn a_hole_is_named_from_the_module_of_the_declaration_that_depends_on_it() {
fn a_host_is_told_the_implicit_arguments_of_a_row() {
fn a_host_lends_a_path_for_fields_of_another_thing() {
fn a_host_lends_names_behind_a_declaration_and_a_refusal_writes_them() {
fn a_host_lends_names_behind_a_variable() {
fn a_host_lists_instances_for_a_term() {
fn a_host_may_ask_for_no_derived_definitions() {
fn a_host_names_a_field_behind_a_variable() {
fn a_host_refuses_names() {
fn a_hosts_entry_says_what_it_rests_on() {
fn a_hosts_telescope_is_told_once_and_a_mutual_blocks_members_with_the_block() {
fn a_hosts_term_does_not_go_through_the_modules_of_its_scope() {
fn a_hosts_term_keeps_the_note_at_empty_parentheses() {
fn a_hosts_term_names_the_derivation_library_with_no_line() {
fn a_hosts_term_names_the_levels_that_are_lent() {
fn a_hosts_term_that_is_cut_short_is_refused() {
fn a_hosts_text_names_by_a_whole_path_only_what_its_scope_names() {
fn a_module_is_begun_once_under_a_name_a_module_may_have() {
fn a_module_is_not_opened_under_a_name_that_its_import_lines_bring() {
fn a_module_made_of_groups_says_what_may_be_unfolded() {
fn a_module_opened_with_its_records_installs_what_was_admitted() {
fn a_module_submitted_group_by_group_is_reported_as_the_file_check_reports_it() {
fn a_module_that_an_import_only_seems_to_mention_is_not_reported() {
fn a_name_of_another_table_is_refused_in_words() {
fn a_name_that_a_host_uses_twice_moves_no_instance() {
fn a_nest_of_binder_groups_takes_a_key() {
fn a_note_moves_with_its_installed_declaration() {
fn a_place_or_a_token_outside_the_lent_text_is_refused() {
fn a_probe_in_a_header_is_a_hole_for_each_definition() {
fn a_projected_blank_in_a_hosts_term_is_the_blank() {
fn a_read_whose_group_is_dropped_tells_no_later_group() {
fn a_record_and_its_fields_are_installed() {
fn a_record_declined_after_a_holed_row_entered_leaves_no_note_of_it() {
fn a_record_that_does_not_fit_its_group() {
fn a_record_that_this_run_put_in_the_place_of_a_handed_one_is_this_run_s() {
fn a_record_with_a_place_outside_its_group_s_text_is_declined() {
fn a_record_with_rows_for_an_earlier_group_s_items_is_declined() {
fn a_refusal_by_a_tactic_is_taken_from_its_record_while_its_reads_hold() {
fn a_refusal_that_was_kept_with_no_help_does_not_serve_a_group_that_wants_it() {
fn a_refused_group_with_no_usable_name_is_still_reported() {
fn a_refused_module_header_keeps_its_number() {
fn a_report_says_what_became_of_its_group_s_record() {
fn a_run_lists_the_groups_it_installed_and_is_clean_only_without_any() {
fn a_run_lists_the_imports_it_took_from_the_cache() {
fn a_sealed_definition_submitted_twice_is_refused_for_its_symbol() {
fn a_second_declaration_of_a_name_is_refused_by_the_kernel() {
fn a_set_put_together_wrongly_is_refused_before_its_members_are_read() {
fn a_snippet_names_a_constructor_of_its_block() {
fn a_submit_says_whether_its_group_was_installed() {
fn a_swap_costs_the_group_that_compared_the_two() {
fn a_tactics_refusal_that_wants_no_advice_is_made_in_one_run() {
fn a_term_that_is_part_of_itself_is_refused() {
fn a_type_and_a_module_do_not_share_a_name() {
fn a_type_and_a_module_of_its_characters_in_one_entry_are_refused_in_either_order() {
fn a_variable_spelled_like_an_earlier_modules_library_keeps_its_name() {
fn a_variable_that_a_host_lends_is_printed_by_the_lent_name() {
fn after_next_module_a_name_has_the_module_that_declares_the_item() {
fn after_next_module_an_axiom_is_accepted_and_listed_under_the_module_that_declares_it() {
fn after_next_module_the_earlier_modules_instances_are_not_looked_up() {
fn after_next_module_the_new_modules_items_are_the_bare_ones() {
fn an_edit_costs_the_groups_that_read_it_and_a_tail_costs_itself() {
fn an_edit_in_one_module_costs_its_readers_in_the_next() {
fn an_open_line_is_held_to_what_was_said_of_it_ahead() {
fn an_own_item_is_shown_as_the_hosts_term_can_read_it() {
fn an_own_name_is_taken_by_what_is_only_spelled_like_it() {
fn an_unadmitted_row_is_named_after_its_own_module() {
fn below_a_hole_allow_holes_moves_only_the_key_of_a_group_that_looks_at_none() {
fn both_sessions(src: &str, alter: Option<fn(Toks<'_>, &mut Scoped)>) -> Vec<Taken> {
fn declined<'f>(fin: &'f Finished, name: &str) -> &'f str {
fn decoded(pack: &[u8]) -> crate::records::Pack {
fn driven(
fn every_report_of_a_group_says_the_same_of_its_record() {
fn exported(fin: &Finished) -> Vec<(String, u32, Option<crate::ast::Fixity>)> {
fn files_joined_into_two_texts_share_their_names_and_records() {
fn group_digests(g: &Scoped) -> (String, String) {
fn imports_given_as_data_are_loaded_before_the_first_group() {
fn in_a_hosts_text_a_definition_beside_a_child_is_not_projected_behind_a_path() {
fn in_a_hosts_text_a_row_with_a_private_twin_is_not_read_from_below() {
fn in_a_hosts_text_no_path_goes_down_from_a_qualifier() {
fn in_a_later_module_of_an_entry_an_earlier_modules_private_item_is_marked() {
fn in_an_entry_a_name_of_the_elaborators_has_the_module_that_declares_the_item() {
fn in_modules<R>(at: &'static [(&'static str, &'static str)], f: impl FnOnce() -> R) -> R {
fn installed_records_are_named_in_the_trust_report() {
fn keys_of(text: &str) -> Vec<(String, String)> {
fn less_its_hint(name: &str) -> String {
fn level_over(
fn modules_are_begun_the_same_with_and_without_records() {
fn named_by_paths(
fn no_record_is_made_with_a_row_for_an_item_admitted_before_its_group() {
fn on_trust(fin: &Finished) -> Vec<String> {
fn one_stretch_read_into_two_groups_is_told_with_each() {
fn only_the_place_of_a_refused_groups_error_is_outside_the_text() {
fn opens_in_a_where_block(group: &crate::scope::Scoped) -> bool {
fn packs(fin: &Finished) -> Vec<Vec<u8>> {
fn path<'t>(
fn recorded(module: &str, src: &str, earlier: &[&[u8]]) -> Finished {
fn records_timing() {
fn report_lines(
fn reused(fin: &Finished) -> Vec<&str> {
fn rewrite_first(g: &mut Scoped, pick: &dyn Fn(&crate::ast::Tm) -> Option<crate::ast::Tm>) {
fn rows_that_stop_entering_half_way_are_taken_out_and_the_group_is_elaborated() {
fn runs_the_resolver_nests_by_a_loop_keep_their_keys_and_take_no_stack() {
fn rw_names_the_call_that_hides_its_endpoint_where_no_advice_is_wanted() {
fn sans_keys(pack: &crate::records::Pack) -> Vec<crate::records::Record> {
fn slices(packs: &[Vec<u8>]) -> Vec<&[u8]> {
fn steps_of_uses(f: &Finished) -> (u64, u64) {
fn the_build_and_the_options_are_in_every_key() {
fn the_cases_of_a_blocks_eliminator_name_their_binders_as_its_methods_do() {
fn the_definitions_under_a_header_fare_alike_on_every_road() {
fn the_key_of_a_group_with_a_named_hole_is_what_it_was() {
fn the_keys_of_a_fixed_text_are_what_they_were() {
fn the_keys_of_groups_within_groups_are_what_they_were() {
fn the_keys_of_nested_tuple_patterns_are_what_they_were() {
fn the_own_path_is_refused_by_what_is_lent_under_the_items_name() {
fn the_part_of_the_goal_is_the_innermost_terms() {
fn the_pool_goes_by_module() {
fn the_recording_session_mints_ids_in_order_and_elaborates_nothing() {
fn the_recording_session_mints_what_the_real_one_does() {
fn the_recording_session_mints_what_the_real_one_does_for_a_group_that_is_not_admitted() {
fn the_recording_session_mints_what_the_real_one_does_for_a_group_turned_away_by_the_checks() {
fn the_unfolding_help_gives_a_host_the_declared_names() {
fn through_the_entry(
fn through_the_entry_spoiling(
fn through_the_entry_with_exports(
fn two_earlier_modules_that_change_places_cost_what_compared_their_definitions() {
fn universe(n: &str, v: &str) -> String {
fn what_a_host_made_and_placed_nowhere_is_not_in_its_group() {
fn what_is_lent_to_one_term_is_not_printed_in_a_late_refusal_of_another() {
fn what_is_lent_to_one_term_is_not_printed_in_another() {
fn what_is_noted_in_a_hosts_term_is_told_with_its_group() {
fn what_rests_on_a_hole_is_said_alike_from_records_handed_back() {
fn what_stands_in_two_terms_of_a_hosts_group_is_told_once() {
fn what_was_caught_is_handed_out_for_an_entry_and_for_what_it_imports() {
fn with_holes(text: &str, earlier: &[&[u8]]) -> crate::session::entry::Finished {
fn with_record_rewritten(
fn with_rows_rewritten(bytes: &[u8], name: &str, how: &dyn Fn(String) -> String) -> Vec<u8> {
fn with_scoped_groups_of<R>(
hidden = zero
hole = ?
impl Admit for Driver<'_, '_> {
impl Driver<'_, '_> {
impl Taken {
infixl 6 ◌+◌
k2 = λ (x y : ℕ). x
lam x y f g = y
Line A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
lub A = A
macro_rules! hosts_declaration {
mod _ (A : Type 0) (a : A) where
mod _ (B : Type 0) where
mod _ (x y : ℕ) (p q : (a b : Q x y) → Q y a) where
mod imports;
mod pooled;
mutual
mutual
mutual
mutual
mutual
nest x y p q = x
not ff = tt
not tt = ff
one = suc zero
pair = λ (x , y). let (u , v) = (y , x) in u
pred n = elim n [ zero ↦ zero | suc m ↦ m ]
pub data 𝔹 : Type 0 where
pub record P (X : Type 0) : Type 0 where
pub record Pt : Type 0 where
pub(super) fn at_tickets(
pub(super) fn kernel_items(fin: &Finished) -> Vec<(String, String, String)> {
pub(super) fn printed(
pub(super) fn replayed_text(src: &str) -> usize {
pub(super) fn replayed_through_the_builder(
pub(super) fn reports_of_the_driven(
pub(super) struct AtTickets {
pub(super) struct Driven {
pub(super) struct Tree {
Q m n = ℕ
record Pt : Type 0 where
record R : Type 0 where
record R : Type 0 where
record R {ℓ} : Type ℓ where
record S : Type 0 where
rejected = suc
struct Driver<'n, 's> {
struct Taken {
suc m + n = suc (m + n)
thread_local! {
thread_local! {
thread_local! {
thread_local! {
thread_local! {
thread_local! {
thread_local! {
thread_local! {
thread_local! {
three x y p q = y
tr A B p x = coe 0 1 (i. p i) x
two = add (suc zero) (suc zero)
two = add (suc zero) (suc zero)
type Minted = Vec<(String, String)>;
type Spoil = Option<(&'static str, fn(&mut Scoped))>;
type Trees = Vec<Tree>;
unscoped = zero
use antt_text::digest::Hashed as _;
use crate::ast::GlobalId;
use crate::names::NameTable;
use crate::scope::{
use crate::session::entry::{Built, Entry, ImportLine, OpenError, PatternVariable};
use crate::session::entry::{Finished, Records};
use crate::session::{CheckOptions, MemoryModules, NoModules, Status, check_with};
use crate::span::Span;
use crate::token::TokIx;
use super::nm;
uses = suc bad
zero + n = n
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
