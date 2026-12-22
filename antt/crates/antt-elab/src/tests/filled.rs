



































































                            "{}.{} {:?} {:?} at {:?} goals {goals:?} on {:?}",
                            .collect();
                            .map(|g| (g.span, g.context_text(), g.goal_text()))
                            m.name, d.name, d.kind, d.status, d.span, d.depends_on_holes
                        "warm and cold say, of a module that does not cite the edited one",
                        "{ahead} {helpers} {allow_holes}"
                        "{} {steps:?} {:?} {:?}",
                        (&a.0, &a.1),
                        (&b.0, &b.1),
                        (name.clone(), served(&name, &at, text, root, stack))
                        )
                        .collect();
                        .filter(|(module, _)| !loader.is_late(*module)),
                        .filter(|d| !d.depends_on_holes.is_empty())
                        .flat_map(|lane| (0..1 << 12).map(move |n| (1 << 31) + (lane << 23) + n)),
                        .map(|d| (d.name.clone(), d.depends_on_holes.clone()))
                        .map(|name| format!("{name}.oantt"));
                        .to_string(),
                        applied: Default::default(),
                        at: written(line.at),
                        at: written(line.at),
                        d.name, d.notes, d.depends_on_holes
                        form: line.form,
                        format!(
                        format!("{name} {}", rest.split_once("] ").expect("a list").1)
                        format!("{ROOT}.{file}")
                        kind: crate::ast::BinderKind::Explicit,
                        let (name, rest) = line.split_once(" handles ").expect("said so");
                        let (root, below) = (name == "Lib", format!("{ROOT}.{name}"));
                        let _ = std::fs::remove_file(over_it.join(file));
                        let at = at(name);
                        let goals: Vec<_> = (d.goals.iter())
                        let name = if root { ROOT.to_string() } else { below };
                        marker: c,
                        matches!(m.origin, crate::session::ModuleOrigin::Artifact { .. })
                        module: line.module,
                        path: line.path,
                        public: line.public,
                        rename: line.rename,
                        ROOT.into()
                        session_over(&after, how, Some(&over_it), false, stack);
                        ty: dom,
                        unfoldable: line.unfoldable,
                        which,
                    !cold.iter().any(|row| row.starts_with(name)),
                    !have_an_idle_line_for(&before, &edited).is_empty()
                    "a run from the warm run's packs says",
                    "a run that leaves files unopened leaves other files",
                    "a run that leaves files unopened started over",
                    "from incr.Lem use same\n\npub ruleset R1 = (same)\n".to_string(),
                    "from incr.N use N\n\nabbrev pub same : (n : N) → Id N n n\nsame n = refl\n"
                    "from incr.S1 use R1\n\npub ruleset R2 = (R1)\n".to_string(),
                    "from incr.S2 use R2\n\npub ruleset R3 = (R2)\n".to_string(),
                    "from incr.S3 use R3\n\npub ruleset R4 = (R3)\n".to_string(),
                    "Lem",
                    "loaded by need, the kernel holds another item",
                    "modules were filled anew for nothing",
                    "PREMISE: {cold:#?}"
                    "PREMISE: {how:?}: {cold:#?}"
                    "S1",
                    "S2",
                    "S3",
                    "S4",
                    "{:?} {:?} {} {:?}",
                    "{more}"
                    &modules,
                    ((told(&c), rest, files(&over_it)), c.unread)
                    (0..16u32)
                    (name.clone(), served(&name, &at, text, root, stack))
                    (name.to_string(), module)
                    )
                    );
                    );
                    ..opts
                    ..opts
                    .and_then(|n| n.strip_suffix(".oantt"));
                    .and_then(|n| n.to_str())
                    .collect()
                    .collect()
                    .collect(),
                    .collect(),
                    .collect();
                    .count();
                    .expect("generated");
                    .file_name()
                    .filter(|(_, d)| !d.goals.is_empty() || !d.depends_on_holes.is_empty())
                    .filter(|m| !by_name || **m == BY_A_PLAIN_NAME.0)
                    .filter(|m| !m.asked_for && m.checked_file == STANDS)
                    .find(|m| of_one(&said_warm, m) != of_one(&said_cold, m));
                    .flat_map(|m| m.decls.iter().map(move |d| (m, d)))
                    .generated(&super::nm(hint), "this test", at)
                    .map(|(m, d)| {
                    .map(|(name, text)| {
                    .map(|k| lent.place(crate::span::Handle(self.first_handle + most + k)));
                    .map(|line| crate::plugin::BuiltImport {
                    .map(|line| crate::plugin::BuiltUse {
                    .map(|m| m.name.clone())
                    .unwrap_or_else(|m| panic!("the builder refused a group: {m}"))
                    // (what needs a module that was never opened stays out)
                    _ => DeclaredKind::Def,
                    allow_holes,
                    allow_holes: true,
                    assert!(a == b, "other files: {ahead} {helpers} {allow_holes}");
                    assert!(then != now && then.len() == now.len(), "PREMISE");
                    assert_eq!(
                    AtTickets::Each,
                    c,
                    cod,
                    cold.iter().any(|row| row.starts_with(name)),
                    continue;
                    continue;
                    crate::span::Handle(0),
                    e.kind,
                    e.message.finding(),
                    e.related
                    e.span,
                    false => (loader.enter(globals, table, [item], None).err())
                    first_of(&said(&packed), &said(&cold)),
                    for file in gone.chain(records.into_iter().filter(|_| !record)) {
                    for_nothing.join(" "),
                    format!(
                    format!("{d:?}")
                    format!("{ROOT}.{name}").replace(".Lib", ""),
                    format!("{} {:?} {:?} {errors:?}", d.name, d.status, d.span)
                    format!("{}: {:?}", given_up.module, given_up.why),
                    found.is_some_and(artifact)
                    generated: out.generated,
                    GlobalKind::Con { .. } => DeclaredKind::Con,
                    GlobalKind::Record => DeclaredKind::Record,
                    GlobalKind::Sort => DeclaredKind::Sort,
                    hears.lock().expect("held").push(module.to_string());
                    left_warm.contains_key(&at) && left_warm.get(&at) == as_before.get(&at)
                    lent.place(crate::span::Handle(self.first_handle + k)),
                    let (mut resolve, roots, mut opts) =
                    let (mut then, now) = (of_c(&other), of_c(&cache));
                    let artifact = |m: &crate::session::ModuleReport| {
                    let assumed = crate::session::assumed_of(&c.modules);
                    let at = path.strip_prefix(dir).expect("under it").to_path_buf();
                    let at = std::path::PathBuf::from(format!("{}.oantt", m.name));
                    let at = tree.join(format!("src/{file}.antt"));
                    let at = tree.join(format!("src/{file}.antt"));
                    let c = check_modules(&roots, &mut resolve, opts).expect("the session opens");
                    let c = sound(c);
                    let edited = name_of(&super::edits::fixture().join(&edit.file));
                    let errors: Vec<String> = d.errors.iter().map(of).collect();
                    let found = undone.modules.iter().find(|m| Some(&*m.name) == module);
                    let gone = (after.keys().step_by(3).filter(|_| some_are_gone))
                    let module = at.file_name().and_then(|n| n.to_str());
                    let module = module.and_then(|n| n.strip_suffix(".oantt"));
                    let module = served(name, &at, text.to_string(), name == ROOT, stack);
                    let name = if root {
                    let records = ["judged", "judged-with-holes"].map(str::to_string);
                    let rest = (resting, assumed, c.first_attempt.is_some());
                    let rest = format!("{which} {:?} {:?}", a.0.1, b.0.1);
                    let resting: Vec<_> = (c.modules.iter().flat_map(|m| &m.decls))
                    let root = file == "Lib";
                    let seal = crate::artifact::seal_of(&now).expect("a line");
                    let short = |line: &String| {
                    let steps = (d.steps.elaboration, d.steps.kernel);
                    let which = first_of(&a.0.0.0, &b.0.0.0);
                    let which = format!("{:?}", (of_one(&said_warm, m), of_one(&said_cold, m)));
                    let which = format!("{again} of {} old files are taken", old.len());
                    matches!(&m.checked_file, Held(how) if how.unopened())
                    matches!(m.origin, crate::session::ModuleOrigin::Artifact { .. })
                    minted: out.minted,
                    names.place(crate::span::Handle(self.first_handle + k)),
                    None => !refused(at) || as_before.get(*at) != Some(*bytes),
                    None => line,
                    opts.allow_holes = true;
                    other.0.clone(),
                    out.insert(at, std::fs::read(&path).expect("read"));
                    parts(
                    parts("under the flag, over the record a run says or leaves", rest);
                    parts("with the edit undone", which);
                    path,
                    refused: out.refused,
                    rests == whole.1 && (foreign || files(&cache) == whole.2),
                    said.iter().map(short).collect()
                    served.text.clone(),
                    session_over(&modules, AtTickets::Each, Some(&cache), false, stack);
                    session_over(&modules, how, Some(&scratch), session_wanted, stack);
                    session_over(&modules, how, Some(&scratch), session_wanted, stack);
                    session_over(&tree(more), AtTickets::One, Some(&cache), false, stack);
                    session_wanted,
                    Some(&cache),
                    Some(cold) => cold != *bytes,
                    Some(whole) => whole.split(" handles ").next().unwrap_or(whole).to_string(),
                    stack,
                    std::fs::remove_file(dir.join(at)).expect("removed");
                    std::fs::remove_file(warm_in.join(at)).expect("removed");
                    std::fs::write(&at, text).expect("written");
                    std::fs::write(at(name), text).expect("written");
                    std::fs::write(cache.join("incr.C.oantt"), then).expect("written");
                    String::new(),
                    text.to_string(),
                    then[..seal.len()].copy_from_slice(seal);
                    true => None,
                    use crate::session::CheckedFile::Held;
                    vec![crate::build::Bind::Domain {
                    }
                    } else {
                    })
                    })
                    })
                    })
                    };
                    };
                    };
                    }],
                !kinds.is_empty() && kinds.iter().all(|k| *k == named),
                "from incr.N use N, z\nfrom incr.S4 use R4\n\npub ruleset R5 = (R4)\n\npub kh : N\nkh = {kh}\n"
                "incr.D.gh.@generated ",
                "incr.D.gw.@generated ",
                "incr.D.gz ",
                "incr.D.h ",
                "incr.D.h.@generated ",
                "incr.D.h2 ",
                "incr.D.h2.@generated ",
                "incr.D.h3 ",
                "incr.D.h3.@generated ",
                "incr.D.n ",
                "incr.D.s1 ",
                "incr.D.s2 ",
                "incr.D.top ",
                "incr.D.Wd ",
                "incr.D.Wrap ",
                "incr.H.hT ",
                "incr.H.k ",
                "incr.M.m ",
                "not found: `{import}` begins with no library's name"
                "{holder}: {kinds:?}"
                "{in_e}"
                "{name}: {:#?}",
                "{} {:?} stopped {:?} handles {:?} {unadmitted:?}",
                "{}",
                (
                (
                (
                (
                (
                (
                ("A", a),
                ("A", a.into()),
                ("A", format!("{n}\nabbrev pub a : N\na = {a}\n")),
                ("B", B.into()),
                ("Base", base),
                ("C", link("B")),
                ("D", link("C")),
                ("D0", "from incr.N use N\nfrom incr.D1 use u1\n\nunfoldable pub u0 : N\nunfolding u1\nu0 = u1\n".to_string()),
                ("D1", "from incr.N use N\nfrom incr.D2 use u2\n\nunfoldable pub u1 : N\nunfolding u2\nu1 = u2\n".to_string()),
                ("D2", "from incr.N use N\nfrom incr.F use f\nfrom incr.D3 use dv\n\nunfoldable pub u2 : N\nu2 = f dv\n".to_string()),
                ("D3", "from incr.N use N, z\n\npub dv : N\ndv = z\n".to_string()),
                ("E", link("D")),
                ("F", "from incr.N use N, s\n\nabbrev pub f : N → N\nf n = s n\n".to_string()),
                ("incr.A", "A", A),
                ("incr.B", "B", b),
                ("K", "from incr.N use N, z\nfrom incr.F use f\nfrom incr.D0 use u0\n\npub g : (a : N) → Id N a u0 → N\ng a p = a\n\npub e : N\nunfolding u0\ne = g (f _) refl\n\npub kh : N\nkh = ?\n".to_string()),
                ("K", k),
                ("Lib", "pub mod A\npub mod X\npub mod Top\n".to_string()),
                ("Lib", lib),
                ("Lib", lib.to_string()),
                ("Lib", lib.to_string()),
                ("Lib", lib.to_string()),
                ("M", &format!("{m}{more}")),
                ("N", N.into()),
                ("N", N_OF_THE_TREE.to_string()),
                ("N", N_OF_THE_TREE.to_string()),
                ("Top", top(more)),
                ("Top", top),
                ("Top", top),
                ("Top", top.to_string()),
                ("X", format!("{uses}\npub p : Id N a z\np = refl\n")),
                ("Zop", top(too).replace("incr.E", "incr.D")),
                ((said(&c), rests, files(&cache)), c)
                (c.modules.iter().filter(from_a_file))
                (cold.modules.iter()).any(|m| Some(&*m.name) == module && !m.accepted())
                (name, module)
                (name.to_string(), module)
                (ROOT, "Lib", "pub mod A\npub mod B\n"),
                (rows, taken(&c))
                (said(&c), reports, files(&cache), pack)
                (texts.into_iter())
                (told(&c), rest, files(&over_it))
                )
                )
                )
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
                )],
                ..BuiltModule::default()
                ..opts
                ..opts
                .all_that_is_left(|_| true)
                .by_need()
                .chain(
                .checked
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
                .count();
                .count();
                .expect("all there");
                .expect("generated");
                .expect("generated");
                .expect("generated");
                .expect("given");
                .expect("given");
                .expect("given");
                .expect("given");
                .expect("given");
                .expect("given");
                .expect("it reads")
                .expect("well formed")
                .filter(|at| !left_cold.contains_key(*at))
                .filter(|d| !d.depends_on_holes.is_empty())
                .filter(|d| d.status != crate::session::Status::Admitted)
                .filter(|edit| {
                .filter(|m| !matches!(m.origin, crate::session::ModuleOrigin::Artifact { .. }))
                .filter(|m| m.accepted())
                .filter(|m| matches!(&m.checked_file, Held(how) if how.unopened()))
                .filter(|m| matches!(m.checked_file, Held(Unopened { .. })))
                .filter(|m| of_one(&said_cold, m) != of_one(&said_base, m))
                .filter(|m| {
                .filter(|m| {
                .filter(|name| name != "incr.Zop")
                .filter(|r| r.owner.as_deref() == Some(held))
                .filter_map(|g| Some((g, m.global(g)?.name.to_string())))
                .find(|(at, bytes)| match left_cold.get(*at) {
                .find(|(key, what)| whole.get(*key) != Some(*what))
                .generated(&super::nm("gh"), "this test", t3)
                .generated(&super::nm("gw"), "this test", w)
                .generated(&super::nm("h"), "this test", t1)
                .given(&super::nm("g2"), "this test", u2)
                .given(&super::nm("h2"), "this test", u1)
                .given(&super::nm("h3"), "this test", u4)
                .given(&super::nm("s1"), "this test", t5)
                .given(&super::nm("s2"), "this test", t5)
                .given(&super::nm("top"), "this test", t2)
                .iter()
                .join(format!("antt-filled-holes-{how:?}-{}", std::process::id()));
                .len();
                .map(crate::ast::GlobalId)
                .map(GlobalId)
                .map(|(at, _)| at)
                .map(|(file, text)| {
                .map(|(line, found)| (line.module.clone(), found.clone()))
                .map(|(name, file, text)| {
                .map(|d| (d.name.clone(), d.depends_on_holes.clone()))
                .map(|d| {
                .map(|k| lent.place(crate::span::Handle(self.first_handle + most + k)));
                .map(|module| (module.clone(), m.import(module).expect("stated").clone()))
                .map(|m| &*m.name)
                .map(|m| m.name.clone())
                .map(|r| r.read.kind)
                .or_else(|| left_cold.keys().find(|at| !left_warm.contains_key(*at)));
                .parsed_reads(file)
                .table
                .take_while(|g| is_asked && m.global(*g).is_some())
                .unowned
                // (each line stands where the text has it)
                // (old packs have fewer records that fit, which is no fault: that control is after a record that is wrongly installed)
                // (only a difference in such a module counts for that control)
                [false, true].map(|some_are_gone| {
                _ => &kept,
                a
                AHEAD.set(0);
                AHEAD.set(ahead);
                allow_holes: true,
                allow_holes: true,
                applied: Default::default(),
                applied: Default::default(),
                assert!(
                assert!(
                assert!(
                assert!(ASKED_TOO_EARLY.take() > 0 || ahead == 2);
                assert!(out.refused.is_none(), "{:?}", out.refused);
                assert!(out.refused.is_none(), "{:?}", out.refused);
                assert!(over || it.unread >= if a == A { 5 } else { 1 }, "{more}");
                assert_eq!(a, b);
                assert_eq!(but_handles(&said(&it)), but_handles(&whole.0), "{more}");
                assert_eq!(from_the_cache, 3, "PREMISE: {how:?}");
                assert_eq!(it.first_attempt.is_some(), over, "{more}");
                assert_eq!(taken, !cited, "{name}: the table of {whole}: {line:?}");
                assert_eq!(warm, cold, "{how:?}, the session wanted: {session_wanted}");
                at,
                at,
                at: line.at,
                at: toks.span(leaf.path),
                below_the_root.is_some_and(|m| !m.contains('.')) && modules.contains_key(&module);
                break;
                Built::from_builder(group, Some(self.m.entry().identity().clone()))
                by_need.prints
                by_need.prints == whole.prints,
                c.modules.iter().map(|m| m.rests_on.clone()).collect()
                check_modules(&roots, &mut resolve, opts).expect("the session opens")
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                continue;
                crate::session::ahead::HELPERS.set(None);
                crate::session::ahead::HELPERS.set(Some(helpers));
                crate::session::entry::Minted {
                crate::session::PRIM_MODULE_NAME.to_string(),
                fixity: None,
                for (a, b) in waited.iter().zip(&there) {
                for (name, text) in &texts {
                for at in files(&warm_in).keys() {
                for at in files(dir).keys() {
                form: None,
                form: None,
                format!(
                format!("{:?}", c.module("incr.R").map(|m| &m.decls[1].errors))
                format!("{ROOT}.{file}")
                found.map_or(format!("{} and {} lines", a.len(), b.len()), |d| {
                g.clause(Lhs::Alias, body, Vec::new(), at);
                g.constructor_decl(&[wc], arrow);
                group.ast.push(at, head);
                if again != old.len() || said(&undone) != said(&base) {
                if foreign {
                if let crate::session::Event::Done { module, .. } = event {
                if let Some((a, b)) = with.iter().zip(&without).find(|(a, b)| a.0 != b.0) {
                if let Some(m) = seen {
                imports.push(ImportLine { module, at });
                imports: (imports.into_iter())
                kind: match kind {
                let (a, b) = (
                let (globals, table) = (&mut light.globals, &mut light.table);
                let (mut resolve, _, opts) =
                let (mut resolve, roots, mut opts) =
                let (mut resolve, roots, opts) =
                let (mut resolve, roots, opts) =
                let (warm, from_the_cache) = told(session_wanted);
                let (with, without) = (under_the_flag(true), under_the_flag(false));
                let [a, b, c] = [6, 7, 8]
                let _ = std::fs::remove_dir_all(&cache);
                let _ = std::fs::remove_dir_all(&cache);
                let _ = std::fs::remove_dir_all(&over_it);
                let _ = std::fs::remove_dir_all(&over_it);
                let _ = std::fs::remove_dir_all(&undone_in);
                let _ = std::fs::remove_dir_all(cache.join("records"));
                let _ = std::fs::remove_dir_all(dir);
                let _ = std::fs::remove_dir_all(warm_in.join("records"));
                let again = old.iter().filter(from_a_file).count();
                let arrow = g.pi(
                let at = group.ast.span(crate::ast::TmRef(0));
                let at = Span::new(0, 1);
                let at = |name: &str| tree.join(format!("src/{}.antt", name.replace('.', "/")));
                let begins = format!("{module} ");
                let body = g.global(id("idle"), at);
                let built = g.data(wd, Vec::new(), t0).expect("built");
                let built = g.function(name, ty).expect("built");
                let but_handles = |said: &[String]| -> Vec<String> {
                let c = check(
                let c = check_modules(&roots, &mut resolve, opts).expect("the session opens");
                let c = check_modules(&roots, &mut resolve, opts).expect("the session opens");
                let c = sound(check_a_third(&after, how, (&over_it, &kept), stand, stack));
                let cache = tree.join("unread");
                let cache = tree.join(folder);
                let cod = g.sibling(wd, c);
                let dom = g.global(id("hT"), c);
                let dropped = found.first().expect("the import has the name").global;
                let each = |d: &crate::session::DeclReport| {
                let file = &as_before[Path::new(&format!("{name}.oantt"))];
                let found = a.iter().zip(b).find(|(a, b)| a != b);
                let found = self.m.named(module, &super::nm(name));
                let from_a_file = |at: &&&std::path::PathBuf| {
                let from_a_file = |m: &&crate::session::ModuleReport| {
                let has_entered = table.by_need().has_entered(item);
                let head = crate::ast::Tm::Head(crate::ast::Head::global(dropped));
                let header = crate::artifact::Header::parse(file).expect("a checked file");
                let idle = c.opened_for_nothing.iter().map(|m| m.name.clone());
                let it = check(&modules, AtTickets::Each, Some(&cache), false, stack);
                let line = header.imports.iter().find(|l| l.module == *whole);
                let module = at
                let module = served(&name, &path, text, name == ROOT, stack);
                let module = served(name, &at(name), text.to_string(), *name == ROOT, stack);
                let modules = over(kh, x);
                let mut g = m.builder().group(&[], &[]);
                let mut g = m.builder().group(&[], &[]);
                let mut group = built.scoped().clone();
                let mut modules = over(A, more, "");
                let name = lent
                let of_c = |dir: &Path| std::fs::read(dir.join("incr.C.oantt")).expect("written");
                let opens_c = !names_of_the_shut(&c).iter().any(|shut| shut == "incr.C");
                let opts = CheckOptions {
                let opts = CheckOptions {
                let out = m.submit(&lent, &built);
                let out = m.submit(&lent, &built);
                let out = self.m.submit(self.lent, &built);
                let over = c.first_attempt.is_some() || foreign && a == A && opens_c;
                let over = unread.first_attempt.map(|it| (it.module, it.why));
                let pack = std::fs::read(cache.join("records/incr.M.decls.oantt")).ok();
                let path = src.join(format!("{name}.antt"));
                let reports = Vec::from_iter(c.modules.iter().flat_map(|m| &m.decls).map(each));
                let rest = (idle.collect::<Vec<_>>(), c.first_attempt.is_some());
                let rest = format!("at {} in {}: {which:.400}", edit.site, edit.file);
                let rests: Vec<_> = c.modules.iter().map(|m| m.rests_on.clone()).collect();
                let rests: Vec<_> = it.modules.iter().map(|m| m.rests_on.clone()).collect();
                let root = "pub mod P\npub mod S\npub mod R\n".to_string();
                let rows: Vec<String> = (c.modules.iter())
                let said_warm = said(&warm);
                let seen = (by_a_line.iter())
                let short = |line: String| match line.strip_suffix(" []") {
                let t0 = g.universe(crate::build::Level::num(0), a);
                let taken = line.is_some_and(|l| l.tables.iter().any(Option::is_some));
                let texts = [("Lib", root), ("P.c", C.to_string()), ("R", top)];
                let texts: Vec<_> = texts.into_iter().chain(scene.clone()).collect();
                let there = told(ahead, helpers, allow_holes);
                let top = format!("from incr.S use h\n\npub ok : Type 1\nok = Type 0\n{more}");
                let ty = g.global(n_id, at);
                let undone = sound(check(&before, how, Some(&undone_in), true, stack));
                let undone_in = scratch.join("undone");
                let wc = lent.given(&super::nm("wc"), "this test", b).expect("given");
                let wd = lent.given(&super::nm("Wd"), "this test", a).expect("given");
                let which = first_of(&said(&light), &said(&cold));
                let which = first_of(&says(&unread), &says(&light));
                let which = first_of(&stood.0.0, &visited.0.0);
                let which = format!("{} for {}", installed(&packed), installed(&packed_cold));
                let which = format!("{} for {}", taken(&light), taken(&warm));
                let which = format!("{} taken for {}", taken(&next), taken(&next_cold));
                let whole = &import.module;
                let whole = leaf.whole(&text, &toks);
                lines.iter().find(|l| l.starts_with(&begins)).cloned()
                m.handles
                m.name,
                m.stopped.as_ref().map(of),
                m.verdict(),
                match has_entered {
                module: held.to_string(),
                module: line.written,
                modules
                modules.get_mut("incr.E").expect("served").text += in_e;
                name.clone(),
                name: self.lent.of_token(*t),
                of_r(&cold)
                Ok(std::sync::Arc::clone(&prelude)),
                opts.allow_holes = allow_holes;
                parts(
                parts(
                parts(
                parts(
                parts(
                parts("a run that leaves files unopened says", which);
                parts("a run that leaves files unopened takes other files", which);
                parts("declarations installed from the warm run's packs", which);
                parts("from what the warm run left", which);
                parts("loaded by need, the table holds another entry", key.clone());
                parts("over the record a run leaves other files", String::new());
                parts("over the record a run says", format!("{which} {over:?}"));
                parts("the files written from the warm run's packs", String::new());
                parts("the folders hold other files", at.display().to_string());
                parts("the kernels hold other items", String::new());
                parts("warm and cold say", first_of(&said(&warm), &said(&cold)));
                parts("what a run left out does not enter", format!("{why:?}"));
                parts("where modules stand below, a run says or leaves", which);
                path => {
                path if path.is_dir() && path.ends_with("records") => {}
                path if path.is_dir() => folders.push(path),
                path if super::records_in(dir).contains(&path) => {}
                path: format!("{held}.{brought}"),
                path: leaf.whole(&text, &toks),
                Plant::OtherHandlesUnopened => &kept_otherwise,
                print_modules(std::slice::from_ref(name), &mut resolve, opts).expect("it opens")
                private: false,
                public: false,
                public: leaf.public,
                reached.push(written);
                rename: leaf.alias.map(|alias| super::nm(&word(alias))),
                rename: Some(super::nm(&format!("Idle{brought}"))),
                ROOT.into()
                said(c).into_iter().map(short).collect()
                says == under_the_flag(&with(hole), &whole, true).0,
                self.fields_opened = out.fields_opened;
                self.m.submit_ahead(self.lent, &built)
                served(&name, &path, text, name == ROOT, stack),
                session_over(&edited, AtTickets::Each, Some(&cache), false, stack);
                session_over(&modules, AtTickets::Each, Some(&cache), false, stack);
                session_over(&modules, AtTickets::Each, Some(&dir), true, stack);
                session_over(modules, AtTickets::Each, Some(cache), whole, stack);
                std::fs::copy(&other, &at).expect("copied");
                std::fs::write(&path, text).expect("written");
                std::fs::write(tree.join(format!("src/{file}.antt")), text).expect("written");
                stretches: vec![crate::plugin::Stretch::at_the_margin(
                super::build::rebuild(&mut self.builder, &mut self.blocks, self.names, group, None)
                super::edits::copy_dir(&above, &over_it);
                super::edits::copy_dir(&judged, &cache);
                super::edits::copy_dir(&judged, &over_it);
                super::edits::copy_dir(&kept, &cache);
                super::edits::copy_dir(&kept.join("records"), &warm_in.join("records"));
                super::edits::copy_dir(&warm_in, &undone_in);
                super::internal::none(super::internal::in_library(&c));
                super::internal::none(super::internal::in_library(&c));
                super::internal::none(super::internal::in_library(&c));
                t.stood_below += (c.modules.iter())
                t.taken_again += again;
                t.unread_under_the_flag += with[0].1.min(with[1].1);
                t.wrong.push((edit.kind.clone(), what, rest));
                to_do.extend(stated(&written));
                unfoldable: false,
                unfoldable: leaf.unfoldable,
                uses: (uses.into_iter())
                warm.unread > 0 && of_r(&cold).contains("out of reach"),
                whole == *module || whole.starts_with(&format!("{module}."))
                }
                }
                }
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
                },
                };
                };
                };
                };
                };
                };
                };
            !crate::artifact::Header::parse(&file)
            "a print has written a checked file"
            "antt-filled-{}-{how:?}-{cited}-{which:?}-{first}-{plant:?}",
            "from incr.H use N, hN, hT, idle\n\npub data Wrap : Type 0 where\n  wrap : hT → Wrap\n\npub n : N\nn = hN\n",
            "from incr.H use N, k\n\npub m : Type 0\nm = k\n\npub clear : N → N\nclear x = x\n",
            "from incr.N use N, z, s\nfrom incr.E use U, b, shut, over\n\npub x : N\nx = z\n{more}"
            "from incr.N use N\nfrom incr.{below} use U as U0, b as b0, shut as shut0, over as over0\n\nabbrev pub U : Type 0\nU = U0\n\nabbrev pub b : N\nb = b0\n\npub shut : N\nshut = shut0\n\npub over : N\nover = over0\n"
            "from incr.{of} use U as U0, f\n\nabbrev pub U : Type 0\nU = U0\n\nabbrev pub h : U\nh = f\n"
            "incr.C".into(),
            "incr.D",
            "incr.H",
            "incr.M",
            "pub data N : Type 0 where\n  z : N\n\npub hT : Type 0\nhT = ?\n\npub hN : N\nhN = ?\n\npub k : Type 0\nk = hT\n\npub idle : N\nidle = z\n",
            "{:#?}",
            "{printed} prints, {left_out} items left out, {shut} modules shut"
            && let Some(first) = tk.text(*name).strip_suffix("-again")
            &over(A, "", ""),
            ("P", "mod c\npub mod Q\n".to_string()),
            ("P.Q", OVER_C.to_string()),
            ("S", over("P.Q")),
            ((said(&c), holes, files(cache)), names_of_the_shut(&c))
            (0..)
            (c.first_attempt.is_some(), top)
            (c.modules.iter())
            (gone.first_attempt.is_some(), said(&gone)),
            (name, module)
            (name.clone(), served(&name, &at, text.clone(), root, stack))
            (names_of_the_shut(&c), c.first_attempt.is_some())
            (said(&again), kernel_items(&again)),
            (said(&base), kernel_items(&base))
            (said(&checked), files(&dir), reads)
            (ScopedKind::Function { .. }, but @ 1..) if !group.ast.len().is_multiple_of(but) => {
            (stated.map(|line| &line.module)).any(|w| w == import && !m.cited.contains(w))
            (texts.into_iter())
            (texts.into_iter())
            (true, said(&cold))
            (true, Which::OfWhatALineAloneHolds)
            )
            )),
            );
            );
            );
            );
            );
            );
            )])
            *name = again.expect("just set").1;
            .chain([(
            .chain(generated)
            .collect())
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .decls
            .expect("reported")
            .filter(|l| l.module != crate::session::PRIM_MODULE_NAME)
            .filter(|p| !p.is_empty())
            .find(|d| d.name == "c");
            .iter()
            .map(|(name, text)| {
            .map(|(t, kind, _)| Declared {
            .map(|k| {
            .map(|leaf| UseLine {
            .map(|line| ImportLine {
            .module("incr.B")
            .named(module);
            .replace("a = z", "a = s z");
            .replace("over = over0", "over = shut0");
            .replace("use N, z", "use N, z, s")
            .split(antt_text::atoms::HOLE)
            .with_modules(std::sync::Arc::new(available))
            // (a module that stands has its handles only where something is said at a place)
            // (an axiom keeps a module from being left unread)
            // (How many files can be taken is asked of a second run over the cold folder. It is not how many modules are accepted: one
            // (how often the edit moves what is said of a module that has only an idle line for the edited one)
            // (the given name `h` rests on no hole, though the generated `h.@generated` beside it does; with `h2` and `h3` it is the other way round)
            // (the last ten are declared by hand: under a generated name, which holds a dot; over that; at a range of no width; with a hole of its own; two at one ticket; two whose
            // (the library's root has `mod` lines and nothing else)
            // (The oracle's two rules for such a run. It never starts over, which would open everything. And it takes the files that the warm
            // a data type, each name at a ticket of its own
            // a generated name at a range with a width
            // a given name at a range of no width, in the text
            // a helper by a generated name, at a ticket
            // a plain name over it, given, at a ticket
            // A run whose caller wants nothing of the session afterward leaves unopened what it can. Other code judges those files, and
            // a second helper, at a ticket, whose row rests on a hole of the module's own: a hole in a generated declaration
            // And a given abstract function on a hole; beside it a generated one on none.
            // And so are its record packs, of which the runs above have read little: a module that is taken from its checked file asks for
            // BY NEED: of a file that such a run opens, it loads the definitions that are asked for. Here all that it has left out enters after
            // it a warm run that filled anew all that the edit reaches, and not only what it changes, would pass.)
            // none. With the checked files gone and the packs left, every module is filled again, from its pack. (A record that the warm
            // not call, rests on one; beside it a generated function of that hint on none.
            // of each row that has a goal or rests on a hole: all that is said of holes; and how many modules came from the cache
            // Over the record of what was judged such a run does not read what stands, also beneath the edit. It says and leaves the same.
            // Over the record what stands beneath the edit is not read, but for A, which states an axiom. With another state's file at C's place, which has the length and
            // own helpers stand behind a generated name too; a data type)
            // place. It is taken again once the edit is undone: the run further down.
            // run installed is written out again. Were it spoiled on the way, the runs above might all agree, and the next be poisoned.)
            // run takes: since the two leave the same files, it too fills nothing for nothing.)
            // So too under `allow_holes`: first by the plain record's lines, and then, with each third file gone, by the run's own, over what hole the edit has dug.
            // So too where modules that are no roots stand over their files below.
            // that imports a refused module may be accepted, and is yet filled anew in every run, since its import came from no file.)
            // the `digest` line that were judged (as if it had come after the look at them), the run says the same, and starts over if it opens C.
            // the check, one item at a time and the last first: so each comes with what its file's directory says that it needs, and with no more. The kernel and
            // The folders hold the same files, but for one thing. Of a module that the edit broke the cold folder may have no file. The
            // the hint itself as a given name beside it, which rests on no hole
            // The oracle's rule of precision: where a fill gives the file from before the edit, that file should have been taken. (Without
            // The other way round: what is the given name's own stands behind the generated name too. A given function on no hole whose `where` function, which it does
            // the table must then hold, of what that run has opened, what the warm run's hold.
            // two declarations at one ticket: what rests on a hole, then what has one
            // warm folder may then still have the one from before the edit, unchanged: the run passed it over and wrote nothing in its
            // what is said of such a module, its handles too, is read off the head of its file.
            // what the warm run leaves is as good as what the cold one does
            // With the edit undone, the old files that the warm folder kept are taken again, and all is as it was before the edit.
            0
            1000
            ["", "-- edited\n"].map(|more| {
            [("Lib", root), ("L", low), ("Top", format!("{top}{more}"))]
            ] {
            ] {
            ];
            ];
            ];
            ];
            ];
            ];
            _ = [&late, &whole].map(std::fs::remove_dir_all);
            _ => {
            after.insert(
            again = Some((*name, first.expect("it is declared above")));
            assert!(
            assert!(
            assert!(
            assert!(
            assert!(!started_over, "{more}");
            assert!(all.made * one_in > 2_500 && all.kinds.len() > 45);
            assert!(all.made > 40 && all.moved_by_a_line >= 3 && all.moved_by_a_name > 0);
            assert!(all.taken_again > 0);
            assert!(by_need.checked.first_attempt.is_none(), "{name}");
            assert!(c.first_attempt.is_none());
            assert!(c.first_attempt.is_none(), "{allow_holes} {kh}");
            assert!(checked.accepted(), "{:#?}", said(&checked));
            assert!(groups.clone().all(|g| g.key.is_some() == packs));
            assert!(out.refused.is_none(), "{:?}", out.refused);
            assert!(out.refused.is_none(), "{:?}", out.refused);
            assert!(out.refused.is_none(), "{:?}", out.refused);
            assert!(out.refused.is_none(), "{:?}", out.refused);
            assert!(out.refused.is_none(), "{:?}", out.refused);
            assert!(out.refused.is_none(), "{:?}", out.refused);
            assert!(out.refused.is_none(), "{:?}", out.refused);
            assert!(out.refused.is_none(), "{:?}", out.refused);
            assert!(out.refused.is_none(), "{:?}", out.refused);
            assert!(out.refused.is_none(), "{:?}", out.refused);
            assert!(whole == late, "{more}: {:#?} for {:#?}", late.0, whole.0);
            assert_eq!(ASKED_TOO_EARLY.take(), 0);
            assert_eq!(none, 0, "{how:?}");
            assert_eq!(of_r(&warm), of_r(&cold));
            assert_eq!(said(&by_need.checked), said(&whole.checked), "{name}");
            assert_eq!(shut, stay);
            assert_eq!(taken(&cold), 0, "a cold run takes no file");
            assert_eq!(told.lock().expect("held").len(), warm.modules.len());
            AtTickets::Each,
            blanked.replace_range(line.clone(), &" ".repeat(line.len()));
            blocks: Default::default(),
            builder,
            built,
            built: served.built.clone().map(|(imports, uses)| BuiltModule {
            bytes: at.start..at.end,
            c
            check(&before, how, Some(&kept_otherwise), true, stack);
            check(&with(""), AtTickets::Each, Some(&cache), false, stack);
            check_modules(&roots, &mut resolve, opts).expect("the session opens")
            children,
            cited: Vec::new(),
            continue;
            crate::incr::NO_READ_IS_ASKED.set(false);
            crate::incr::NO_READ_IS_ASKED.set(false);
            crate::incr::NO_READ_IS_ASKED.set(false);
            crate::incr::NO_READ_IS_ASKED.set(plant == Plant::NoReadIsAsked || aimed);
            crate::incr::NO_READ_IS_ASKED.set(plant == Plant::NoReadIsAskedUnopened);
            crate::incr::NO_READ_IS_ASKED.set(plant == Plant::OldPacks);
            crate::session::EVERY_LINE_HOLDS.set(false);
            crate::session::EVERY_LINE_HOLDS.set(plant == Plant::EveryLineHolds);
            crate::session::named_by_the_use_lines(&text, &toks, &cst, name, &mut *modules, stack);
            crate::session::resolver_for(path, stack).expect("a module of the tree");
            d.name.to_string(),
            dir: dir.to_path_buf(),
            false => (m.imports().iter())
            false => Built::from_scoper(group.clone(), self.m.entry().identity()),
            false => Err(format!(
            false if from.is_none() => Ok(format!("{ROOT}.{import}")),
            false,
            fields_opened: None,
            files(&scratch) == full,
            filled_tree(&tree, &texts, stack)
            filled_tree(&tree, &texts, stack)
            first.modules.iter().all(|m| m.stopped.is_none()),
            FIRST_HANDLE.set(1000);
            for (ahead, helpers) in [(usize::MAX, 0), (usize::MAX, 3), (2, 1)] {
            for (file, text) in &texts {
            for (hint, at) in [("h2", u3), ("h3", u5)] {
            for dir in [&cold_in, &warm_in] {
            for dir in [&warm_in, &cold_in] {
            for foreign in [false, true] {
            for import in stated.filter(|line| !m.cited.contains(&line.module)) {
            for name in [
            for name in [
            for session_wanted in [true, false] {
            format!(
            free,
            g.body_hash(id).expect("held").to_hex(),
            g.clause(Lhs::Alias, body, vec![uncalled], u1);
            g.clause(Lhs::Alias, body, Vec::new(), t0);
            g.clause(Lhs::Alias, body, Vec::new(), t1);
            g.clause(Lhs::Alias, body, Vec::new(), t2);
            g.clause(Lhs::Alias, body, Vec::new(), t3);
            g.clause(Lhs::Alias, body, Vec::new(), t5);
            g.clause(Lhs::Alias, body, Vec::new(), t5);
            g.clause(Lhs::Alias, body, Vec::new(), u4);
            g.clause(Lhs::Alias, body, Vec::new(), w);
            g.clause(Lhs::Alias, body, Vec::new(), z);
            g.iface_hash(id).expect("held").to_hex(),
            g.set_abstract();
            given: Default::default(),
            how: self.how,
            identity: self.mark(name).unwrap_or_default(),
            idle: Vec::new(),
            if !for_nothing.is_empty() {
            if !old.is_empty() {
            if !reached.contains(&written) {
            if (said(&next), taken(&next)) != (said(&cold), taken(&next_cold)) {
            if (said(&packed), kernel_items(&packed)) != (said(&cold), kernel_items(&cold)) {
            if aimed {
            if files(&light_in) != left_warm {
            if files(&over_it) != left_warm {
            if kernel_items(&warm) != kernel_items(&cold) {
            if let crate::session::Event::Begun { .. } = event {
            if let Some((key, _)) = by_need
            if let Some(at) = amiss {
            if let Some(given_up) = &light.first_attempt {
            if let Some(other) = kernel_items(&light).iter().find(|it| !whole.contains(*it)) {
            if let Some(why) = refused {
            if names(&light) != names(&warm) {
            if ONLY_PUB_LINES.get() {
            if plant != Plant::Nothing && !t.wrong.is_empty() {
            if plant == Plant::NoFileIsThere {
            if plant == Plant::Nothing {
            if plant == Plant::OldPacks {
            if said(&light) != said(&cold) {
            if said(&warm) != said(&cold) {
            if stood != visited {
            if told(&unread) != told(&light) || unread.first_attempt.is_some() {
            if top && !imports.iter().any(|l| l.module == module) {
            imports.iter().map(|l| l.module.clone()).collect()
            imports.push(ImportLine {
            in_a_block: false,
            keeps_its_imports: false,
            kept: 0,
            leaves.iter().filter(begins).any(used)
            left_out += by_need
            left_out.reverse();
            lent: &lent,
            let ((whole, _), (late, c)) = (run("whole", true), run("late", false));
            let (by_need, whole) = (prints(false), prints(true));
            let (cold, none) = told(true);
            let (cold_in, warm_in) = (scratch.join("cold"), scratch.join("warm"));
            let (holder, held, _) = BY_A_PLAIN_NAME;
            let (late, whole) = (tree.join("holes-late"), tree.join("holes-whole"));
            let (left_warm, left_cold) = (files(&warm_in), files(&cold_in));
            let (mut resolve, roots, mut opts) =
            let (mut resolve, roots, mut opts) =
            let (mut resolve, roots, opts) =
            let (mut resolve, roots, opts) =
            let (n_id, hole) = (id("N"), id("hN"));
            let (said_cold, said_base) = (said(&cold), said(&base));
            let (says, shut) = under_the_flag(&with(hole), &late, false);
            let (shut, started_over) = checked(a, more, "");
            let [stood, visited] = [true, false].map(|stand| {
            let [u1, u2, u3, u4, u5] = [12, 13, 14, 15, 16]
            let _ = std::fs::remove_dir_all(&cache);
            let _ = std::fs::remove_dir_all(&cache);
            let _ = std::fs::remove_dir_all(&light_in);
            let _ = std::fs::remove_dir_all(&over_it);
            let _ = std::fs::remove_dir_all(&scratch);
            let _ = std::fs::remove_dir_all(&scratch);
            let _ = std::fs::remove_dir_all(&tree);
            let aimed = plant == Plant::NoReadIsAskedOfWhatIsNotCited || by_name;
            let amiss = (left_warm.iter())
            let at = Span::new(0, 1);
            let at = tree.join(format!("src/{file}.antt"));
            let begins = |leaf: &&crate::cst::UseLeaf| {
            let below_the_root = module.strip_prefix(ROOT).and_then(|m| m.strip_prefix('.'));
            let beside = lent.given(&super::nm("h"), "this test", t0).expect("given");
            let body = g.global(helper, t2);
            let body = g.global(hole, t1);
            let body = g.global(hole, t5);
            let body = g.global(hole, u4);
            let body = g.global(hole, w);
            let body = g.global(hole, z);
            let body = g.global(id("idle"), t0);
            let body = g.global(id("idle"), u1);
            let body = g.hole(None, None, t4);
            let body = g.hole(None, None, t5);
            let body = w.global(hole, u2);
            let built = g.function(beside, ty).expect("built");
            let built = g.function(gh, ty).expect("built");
            let built = g.function(gw, ty).expect("built");
            let built = g.function(gz, ty).expect("built");
            let built = g.function(helper, ty).expect("built");
            let built = g.function(name, ty).expect("built");
            let built = g.function(name, ty).expect("built");
            let built = g.function(s1, ty).expect("built");
            let built = g.function(s2, ty).expect("built");
            let built = g.function(top, ty).expect("built");
            let by_a_line = have_an_idle_line_for(&after, &name);
            let by_name = plant == Plant::NoReadIsAskedOfWhatAPlainNameHolds;
            let by_need = light.table.left_behind(&light.globals);
            let c = check(&modules, AtTickets::Each, Some(&cache), false, stack);
            let c = check_modules(&roots, &mut resolve, opts).expect("the session opens");
            let c = run("kh");
            let cache = tree.join("cache");
            let cache = tree.join("cache");
            let checked = check_modules(&roots, &mut resolve, opts).expect("the session opens");
            let cold = check(&edited, AtTickets::Each, None, false, stack);
            let cold = sound(check(&after, how, Some(&cold_in), true, stack));
            let dir = scratch.join(format!("{packs}"));
            let edited = with("\npub bad : Type 1\nbad = h\n");
            let file = &as_before[Path::new(&format!("{holder}.oantt"))];
            let file = name.strip_prefix("incr.").unwrap_or("Lib");
            let first = (0..name.0).map(TokIx).find(|t| tk.text(*t) == first);
            let first_of = |a: &[String], b: &[String]| {
            let for_nothing: Vec<&str> = (warm.modules.iter())
            let from = match plant {
            let g2 = lent
            let gh = lent
            let groups = checked.modules.iter().flat_map(|m| &m.group_records);
            let gw = lent
            let gz = lent.given(&super::nm("gz"), "this test", z).expect("given");
            let header = crate::artifact::Header::parse(file).expect("a checked file");
            let hears = std::sync::Arc::clone(&told);
            let helper = lent
            let helper = out.generated[0].1;
            let holes: Vec<_> = (c.modules.iter().flat_map(|m| &m.decls))
            let id = |n: &str| rows.iter().rfind(|(_, row)| row == n).expect(n).0;
            let k = format!(
            let kinds: Vec<_> = (reads.iter())
            let lib = "pub mod N\npub mod A\npub mod B\npub mod C\npub mod D\npub mod E\npub mod Top\npub mod Zop\n";
            let lib = "pub mod N\npub mod F\npub mod D3\npub mod D2\npub mod D1\npub mod D0\npub mod K\npub mod Top\n";
            let lib = "pub mod N\npub mod Lem\npub mod S1\npub mod S2\npub mod S3\npub mod S4\npub mod K\npub mod Top\n";
            let light_in = scratch.join("light");
            let low = "pub data T : Type 0 where\n  t : T\n".to_string();
            let module = served(&name, path, text, name == ROOT, stack);
            let modules = filled_tree(&tree, &texts, stack);
            let modules = over(a, more, too);
            let modules = over(top);
            let moved: Vec<&String> = (by_a_line.iter())
            let mut after = before.clone();
            let mut g = m.builder().group(&[], &[]);
            let mut g = m.builder().group(&[], &[]);
            let mut g = m.builder().group(&[], &[]);
            let mut g = m.builder().group(&[], &[]);
            let mut g = m.builder().group(&[], &[]);
            let mut g = m.builder().group(&[], &[]);
            let mut g = m.builder().group(&[], &[]);
            let mut g = m.builder().group(&[], &[]);
            let mut g = m.builder().group(&[], &[]);
            let mut g = m.builder().group(&[], &[]);
            let mut left_out = light.table.by_need().all_that_is_left(|_| true);
            let mut light = sound(check(&after, how, Some(&light_in), false, stack));
            let mut loader = light.loader.take().expect("such a run loads by need");
            let mut parts = |what: &'static str, which: String| {
            let mut text = of.text.clone();
            let mut w = m.builder().group(&[], &[]);
            let n = "pub data N : Type 0 where\n  z : N\n  o : N\n\naxiom pub given : N\n";
            let name = if root {
            let name = lent
            let name = lent
            let name = name_of(&path);
            let named = crate::records::ReadKind::Named;
            let names = |c: &LibraryChecked| -> Vec<String> {
            let next = sound(check(&after, how, Some(&warm_in), true, stack));
            let next_cold = sound(check(&after, how, Some(&cold_in), true, stack));
            let nothing = Plant::Nothing;
            let of = |e: &crate::elab::error::ElabError| {
            let of_one = |lines: &[String], module: &str| {
            let of_r = |c: &LibraryChecked| {
            let old: Vec<&std::path::PathBuf> = (left_warm.keys())
            let opts = CheckOptions {
            let opts = CheckOptions {
            let out = m.submit(&lent, &built);
            let out = m.submit(&lent, &built);
            let out = m.submit(&lent, &built);
            let out = m.submit(&lent, &built);
            let out = m.submit(&lent, &built);
            let out = m.submit(&lent, &built);
            let out = m.submit(&lent, &built);
            let out = m.submit(&lent, &built);
            let out = m.submit(&lent, &built);
            let out = m.submit(&lent, &built);
            let over_it = scratch.join("over-the-record");
            let packed = sound(check(&after, how, Some(&warm_in), true, stack));
            let packed_cold = sound(check(&after, how, Some(&cold_in), true, stack));
            let path = super::edits::fixture().join(&edit.file);
            let paths = texts.map(|(name, text)| {
            let prints = |session_wanted: bool| {
            let project = format!(r#"{{"name":"{ROOT}"}}"#);
            let reads = header
            let reads = Vec::from_iter(groups.map(|g| (g.name.clone(), g.reads.clone())));
            let refused = left_out.into_iter().find_map(|item| {
            let refused = |at: &Path| {
            let rests = |c: &LibraryChecked| -> Vec<_> {
            let root = "pub mod L\npub mod Top\n".to_string();
            let root = *file == "Lib";
            let rows: Vec<(crate::ast::GlobalId, String)> = (0..1 << 16)
            let run = |folder: &str, session_wanted: bool| {
            let run = |x: &str| {
            let s1 = lent
            let s2 = lent
            let says = |c: &LibraryChecked| -> Vec<String> {
            let scratch = std::env::temp_dir()
            let serve = |(name, path, text): (String, std::path::PathBuf, String)| {
            let Some(of) = before.get(&name) else {
            let stated = m.built.iter().flat_map(|(imports, _)| imports);
            let stated = m.built.iter().flat_map(|(imports, _)| imports);
            let t0 = lent.place(crate::span::Handle(self.first_handle + most + 11));
            let t1 = lent.place(crate::span::Handle(self.first_handle + most + 1));
            let t2 = lent.place(crate::span::Handle(self.first_handle + most + 2));
            let t3 = lent.place(crate::span::Handle(self.first_handle + most + 3));
            let t4 = lent.place(crate::span::Handle(self.first_handle + most + 4));
            let t5 = lent.place(crate::span::Handle(self.first_handle + most + 5));
            let text = std::fs::read_to_string(path).expect("read");
            let texts = [
            let texts = [
            let texts = [
            let texts = [
            let texts = [
            let texts = [
            let told = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
            let told = |c: &LibraryChecked| (says(c), names(c), rests(c), c.imports.clone());
            let told = |session_wanted: bool| {
            let top =
            let top = c.module("incr.Top").expect("a root").all_admitted();
            let top = format!("from incr.N use N, z\nfrom incr.K use kh\n\npub x : N\nx = {x}\n");
            let top = format!("{uses}from incr.X use p\n\npub q : Id N a z\nq = p\n{more}");
            let top = lent
            let ty = g.global(n_id, t0);
            let ty = g.global(n_id, t1);
            let ty = g.global(n_id, t2);
            let ty = g.global(n_id, t3);
            let ty = g.global(n_id, t5);
            let ty = g.global(n_id, t5);
            let ty = g.global(n_id, u1);
            let ty = g.global(n_id, u4);
            let ty = g.global(n_id, w);
            let ty = g.global(n_id, z);
            let ty = w.global(n_id, u2);
            let unadmitted: Vec<String> = (m.decls.iter())
            let uncalled = w.where_function(g2, ty).expect("where");
            let under_the_flag = |record: bool| {
            let unread = sound(check(&after, how, Some(&over_it), false, stack));
            let uses = "from incr.A use N, z, a\n";
            let w = Span::new(0, 3);
            let waited = told(0, 0, allow_holes);
            let warm = check_modules(&roots, &mut resolve, opts).expect("the session opens");
            let warm = sound(check(&after, how, Some(&warm_in), true, stack));
            let way = (how, cited);
            let whole = warm.table.left_behind(&warm.globals);
            let whole: std::collections::BTreeSet<_> = kernel_items(&warm).into_iter().collect();
            let with = |more: &str| -> BTreeMap<String, Served> {
            let with = |more: &str| {
            let z = Span::new(3, 3);
            m: &mut m,
            match entry.path() {
            moved: 0,
            name: word(name),
            names: &names,
            None => built,
            one,
            ONLY_PUB_LINES.set(false);
            ONLY_PUB_LINES.set(true);
            opts.keeps_records = if packs { |_, _| true } else { |_, _| false };
            opts.progress = Some(crate::session::Progress::to(move |event| {
            own.grow_as(tk.tokens());
            paths.map(serve).into()
            printed += by_need.prints.len();
            printed > 50 && left_out > printed && shut > 0,
            public,
            run("z");
            said(&first)
            scoper.import(i.clone());
            served("incr.C", &at, swapped, false, stack),
            session_over(&modules, AtTickets::Each, Some(&cache), false, stack);
            shut
            shut += (by_need.checked.modules.iter())
            Some(&judged),
            Some((module, name)) => {
            stack,
            std::env::temp_dir().join(format!("antt-filled-holes-tree-{}", std::process::id()));
            std::env::temp_dir().join(format!("antt-filled-packs-{}", std::process::id()));
            std::env::temp_dir().join(format!("antt-filled-prints-{}", std::process::id()));
            std::fs::create_dir_all(tree.join("src/P")).expect("a folder");
            std::fs::remove_file(file).expect("it is there");
            std::fs::write(at(name), text).expect("written");
            std::fs::write(tree.join("antt-project.json"), project).expect("written");
            std::process::id()
            std::thread::spawn(move || a_share_of_the_edits(way, which, (share, threads), nothing))
            stretch: 0,
            super::edits::copy_dir(&judged, &over_it);
            super::edits::copy_dir(&kept, &warm_in);
            super::edits::copy_dir(&late, &whole);
            super::edits::copy_dir(from, &light_in);
            super::internal::none(super::internal::in_library(&by_need.checked));
            syntax: Vec::new(),
            t.installed += installed(&packed);
            t.kinds.insert(edit.kind.clone());
            t.left_out += left_out.len();
            t.made += 1;
            t.moved_by_a_line += moved.len();
            t.moved_by_a_name += moved.iter().filter(|m| **m == BY_A_PLAIN_NAME.0).count();
            t.reported += warm.modules.len();
            t.taken += taken(&warm);
            t.unopened += (light.modules.iter())
            t.unread += unread.unread;
            text,
            text.replace_range(edit.range.clone(), &edit.text);
            threads: 0,
            tree.join(format!("src/{file}.antt"))
            true => (served.cited.iter())
            true => Ok(import.to_string()),
            true => {
            under_the_flag(&with(""), &late, true);
            use crate::build::Lhs;
            use crate::session::CheckedFile::Held;
            use crate::{artifact::Validity::Unopened, session::CheckedFile::Held};
            uses.extend(names.map(|brought| UseLine {
            w.clause(Lhs::Alias, body, Vec::new(), u2);
            Which::OfWhatALineAloneHolds => (super::edits::edits().into_iter())
            Which::OneIn(one_in) | Which::OneInWithPubLinesAlone(one_in) => a_sample(one_in),
            {
            {
            |leaf: &&crate::cst::UseLeaf| line.contains(&(toks.span(leaf.path).start as usize));
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } else if files(&warm_in) != left_cold {
            } else if plant != Plant::OldPacks && installed(&packed) != installed(&packed_cold) {
            } else {
            })
            })
            })
            })
            })
            })
            }));
            }));
            }),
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
        !leaves.iter().filter(here).any(used)
        "a run from the warm run's packs says",
        "a run that leaves files unopened leaves other files",
        "a run that leaves files unopened says",
        "EDITS-UNDER-A-PLUG-IN the control {plant:?}: seen at the edit number {}: {kind}: {what}: {rest:.300}",
        "EDITS-UNDER-A-PLUG-IN {how:?}, tables only where cited: {cited}, {which:?}: {} edits of {} kinds. {} times an edit moved what is said of a module that has only an idle line for the edited one, {} of them by a plain name. The warm runs took {} modules of {} from their files. {} files were left unopened, and {} kernel items of opened files were left out. {} declarations were installed from the packs that the warm runs left. {} old files of broken modules were taken again with the edit undone. {} differences",
        "EDITS-UNDER-A-PLUG-IN: {} modules were not read, {} stood below",
        "from incr.A use N, z, nil, len\n\npub b : N\nb = z\n\npub c : N\nc = len nil\n";
        "from incr.P.c use T, g\n\nabbrev pub U : Type 0\nU = T\n\nabbrev pub f : U\nf = g\n";
        "over the record a run leaves other files",
        "over the record a run says",
        "the files written from the warm run's packs",
        "the folders hold other files",
        "the kernels hold other items",
        "this test".into()
        "warm and cold say",
        "{plant:?} was to show in one of {shows:?}, with {words:?}: {what:?}: {rest:?}"
        "{} differences: by the comparison and the kind of edit: {sums:#?}\nthe first: {shown:#?}",
        "{} items were left out",
        &mut self,
        &mut self,
        &self,
        &self,
        (
        (
        (
        (
        (d.sorts[0].name.to_string(), hash, String::new())
        (imports, uses)
        (leaves.iter()).any(|leaf| line_of(toks.span(leaf.path).start as usize).contains(&at))
        (r.name.to_string(), hash, String::new())
        (read.map(|_| ())).map_err(|e| Refusal::new(e.span, e.message.finding()))
        (ROOT, "pub mod H\npub mod D\npub mod M\n"),
        (words.iter()).any(|w| *w == brought || parts.contains(w) || w.starts_with(&behind))
        )
        )
        )
        )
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
        *globals = self.m.entry().scope_table().clone();
        *globals = self.m.entry().scope_table().clone();
        *n += 1;
        *n - 1
        *sums.entry((what, kind)).or_default() += 1;
        ..CheckOptions::on(stack)
        .and_then(|raw| crate::layout::layout(&text, raw).ok())
        .and_then(|toks| Some((crate::parse::parse(&text, &toks, stack).ok()?, toks)));
        .collect()
        .collect()
        .collect()
        .collect()
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .count()
        .expect("under src")
        .filter(from_a_record)
        .filter(|(_, m)| {
        .filter(|(name, _)| !BY_PATH_ALONE.contains(&&**name))
        .filter(|edit| nth_of_its_kind(edit) % one_in == 0)
        .filter(|module| {
        .filter(|t| !on_a_use_line(toks.span(*t).start as usize))
        .flat_map(|(imports, _): &(Vec<ImportLine>, _)| imports);
        .iter()
        .map(TokIx)
        .map(|(file, text)| {
        .map(|(name, _)| name.clone())
        .map(|(name, path)| {
        .map(|(name, public)| Child {
        .map(|(name, s)| (name.clone(), s.text.clone()));
        .map(|leaf| line_of(toks.span(leaf.path).start as usize))
        .map(|m| {
        .map(|path| (name_of(path), path))
        .map(|share| {
        .map(|t| toks.text(&text, t))
        .strip_prefix(src)
        .with_extension("");
        // ([`BY_A_PLAIN_NAME`]: lines that stand in no text)
        // ([`served`] reads a module's `use` lines as a project's resolver does: so the texts lie in a project of their own)
        // (a host can declare a name again: `f-again` goes in as `f`)
        // (a table that was opened for one module gets what it reaches for the next)
        // (a token that the scope checker has made since is copied into both tables, and gets the same number there)
        // (an axiom under a body enters; what unfolds everywhere does, a type too; and a refusal shows them)
        // (an edit that moves such a module is what its file must be seen to fall to)
        // (cold, and then with the modules below in the cache, from which items come by need)
        // (no run meets a fault of antt's own: two runs that are compared can meet the same one, and agree)
        // (PREMISE: the implicit argument stays undetermined, so antt words what to write for it)
        // (the modules above an edited one are judged by their files)
        // (tickets enough for every place of the text, the least last)
        // (Where it takes a table only of a module that it cites, it does not read the `use` lines of which the text uses nothing: they
        // (with the record of what was judged; and another state's files)
        // A miss starts the check over: a name that is looked up under a shut module; a need where nothing can be opened; a file that is gone when it is needed.
        // And of the module that it holds by plain names, the file of [`BY_A_PLAIN_NAME`]'s first has reads by name, and no other.
        // are blanked, so that every place stays where it is. antt has them all the same, as data: [`BuiltModule::uses`].)
        // By hand, as a host declares: nothing of it stands in the text.
        // table only then ([`crate::artifact::SeenLine::tables`]). A module that has only an idle line for an import has taken none of it,
        // The files themselves show of which imports a table was taken, or was led into from another: an import's line has a hash of the
        // Under `allow_holes` the same modules stay shut. A file that is loaded for its hole opens what its items need.
        // what stays shut, and whether the check started over
        // where tables are taken only of what is cited, and has taken one otherwise.
        // with no edit all is accepted, and a second run takes every file
        ["Lib"] => ROOT.to_string(),
        ],
        _ => (false, Which::OneIn(40)),
        _ => format!("{ROOT}.{}", below.join(".")),
        _: &mut Scope<'_, '_, 't>,
        _: NameTable<'_, 't>,
        _file: FileId,
        _group: Option<TokIx>,
        _tk: Toks<'_>,
        all.installed += t.installed;
        all.installed,
        all.kinds.extend(t.kinds);
        all.kinds.len(),
        all.left_out
        all.left_out += t.left_out;
        all.left_out > all.made,
        all.left_out,
        all.made += t.made;
        all.made,
        all.moved_by_a_line += t.moved_by_a_line;
        all.moved_by_a_line,
        all.moved_by_a_name += t.moved_by_a_name;
        all.moved_by_a_name,
        all.reported += t.reported;
        all.reported,
        all.stood_below += t.stood_below;
        all.taken += t.taken;
        all.taken,
        all.taken_again += t.taken_again;
        all.taken_again,
        all.unopened += t.unopened;
        all.unopened,
        all.unread += t.unread;
        all.unread, all.stood_below
        all.unread_under_the_flag += t.unread_under_the_flag;
        all.wrong.extend(t.wrong);
        all.wrong.is_empty(),
        all.wrong.len()
        all.wrong.len()
        archive: None,
        ASKED_TOO_EARLY.set(ASKED_TOO_EARLY.get() + untold.count());
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(!k.file_written && c.first_attempt.is_none());
        assert!(base.accepted(), "{:#?}", said(&base));
        assert!(c.accepted() && c.unread == 1 && c.first_attempt.is_none());
        assert!(c.is_some_and(|c| !c.obligations.is_empty()), "PREMISE");
        assert!(check(&modules, how, Some(&scratch), true, stack).accepted());
        assert!(check(&over(B), AtTickets::One, Some(&cache), true, stack).accepted());
        assert!(checked(A, holds, "").1);
        assert!(checked(A, plain, "").1);
        assert!(modules["incr.UsesSets"].built.is_some(), "PREMISE");
        assert!(out.refused.is_none(), "{:?}", out.refused);
        assert!(shut(A, "\npub y : N\ny = b\n").is_empty());
        assert!(shut(A, "\npub y : U → U\ny w = w\n").is_empty());
        assert!(shut(A, "\npub y : U\ny = z\n").is_empty());
        assert!(shut(A, holds).is_empty());
        assert!(unread >= all.made, "{unread} were not read under the flag");
        assert!(with.1.len() > 50 && with == without);
        assert_eq!(
        assert_eq!(
        assert_eq!(checked(A, plain, plain), (two.to_vec(), false));
        assert_eq!(modules.values().filter(|m| m.built.is_some()).count(), 3);
        assert_eq!(over_another, (true, false));
        assert_eq!(run("z", ""), (false, true));
        assert_eq!(shut(A, "\npub y : N\ny = over\n"), ["incr.B", "incr.C"]);
        assert_eq!(shut(A, "\npub y : N\ny = s shut\n"), three);
        assert_eq!(started_over, None);
        assert_eq!(taken(&again), again.modules.len(), "with no edit");
        at: &Bracket<'_>,
        built,
        built.map_or(Vec::new(), |(imports, _)| {
        BY_HAND_IN.set(None);
        BY_HAND_IN.set(Some("incr.D"));
        cache: cache.map(|dir| Cache {
        check(
        check(&modules, AtTickets::Each, Some(&cache), false, stack);
        check(&otherwise, AtTickets::Each, Some(&other), true, stack);
        children,
        cited,
        crate::project::check_module_name(import)?;
        crate::session::EVERY_LINE_HOLDS.set(false);
        crate::session::EVERY_LINE_HOLDS.set(true);
        dir: below.to_path_buf(),
        Err(Refusal::new(at.whole, "no syntax"))
        Err(Refusal::new(at.whole, "no syntax"))
        err: &ScopeError,
        false => modules.clone(),
        FIRST_HANDLE.set(0);
        FIRST_HANDLE.set(if plant == Plant::OtherHandles {
        first_handle: FIRST_HANDLE.get(),
        for (allow_holes, kh) in [(false, "z"), (true, "z"), (true, "?")] {
        for (in_e, stay) in [("", &three[..]), (hole, &[])] {
        for (name, _) in modules.iter().filter(|(_, m)| m.built.is_some()) {
        for (name, m) in &before {
        for (name, text) in TEXTS {
        for allow_holes in [false, true] {
        for edit in edits.into_iter().skip(first).step_by(step) {
        for entry in std::fs::read_dir(&folder).into_iter().flatten().flatten() {
        for how in [AtTickets::Each, AtTickets::One] {
        for i in &prelude.names {
        for line in served.idle.iter().filter(|_| self.only_where_cited) {
        for module in reached {
        for own in [self.names.toks().tokens(), self.lent.toks().tokens()] {
        for scene in scenes {
        format!(
        format!(
        format!(
        free.reverse();
        from..text[at..].find('\n').map_or(text.len(), |n| at + n)
        globals: &mut GlobalTable,
        globals: &mut GlobalTable,
        group: &Scoped,
        how,
        idle,
        if BY_HAND_IN.get() == Some(module) {
        if cited {
        if let ScopedKind::Function { name, .. } = &mut renamed.kind
        if let Some(file) = REMOVES_AT_A_FILL.take() {
        if name == holder {
        if plant == Plant::OtherHandlesUnopened {
        lent.gives_back_to(&Default::default());
        let (_, mut modules) =
        let (at, other) = (cache.join("incr.L.oantt"), cache.join("incr.Top.oantt"));
        let (built, children) = (None, Vec::new());
        let (holder, held, names) = BY_A_PLAIN_NAME;
        let (is_asked, seen) = (crate::session::ahead::HELPERS.get().is_some(), &m);
        let (judged, other) = (tree.join("judged"), tree.join("other"));
        let (modules, how) = (the_fixture(stack), AtTickets::Each);
        let (mut otherwise, at) = (over(A, "", ""), tree.join("src/C.antt"));
        let (mut printed, mut left_out, mut shut) = (0, 0, 0);
        let (mut reached, mut to_do) = (Vec::<String>::new(), stated(name));
        let (mut resolve, roots, mut opts) =
        let (src, cache) = (root.join("src"), root.join("cache"));
        let [with, without] = [true, false].map(|packs| {
        let _ = std::fs::remove_dir_all(&root);
        let _ = std::fs::remove_dir_all(&scratch);
        let _ = std::fs::remove_dir_all(&scratch);
        let _ = std::fs::remove_dir_all(&scratch);
        let _ = std::fs::remove_dir_all(&scratch);
        let _ = std::fs::remove_dir_all(&scratch);
        let _ = std::fs::remove_dir_all(&scratch);
        let _ = std::fs::remove_dir_all(&tree);
        let _ = std::fs::remove_dir_all(&tree);
        let _ = std::fs::remove_dir_all(&tree);
        let _ = std::fs::remove_dir_all(&tree);
        let _ = std::fs::remove_dir_all(&tree);
        let _ = std::fs::remove_dir_all(&tree);
        let _ = std::fs::remove_dir_all(&tree);
        let _ = std::fs::remove_dir_all(&tree);
        let _ = std::fs::remove_dir_all(&tree);
        let _ = std::fs::remove_dir_all(&tree);
        let _ = std::fs::remove_dir_all(&tree);
        let _ = std::fs::remove_dir_all(&tree);
        let _ = std::fs::remove_dir_all(&tree);
        let _ = std::fs::remove_dir_all(&tree);
        let _ = std::fs::remove_dir_all(&tree);
        let above = scratch.join("before-above");
        let again = sound(check(&before, how, Some(&kept), true, stack));
        let as_before = files(&kept);
        let asks = |g: GlobalId| std::panic::AssertUnwindSafe(move || seen.is_admitted(g));
        let at = |name: &str| {
        let available: crate::scope::Available = (tables.into_iter())
        let base = sound(check(&before, how, Some(&kept), true, stack));
        let before = the_fixture(stack);
        let behind = format!("{brought}.");
        let brought = brought.rsplit('.').next().unwrap_or_default().to_string();
        let brought = word(leaf.alias.unwrap_or(leaf.path));
        let builder = crate::build::Builder::nth(m.stack(), 0, m.entry().identity().clone());
        let built = built.of_any_table();
        let built = match MENTIONS_AND_DROPS.get() {
        let built = modules.get(name).and_then(|m| m.built.as_ref());
        let built: Built<'static> = match super::build::expressible(group) {
        let c = check_modules(&roots, &mut resolve, opts).expect("the session opens");
        let c = run(&format!("{top}\npub y : N\ny = x\n"));
        let c = warm
        let cache = tree.join("cache");
        let cache = tree.join("cache");
        let cache = tree.join("cache");
        let cache = tree.join("cache");
        let cache = tree.join("gone");
        let checked = |a: &str, more: &str, too: &str| -> (Vec<String>, bool) {
        let cold = check(&modules, AtTickets::Each, None, true, stack);
        let cst = crate::parse::parse(src, &toks, m.stack()).expect("and parsed");
        let declared: Vec<Declared<'_>> = (names.iter())
        let edits = match which {
        let file = std::fs::read(cache.join("incr.Top.oantt")).expect("written");
        let first = check(&over(A, "", ""), AtTickets::Each, Some(&kept), true, stack);
        let from = text[..at].rfind('\n').map_or(0, |n| n + 1);
        let full = files(&scratch);
        let generated = out.generated.into_iter().map(|(n, g)| (n.tok(), g));
        let gone = check(&modules, AtTickets::Each, Some(&cache), false, stack);
        let group = &renamed;
        let hash = g.data_hash(d.id).expect("held").to_hex();
        let hash = g.record_hash(r.id).expect("held").to_hex();
        let here =
        let holds = "\npub y : Id N b z\ny = refl\n";
        let hole = "\npub h : N\nh = ?\n\npub k : N\nk = h\n";
        let id = g.lookup(&d.name).expect("held");
        let judged = scratch.join("before-judged");
        let k = (c.modules.iter().find(|m| m.name == "incr.K")).expect("reported");
        let kept = scratch.join("before");
        let kept = tree.join("kept");
        let kept_otherwise = scratch.join("before-otherwise");
        let lib = "pub mod Base\npub mod A\npub mod M\n";
        let modules = filled_tree(&tree, &texts(""), stack);
        let modules = filled_tree(&tree, &texts("\npub y : T\ny = x\n"), stack);
        let modules = over(A, &format!("{holds}\npub w : N\nw = b\n"), "");
        let modules = the_fixture(stack);
        let modules: BTreeMap<String, Served> = (TEXTS.iter())
        let most = 8 * toks.toks.len() as u32 + 8;
        let moved = A
        let mut again = None;
        let mut blanked = m.written(0).to_string();
        let mut filler = Filler {
        let mut free: Vec<Span> = (0..most)
        let mut imports: Vec<ImportLine> = (named.into_iter())
        let mut lent: NameTable<'_, 't> = NameTable::from_toks(Toks::new(src, &toks));
        let mut names: NameTable<'_, 'static> = NameTable::from_toks(Toks::new(src, &toks));
        let mut renamed = group.clone();
        let mut scoper = Scoper::new(src, &toks, &cst, FileId(0), &mut table, unlimited)
        let mut t = Tally::default();
        let mut table = m.entry().scope_table().clone();
        let mut uses: Vec<UseLine> = (cst.uses().iter())
        let n = met.entry(edit.kind.clone()).or_default();
        let named =
        let names_of_the_shut = |c: &LibraryChecked| -> Vec<String> {
        let one = free.pop().expect("there are eight");
        let out = match (&group.kind, AHEAD.get()) {
        let out = self.m.submit_refused(self.lent, &declared, err.clone());
        let over = |a: &str, more: &str, too: &str| -> BTreeMap<String, Served> {
        let over = |b: &str| -> BTreeMap<String, Served> {
        let over = |kh: &str, x: &str| {
        let over = |top: &str| {
        let over_another = run("o", "-- edited\n");
        let own = format!(
        let parts: Vec<&str> = brought
        let plain = "\npub y : N\ny = s shut\n";
        let prelude = std::sync::Arc::new(m.prelude().clone());
        let project = format!(r#"{{"name":"{ROOT}"}}"#);
        let project = format!(r#"{{"name":"{ROOT}"}}"#);
        let project = format!(r#"{{"name":"{ROOT}"}}"#);
        let project = r#"{ "name": "incr" }"#;
        let raw = crate::token::lex(src).expect("it lexed when it was served");
        let read = scoper.file(&cst.file, &mut filler);
        let root = std::env::temp_dir().join(format!("antt-ahead-{}", std::process::id()));
        let rows = || {
        let run = |a: &str, more: &str| {
        let run = |top: &str| {
        let scratch =
        let scratch =
        let scratch = std::env::temp_dir().join(own);
        let served = &self.modules[module];
        let served = (self.modules.get(name)).filter(|m| self.marks && m.built.is_some())?;
        let served = self.modules.get(name).ok_or(format!("no module {name}"))?;
        let shut = |a: &str, more: &str| {
        let Some((imports, _)) = &mut m.built else {
        let sound = |c: LibraryChecked| {
        let src = &*blanked;
        let started_over = warm.first_attempt.as_deref().map(|a| a.came_upon.clone());
        let swapped = (link("B").replace("shut = shut0", "shut = over0"))
        let t = share.join().expect("a thread of the test's own");
        let tables: Vec<_> = match self.only_where_cited {
        let texts = |more: &str| {
        let three = ["incr.A", "incr.B", "incr.C"];
        let toks = crate::layout::layout(src, raw).expect("and was laid out");
        let told = |ahead: usize, helpers: usize, allow_holes: bool| {
        let top = "from incr.L use T, t\n\npub x : T\nx = t\n";
        let top = "from incr.N use N, z\nfrom incr.K use kh\n\npub x : N\nx = z\n";
        let tree =
        let tree = std::env::temp_dir().join(format!("antt-filled-anew-{}", std::process::id()));
        let tree = std::env::temp_dir().join(format!("antt-filled-drops-{}", std::process::id()));
        let tree = std::env::temp_dir().join(format!("antt-filled-late-{}", std::process::id()));
        let tree = std::env::temp_dir().join(format!("antt-filled-named-{}", std::process::id()));
        let tree = std::env::temp_dir().join(format!("antt-filled-over-{}", std::process::id()));
        let tree = std::env::temp_dir().join(format!("antt-filled-sets-{}", std::process::id()));
        let tree = std::env::temp_dir().join(format!("antt-filled-unread-{}", std::process::id()));
        let tree = |more: &str| -> BTreeMap<String, Served> {
        let two = ["incr.A".to_string(), "incr.B".into()];
        let under_the_flag = |modules: &BTreeMap<String, Served>, cache: &Path, whole: bool| {
        let unlimited = antt_terms::StackBudget::UNLIMITED;
        let unread = all.unread_under_the_flag;
        let untold = rows().filter(|g| std::panic::catch_unwind(asks(*g)).is_err());
        let warm = check(&over(EDITED), AtTickets::One, Some(&cache), false, stack);
        let whole = import == ROOT || import.starts_with(&format!("{ROOT}."));
        let written = |at: Span| crate::plugin::StatedAt::Written {
        let written = |tok| again.filter(|it| it.1 == tok).map_or(tok, |it| it.0);
        LOOKS_UP.set(None);
        LOOKS_UP.set(Some("incr.A.a"));
        m.settle(&lent);
        marks: ONLY_PUB_LINES.get(),
        match whole || crate::session::is_builtin_module(import) {
        matches!(d.record, crate::session::RecordUse::Installed { .. })
        matches!(m.origin, crate::session::ModuleOrigin::Artifact { .. })
        MENTIONS_AND_DROPS.set(None);
        MENTIONS_AND_DROPS.set(Some(("incr.A", "lone")));
        module: &str,
        modules: all.into_iter().filter(|m| !roots.contains(m)).collect(),
        modules: modules.clone(),
        mut m: Filling<'_, 't>,
        names: &[(TokIx, GlobalKind, Option<Span>)],
        NOTHING_OPENS_LATE.set(false);
        NOTHING_OPENS_LATE.set(true);
        Ok((out.minted.into_iter().map(|(n, g)| (written(n.tok()), g)))
        Ok(PluginModule {
        ONLY_PUB_LINES.set(false);
        ONLY_PUB_LINES.set(false);
        ONLY_PUB_LINES.set(false);
        ONLY_PUB_LINES.set(false);
        ONLY_PUB_LINES.set(false);
        ONLY_PUB_LINES.set(false);
        ONLY_PUB_LINES.set(matches!(which, Which::OneInWithPubLinesAlone(_)));
        ONLY_PUB_LINES.set(true);
        ONLY_PUB_LINES.set(true);
        ONLY_PUB_LINES.set(true);
        ONLY_PUB_LINES.set(true);
        ONLY_PUB_LINES.set(true);
        ONLY_WHERE_CITED.set(cited);
        ONLY_WHERE_CITED.set(false);
        only_where_cited: ONLY_WHERE_CITED.get(),
        opts.progress = Some(crate::session::Progress::to(move |event| {
        otherwise.insert(
        out.minted.into_iter().map(|(n, g)| (n.tok(), g)).collect()
        Plant::NoReadIsAskedOfWhatIsNotCited | Plant::NoReadIsAskedOfWhatAPlainNameHolds => {
        reached.sort();
        REMOVES_AT_A_FILL.set(Some(cache.join("incr.A.oantt")));
        return Served {
        ROOT
        run(top);
        scoper.qualify("Prim", std::sync::Arc::clone(&prelude));
        self.0.children_given(name)
        self.0.read(name)
        self.fields_opened.take()
        self.stands_below
        session_wanted,
        shows.contains(&what) && rest.contains(words),
        shut(&moved, holds);
        Some(crate::artifact::sha256(served.text.as_bytes()))
        Some(self.modules.get(name)?.children.clone())
        sound(check(&before, how, Some(&judged), false, stack));
        sound(check_a_third(&before, how, (&above, &kept), true, stack));
        stands_below: STANDS_BELOW.get(),
        std::fs::create_dir_all(&src).expect("a folder");
        std::fs::create_dir_all(tree.join("src")).expect("a folder");
        std::fs::create_dir_all(tree.join("src")).expect("a folder");
        std::fs::create_dir_all(tree.join("src")).expect("a folder");
        std::fs::write(root.join(crate::project::PROJECT_FILE), project).expect("written");
        std::fs::write(tree.join("antt-project.json"), project).expect("written");
        std::fs::write(tree.join("antt-project.json"), project).expect("written");
        std::fs::write(tree.join("antt-project.json"), project).expect("written");
        std::fs::write(tree.join(format!("src/{file}.antt")), text).expect("written");
        super::build::TICKETS.set(Some(super::build::Pool {
        super::build::TICKETS.take();
        super::edits::copy_dir(&kept, &cache);
        super::edits::copy_dir(&kept, &judged);
        super::edits::copy_dir(&kept, &judged);
        t
        t.made
        text,
        tk: Toks<'_>,
        true
        true => stating_all_that_they_reach(modules),
        under: Vec::new(),
        use crate::by_need::{LOOKS_UP, NOTHING_OPENS_LATE};
        use crate::session::entry::{Declared, DeclaredKind};
        uses.retain(|line| line.public || !ONLY_PUB_LINES.get());
        vec![
        vec![("P", format!("mod c\n{OVER_C}")), ("S", over("P"))],
        Which::OfWhatALineAloneHolds => {
        Which::OneIn(one_in) | Which::OneInWithPubLinesAlone(one_in) => {
        while let Some(written) = to_do.pop() {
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
        } else {
        })
        })
        })
        })
        })
        })
        })
        })
        })
        }));
        }));
        }),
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
    "incr.NamesByPath",
    "incr.PathsNamed",
    "incr.PathsNamedBeside",
    (c.modules.iter())
    (c.modules.iter().flat_map(|m| &m.decls))
    (cache, below): (&Path, &Path),
    (first, step): (usize, usize),
    (how, cited): (AtTickets, bool),
    (modules.iter())
    (resolve, roots, opts)
    (super::edits::edits().into_iter())
    (texts.iter())
    ) -> Result<(), Refusal> {
    ) -> Result<crate::build::Node, Refusal> {
    ) -> Result<Vec<(TokIx, GlobalId)>, ScopeError> {
    ) -> Vec<(TokIx, GlobalId)> {
    );
    );
    );
    );
    );
    );
    // (only antt's read for the line holds this one to the field that it names)
    // (so that it cannot pass by making few edits, or by never going down one of its roads)
    // leaf brings, or a part of it if it is an operator's, or begins with the name and a dot. (Should this take a used leaf for an unused
    // one, a name of the text is not in scope, and the check with no edit fails.)
    // What the text uses of its `use` lines, by its words alone. A leaf is used if, on a line with no leaf, some token is the name that the
    /// ([`Filling::import`]), and not of every stated import ([`Filling::imports`]). The module's file then has no hash of the table of an
    /// [`a_sample`]
    /// [`crate::plugin::PluginModule::identity`] does not say so: a file that is taken brings handles that a fill would not.
    /// [`Fills::first_handle`] in the checks that this thread runs from now on.
    /// [`ONLY_WHERE_CITED`]
    /// [`Plugin::stands_below`] of the plug-in
    /// A file that the plug-in removes when it next fills a module.
    /// and of those, how often it was the module that holds the edited one by plain names ([`BY_A_PLAIN_NAME`])
    /// asked for the same tickets in the same order.
    /// declarations that were installed from the packs that the warm runs left
    /// each difference: the kind of edit, which comparison shows it, and the rest
    /// edited module but reads by name, so for that file the plant is the loss of those and of nothing else.
    /// every edit of a module for which another has a `use` line of which it uses nothing ([`have_an_idle_line_for`]). A sample has few
    /// files that the runs which want nothing of the session left unopened
    /// first node, and uses it nowhere: as a host's builder does that makes several nodes at once and keeps one.
    /// Functions are submitted ahead, but for one in so many; 0: none is.
    /// held to, such as its imports' tables, is still asked.
    /// how often an edit moved what is said of a module that has a `use` line for the edited one and uses nothing of it
    /// import for which the text has only a `use` line of which it uses nothing: of that import it is held to what antt read for the line.
    /// In the checks that this thread runs from now on, the plug-in goes on, at the end of this module's filling, to declare some things by hand as a host does, with nothing of
    /// In the checks that this thread runs from now on, the plug-in makes, in each group that it submits, a node for this name of this stated import, at the place of the group's
    /// In the checks that this thread runs from now on, the plug-in states only the `pub use` lines of a module. So to open one opens few others. And it states marks.
    /// In the checks that this thread runs from now on, the plug-in takes the table of an import only if the module's text cites it
    /// In the warm run no read is found stale, of a checked file or of a record ([`crate::incr::NO_READ_IS_ASKED`]). What else a file is
    /// in what is said of that other module counts: of the edited one its file is held to what antt read for the line.
    /// installed whatever has become of what it read.
    /// kernel items of the files that those runs opened which they left out
    /// leaves unopened, it reads off the head of the file.
    /// modules that stood in the graph unread
    /// modules that the warm runs took from their checked files, of all that they reported
    /// modules that were no roots and stood
    /// Of how many rows [`Filling::is_admitted`] would not tell before [`Filling::settle`].
    /// of them, or none.
    /// old files of broken modules that were taken again once the edit was undone
    /// The files from before the edit were written by a plug-in that asked for its tickets under other handles, and whose
    /// the handle under which it asks for its first ticket
    /// The lines of the text on which a `use` line stands of which the text uses nothing, as ranges of bytes; and the stated imports, as
    /// the record's lines are believed whatever the marks say
    /// The same, in the run that leaves files unopened, and in no other.
    /// The same, in the warm run, over the edits of a module for which another has a `use` line of which it uses nothing. Only a difference
    /// The same, of the files that the run which leaves files unopened finds, and of no other run's: what it says of a module that it
    /// the same, under [`ONLY_PUB_LINES`]
    /// The same, where only the module counts that holds the edited one by plain names ([`BY_A_PLAIN_NAME`]). Its file has no read of the
    /// The text's tokens as a table, twice: under the brand that `tests/build.rs` builds by, and under the filling's. The two are
    /// The warm run finds no checked file, only the packs: it fills every module anew, and writes the files that were there.
    /// The warm run leaves the record packs as they were before the edit, and the run over the packs asks about no read: a record is
    /// them in the text (the end of this plug-in's `fill`).
    /// what is stated of it as data, if the plug-in fills it; `None`: it is served as a text
    /// what its `mod` lines say
    /// whether it states a mark for each module that it fills
    /// written, that the text cites: some line that begins with one brings a name that is used ([`ONLY_WHERE_CITED`]).
    ];
    ];
    ];
    ];
    ];
    ];
    a_planted_fault_is_seen(plant, &shows, BY_A_PLAIN_NAME.0);
    a_planted_fault_is_seen(Plant::EveryLineHolds, &shows, "");
    a_planted_fault_is_seen(Plant::NoFileIsThere, &shows, "incr.Base");
    a_planted_fault_is_seen(Plant::NoReadIsAsked, &early, "");
    a_planted_fault_is_seen(Plant::NoReadIsAskedOfWhatIsNotCited, &shows, "");
    a_planted_fault_is_seen(Plant::NoReadIsAskedUnopened, &shows, "");
    a_planted_fault_is_seen(Plant::OldPacks, &late, "");
    a_planted_fault_is_seen(Plant::OtherHandles, &["warm and cold say"], "Handle(1000)");
    a_planted_fault_is_seen(Plant::OtherHandlesUnopened, &shows, "Handle(1000)");
    Admit, FileId, GlobalKind, GlobalTable, ScopeError, Scoped, ScopedKind, Scoper, Toks,
    all
    all.sort();
    as_text: bool,
    assert!(
    assert!(
    assert!(
    assert!(all.installed > 50 * all.made && all.stood_below > all.made);
    assert!(all.taken * 2 > all.reported && all.unopened > all.made);
    assert!(all.unread >= all.made, "{} were not read", all.unread);
    assert!(filled > 50, "{filled} modules are filled");
    blocks: super::build::Blocks,
    Bracket, BuiltModule, Filling, Plugin, PluginModule, Plugins, Refusal, Scope, WithPlugins,
    builder: crate::build::Builder<'static>,
    built: Option<(Vec<ImportLine>, Vec<UseLine>)>,
    c.modules.iter().filter(from_a_file).count()
    Cache, CheckOptions, Child, LibraryChecked, MemoryModules, check_modules, print_modules,
    cache: Option<&Path>,
    cache: Option<&Path>,
    check_modules(&roots, &mut resolve, opts).expect("the session opens")
    check_modules(&roots, &mut resolve, opts).expect("the session opens")
    children: Vec<Child>,
    cited: Vec<String>,
    const A: &str = "from incr.N use N, z\n\npub data T : Type 0 where\n  t : T\n\naxiom pub ax : N\n\nabbrev pub a : N\na = z\n\nunfoldable pub u : T\nu = t\n";
    const A: &str = "pub data N : Type 0 where\n  z : N\n\npub data L (a : Type 0) : Type 0 where\n  nil : L a\n\npub len : {a : Type 0} → L a → N\nlen l = z\n\npub lone : N\nlone = z\n";
    const B: &str = "from incr.A use N, z\n\npub b : N\nb = z\n";
    const B: &str = "from incr.N use N\nfrom incr.A use T, a, ax, u\n\nabbrev pub U : Type 0\nU = T\n\nabbrev pub b : N\nb = a\n\npub shut : N\nshut = a\n\npub over : N\nover = ax\n\nunfoldable pub v : T\nunfolding u\nv = u\n";
    const C: &str = "pub data T : Type 0 where\n  t : T\n\naxiom pub ax : T\n\npub g : T\ng = t\n";
    const EDITED: &str =
    const N: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n";
    const OVER_C: &str =
    const TEXTS: [(&str, &str); 4] = [
    crate::session::CheckedFile::Held(crate::artifact::Validity::StandsAsJudged);
    eprintln!(
    eprintln!(
    eprintln!(
    EveryLineHolds,
    fields_opened: Option<crate::scope::FieldsOpened>,
    first_handle: u32,
    fn admit(
    fn build<'t>(
    fn children(&self, name: &str) -> Option<Vec<Child>> {
    fn children_given(&mut self, name: &str) -> Option<Vec<Child>> {
    fn describe(&self) -> String {
    fn fields_of_the_open(&mut self) -> Option<crate::scope::FieldsOpened> {
    fn fill<'t>(
    fn format(&self, at: &Bracket<'_>, _: &mut FmtScope<'_>) -> Result<String, Refusal> {
    fn mark(&self, name: &str) -> Option<String> {
    fn module(&self, name: &str) -> Result<PluginModule, String> {
    fn names_are_fixed(&self) -> bool {
    fn read(&mut self, name: &str) -> Result<crate::session::ModuleText, String> {
    fn resolve(&mut self, from: Option<&str>, import: &str) -> Result<String, String> {
    fn root(&self) -> &str {
    fn stands_below(&self) -> bool {
    fn unscoped(
    for (_, uses) in others.filter_map(|(_, m)| m.built.as_mut()) {
    for (file, text) in texts {
    for (kind, what, _) in &all.wrong {
    for (name, m) in &mut out {
    for share in shares {
    how: AtTickets,
    how: AtTickets,
    how: AtTickets,
    how: AtTickets,
    idle.dedup();
    idle.retain(|line| {
    idle: Vec<std::ops::Range<usize>>,
    if let Which::OneInWithPubLinesAlone(_) = which {
    installed: usize,
    kinds: std::collections::BTreeSet<String>,
    left_out: usize,
    lent: &'a NameTable<'s, 't>,
    let (cited, which) = match plant {
    let (kind, what, rest) = t.wrong.first().cloned().unwrap_or_default();
    let (mut out, mut folders) = (BTreeMap::new(), vec![dir.to_path_buf()]);
    let (mut resolve, all, mut opts) = session_over(modules, how, Some(cache), false, stack);
    let (mut resolve, roots, opts) = session_over(modules, how, cache, session_wanted, stack);
    let a = "from incr.Base use N, up\n\nunfoldable pub twice : N → N\ntwice q = up (up q)\n";
    let base = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\nunfoldable pub up : N → N\nup z = z\nup (s n) = s (up n)\n";
    let below = path
    let below: Vec<_> = below.iter().map(|p| p.to_str().expect("a name")).collect();
    let built = (!as_text).then(|| {
    let children = (cst.mods().into_iter())
    let cited = (stated.map(|line| line.module.clone()))
    let datas = (g.datas().iter().flatten()).map(|d| {
    let defs = (g.defs().iter().flatten()).map(|d| {
    let early = [
    let filled = modules.values().filter(|m| m.built.is_some()).count();
    let fills = Fills {
    let from_a_file = |m: &&crate::session::ModuleReport| {
    let from_a_record = |d: &&crate::session::DeclReport| {
    let g = &c.globals;
    let inner = Box::new(OfTheLibrary(MemoryModules(texts.collect())));
    let late = [
    let leaves = cst.uses();
    let line_of = |at: usize| {
    let link = |below: &str| {
    let m = "from incr.Base use N, z, s, up\nfrom incr.A use twice\n\nhelped : (q : N) → Id N (twice q) q\nhelped q = refl\n\nv : N\nv = up z\n\ncites : (q : N) → Id N (twice q) q\ncites q = go\n  where\n    go : Id N (twice q) q\n    go = helped q\n\nf : N\nf = z z\n\nabbrev f-again : N\nf-again = z\n\nopens : Id N v z\nunfolding v up\nopens = refl\n\nlast : N\nlast = s v\n";
    let modules = &modules;
    let modules: BTreeMap<String, Served> = (paths.iter())
    let mut all = Tally::default();
    let mut all: Vec<_> = defs.chain(datas).chain(records).collect();
    let mut idle: Vec<std::ops::Range<usize>> = (leaves.iter())
    let mut met: BTreeMap<String, usize> = BTreeMap::new();
    let mut modules = match ONLY_WHERE_CITED.get() {
    let mut nth_of_its_kind = nth_of_its_kind;
    let mut out = modules.clone();
    let mut paths = Vec::new();
    let mut sums: BTreeMap<(&str, &str), usize> = BTreeMap::new();
    let nth_of_its_kind = |edit: &super::edits::Edit| {
    let on_a_use_line = |at: usize| {
    let opts = CheckOptions {
    let others = (modules.iter_mut()).filter(|(name, _)| *name != "incr.HeaderNames");
    let over = |of: &str| {
    let parsed = (crate::token::lex(&text).ok())
    let plant = Plant::NoReadIsAskedOfWhatAPlainNameHolds;
    let planted = std::thread::spawn(move || a_share_of_the_edits(way, which, (0, 1), plant));
    let plugins = Plugins::new(vec![Arc::new(fills) as Arc<dyn Plugin>]).expect("one");
    let project = format!(r#"{{"name":"{ROOT}"}}"#);
    let records = (g.records().iter().flatten()).map(|r| {
    let resolve = WithPlugins::new(inner, plugins).expect("the root is a library");
    let roots: Vec<String> = all.iter().step_by(3).cloned().collect();
    let roots: Vec<String> = modules.keys().filter(|n| *n != ROOT).cloned().collect();
    let scenes = [
    let shares: Vec<_> = (0..threads)
    let shown: Vec<_> = all.wrong.iter().take(6).collect();
    let shows = [
    let shows = [
    let shows = ["a run that leaves files unopened says"];
    let shows = ["modules were filled anew for nothing"];
    let shows = ["warm and cold say, of a module that does not cite the edited one"];
    let shows = ["warm and cold say, of a module that does not cite the edited one"];
    let Some((cst, toks)) = parsed else {
    let src = super::edits::fixture().join("src");
    let stated = built
    let stated = |name: &str| -> Vec<String> {
    let t = planted.join().expect("the runs themselves go through");
    let texts = (modules.iter().filter(|(_, s)| s.built.is_none()))
    let threads = std::env::var("ANTT_EDITS_THREADS").ok();
    let threads: usize = threads.and_then(|n| n.parse().ok()).unwrap_or(6).max(1);
    let top = |more: &str| {
    let used = |leaf: &crate::cst::UseLeaf| {
    let way = (AtTickets::Each, cited);
    let word = |t: TokIx| toks.text(&text, t).to_string();
    let words: Vec<&str> = (0..toks.toks.len() as u32)
    m: &'a mut Filling<'e, 't>,
    made: usize,
    marks: bool,
    match below[..] {
    match which {
    modules
    modules: &BTreeMap<String, Served>,
    modules: &BTreeMap<String, Served>,
    modules: &BTreeMap<String, Served>,
    modules: BTreeMap<String, Served>,
    moved_by_a_line: usize,
    moved_by_a_name: usize,
    name: &str,
    names: &'a NameTable<'s, 'static>,
    NoFileIsThere,
    NoReadIsAsked,
    NoReadIsAskedOfWhatAPlainNameHolds,
    NoReadIsAskedOfWhatIsNotCited,
    NoReadIsAskedUnopened,
    Nothing,
    OfWhatALineAloneHolds,
    OldPacks,
    OneIn(usize),
    OneInWithPubLinesAlone(usize),
    only_where_cited: bool,
    opts.cache_below = vec![crate::session::Below {
    OtherHandles,
    OtherHandlesUnopened,
    out
    out
    path: &Path,
    plant: Plant,
    reported: usize,
    Served {
    session_wanted: bool,
    session_wanted: bool,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stack: antt_terms::StackBudget,
    stand: bool,
    STANDS_BELOW.set(false);
    STANDS_BELOW.set(stand);
    stands_below: bool,
    static AHEAD: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static ASKED_TOO_EARLY: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static BY_HAND_IN: std::cell::Cell<Option<&'static str>> = const { std::cell::Cell::new(None) };
    static FIRST_HANDLE: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
    static MENTIONS_AND_DROPS: std::cell::Cell<Option<(&'static str, &'static str)>> = const { std::cell::Cell::new(None) };
    static ONLY_PUB_LINES: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static ONLY_WHERE_CITED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static REMOVES_AT_A_FILL: std::cell::Cell<Option<std::path::PathBuf>> = const { std::cell::Cell::new(None) };
    static STANDS_BELOW: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    std::fs::create_dir_all(tree.join("src")).expect("a folder");
    std::fs::write(tree.join("antt-project.json"), project).expect("written");
    stood_below: usize,
    super::edits::texts_under(&super::edits::fixture().join("src"), &mut paths);
    super::with_large_stack(move |stack| {
    super::with_large_stack(move |stack| {
    super::with_large_stack(move |stack| {
    super::with_large_stack(move |stack| {
    super::with_large_stack(move |stack| {
    super::with_large_stack(move |stack| {
    super::with_large_stack(move |stack| {
    super::with_large_stack(move |stack| {
    super::with_large_stack(|stack| {
    super::with_large_stack(|stack| {
    super::with_large_stack(|stack| {
    super::with_large_stack(|stack| {
    taken: usize,
    taken_again: usize,
    text: String,
    text: String,
    texts: &[(&str, String)],
    the_edits_under_a_plug_in(AtTickets::AllButBodies, false, Which::OneIn(3));
    the_edits_under_a_plug_in(AtTickets::AllButBodies, true, Which::OfWhatALineAloneHolds);
    the_edits_under_a_plug_in(AtTickets::Each, false, Which::OneIn(1));
    the_edits_under_a_plug_in(AtTickets::Each, false, Which::OneIn(20));
    the_edits_under_a_plug_in(AtTickets::Each, false, Which::OneInWithPubLinesAlone(20));
    the_edits_under_a_plug_in(AtTickets::Each, false, Which::OneInWithPubLinesAlone(3));
    the_edits_under_a_plug_in(AtTickets::Each, true, Which::OfWhatALineAloneHolds);
    the_edits_under_a_plug_in(AtTickets::Each, true, Which::OneIn(20));
    the_edits_under_a_plug_in(AtTickets::Each, true, Which::OneIn(3));
    the_edits_under_a_plug_in(AtTickets::One, false, Which::OneIn(3));
    tree: &Path,
    unopened: usize,
    unread: usize,
    unread_under_the_flag: usize,
    use antt_text::digest::HashedAsStored as _;
    which: Which,
    while let Some(folder) = folders.pop() {
    wrong: Vec<(String, &'static str, String)>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    }];
#[derive(Clone)]
#[derive(Clone, Copy, PartialEq, Debug)]
#[derive(Clone, Copy, PartialEq, Debug)]
#[derive(Default)]
#[ignore = "a minute or more: devloop.sh runs it without --landing"]
#[ignore = "a minute or more: devloop.sh runs it without --landing"]
#[ignore = "minutes: run it by hand after a change to the cache (see the doc comment)"]
#[ignore = "minutes: run it by hand after a change to the cache"]
#[ignore = "minutes: run it by hand after a change to the cache"]
#[ignore = "minutes: run it by hand after a change to the cache"]
#[ignore = "minutes: run it by hand after a change to the cache"]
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
) -> (WithPlugins<'static>, Vec<String>, CheckOptions) {
) -> BTreeMap<String, Served> {
) -> LibraryChecked {
) -> LibraryChecked {
) -> Served {
) -> Tally {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//!
//!
//!   goes unrecorded would be a stale yes. Only `tests/plugin_looks.rs` holds that. (The reads by name that are
//!   held here are antt's own, for a `use` line.)
//!   plug-in that asks by name ([`Filling::named`]) has its files held to the rows that it read, which is finer, and where a look that
//!   the text. What is judged by its reads is the files of the modules that IMPORT the edited one.
//!   those over a small tree of its own. No edit is made there, and none of the three is met here.
//! # What it does not hold
//! ([`Filling::imports`]). In the other it takes a table only of a module that the text cites ([`Filling::import`]), does not read the `use`
//! ([`ONLY_WHERE_CITED`]). Of an import for which a module has only such a line, no hash of the table then stands in the module's file:
//! **The gate runs a sample:** of each kind of edit the first, and every twentieth after it, in both ways; and every edit of a module that
//! **The plug-in asks for its imports' tables in two ways.** In the one it takes the table of every stated import
//! - **A plug-in's own reads by name.** What this plug-in itself takes of an import is the whole table, to hand it to the scope checker. A
//! - **The edited module's own file.** A built module's text is here the module's whole source, so that file always falls to the hash of
//! - A change of [`crate::plugin::PluginModule::identity`] with no change of the text; a plug-in's syntax and tactics. `tests/identity.rs` holds
//! - a run over the warm run's record packs alone, with the checked files removed.
//! - a run over what the warm run left, which must take every file that can be taken;
//! - a run whose caller wants nothing of the session, which leaves unopened what it can: other code judges those files;
//! - a run with the edit undone, which must take the old files again;
//! - No control spoils a pack as it is written out. The one for the packs puts old ones in their place.
//! - The three modules that name a module by a whole path alone ([`BY_PATH_ALONE`]); a project file; any tree but the fixture.
//! `tests/edits.rs` makes those edits under a host that drives an entry, and holds a check from the groups' records to one from none. It
//! another holds by a `use` line alone. No gate runs the whole set. It is for a run by hand after a change to the cache, the loader or
//! each group that the surface builder can express again through it, at tickets. The tree is checked by [`check_modules`].
//! file of a module that the edit broke. Then come:
//! fixture as built modules ([`crate::plugin::BuiltModule`]): its `fill` has antt's own scope checker read the module's text, and builds
//! For each edit the tree is checked COLD, over an empty cache folder, and WARM, over a copy of the folder as it was before the edit. The
//! kernel's items, and the bytes of the checked files that they leave. One difference is allowed: the warm folder may keep the old
//! lines of which the text uses nothing, and states, beside the imports that its lines name, what it reaches through them
//! of that import the file is held to what antt itself read for the line. One module is given such lines with plain names, as data, so
//! on a quiet box, and 24 on a busy one.) That command also runs the two samples that a landing's gate leaves out.
//! own. Eight controls plant a fault each and see it found ([`Plant`]).
//! says what it leaves out: a built module's CHECKED FILE. That is held here. A plug-in serves the modules of the oracle's `incr`
//! that reads by name are all that its file is held to ([`BY_A_PLAIN_NAME`]).
//! The incremental oracle's edits, made under a plug-in that FILLS the fixture's modules.
//! two must agree in each module's verdict, what stopped it, the reports of what is not admitted, the handles of its tickets, the
//! what a checked file holds: `cargo test -p antt-elab --lib -- --ignored tests::filled`. (Three of its four tests took 11 minutes together
//! With no edit every file is taken. No warm run fills a module only to write the file that was there. No run may meet a fault of antt's
/// ([`crate::records::KEEP_GENERATIONS`]), so a warm run's differs from a cold one's by design. What a pack is good for is held by a run
/// ([`crate::session::Modules::resolve`]).
/// (Which of the two it was, a file or a record, the test cannot tell: the flag blinds both.)
/// `cargo test -p antt-elab --lib -- --ignored tests::filled`.
/// `e` comes to mention `dv` by unfolding `u0`, whose statement leads nowhere near it. So under `allow_holes` only the directory of `K`, which is loaded for its hole, names the module of `dv`.
/// `modules`, where each module that is filled states, beside the imports that its `use` lines name, the modules that it reaches through
/// A check of each third module, over `below`, from which the others' files are taken. `stand`: [`Plugin::stands_below`].
/// A fault that a control plants, to see whether these tests would notice it. Each is aimed at one of the comparisons.
/// A host's builder makes a node for a global and then uses it nowhere: the term that it submits does not hold the node. The global is a definition of a cached module that
/// A module of the fixture that is given, as data, `use` lines for another, of which it uses nothing: the module, the other as a line
/// A module of the tree as the plug-in serves it.
/// A module that is not read enters unjudged only over the files over which it was judged. Here every line is made to hold, so `X` stands though `A` beneath it is made anew with another
/// A session that prints loads by need too. Each filled module of the fixture is printed by itself over a full cache folder, for a caller that wants nothing of the
/// A set lists the set of the module below it by its row. Nothing starts over where such a module is opened late.
/// An author's right sides under a host's signatures and patterns: Rattle's shape.
/// and all told it leaves kernel items out and modules shut.
/// and the other's file stands or falls by what antt itself read for the line. (A sample has next to none of these edits.)
/// And with a plug-in that takes the table of an import only if it cites the module ([`ONLY_WHERE_CITED`]).
/// And with modules that are opened only when they are needed ([`ONLY_PUB_LINES`]).
/// Another run writes anew the file of a module that this run did not read at its turn and has opened since. The file that is made above it gets no mark that it cannot be judged apart.
/// antt reads for the lines is what the other's table says of a spelling. Where the plug-in takes a table only of what it cites, the
/// antt's scope checker as the front end of a filling: `tests/entry.rs`'s `Driver`, over a [`Filling`].
/// axiom; only modules that are not read lead to it.
/// before it is filled, and this plug-in reads them off the `use` lines. (As texts they fare no better here: the resolver of these
/// body. The check starts over, and refuses what rests on `X`.
/// edits is gone through until one shows it, in a comparison that it is aimed at: one of `shows`, with `words` in what is said of it.
/// Every edit of a module that another holds by a `use` line alone: it uses nothing of what the line brings, so the plug-in takes no table,
/// Every edit. For whoever changes the cache, the loader or what a checked file holds:
/// Everything that the kernel holds after a run: each item's name and hashes, sorted.
/// group that the surface builder can express again through it, placed as `how` says.
/// Groups that are submitted ahead fare as those whose verdicts the plug-in waits for: all of them ahead, or every second; on this thread alone, or with helpers.
/// How many declarations a run installed from records.
/// If that module stayed shut, the load of `K` would be refused and `K` made from source.
/// makes one, so of two roads that are compared here one often has none, and a warm run's keeps lines that a cold run has no cause to make. `tests/standing.rs` holds the records.
/// module's file is held, as to the other, to those reads, and to the other's having a file. [`a_share_of_the_edits`] reads the file to
/// named hangs on the `pub` of `mod` lines.)
/// Of a chain of filled modules, an edit of the top one opens two below it, and the others when one of their items is needed. The run says what a run says that
/// Of each kind of edit the first, and each `one_in`th after it. (The list is sorted by kind, so a plain stride would pass whole kinds by.)
/// Of the edits `which`, the one number `first` and each `step`th after it. `cited`: [`ONLY_WHERE_CITED`]. With a fault planted it ends at
/// opens all, of refusals and of axioms too, and leaves the same files. An edit of a module that nothing opens still moves what stands above it.
/// Over modules that are not read a refusal has the words of a run from nothing, and each module is told once. `P.c` is private to `P`, and is visited, since it states an
/// pack counts how often it was written, and keeps a record that nobody uses any more for some rewrites
/// parse is served as a text: a host builds nothing from such a one.
/// see that. (The fixture's own idle line that matters names a member, for which antt reads a row too.)
/// Serves the modules of a tree. It fills a module by having antt's own scope checker read the module's text, and building each
/// session and for one that wants it whole. The two get one print, to the byte and to the place, and the same reports. Neither writes a file. The first never starts over,
/// tests holds its texts in memory, and finds no module for a path in a term.) They are left out, and so are the edits of their files.
/// that must read it ([`a_share_of_the_edits`], the last pair of runs). The records of what was judged (`crate::judged`; [`super::records_in`]) are left out too: only a run that may leave modules unopened
/// The checked files under `dir`, each by its place there, with its bytes. The record packs, in the folder `records`, are left out: a
/// The controls: the comparisons above are seen to find a difference. A fault is planted ([`Plant`]), and a fortieth of the
/// The edits `which` of the fixture under the plug-in, with what it builds placed as `how` says. ANTT_EDITS_THREADS threads (6) share
/// the first edit at which a difference shows.
/// The fixture's library.
/// The fixture's modules as the plug-in serves them, by name.
/// The module `name`, whose file in the fixture is `path`, with the text `text`, as the plug-in is to serve it. A text that does not
/// The modules of `modules` that have a `use` line for the module `import`, and use nothing of what their lines for it bring.
/// The modules of the fixture that name a module by a whole path alone, with no `use` line for it. A built module states its imports
/// The same, with an author's right sides under a host's signatures and patterns.
/// The texts of a tree under the test's plug-in, in `tree`: the first is the library's root, and `tree` holds its project file.
/// The texts of the tree that the plug-in does not fill. A path begins with the library's name. A root of the session may be plain, as a project's resolver has it
/// The whole name of the module at `path` of the fixture.
/// them.
/// them. It cites none of those, and has no line for them. (Only children of the library's root: whether a module further down may be
/// tickets, or all at one, and for what a host declares by hand, at tickets and at ranges of the text ([`BY_HAND_IN`]): each declaration that has a hole or rests on one is told from the cache as the run that filled the module told it, goals and all, and nothing else is.
/// Under `allow_holes`, what a run says of holes does not hang on what the cache held, for modules that a plug-in fills too, whose nodes and goals stand at
/// waits to be loaded by need, and the node shares its place with the head of an application that leaves an implicit argument out, of which antt says what to
/// What a run says, as far as a run that takes a module from its checked file says the same as one that fills it.
/// What a session over the tree `modules` is opened on: the resolver with the plug-in, every module but the library's root, and the options.
/// What a thread has to say of its share of the edits.
/// What the gate runs.
/// Which edits are gone through.
/// With no record pack a group's rows come from the entry's walk, unless the group was rewritten ([`crate::incr::key::is_as_hashed`]), as those of `incr.UsesSets` are.
/// write. The check does not start over.
/// writes it, and the names that the lines bring. Neither has an import in its text. The names are plain ones, of no member, so all that
];
const BY_A_PLAIN_NAME: (&str, &str, [&str; 2]) = ("incr.DerivA", "incr.Twins", ["L", "R"]);
const BY_PATH_ALONE: [&str; 3] = [
const N_OF_THE_TREE: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n";
const ROOT: &str = "incr";
const STANDS: crate::session::CheckedFile =
enum Plant {
enum Which {
fn a_file_left_unopened_that_brings_other_handles_than_a_fill_is_seen() {
fn a_file_left_unopened_though_what_it_read_has_changed_is_seen() {
fn a_file_or_a_record_that_is_used_though_what_it_read_has_changed_is_seen() {
fn a_file_that_brings_other_handles_than_a_fill_is_seen() {
fn a_file_that_is_held_by_a_use_line_alone_and_taken_though_that_has_changed_is_seen() {
fn a_file_that_is_held_by_reads_by_name_alone_and_taken_though_they_have_changed_is_seen() {
fn a_file_that_is_loaded_for_its_hole_opens_the_modules_that_its_directory_names() {
fn a_file_that_is_written_anew_beneath_leaves_no_mark_where_it_was_not_read() {
fn a_filled_module_is_opened_when_it_is_needed() {
fn a_filled_modules_file_is_the_same_with_packs_and_without() {
fn a_global_that_a_builder_mentions_and_drops_costs_no_start_over() {
fn a_module_that_is_not_read_does_not_stand_over_other_files() {
fn a_module_that_is_not_read_though_it_has_changed_is_seen() {
fn a_module_with_nested_sets_is_opened_late() {
fn a_pack_whose_records_are_installed_though_what_they_read_has_changed_is_seen() {
fn a_planted_fault_is_seen(plant: Plant, shows: &[&str], words: &str) {
fn a_refusal_over_modules_that_are_not_read_is_worded_as_from_nothing() {
fn a_run_that_fills_what_it_could_have_taken_is_seen() {
fn a_sample(one_in: usize) -> Vec<super::edits::Edit> {
fn a_share_of_the_edits(
fn a_twentieth_of_the_edits_with_a_ticket_for_each_place() {
fn a_twentieth_of_the_edits_with_modules_that_are_opened_late() {
fn a_twentieth_of_the_edits_with_tables_taken_only_where_cited() {
fn check(
fn check_a_third(
fn each_module_has_one_print_by_need_and_whole() {
fn every_edit_of_what_a_use_line_alone_holds() {
fn every_edit_of_what_a_use_line_alone_holds_with_written_bodies_under_tickets() {
fn every_edit_with_a_ticket_for_each_place() {
fn every_third_edit_with_modules_that_are_opened_late() {
fn every_third_edit_with_one_ticket_for_each_group() {
fn every_third_edit_with_tables_taken_only_where_cited() {
fn every_third_edit_with_written_bodies_under_tickets() {
fn filled_tree(
fn groups_that_are_submitted_ahead_fare_as_those_that_are_waited_for() {
fn have_an_idle_line_for(modules: &BTreeMap<String, Served>, import: &str) -> Vec<String> {
fn name_of(path: &Path) -> String {
fn served(
fn session_over(
fn stating_all_that_they_reach(modules: &BTreeMap<String, Served>) -> BTreeMap<String, Served> {
fn the_edits_under_a_plug_in(how: AtTickets, cited: bool, which: Which) {
fn the_fixture(stack: antt_terms::StackBudget) -> BTreeMap<String, Served> {
fn under_allow_holes_a_filled_module_from_the_cache_says_what_rests_on_a_hole() {
impl Admit for Filler<'_, '_, '_, '_> {
impl crate::session::Modules for OfTheLibrary {
impl Plugin for Fills {
pub(super) fn files(dir: &Path) -> BTreeMap<std::path::PathBuf, Vec<u8>> {
pub(super) fn installed(c: &LibraryChecked) -> usize {
pub(super) fn kernel_items(c: &LibraryChecked) -> Vec<(String, String, String)> {
pub(super) fn said(c: &LibraryChecked) -> Vec<String> {
pub(super) fn taken(c: &LibraryChecked) -> usize {
struct Filler<'a, 'e, 't, 's> {
struct Fills {
struct OfTheLibrary(MemoryModules);
struct Served {
struct Tally {
thread_local! {
use crate::ast::GlobalId;
use crate::fmt::FmtScope;
use crate::names::NameTable;
use crate::plugin::{
use crate::scope::{
use crate::session::entry::{Built, ImportLine, UseLine};
use crate::session::{
use crate::span::Span;
use crate::token::TokIx;
use std::collections::BTreeMap;
use std::path::Path;
use std::sync::Arc;
use super::build::AtTickets;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
