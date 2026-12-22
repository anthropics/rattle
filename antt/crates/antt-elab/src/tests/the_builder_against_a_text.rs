
















































































































































                            .clone()
                            .global
                            .import("Prim.Axiom")
                            .named("Lem")[0]
                            .unwrap()
                            .unwrap()
                         head: fn(Base, NameRef<'t>) -> PatHead<'t>|
                         word: &str,
                        "admitted",
                        "h = go where go = inner where inner calls itself",
                        "M.use",
                        && !d.depends_on_holes.iter().any(is_an_axiom),
                        &["A", "C"],
                        &came,
                        &fin.globals,
                        &fin.report.decls,
                        ..opts.clone()
                        .any(|n| e.name.contains(n))
                        .expect("held")
                        .iter()
                        .mentions
                        .name;
                        .named(name)
                        .unwrap_or_else(|| panic!("{}: no item {name}", path.display()))
                        allow_holes: true,
                        brand,
                        d.body.is_assumed().then(|| d.name.to_string()),
                        d.mentions.clone(),
                        false,
                        false,
                        fin.imported.iter().map(|m| m.name.clone()).collect(),
                        found.extend(bodiless);
                        g.app(f, Argument::Levels(vec![Level::num(0)]), at),
                        g.universe(Level::num(1), at),
                        kind: BinderKind::Cof,
                        LamBind::Typed { name: x, ty: ann },
                        LamBind::TypedAgain { name: y },
                        let (mentions, bodiless) = by_views(&k);
                        lines,
                        marker: at,
                        opts.clone(),
                        records,
                        todo.extend(mentions);
                        ty: p,
                        w.entry
                        || (l.starts_with("module ") && !l.starts_with("module _"))
                        || (unmarked.starts_with("from ") && unmarked.contains(" use"))
                        || (unmarked.starts_with("mod ") && !unmarked.starts_with("mod _"))
                    "name-refused".to_string(),
                    "two NameRefs, mode {mode}, with the one-NameRef run's records as without"
                    "VERDICT function | a second declaration of a name | {} | {}",
                    "{case}: {} is {:?}: {}",
                    "{}: {}",
                    "{}: {}: on holes {:?}, on axioms {:?}",
                    &kg.def(kg.lookup(&v.name).expect("a definition"))
                    &src,
                    (
                    (
                    (arrow(g, d, c, at), g.lam(vec![LamBind::Name(x)], t, at))
                    (base.bool_, t)
                    (checked.decls.iter()).any(|r| r.name == *name && r.status == axiom)
                    (g.universe(Level::num(0), at), g.global(one, at))
                    (g.universe(Level::num(0), at), g.global(two, at))
                    (g.universe(Level::num(0), at), g.hole(None, None, at))
                    (t, base.bool_)
                    )
                    )
                    )
                    ),
                    );
                    ..opts.clone()
                    .and_then(|k| globals.body_hash(k)))
                    .and_then(|k| globals.iface_hash(k)))
                    .any(|w| n.contains(w))
                    .chain(&d.depends_on_axioms)
                    .cloned()
                    .collect();
                    .collect();
                    .collect();
                    .exports
                    .iter()
                    .iter()
                    .lookup(kernel_name)
                    .lookup(kernel_name)
                    .map(|(label, part)| (w.name(label, 1), TuplePattern::name(*part)))
                    .map(|i| i.spelling.clone())
                    .named(name)
                    .names
                    .or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string()))
                    .unwrap_or_else(|| "(a panic that is no text)".into()),
                    .unwrap_or_else(|| panic!("{}: no item {name}", path.display()));
                    ["by_cases", "inner", "helper"]
                    ],
                    _ => panic!("nothing came back"),
                    allow_holes: true,
                    ArgPat::explicit(Pat::var(x)),
                    ArgPat::explicit(Pat::var(x0)),
                    ArgPat::explicit(Pat::var(x1)),
                    ArgPat::explicit(Pat::var(xs)),
                    args.push(Some(g.constructor_ref(vec![base.tru], at)));
                    at,
                    at,
                    at,
                    Bind::Domain {
                    bodiless_under(r, &by_structs),
                    body,
                    body: t,
                    brand,
                    BTreeSet::from([name.clone()]),
                    BTreeSet::new(),
                    by_views(name).0,
                    call = g.app(call, Argument::Explicit(x), at);
                    Came::Back(s) => s.reports[0].depends_on_holes.clone(),
                    CheckOptions {
                    cof: Cof::eq(Dim::var(x), Dim::ZERO),
                    cons: &[(&str, usize)],
                    d.depends_on_axioms
                    d.depends_on_axioms.iter().all(is_an_axiom)
                    d.depends_on_holes,
                    d.name,
                    d.name,
                    d.status,
                    d: (&str, usize),
                    DataName::Record(r) => &kg.record(r).expect("held").mentions,
                    DataName::Sort(s) => &kg.data(s.data).expect("held").mentions,
                    dirs.push(p)
                    e.to_string().chars().take(200).collect(),
                    exports,
                    false => format!("{}:{}", r.status.name(), kinds.join("+")),
                    false => w.row("Lem", |e| e.site.file == AXIOM_FILE),
                    fields.push((l, g.constructor_ref(vec![base.tru], at)));
                    files.push(p)
                    g.constructor_decl(&[n], ty);
                    g.constructor_ref(vec![base.tru], at),
                    g.constructor_ref(vec![base.tru], at),
                    g.constructor_ref(vec![eq[1]], at),
                    g.global(base.bool_, at),
                    g.lam(vec![LamBind::Record(fields.into())], body, at),
                    g.local(kk, at),
                    g.local(m, at),
                    g.misuse().map(|m| &m.kind),
                    g.pat_con(PatHead::Con(vec![base.zero]), Vec::new(), at),
                    g.universe(Level::num(1 + up), at),
                    g.universe(Level::num(up), at),
                    h.case(
                    head_parts: vec![at],
                    head_parts: vec![at],
                    head_parts: vec![at],
                    head_parts: vec![at],
                    head_parts: vec![at],
                    if seen.insert(k.clone()) {
                    ItemRef::Data(d) => g.data(d).unwrap().sorts[0].name.clone(),
                    ItemRef::Def(d) => g.def(d).unwrap().name.clone(),
                    ItemRef::Record(r) => g.record(r).unwrap().name.clone(),
                    kind: BinderKind::Implicit,
                    let (d, c) = (g.universe(l, at), g.global(base.bool_, at));
                    let axiom = antt_elab::session::Status::Axiom;
                    let built = g.function(own, ty);
                    let c = g.constructor_ref(vec![base.tru], at);
                    let came = w.close(built);
                    let d = g.def(d).unwrap();
                    let f = g.global(lem, at);
                    let l = l(g, at);
                    let name = kernel
                    let t = g.constructor_ref(vec![base.tru], at);
                    let ty = g.sibling(dn, at);
                    let unmarked = (l.trim_start_matches("unfoldable ")).trim_start_matches("pub ");
                    let x = w.var("x", 0);
                    name: a,
                    named(x, d),
                    None => name,
                    one_line: bool|
                    one_name_ref_twice(w, base, mode)
                    path.display(),
                    path.display(),
                    PatHead::Con(vec![base.suc]),
                    pats,
                    pats: vec![ArgPat::explicit(f), ArgPat::explicit(Pat::anon(blank))],
                    pats: vec![ArgPat::explicit(p)],
                    pats: vec![ArgPat::explicit(p)],
                    pats: vec![ArgPat::explicit(t), ArgPat::explicit(Pat::var(y))],
                    recorded_join_importing(
                    solved,
                    Some(bare) => bare.to_string(),
                    Some(MisuseKind::OtherEntry)
                    stands,
                    t = g.app(t, Argument::Explicit(c), at);
                    the_type(w, g, base, at),
                    told(
                    true => r.status.name().to_string(),
                    true => {
                    twin_wheres(w, base, second)
                    two_gos(w, base, crossed)
                    ty: u,
                    under(&v.name),
                    unmarked.starts_with("use ")
                    v.name
                    vec![
                    vec![ArgPat::explicit(Pat::var(kk))],
                    verdict(&came),
                    want.extend(by_views(&name).1);
                    want.extend(under(&name));
                    words(&came)
                    words(came)
                    }
                    }
                    },
                    },
                "",
                "",
                "",
                "",
                "",
                "",
                "",
                "",
                "(its twin, with the parameter itself written: nothing to keep)"
                "a recursive call: another text than the variable at the matched type's parameter"
                "A, B, C, D: a module more between the two",
                "A, C, D, another file under the name A",
                "B, A, C, D: a module more above the two",
                "C, A, D: the two have changed places",
                "def" => {
                "f",
                "false",
                "g",
                "hole_in = {hole_in}"
                "M",
                "malformed",
                "misuse:OtherGroup",
                "no panic",
                "one module: a, b, c, use, too: a definition more between the two",
                "one module: a, c, use, too, its records",
                "one module: c, a, use, too: the two have changed places",
                "status={} notes={} aux={} unadmitted={:?} holes={:?} assumed={} reused={} steps={}/{} iface={} body={} admission={:?} trust=({:?},{:?},{:?}) modules={modules:?}",
                "the same join, its records",
                "the use at a place that holds another word",
                "the use at a place that holds the variable's name",
                "true",
                "true",
                "two of one sort",
                "use admitted reused=true, too admitted reused=true",
                "use admitted reused=true, too admitted reused=true",
                "use admitted reused=true, too admitted reused=true",
                "use admitted reused=true, too admitted reused=true",
                "use admitted reused=true, too admitted reused=true",
                "use admitted reused=true, too admitted reused=true",
                "use admitted reused=true, too admitted reused=true",
                "use rejected:TypeMismatch reused=false, too admitted reused=true",
                "use=skipped:DependsOnUnadmitted reused=false",
                "VERDICT op_app | a plain function as an operator's head, {what} | {} | {}",
                "y",
                "z",
                "{}: two items of one name",
                &(verdict(&came) != "panic").to_string(),
                &(warm == fresh).to_string(),
                &["A", "B", "C"][..],
                &["A", "B", "C"][..],
                &["A", "C"][..],
                &["A", "C"][..],
                &["A", "C"][..],
                &["B", "A", "C"][..],
                &["C", "A"][..],
                &["C", "A"][..],
                &["M.Bool".into()][..]
                &[],
                &came,
                &came,
                &closed.is_ok().to_string(),
                &closed.is_ok().to_string(),
                &format!(
                &format!("(the kernel holds no {name})"),
                &format!("a block of {what} builder closes"),
                &format!("after the other entry is gone, handle {k}"),
                &format!("its block {k} closes"),
                &format!("open of {what} as if a record"),
                &format!("the kernel holds {name}"),
                &format!("the use of the second f, {what}"),
                &format!("{what}: the packs given back are a fresh run's"),
                &kernel_def(&fin, name),
                &kernel_def(&fin, name),
                &mut MemoryModules(Default::default()),
                &run(&packs, mode).0,
                &run[3],
                &src,
                &without,
                (
                (
                (
                (
                (
                ("f", 0),
                ("z", 1),
                (&["dE"], &["dO"])
                (&["k"], &["k"])
                (g.global(base.bool_, at), g.constructor_ref(vec![con], at))
                (g.global(base.bool_, at), g.global(id, at))
                (g.global(base.bool_, at), t)
                (g.global(p, at), g.record_lit(fields, at))
                (g.global(ty, at), g.constructor_ref(vec![con], at))
                (g.universe(Level::num(ty), at), g.global(body, at))
                (globals
                (globals
                (lp, g.constructor_ref(vec![base.tru], at)),
                (lq, idh_true(g, at)),
                (p, call)
                (p.downcast_ref::<String>().cloned())
                (v.mentions, bodiless.then(|| v.name.to_string()))
                (x, g.constructor_ref(vec![base.tru], at)),
                (y, g.constructor_ref(vec![base.zero], at)),
                )
                )
                )
                )
                )
                ))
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
                ..opts
                ..opts
                ..opts
                ..opts.clone()
                .all(|name| words(&came).contains(name))
                .and_then(|d| d.sorts.first().map(|s| s.name.to_string())),
                .and_then(|name| Var::named(&mut names, &name, at));
                .any(|i| w.entry.global(i.global).unwrap().site.file == DERIVE_FILE)
                .assumed
                .assumed
                .clone()
                .collect(),
                .collect::<Vec<_>>()
                .count()
                .count()
                .data(id)
                .decls
                .depends_on
                .expect("the kernel holds it")
                .expect("the kernel holds it")
                .expect("the kernel holds it");
                .expect("use is reported");
                .filter(|d| d.kind != antt_elab::report::DeclKind::Set)
                .filter(|d| matches!(d.status, antt_elab::session::Status::Admitted) || d.assumed)
                .filter(|e| {
                .filter(|n| ["Fiber", "IsContr", "Equiv"].contains(&n.as_str()))
                .find(|d| d.name == "use")
                .find(|k| &*k.name == kernel_name)
                .iter()
                .iter()
                .join(" = ")
                .len()
                .len()
                .map(|(m, t)| (m.to_string(), t.to_string()))
                .map(|e| e.message.finding())
                .map(|t| print.term(&[], t))
                .map_err(|e| e.at(at))
                .map_or("not stopped".to_string(), |e| e.kind.name().to_string()),
                .module_header(Vec::new(), at)
                .module_header(Vec::new(), at)
                .module_header(Vec::new(), at)
                .next()
                .push(format!("{what}: expected {expected}, got {got} ({words})"));
                .to_hex(),
                .to_hex(),
                .to_string(),
                .to_string(),
                .to_string(),
                .to_string(),
                .to_string(),
                .to_string(),
                .unwrap();
                .unwrap();
                .unwrap();
                .unwrap_or_default(),
                // (a `ruleset` is a name for a list: the kernel holds no item for it)
                // (a report's own name is as declared; an auxiliary's is the kernel's)
                // (and its list writes the module's own items bare)
                // (each list is the struct's own, as names)
                // (on which of the two lists a name stands goes by its own report)
                // word : Type l → Bool ; word = λ x. true
                ["by_cases", "inner", "helper"]
                ],
                ],
                ],
                ];
                _ => "another",
                _ => match kg.lookup_data(&v.name).expect("a data type or a record") {
                allow_holes: true,
                allow_holes: true,
                allow_holes: true,
                allow_holes: true,
                ArgPat::explicit(last),
                ArgPat::explicit(Pat::var(m)),
                ArgPat::explicit(Pat::var(n)),
                ArgPat::explicit(r),
                args.extend((0..open).map(|_| None));
                arrow(g, dom, cod, at),
                arrow(g, dom, cod, at),
                assert!(
                assert!(
                assert_eq!(
                assert_eq!(!list(&came).is_empty(), over_a_hole_first, "M.x");
                assert_eq!(kernel.named(&v.name).as_ref(), Some(v));
                assert_eq!(list(&came).is_empty(), over_a_hole_first, "N.x");
                assert_eq!(said, want, "{}: {}", path.display(), d.name);
                assert_eq!(v.mentions, theirs, "{}: {}", path.display(), v.name);
                assert_eq!(verdict(&came), "admitted", "{}", words(&came));
                assumed,
                at,
                at,
                at,
                at,
                at,
                at,
                at,
                at,
                at,
                at: Span::new(0, 0),
                Blank::at(&mut w.names, place(&src, "_", usize::from(word == "f"))).unwrap();
                block,
                body = g.app(s, Argument::Explicit(body), at);
                body,
                body,
                body,
                body,
                body,
                branded(|brand| mutual_blocks(brand, hole_in, opts.clone())),
                branded(|brand| recorded_join(brand, opts.clone(), &packs, above, false, true));
                branded(|brand| {
                c,
                c,
                c,
                CheckOptions {
                continue;
                continue;
                d.assumed,
                d.auxiliary.len(),
                d.depends_on_holes,
                d.depends_on_unadmitted,
                d.notes.len(),
                d.reused,
                d.status.name(),
                d.steps.elaboration,
                d.steps.kernel,
                e.name == name && pick(e)
                Err(e) => (
                expected,
                false => b2.group(&[], &[&m2]),
                false,
                false,
                false,
                false,
                first_arg = g.app(h, Argument::Explicit(first_arg), at);
                fixity: None,
                for _ in 0..2 {
                for _ in 0..given {
                for l in labels {
                for n in names {
                for name in std::iter::once(&*declared).chain(d.auxiliary.iter().map(|a| &*a.name))
                for x in args {
                found
                g.app(fv, Argument::Explicit(t), at)
                g.app(fx, Argument::Explicit(y), at),
                g.app(fx, Argument::Explicit(y), at),
                g.constructor_decl(&names, ty);
                g.constructor_ref(vec![base.fls, base.tru], at),
                g.constructor_ref(vec![base.tru, base.bool_], at),
                g.constructor_ref(vec![base.tru, base.fls], at),
                g.constructor_ref(vec![base.tru, base.tru], at),
                g.constructor_ref(vec![base.tru], at),
                g.constructor_ref(vec![base.tru], at),
                g.constructor_ref(vec![base.tru], at),
                g.constructor_ref(vec![base.tru], at),
                g.constructor_ref(vec![base.tru], at),
                g.constructor_ref(vec![base.zero, base.tru], at),
                g.constructor_ref(vec![base.zero, base.tru], at),
                g.constructor_ref(vec![base.zero, base.tru], at),
                g.constructor_ref(vec![base.zero], at),
                g.constructor_ref(vec![base.zero], at),
                g.constructor_ref(vec![d1[1], d2[1]], at),
                g.constructor_ref(vec![d1[1], d2[1]], at),
                g.constructor_ref(vec![GlobalId(u32::MAX)], at),
                g.derived(base.bool_, Derived::Ap(base.suc), at),
                g.derived(base.bool_, Derived::Ap(third), at),
                g.derived(base.nat, Derived::Tail(base.suc, 7), at),
                g.derived(base.tru, Derived::Diag, at),
                g.derived(not_a_sort, Derived::NoConfusion, at),
                g.global(base.bool_, at),
                g.global(base.bool_, at),
                g.global(base.bool_, at),
                g.global(base.bool_, at),
                g.global(base.bool_, at),
                g.global(base.bool_, at),
                g.global(base.bool_, at),
                g.global(base.bool_, at),
                g.global(base.bool_, at),
                g.global(base.bool_, at),
                g.global(base.bool_, at),
                g.global(base.bool_, at),
                g.global(base.bool_, at),
                g.global(base.bool_, at),
                g.global(base.bool_, at),
                g.global(base.bool_, at),
                g.global(base.bool_, at),
                g.global(base.bool_, at),
                g.global(base.bool_, at),
                g.global(base.nat, at),
                g.global(base.nat, at),
                g.global(base.nat, at),
                g.global(base.nat, at),
                g.global(base.nat, at),
                g.global(d1[0], at),
                g.global(d2[0], at),
                g.global(unit, at),
                g.lam(
                g.lam(vec![LamBind::Name(outer)], l, at),
                g.lam(vec![LamBind::Name(x)], body, at),
                g.lam(vec![LamBind::Name(y0), LamBind::Name(y1)], body, at),
                g.lam(vec![LamBind::Typed { name: x, ty: ann }], body, at),
                g.local(a2, at)
                g.op_app(op, vec![at], Vec::new(), at),
                g.pat_con(PatHead::Con(vec![b]), Vec::new(), at),
                g.pat_con(PatHead::Con(vec![base.zero]), Vec::new(), at),
                g.pi(vec![named(x, d)], c, at),
                g.universe(Level::num(0), at),
                g.universe(Level::num(0), at),
                g.universe(Level::num(1 + up), at),
                g.universe(Level::num(up), at),
                global: base.bool_,
                h.case("(the first declaration of the name)", &came, expected);
                h.said("it is not admitted", &turned_away(&came), "", "true");
                h.said("its report names it", &s.reports[0].name, "", "six");
                h.said(what, &v, &w, expected);
                head_parts: vec![at],
                head_parts: vec![at],
                head_parts: vec![at],
                if p.is_dir() {
                ItemKind::Definition { has_body: true },
                ItemRef::Data(d) => (g.data(d).unwrap().mentions.clone(), None),
                ItemRef::Def(d) => {
                ItemRef::Record(r) => (g.record(r).unwrap().mentions.clone(), None),
                items += 1;
                k.admission,
                kernel.named("")
                kernel.named("Ev"),
                kernel.named(&own_item("ez")),
                kernel.named(&own_item("os")),
                kind: BinderKind::Implicit,
                kinds.dedup();
                let (a, b, c) = (w.var("a", 0), w.var("b", 0), w.var("c", 0));
                let (f, v, t) = (g.global(k.first, at), g.local(a2, at), g.global(k.t, at));
                let (mut seen, mut found, mut todo) = (
                let (one, two) = if over_a_hole_first {
                let (pf, pm, pa_) = (g.global(pick_n, at), g.local(m, at), g.global(k.a, at));
                let _ = g.constructor_ref(vec![base.fls], at);
                let args = [
                let b = g.global(base.bool_, at);
                let bare = |name: String| match name.strip_prefix(&own_item("")) {
                let base = w.base();
                let bodiless = v.kind == ItemKind::Definition { has_body: false };
                let body = g.local(a, at);
                let c = g.constructor_ref(vec![base.tru], at);
                let came = w.define(("T", 0), |_, g, at| {
                let came = w.define(("use", 0), |_, g, at| {
                let came = w.define(("x", 0), |_, g, at| {
                let came = w.define(("x", 0), |_, g, at| {
                let declared = own_item(&d.name);
                let e = self.entry.global(*g).expect("a row");
                let exports = fin
                let fields: Vec<_> = (labels.iter().zip(parts))
                let fin = w.finish();
                let fv = g.app(f, Argument::Explicit(v), at);
                let h = g.global(k.idh, at);
                let is_an_axiom = |name: &String| {
                let kk = w.var("t25k", 0);
                let lem = match imported {
                let lines: &[&str] = if imported { &["Prim.Axiom"] } else { &[] };
                let list = |came: &Came<'_>| match came {
                let mut args = Vec::new();
                let mut call = g.sibling(own, at);
                let mut fields = Vec::new();
                let mut kinds: Vec<String> = r.errors.iter().map(|e| e.kind.name()).collect();
                let mut t = g.global(path, at);
                let mut w = World::open(
                let mut w = World::open_with(src, opts, lines, &[], brand);
                let mut want = BTreeSet::new();
                let mut want: BTreeSet<String> = want.into_iter().map(bare).collect();
                let name_of = |r: &ItemRef| match *r {
                let others = [b, c];
                let p = e.unwrap().path();
                let p = g.pat_con(
                let parts = others[..labels.len() - 1].iter().chain([&a]);
                let pfm = g.app(pf, Argument::Explicit(pm), at);
                let records = Records { earlier };
                let s = g.constructor_ref(vec![base.suc], at);
                let said: BTreeSet<String> = (d.depends_on_holes.iter())
                let solved = g.app(pfm, Argument::Explicit(pa_), at);
                let src = "use";
                let src = format!("{BASE} T x");
                let stands = matches!(d.status, antt_elab::session::Status::Admitted) || d.assumed;
                let t = g.op_app(OpHead::Global(not), vec![at], args, at);
                let t = World::first_id(&came);
                let theirs: Vec<Arc<str>> = by_structs(r).0.iter().map(name_of).collect();
                let ty = g.sibling(dn, at);
                let v = kernel
                Lhs::Patterns {
                Lhs::Patterns {
                Lhs::Patterns {
                Lhs::Patterns {
                Lhs::Patterns {
                lists += usize::from(!said.is_empty());
                match kinds.is_empty() {
                MisuseKind::OtherEntry => "OtherEntry",
                MisuseKind::OtherGroup => "OtherGroup",
                MisuseKind::TooDeep { .. } => "TooDeep",
                MisuseKind::WrongShape(_) => "WrongShape",
                module: m.to_string(),
                n.to_string(),
                name: pa,
                names.len(),
                None => {
                Ok(_) => ("a name".to_string(), String::new()),
                on.iter().map(|s| s.to_string()).collect(),
                on_axioms += usize::from(!d.depends_on_axioms.is_empty());
                opts.clone(),
                own: Default::default(),
                passes: Default::default(),
                path.display()
                PatHead::Con(vec![base.suc]),
                PatHead::Con(vec![list[2]]),
                pats: vec![
                pats: vec![ArgPat::explicit(Pat::var(a)), ArgPat::explicit(p)],
                pats: vec![ArgPat::explicit(Pat::var(x))],
                println!(
                println!("VERDICT names | {what} | {v} | {w}");
                public: true,
                recorded_group(brand, opts.clone(), earlier, &src, "f", |w, base| {
                recorded_group(brand, opts.clone(), earlier, &src, "h", |w, base| {
                recorded_group(brand, opts.clone(), earlier, &src, "h", |w, base| {
                recorded_join(brand, opts.clone(), &packs, before_d, other_a, false)
                resting += usize::from(!under(&v.name).is_empty());
                return;
                return;
                row("A", false, &["T"]),
                row("B", false, &["T"]),
                row("dE", holed, own),
                row("dO", holed, own),
                row("E", false, &[]),
                row("far", false, d_o),
                row("k", true, &[]),
                row("O", false, &[]),
                row("overA", false, &["T"]),
                row("overB", false, &["T"]),
                row("T", true, &[]),
                row("useE", false, de),
                row("useO", false, d_o),
                row("va", false, &["T"]),
                rows.push((d.name.clone(), d.assumed, d.depends_on_holes.clone()));
                Some(name) => wheres.push(g.where_function(name, ty).unwrap()),
                spelling: "Bool".into(),
                t
                t = g.app(t, Argument::Explicit(b), at);
                t = g.app(t, Argument::Explicit(c), at);
                t.assumed,
                t.native_extensions,
                t.on_trust,
                to_bool(g, at),
                true => w.b.group(&[], &[&m1]),
                true,
                ty,
                ty,
                ty: ta,
                unfold: true,
                usize::from(matches!(
                vec![
                vec![
                vec!["M.Bool".to_string(), "M.a".to_string()]
                vec!["M.f.@where.go"],
                vec![ArgPat::explicit(Pat::var(n))],
                vec![Bind::Named {
                vec![Face {
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                Vec::new(),
                verdict(&came),
                views.len(),
                w.at(&format!("{word}m"), 0),
                w.define((word, 0), |w, g, at| {
                w.entry.next_module("N").expect("begins");
                w.entry.next_module(module).unwrap();
                w.var(&format!("{name}A"), 0),
                w.var(&format!("{name}x"), 0),
                w.var(&format!("{name}xs"), 0),
                want,
                want.remove(&d.name);
                while let Some(k) = todo.pop() {
                words(&came)
                {
                || (src.lines()).any(|l| {
                || path.to_string_lossy().ends_with(".core.antt")
                }
                }
                }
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
                } else {
                })
                })
                })
                })
                })
                })
                })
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
                };
                };
                };
                };
                };
                };
                }],
                }],
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "",
            "(a function with a where-function, through the builder)",
            "(the data type that is rejected)",
            "(the first tree with its own records)",
            "(the group that the elaborator rejects)",
            "(the kernel holds no M.a)",
            "(the kernel holds no M.f)",
            "../../../../fixtures/surface/reject/signatures/DataAtTheLargestWrittenLevel.antt"
            "/../../fixtures/surface"
            "0",
            "0",
            "0",
            "0",
            "0",
            "0",
            "1",
            "1",
            "1",
            "3",
            "4",
            "[64, 64, 64]",
            "a : Nat where a Bool is wanted is turned away",
            "a clause of the first takes a where-function of the second",
            "a clause's body, under a constructor pattern",
            "a constructor declared twice is exported once",
            "a constructor named only in a nested pattern (held by the DIRECT list below: the declared type rests on the hole too)",
            "a constructor named only in a nested pattern"
            "a data type in its own signature",
            "a definition's declared type",
            "a field whose label is a written _",
            "a function in its own signature",
            "a group of the first in a block of the second",
            "a hole as the whole body: the declared type",
            "a later sort finds the block, under its first sort's name"
            "a module begun before cannot be begun again",
            "a mutual block of one member of each",
            "a mutual block whose members stand in the two builders' first blocks",
            "a name",
            "a name",
            "a name",
            "a node of a recording session's first builder's group placed in its second's",
            "a node of the first builder's group placed in the second's",
            "a pattern's head: A CANDIDATE THAT IS NOT PICKED",
            "a piece of the word at that place",
            "a place inside a character",
            "a place past the text",
            "a record whose field is a written _",
            "a recording session",
            "a recursive call's argument at a parameter"
            "a recursive call: an argument already refined by a pattern",
            "a recursive call: an argument at the matched type's index",
            "a recursive call: an argument that a match above has solved (its pattern is a variable)",
            "a recursive call: an argument that the hypothesis takes",
            "a row of a group that the elaborator rejected",
            "a row of a group that the front end refused",
            "a row of a group that the session refused",
            "a second name minted at the declaring one's place",
            "a term read into its own",
            "a term read into the other's group",
            "a term variable as a cofibration",
            "a term variable as a dimension, where its own type is expected",
            "a term variable in a face's equation",
            "a text with its escape, as antt's notation writes the name",
            "a use of a private row is installed from its record",
            "a variable whose binder stands in the signature, used in the body",
            "a λ binder's type, in a body"
            "A, C, D, no records",
            "abbrev far : Type 1\nfar = Type 0\n".to_string(),
            "admitted",
            "admitted",
            "admitted",
            "admitted",
            "admitted",
            "admitted",
            "admitted",
            "admitted",
            "admitted",
            "admitted",
            "admitted",
            "admitted",
            "admitted",
            "admitted",
            "admitted; M.Nat = M.h.@where.go",
            "admitted; M.Nat = M.h.@where.go.@again-2",
            "after the module's end"
            "alph",
            "alpha",
            "alpha",
            "an implicit binder inside a domain",
            "an imported module's private definition, at its type",
            "an unadmitted row as the type",
            "and for that",
            "and is told so",
            "and refuses the entry's",
            "and stands past them all",
            "another text at that place",
            "app on a constructor: a field's value",
            "app: a named argument",
            "app: an explicit argument",
            "beta",
            "Bool's ap_ of the third constructor of another type",
            "by hand as the text",
            "by hand as with the line",
            "constructor_ref: A CANDIDATE THAT IS NOT PICKED",
            "constructor_ref: the candidate picked (the case above's control: its declared type rests on the hole too)",
            "count_0",
            "count_0, bare",
            "D : Type 1 ; D = record { A : Type 0 ; a : A }",
            "D",
            "data: a constructor's field type",
            "data: a parameter's type",
            "data: an index in a constructor's result type",
            "data: an index's type, in the type after the colon",
            "Derive.subst (its body holds a coe) where a Bool is expected",
            "derived of an ADMITTED definition that is no data type",
            "E",
            "each go calls itself: admitted",
            "each of the 128 ends before the next begins",
            "false",
            "false",
            "false",
            "false",
            "G.Facts: a second six",
            "global, as the head of an application in a body",
            "item views: {texts} texts, {items} items, {resting} of them over a hole or an axiom, {lists} lists that are not empty, {on_axioms} of them with an axiom"
            "its constructor, alone in the set, where a Bool is expected",
            "lam, Anon: the body",
            "lam, Name: the body",
            "lam, Typed and TypedAgain: the binders' type, in a body",
            "lam, Typed: the binder's type, in a body (kept)",
            "M.Bool = M.second",
            "M.Bool = M.true",
            "M.Bool = M.true",
            "M.Bool → M.Nat → M.Bool = λ x x'. x",
            "M.f in the kernel",
            "M.h.@where.go in the kernel",
            "M.h.@where.go M.h",
            "M.h.@where.go M.h",
            "M.Nat = M.zero",
            "M.Nat → M.Nat = λ n. n",
            "M.t in the kernel",
            "malformed",
            "malformed",
            "malformed",
            "malformed",
            "malformed",
            "malformed",
            "malformed",
            "malformed",
            "malformed",
            "misuse:OtherEntry",
            "misuse:OtherGroup",
            "misuse:OtherGroup",
            "misuse:WrongShape",
            "misuse:WrongShape",
            "misuse:WrongShape",
            "misuse:{}",
            "mk",
            "name-refused",
            "name-refused",
            "name-refused",
            "name-refused",
            "no candidate of the expected sort",
            "no panic",
            "no records, a second token at the same place",
            "no written name is minted",
            "none of its names is entered",
            "not yet declared there"
            "one block of one level parameter, a group that lists none",
            "one label twice is turned away, in words that say so",
            "one spelling twice in a telescope and in a λ",
            "one spelling twice on a side, two occurrences",
            "one that the hypothesis takes"
            "Parse",
            "pi: a named domain",
            "pi: an unnamed domain",
            "pi: the codomain",
            "Prim.Axiom's private Empty, its level inferred",
            "private=admitted reused=true",
            "proj: what the projection is taken of (the other field rests on the hole)",
            "r : Bool ; r = v.0 is turned away",
            "R",
            "record: a field's type",
            "record: a parameter's type",
            "record_lit: a field's value",
            "rejected:CannotInfer",
            "rejected:ConstructorOfWrongType",
            "rejected:ConstructorOfWrongType",
            "rejected:ConstructorOfWrongType",
            "rejected:ConstructorOfWrongType",
            "rejected:DuplicateDefinition",
            "rejected:DuplicateDefinition",
            "rejected:ExpectedType",
            "rejected:ExpectedType",
            "rejected:LevelTooLarge",
            "rejected:LevelTooLarge",
            "rejected:LevelTooLarge",
            "rejected:TypeMismatch",
            "rejected:TypeMismatch",
            "rejected:TypeMismatch",
            "rejected:Unsupported",
            "rejected:Unsupported",
            "rows named Fiber, IsContr or Equiv",
            "rows of the kind Lifted, after the prelude, Prim.Derive, Prim.Axiom (by_cases), an import (inner) and helper",
            "rows whose name holds a colon",
            "rows whose name holds by_cases, inner or helper",
            "run 1's records, a second token at the same place",
            "run 1, no records, the declaring occurrence",
            "run 1: the use of the first f",
            "S",
            "session A's id of first, used in session B",
            "session A's id of more, which in session B is the row of use",
            "sibling: a recursive function whose other clause names it",
            "skipped:DependsOnUnadmitted",
            "skipped:DependsOnUnadmitted",
            "skipped:DependsOnUnadmitted",
            "skipped:DependsOnUnadmitted",
            "so is one label twice in a clause",
            "T : Type 0 ; T = record { x : Bool ; y : Nat }",
            "t0",
            "t1",
            "t10",
            "t11",
            "t12",
            "t13",
            "t14",
            "t15",
            "t16",
            "t17",
            "t18",
            "t2",
            "t21",
            "t22",
            "t23",
            "t24",
            "t25",
            "t3",
            "t4",
            "t5",
            "t6",
            "t7",
            "t8",
            "t9",
            "the 129th has none",
            "the binder of a written _ has an occurrence to declare by",
            "the body names the first",
            "the body names the second",
            "the closed group, the block and a where-function, in 64 later recording sessions",
            "the declared name is not the kernel's"
            "the export sets alike",
            "the hidden outer binder in the kernel",
            "the ill-typed group",
            "the import's export set lists the private name",
            "the kernel does not hold it",
            "the kernel holds it by its type alone",
            "the kernel holds nothing by its type alone",
            "the kernel's definitions whose name holds a colon",
            "the next is refused within two seconds",
            "the number that the group's own name will get",
            "the prelude's export set lists a row of the derivation library",
            "the recording session takes its own",
            "the refusal names both and their data type",
            "the rows that it added",
            "the same Built submitted again",
            "the same with the first run's records",
            "the second go calls the first clause's: refused as malformed",
            "the second, with the first run's records",
            "the text _ : Type 1 ; _ = Type 0",
            "the text at its place",
            "the two sessions gave one number to two names",
            "there, a name of the first builder's block is met from outside its block: idA zero",
            "true",
            "true",
            "true",
            "true",
            "true",
            "true",
            "true",
            "true",
            "true",
            "true",
            "true",
            "true",
            "true",
            "true",
            "true",
            "true",
            "true",
            "true",
            "true",
            "true",
            "true",
            "true",
            "true",
            "true",
            "two blocks of one level parameter each, a group that lists one name",
            "two spellings, zero and true, where a Bool is expected",
            "Type (1 + u64::MAX + u64::MAX)",
            "Type (2^24 + 1) as a domain",
            "Type (u32::MAX + u64::MAX)",
            "Type 1 = Lib.secret",
            "use admitted reused=false, too admitted reused=false",
            "use=admitted reused=false",
            "VERDICT data | a constructor named as another type's (a text may: overloading) | {} | {}",
            "VERDICT data | a constructor named as its own type | {} | {}",
            "VERDICT data | a data type named as an earlier one | {} | {}",
            "VERDICT data | one constructor twice, one place, one line | {} | {}",
            "VERDICT data | one constructor twice, two occurrences, two lines | {} | {}",
            "VERDICT data | one NameRef twice on one line | {} | {}",
            "VERDICT function | M.b in the kernel | {} |",
            "VERDICT global_derive | M.a in the kernel | {} |",
            "VERDICT global_derive | M.c in the kernel | {} |",
            "VERDICT global_foreign | M.more in the kernel | {} |",
            "VERDICT global_private | M.c in the kernel | {} |",
            "VERDICT labels | a label that is no field | {} | {}",
            "VERDICT labels | a projection by a label that is no field | {} | {}",
            "VERDICT labels | one label twice | {} | {}",
            "VERDICT local | (a binder at the very place of the level parameter's name) | {} | {}",
            "VERDICT mutual | no member | {} | {}",
            "VERDICT open_value | a value of another type | {} | {}",
            "VERDICT pat_head | the function's own name as a pattern's constructor | {} | {}",
            "VERDICT record | a field named as a parameter | {} | {}",
            "VERDICT record | a field that is a written _ | {} | {}",
            "VERDICT record | a record named as an earlier data type | {} | {}",
            "VERDICT record | one field twice, two occurrences | {} | {}",
            "VERDICT records | run 1's records, use = the SECOND f (unadmitted) | {other:?} |"
            "VERDICT telescopes | a label that is no implicit of the head | {} | {}",
            "Vx",
            "what it denotes in B",
            "what the kernel holds for it",
            "what the kernel holds of it",
            "what the kernel holds of them",
            "Wx",
            "zero|true at Bool",
            "zero|true at Nat",
            "{BASE} pick px py first fA fB a T Bool' idh ix const cx cy P p q p q p mk L A lx nil A Vx vc Wx wc R rx rf S sf D dx dc E ec In i0 i1 iy Out o o2 D1 z1 D2 z2 w2 _ List lnil lcons lA t19A t19x t19xs t20A t20x t20xs t21y t22f t22fn t22t t22tn Bx bx pickN pn pm Vc vnil vcons vk t24n t24k t24x t24xs EqN rflN ex t25zm t25zn t25sm t25sn t25k f go {}",
            "{case}: no report of {name}: {} {}",
            "{case}: nothing came back: {} {}",
            "{case}: nothing came back: {} {}",
            "{case}: {name} is {:?} with {:?}, wanted {want:?}: {}",
            "{texts} {resting} {lists} {on_axioms}: the fixtures have gone?"
            "«x»",
            "é",
            "λ d. Derive.sym d, whose unfolding holds an hcom",
            &(!exported.named("secret").is_empty()).to_string(),
            &(["`true`", "`false`", "`Bool`"].iter())
            &(all.iter())
            &(all.iter().filter(|e| e.kind == GlobalKind::Lifted).count()).to_string(),
            &(began.elapsed().as_secs() < 2).to_string(),
            &(by_hand == by_text).to_string(),
            &(by_hand == with_line).to_string(),
            &(checked.stopped.as_ref())
            &(exports_with == exports_by_hand).to_string(),
            &(first_in_a == second_in_b).to_string(),
            &(last <= next).to_string(),
            &(next + 1 == end).to_string(),
            &(rows.iter())
            &(Session::submit(&mut fake, &names, &built).refused.is_none()).to_string(),
            &(turned_away(&came) == "true" && words(&came).contains("stands twice")).to_string(),
            &(turned_away(&came) == "true" && words(&came).contains("stands twice")).to_string(),
            &(verdict(&came) != "panic").to_string(),
            &(w.entry.prelude().names.iter())
            &(w.rows() - before).to_string(),
            &again[2],
            &antt_elab::session::trust_but_for_idle_axioms(&fin.globals)
            &antt_elab::session::trust_but_for_idle_axioms(&fin.globals)
            &apart.to_string(),
            &back.minted.len().to_string(),
            &back.minted.len().to_string(),
            &blank.var().name().is_some().to_string(),
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &came,
            &checked.decls,
            &checked.globals,
            &checked.kernel_name("use"),
            &fared,
            &first,
            &first,
            &first[3],
            &format!("{own:?}"),
            &format!("{refused:?}"),
            &fresh,
            &honest,
            &honest,
            &honest.starts_with("admitted;").to_string(),
            &kernel_def(&fin, "M.a"),
            &kernel_def(&fin, "M.a"),
            &kernel_def(&fin, "M.b"),
            &kernel_def(&fin, "M.c"),
            &kernel_def(&fin, "M.d"),
            &kernel_def(&fin, "M.f"),
            &kernel_def(&fin, "M.h.@where.go"),
            &kernel_def(&fin, "M.t"),
            &kernel_def(&fin, "M.use"),
            &kernel_names(&fin, "M.h"),
            &kernel_names(&fin, "M.h"),
            &own.len().to_string(),
            &read.err().map_or(String::new(), |r| r.message.to_string()),
            &read.err().map_or(String::new(), |r| r.message.to_string()),
            &read.is_ok().to_string(),
            &read.is_ok().to_string(),
            &rows.iter().filter(|n| n.contains(':')).count().to_string(),
            &run(&packs, false).0,
            &run(&packs, true).0,
            &run(&packs, true).0,
            &second,
            &second,
            &src,
            &src,
            &src,
            &src,
            &taken.refused.is_none().to_string(),
            &taken.refused.is_some().to_string(),
            &turned_away(&came),
            &turned_away(&came),
            &turned_away(&came),
            &twice.iter().filter(|n| *n == "c").count().to_string(),
            &w.entry,
            &w.entry,
            &w.entry,
            &w.entry,
            &w.entry,
            &w.entry,
            &w.entry,
            &w.entry,
            &w.entry,
            &w.entry,
            &w.entry,
            &w.entry,
            &w.entry,
            &w.entry,
            &w.entry,
            &w.entry,
            &w.entry,
            &w.entry,
            &w.entry,
            &w.entry,
            &w.entry,
            &w.entry,
            &w.entry,
            &w.entry,
            &w.entry,
            &w.entry,
            &w.entry,
            &w.entry,
            &w.entry,
            &w.entry,
            &w.entry,
            &w.entry.next_module("F.Facts").is_err().to_string(),
            &with,
            &without,
            &without,
            &without.starts_with("malformed;").to_string(),
            &words(&came),
            &words(&came),
            &words(&came),
            &words(&came),
            &words(&came),
            &words(&came),
            &words(&came),
            &words(&came),
            &words(&came).contains("both constructors of").to_string(),
            &words(&came).contains("stands twice").to_string(),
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
            ("a constructor", base.tru),
            ("a data type", base.bool_),
            ("a definition", not_a_sort),
            ("a", 1, six_f, "admitted"),
            ("b", 2, six_g, "admitted"),
            ("c", 1, six_g, "rejected:TypeMismatch"),
            ("d", inv_f, mk_f, "admitted"),
            ("data", own_item("Big").as_str())
            ("e", inv_g, mk_f, "rejected:ConstructorOfWrongType"),
            ("F.Facts.six", "Type 1 = Type 0"),
            ("G.Facts.six", "Type 2 = Type 1"),
            ("M.D", "Type 1 = {A : Type 0; a : A}"),
            ("M.T", "Type 0 = {x : M.Bool; y : M.Nat}"),
            ("M.U", "Type 0 = {}"),
            ("no part, no argument", "a", 0, 0),
            ("one argument", "b", 1, 0),
            ("the first number past the end", "a"),
            ("the one after", "b"),
            ("three arguments for a function of one", "c", 3, 0),
            ("two open holes", "d", 0, 2),
            ("Use.a", "Type 1 = F.Facts.six"),
            ("Use.b", "Type 2 = G.Facts.six"),
            ("Use.d", "F.Facts.Inv = F.Facts.mk"),
            ("Use.e", "G.Facts.Inv = G.Facts.mk"),
            (&*first.name, first.kind),
            (&["Far", "Farther"], &["Far"], yes),
            (&["Far", "Farther"], &["Farther", "Far"], yes),
            (&["Far"], &["Far", "Farther"], yes),
            (&["Far"], &[], yes),
            (&[][..], &["Far"][..], yes),
            ([d.ty].into_iter().chain(d.body.term()))
            (arrow(g, d, c, at), g.lam(vec![LamBind::Name(x)], body, at))
            (arrow(g, d, c, at), g.lam(vec![LamBind::Name(x)], body, at))
            (arrow(g, d, c, at), g.lam(vec![LamBind::Name(x)], body, at))
            (arrow(g, d, c, at), g.lam(vec![LamBind::Name(x)], body, at))
            (arrow(g, d, c, at), g.lam(vec![LamBind::Name(x)], inner, at))
            (arrow(g, first, cod, at), lam)
            (b2b(g, at), g.lam(vec![LamBind::Name(x)], body, at))
            (b2b(g, at), g.lam(vec![LamBind::Name(x)], body, at))
            (early.kind, &early.mentions[..]),
            (g.global(bad, at), g.constructor_ref(vec![base.tru], at))
            (g.global(base.bool_, at), g.constructor_ref(vec![con], at))
            (g.global(base.bool_, at), g.constructor_ref(Vec::new(), at))
            (g.global(base.bool_, at), g.global(a, at))
            (g.global(base.bool_, at), g.global(bad, at))
            (g.global(base.bool_, at), g.global(base.tru, at))
            (g.global(base.bool_, at), g.global(GlobalId(u32::MAX), at))
            (g.global(base.bool_, at), g.global(gone, at))
            (g.global(base.bool_, at), g.global(own, at))
            (g.global(base.bool_, at), g.global(past, at))
            (g.global(base.bool_, at), g.global(subst, at))
            (g.global(base.bool_, at), g.global(worse, at))
            (g.global(base.bool_, at), g.hole(None, None, at))
            (g.global(base.bool_, at), g.hole(None, None, at))
            (g.global(base.bool_, at), g.local(x, at))
            (g.global(base.bool_, at), g.proj(e, label, at))
            (g.global(base.bool_, at), g.proj(e, lp, at))
            (g.global(base.bool_, at), g.proj(value, f, at))
            (g.global(base.bool_, at), g.proj(value, f, at))
            (g.global(base.bool_, at), g.proj_n(e, 0, at))
            (g.global(base.bool_, at), g.sibling(second, at))
            (g.global(base.bool_, at), idh_true(g, at))
            (g.global(base.bool_, at), op)
            (g.global(base.bool_, at), t)
            (g.global(base.nat, at), g.proj(e, label, at))
            (g.global(base_b.bool_, at), g.global(first_in_a, at))
            (g.global(base_b.bool_, at), g.global(more_in_a, at))
            (g.global(bx[0], at), g.app(c, Argument::Explicit(x), at))
            (g.global(inv_g, at), g.constructor_ref(vec![mk_f, mk_g], at))
            (g.global(k.bool2, at), g.constructor_ref(vec![base.tru], at))
            (g.global(k.bool2, at), g.hole(None, None, at))
            (g.global(p, at), g.record_lit(fields, at))
            (g.universe(Level::num(0), at), arrow(g, d, c, at))
            (g.universe(Level::num(0), at), arrow(g, d, c, at))
            (g.universe(Level::num(0), at), g.global(empty, at))
            (g.universe(Level::num(0), at), g.global(secret, at))
            (g.universe(Level::num(0), at), g.record_type(Vec::new(), at))
            (g.universe(Level::num(0), at), t)
            (g.universe(Level::num(0), at), the_type(w, g, base, at))
            (g.universe(Level::num(1), at), g.global(id, at))
            (g.universe(Level::num(1), at), g.global(secret, at))
            (g.universe(Level::num(1), at), g.record_type(fields, at))
            (g.universe(Level::num(1), at), g.record_type(fields, at))
            (g.universe(Level::num(1), at), g.universe(Level::num(0), at))
            (helpers, view.depends_on),
            (modules.iter())
            (None, None, None, None)
            (own_item("Ev").as_str(), ItemKind::Data)
            (the_type(w, g, base, at), g.record_lit(fields, at))
            (to_bool(g, at), g.lam(vec![LamBind::Anon(blank)], body, at))
            (to_bool(g, at), g.lam(vec![LamBind::Name(x)], body, at))
            (ty, g.lam(vec![LamBind::Name(x)], t, at))
            (ty, g.lam(vec![LamBind::Name(y)], body, at))
            (ty, g.lam(vec![LamBind::Name(y)], t, at))
            (ty, g.lam(vec![LamBind::Name(y)], t, at))
            (view.item, view.name.as_str()),
            (w.names.generated(&nm("v"), "this test", at)).unwrap_or_else(|e| panic!("{e}"));
            (w.names.generated(&nm("v"), "this test", at)).unwrap_or_else(|e| panic!("{e}"));
            (w.names.generated(&nm("w"), "this test", at)).unwrap_or_else(|e| panic!("{e}"));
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
            ..GuestScope::default()
            ..opts
            ..opts
            ..opts
            .and_then(|digits: String| digits.parse().ok())
            .chain((1..128).map(|_| numbers_of(&w.entry.builder())))
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect();
            .collect::<Vec<_>>()
            .entry
            .expect("declared");
            .expect("the entry opens")
            .expect("the kernel holds Big");
            .expect("the kernel holds f");
            .expect("the table ends")
            .filter(|n| n.contains(':'))
            .filter(|n| {
            .filter(|p| p.extension().is_some_and(|x| x == "antt"))
            .find(|g| {
            .find(|k| self.entry.global(GlobalId(*k)).is_none())
            .flat_map(|k| [format!("t{k}"), format!("x{k}"), format!("y{k}")])
            .into_iter()
            .iter()
            .join(" "),
            .kernel_views(&s.reports)
            .map(GlobalId)
            .map(|_| theirs.constructor_ref(vec![base.tru], at))
            .map(|d| d.name.to_string())
            .map(|d| d.name.to_string())
            .map(|i| i.spelling.clone())
            .map(|i| i.spelling.clone())
            .map(|k| w.entry.global(GlobalId(k)).unwrap())
            .map(|k| w.entry.global(GlobalId(k)).unwrap().name.clone())
            .map(|m| ImportLine {
            .map(|rest| rest.chars().take_while(char::is_ascii_digit).collect())
            .map(|r| {
            .map(|v| ArgPat::explicit(Pat::var(v)))
            .name(&nm(word), at)
            .position(|d| d.name == "Big")
            .remove(0)
            .remove(at)
            .unwrap_or_else(|e| panic!("{e}"))
            .unwrap_or_else(|| panic!("no row {name}"))
            .unwrap_or_else(|| panic!("no {name} in {shown}"))
            // (a `?` or the word `axiom` is looked for first, since most texts have neither and a check takes its time)
            // (counted afresh: a refused group's name takes a row)
            // (what is no name is refused where the name is made, and what does not stand at its place at the door)
            // (what the functions and their users rest on)
            // and antt's own report
            // data Inv : Type 0 where mk : Inv
            // six : Type (1 + nth) ; six = Type nth
            // the kernel's own structs
            // the views, each found by its name: every name that a view mentions finds a view
            // word : Bool → ⊥ → Bool ; word true var = elim var [ ] ; word false _ = true
            ["M.Bool", "M.Bool'"],
            ["M.Bool", "M.In", "M.Out"],
            ["M.Bool", "M.Nat", "M.idh"],
            ["M.List", "M.Nat"],
            ];
            ];
            ];
            ];
            _ => false,
            _ => panic!("nothing came back: {}", words(came)),
            _ => unreachable!(),
            allow_holes: true,
            allow_holes: true,
            allow_holes: true,
            another,
            antt_elab::session::Status::Rejected
            antt_elab::session::Status::Rejected
            arrow(g, d, c, at)
            arrow(g, d, c, at)
            assert!(g.hoisted().is_empty());
            assert!(s.refused.is_none(), "{case}: refused: {}", words(came));
            assert_eq!(
            assert_eq!(
            assert_eq!(left, [(y, at_y), (z, at_z)]);
            assert_eq!(v.depends_on, held, "{}", v.name);
            assert_eq!(views.len(), g.item_refs().count());
            at,
            at,
            at,
            at,
            at,
            at,
            at,
            at,
            at: Span::new(0, 1),
            b,
            Bind::Named {
            body,
            body,
            body,
            bool_: b[0],
            brand,
            brand,
            branded(|brand| recorded_join(brand, opts.clone(), &[], &["A", "C"], false, false));
            branded(|brand| recorded_join(brand, opts.clone(), &[], &["A", "C"], false, true));
            branded(|brand| {
            branded(|brand| {
            branded(|brand| {
            branded(|brand| {
            Came::Back(s) => s.minted.first().expect("a name was minted").1,
            Came::Back(s) => s.minted.iter().map(|(_, g)| *g).collect(),
            Came::Back(s) => s.reports.iter().all(|r| r.reused),
            checked.decls[at].status,
            checked.modules.iter().map(|m| m.name.clone()).collect(),
            CheckOptions {
            CheckOptions {
            CheckOptions {
            CheckOptions {
            d.depends_on_holes,
            d.status,
            decls: &[antt_elab::session::DeclReport],
            direct("M.t10"),
            direct("M.t15"),
            direct("M.t20"),
            direct("M.t21"),
            entry,
            Entry::open(
            env!("CARGO_MANIFEST_DIR"),
            Err(m) => Came::Misuse(m),
            Err(p) => Came::Panic(
            fake.seed(&row.name, row.kind);
            false => g.global(base.bool_, at),
            fate(u, &w.entry, case, &came, name, want);
            Fate::Dropped,
            Fate::Dropped,
            Fate::Kept("a"),
            Fate::Kept("a"),
            Fate::Kept("a"),
            Fate::Kept("a"),
            Fate::Kept("a"),
            Fate::Kept("a"),
            Fate::Kept("a"),
            Fate::Kept("a"),
            Fate::Kept("a"),
            Fate::Kept("a"),
            Fate::Kept("a"),
            Fate::Kept("a"),
            Fate::Kept("a"),
            Fate::Kept("a"),
            Fate::Kept("T"),
            Fate::Kept("T"),
            Fate::Kept("T"),
            Fate::Kept("T"),
            Fate::Kept("T"),
            Fate::Kept("T"),
            Fate::Kept("T"),
            Fate::Kept("T"),
            Fate::Kept("T"),
            Fate::Kept("T"),
            Fate::Kept("T"),
            Fate::Kept("T"),
            Fate::Kept("T"),
            Fate::Kept("T"),
            Fate::Kept("T"),
            fin.kernel().named(&early.name),
            fixity: None,
            fls: b[2],
            for (v, r) in views.iter().zip(refs) {
            for _ in 0..2 {
            for _ in 0..32 {
            for d in &s.reports {
            for d in checked
            for e in std::fs::read_dir(dir).unwrap() {
            format!(
            found.extend(bodiless);
            g.app(f, Argument::Explicit(arg), at),
            g.app(f, Argument::Explicit(x), at)
            g.app(fx, Argument::Explicit(y), at),
            g.app(h, Argument::Explicit(x), at)
            g.clause(
            g.clause(
            g.clause(
            g.clause(
            g.clause(
            g.clause(lhs2(a1, p), body, Vec::new(), at);
            g.clause(lhs2(a2, p), body, Vec::new(), w.at(&format!("{name}A"), 0));
            g.clause(lhs2(p, q), body, Vec::new(), w.at(&format!("{word}n"), 0));
            g.clause(lhs2(p, q), body, Vec::new(), w.at(word, 0));
            g.clause(Lhs::Alias, body, std::mem::take(&mut wheres), at);
            g.clause(Lhs::Alias, body, vec![kept], at);
            g.clause(Lhs::Alias, body, Vec::new(), at);
            g.clause(Lhs::Alias, body, Vec::new(), at);
            g.clause(Lhs::Alias, body, Vec::new(), at);
            g.constructor_decl(&[c], ty);
            g.constructor_ref(vec![base.suc], at),
            g.constructor_ref(vec![base.suc], at),
            g.constructor_ref(vec![base.tru], at),
            g.constructor_ref(vec![base.zero], at),
            g.constructor_ref(vec![e0], at),
            g.constructor_ref(vec![os], at),
            g.field_decl(f, ty, None);
            g.field_decl(f, ty, None);
            g.global(base.bool_, at),
            g.global(base.bool_, at),
            g.global(base.bool_, at),
            g.global(base.bool_, at),
            g.global(base.bool_, at),
            g.global(base.bool_, at),
            g.global(base.nat, at),
            g.global(first, at),
            g.global(k.idh, at),
            g.global(t, at),
            g.hoist(x, at);
            g.hoist(y, at_y);
            g.hoist(z, at_z);
            g.level_plus(l, u64::MAX, at)
            g.level_plus(Level::num(u32::MAX), u64::MAX, at)
            g.local(kf, at),
            g.local(n, at),
            g.local(y2, at),
            g.sibling(d, at),
            g.sibling(own, at),
            g.universe(Level::num(0), at),
            g.where_function(go, ty).unwrap()
            g.where_ref(go, at),
            g1.constructor_ref(vec![base.tru], at),
            g2.constructor_ref(vec![base.fls], at),
            globals: &antt_terms::Globals,
            globals: vec![Import {
            h,
            h,
            h,
            h,
            h,
            h,
            h,
            h.case(
            h.case(
            h.case(&format!("a group of {what} builder"), &came, "admitted");
            h.case(&format!("Use: {word}"), &came, expected);
            h.case(&format!("Use: {word}"), &came, expected);
            h.case(&format!("{module}: data Inv, mk"), &came, "admitted");
            h.case(&format!("{module}: six"), &came, "admitted");
            h.case(what, &came, "admitted");
            h.case(what, &came, "malformed");
            h.case(what, &Came::Back(entry.submit(&names, &built)), "admitted");
            h.said(
            h.said(
            h.said(
            h.said(
            h.said(
            h.said(
            h.said(
            h.said(
            h.said("the generated name's id comes back", "none", "", "one");
            h.said("the generated name's id comes back", "none", "", "one");
            h.said(&what, &fared, "", expected);
            h.said(name, &kernel_def(&fin, name), "", text);
            h.said(what, &fared, "", expected);
            h.said(what, &fared, "", expected);
            head_parts: vec![at],
            head_parts: vec![at],
            head_parts: vec![at],
            head_parts: vec![at],
            head_parts: vec![at],
            head_parts: vec![at],
            held.sort();
            ids.push((six, made[0], made[1]));
            if !(src.contains('?') || src.contains("axiom "))
            if !g.defs().iter().flatten().any(|d| d.body.is_assumed()) {
            if by_name {
            if expected.is_empty() {
            if expected.is_empty() {
            if first == base.fls {
            if let Came::Back(s) = &came {
            if nth > 0 {
            if one_line {
            if verdict(&came) == "panic" {
            if verdict(&came) == "panic" {
            ItemKind::Data
            ItemRef::Data(id) => kg
            ItemRef::Def(id) => kg.def(id).map(|d| d.name.to_string()),
            ItemRef::Record(id) => kg.record(id).map(|r| r.name.to_string()),
            kernel.named(&own_item("Ev")).expect("held"),
            kernel.named(&own_item("Od")).expect("held"),
            kernel_def(&fin, "M.a")
            kernel_def(&fin, "M.b")
            kernel_def(&fin, "M.c")
            kernel_def(&fin, "M.c")
            kernel_def(&fin, "M.more")
            kernel_name: &str,
            kind: BinderKind::Explicit,
            kind: DeclaredKind::Def,
            kind: ScopeErrorKind::Scope,
            last = w.entry.builder();
            last = w.entry.builder();
            later, first,
            let ((fared, warm), (_, fresh)) = (run(&packs, read_under), run(&[], read_under));
            let (_, packs) = run(&[], made_under);
            let (a2, x, xs) = (
            let (ann, body) = (g.global(k.bool2, at), g.local(x, at));
            let (ann, body) = (g.global(k.bool2, at), g.local(y, at));
            let (at, d, c) = (w.at("Inv", nth), w.name("Inv", nth), w.name("mk", nth));
            let (at, dn) = (w.at(d.0, d.1), w.name(d.0, d.1));
            let (at, item) = (w.at("w", 0), w.name("w", 0));
            let (at, own) = (w.at(name, 0), w.name(name, 0));
            let (at, own) = (w.at(word, 0), w.name(word, 0));
            let (at, own) = (w.at(word, 0), w.name(word, 0));
            let (at_y, at_z) = (w.at("y", 0), w.at("z", 0));
            let (b, n, c) = (
            let (c, x) = (g.constructor_ref(vec![bx[1]], at), idh_true(g, at));
            let (d, c) = (g.global(base.bool_, at), b2b(g, at));
            let (d, c) = (g.global(base.bool_, at), g.global(base.bool_, at));
            let (d, c) = (g.global(base.bool_, at), g.global(base.bool_, at));
            let (d, c) = (g.global(base.bool_, at), g.global(base.bool_, at));
            let (d, c) = (g.global(base.bool_, at), g.global(base.bool_, at));
            let (d, c) = (g.global(base.bool_, at), g.global(base.bool_, at));
            let (d, c) = (g.global(base.bool_, at), g.global(base.bool_, at));
            let (d, c) = (g.global(base.bool_, at), g.global(k.bool2, at));
            let (d, c) = (g.global(base.bool_, at), g.global(rec, at));
            let (d, c) = (g.global(base.bool_, at), g.global(rec, at));
            let (d, c) = (g.global(base.nat, at), g.global(base.nat, at));
            let (d, c) = (g.global(bottom, at), g.global(base.bool_, at));
            let (d, c) = (g.global(k.bool2, at), g.global(base.bool_, at));
            let (d, c) = (g.global(k.bool2, at), g.global(base.bool_, at));
            let (de, d_o): (&[&str], &[&str]) = if holed {
            let (dom, cod) = (loop_at_true(g), loop_at_true(g));
            let (f, a) = (g.global(sym, at), g.local(x, at));
            let (f, b) = (g.global(absurd, at), g.global(base.bool_, at));
            let (f, tail) = (g.sibling(own, at), g.local(xs, at));
            let (f, ty) = (w.var("f", k), g.global(base.bool_, at));
            let (f, ty) = (w.var(f, 0), g.global(base.bool_, at));
            let (f, v) = (g.global(k.idh, at), g.local(x, at));
            let (f, vn) = (g.sibling(own, at), g.local(n, at));
            let (f, x) = (g.global(k.idh, at), g.constructor_ref(vec![base.tru], at));
            let (f, x) = (g.global(konst, at), g.constructor_ref(vec![base.tru], at));
            let (f, x) = (g.global(l, at), g.global(k.bool2, at));
            let (fared, _) =
            let (fared, _) = branded(|brand| {
            let (g, kernel) = (&checked.globals, KernelItems::of(&checked.globals));
            let (h, x) = (g.global(list[0], at), g.local(sig_a, at));
            let (h, x) = (g.sibling(d, at), g.local(pa, at));
            let (label, e) = (w.name("y", 1), g.global(v, at));
            let (last, body) = if rec {
            let (m, n) = (w.var(&format!("{word}m"), 0), w.var(&format!("{word}n"), 0));
            let (mentions, bodiless) = step(k);
            let (n, c) = (g.global(base.nat, at), g.global(base.bool_, at));
            let (outer, inner) = (w.var("x", 0), w.var("x", 1));
            let (p, q) = (
            let (ty, a) = (w.var("A", 0), w.var("a", 0));
            let (ty, body) = (
            let (ty, body) = (
            let (ty, body) = (
            let (u, c) = (g.universe(Level::num(0), at), g.global(base.bool_, at));
            let (v, w) = match &got {
            let (value, f) = (g.global(opened, at), w.name("f", 1));
            let (value, f) = (g.global(opened, at), w.name("f", 1));
            let (without, _) = run(&[], mode);
            let (x, f) = (w.var("x", 0), w.name("f", 1));
            let (x, f) = (w.var("x", 0), w.name("f", 1));
            let (x, y) = (w.name("x", 1), w.name("y", 1));
            let (x, y) = (w.var("x", 0), w.var("y", 0));
            let (x, y) = (w.var("x", 0), w.var("y", 0));
            let (x0, x1, y0, y1) = (w.var("x", 0), w.var("x", 1), w.var("y", 0), w.var("y", 1));
            let [first, second, cod] = [(); 3].map(|()| g.global(base.bool_, at));
            let a = w.var("A", 0);
            let a1 = w.var(&format!("y{}", &name[1..]), 0);
            let b = g.global(base.bool_, at);
            let binds = left.into_iter().map(|(x, _)| LamBind::Name(x)).collect();
            let blank =
            let blank = Blank::at(&mut w.names, place).unwrap();
            let body = g.app(f, Argument::Explicit(a), at);
            let body = g.app(f, Argument::Explicit(v), at);
            let body = g.app(fa, Argument::Explicit(vn), at);
            let body = g.app(s, Argument::Explicit(call), at);
            let body = g.constructor_ref(vec![b], at);
            let body = g.constructor_ref(vec![base.tru], at);
            let body = g.constructor_ref(vec![base.tru], at);
            let body = g.constructor_ref(vec![base.zero], at);
            let body = g.dim(Dim::var(x), at);
            let body = g.elim(Some(scrut), Vec::new(), Vec::new(), at);
            let body = g.local(outer, at);
            let body = g.local(x, at);
            let body = g.local(x, at);
            let body = g.local(x, at);
            let body = g.local(x, at);
            let body = g.local(y, at);
            let body = g.local(y, at);
            let body = g.local(y1, at);
            let body = g.record_lit(vec![(f, value)], at);
            let body = g.record_lit(vec![(f, value)], at);
            let body = g.where_ref(go, at);
            let body = g.where_ref(mention, at);
            let body = idh_true(g, at);
            let built = a_bool(&mut w, g, base, "b", of_theirs);
            let built = a_type(&mut names, &mut entry.builder(), "a");
            let built = g.data(d, Vec::new(), ty);
            let built = g.data(dn, Vec::new(), ty);
            let built = g.function(own, ty);
            let built = g.function(own, ty);
            let built = g.function(own, ty);
            let built = g.function(own, ty);
            let built = g.open_record(row, openee, &[item.into()]);
            let by_structs = |r: ItemRef| match r {
            let by_views = |name: &Arc<str>| {
            let c = g.global(base.bool_, at);
            let c = g.global(base.bool_, at);
            let c = g.global(base.bool_, at);
            let call = g.app(fa, Argument::Explicit(tail), at);
            let came = w.close(built);
            let came = w.close(built);
            let came = w.close(built);
            let came = w.close(built);
            let came = w.close(built);
            let came = w.close(built);
            let came = w.define(("c", k), |_, g, at| {
            let came = w.define(("six", nth), |_, g, at| {
            let came = w.define((word, 0), |_, g, at| {
            let came = w.define((word, 0), |_, g, at| {
            let came = w.define((word, 0), |_, g, at| {
            let came = w.define((word, 0), |_, g, at| {
            let case = if by_name {
            let checked = antt_elab::session::check_file_with(
            let checked = internal::none_in(path, checked);
            let closed = last.module_group(&[]).module_header(Vec::new(), at);
            let closed = late.module_group(&[]).module_header(Vec::new(), at);
            let cod = arrow(&mut g, d, c, at);
            let cod = arrow(g, n, c, at);
            let cod = arrow(g, second, cod, at);
            let cod = g.global(base.nat, at);
            let d = decls
            let d = g.global(base.bool_, at);
            let d = g.global(base.bool_, at);
            let d = g.global(base.bool_, at);
            let dom = g.app(h, Argument::Explicit(x), at);
            let dom = g.global(base.bool_, at);
            let dom = g.global(base.bool_, at);
            let e = g.global(mk, at);
            let e = g.global(v, at);
            let e = g.global(whole, at);
            let f = g.pat_con(PatHead::Con(vec![base.fls]), Vec::new(), at);
            let fa = g.app(f, Argument::Explicit(first_arg), at);
            let fa = g.app(f, Argument::Explicit(param), at);
            let fields = vec![
            let fields = vec![
            let fields = vec![(blank.var(), ty)];
            let fields = vec![(ty, g.universe(Level::num(0), at)), (a, g.local(ty, at))];
            let first = cands[0];
            let fx = g.app(f, Argument::Explicit(x), at);
            let fx = g.app(f, Argument::Named(label, x), at);
            let got = (Name::read(text).or_else(|_| Name::atom(text)))
            let held = match v.item {
            let holed = hole_in < 2;
            let id = GlobalId(w.rows() + k as u32);
            let inner = arrow(&mut g, dom, cod, at);
            let inner = g.lam(vec![LamBind::Name(x)], body, at);
            let inner = g.pi(
            let inner = to_bool(g, at);
            let k = (globals.defs().iter().flatten())
            let l = g.lam(vec![LamBind::Name(inner)], body, at);
            let l = g.level_plus(Level::num(1), u64::MAX, at);
            let label = w.name("snd", 0);
            let label = w.name("y", 0);
            let labels: Vec<NameRef<'t>> = labels.iter().map(|l| w.name(l.0, l.1)).collect();
            let lam = g.lam(binds, body, at);
            let left = g.hoisted();
            let lhs2 = |a: Var<'t>, p| Lhs::Patterns {
            let loop_at_true = |g: &mut Group<'t>| {
            let made = World::admitted(came);
            let mut b = later.builder();
            let mut body = g.constructor_ref(vec![base.zero], at);
            let mut first_arg = g.constructor_ref(vec![b], at);
            let mut g = b.group(&[], &[]);
            let mut g = b.group(&[], &[]);
            let mut g = last.group(&[], &[]);
            let mut g = match first {
            let mut g = w.b.group(&[], &[]);
            let mut g = w.b.group(&[], &[]);
            let mut g = w.b.group(&[], &[]);
            let mut g = w.b.group(&[], &[]);
            let mut g = w.b.group(&[], &[]);
            let mut g = w.b.group(&[], &[]);
            let mut g = w.b.group(&[], &[]);
            let mut g = w.b.group(&[], &[]);
            let mut held: Vec<String> = held.iter().filter_map(name_of).collect();
            let mut later = RecordingSession::on_stack(opts.limits.stack);
            let mut t = g.global(path, at);
            let n = w.var(&format!("{word}n"), 0);
            let names: BTreeSet<&Arc<str>> = views.iter().map(|v| &v.name).collect();
            let names: Vec<NameRef<'t>> = cons.iter().map(|c| w.name(c.0, c.1)).collect();
            let of_another = |g: &Group<'t>| {
            let op = g.op_app(OpHead::Global(yes), vec![at], Vec::new(), at);
            let op = OpHead::Con(vec![base.zero, base.suc]);
            let openee = g.constructor_ref(vec![base.tru], at);
            let own = w.name(word, 0);
            let own = w.name(word, 0);
            let own: &[&str] = if holed { &[] } else { &["k"] };
            let p = g.pat_con(
            let p = g.pat_con(head(base, own), Vec::new(), at);
            let p = g.pat_con(PatHead::Con(cands), Vec::new(), at);
            let p = g.pat_con(PatHead::Con(vec![b]), Vec::new(), at);
            let p = g.pat_con(PatHead::Con(vec![list[1]]), Vec::new(), at);
            let p = g.prf(Cof::var(x), at);
            let packs: Vec<&[u8]> = packs.iter().map(|p| &**p).collect();
            let param = if by_name {
            let pats = vec![
            let place = w.at("_", 0);
            let q = g.pat_con(
            let r = g.pat_con(PatHead::Con(vec![eq[1]]), Vec::new(), at);
            let refs = g.item_refs();
            let row = w.entry.global(GlobalId(k)).expect("a row");
            let run = |earlier: &[&[u8]], lines| {
            let s = g.constructor_ref(vec![base.suc], at);
            let scrut = g.local(y, w.at(use_at.0, use_at.1));
            let second = w.name("a", 1);
            let sig_a = w.var(&format!("x{}", &name[1..]), 0);
            let six = World::first_id(&came);
            let src = std::fs::read_to_string(path).unwrap();
            let start = w.as_ptr() as usize - src.as_ptr() as usize;
            let sub = g.sub(
            let t = antt_elab::session::trust_but_for_idle_axioms(globals);
            let t = g.app(f, Argument::Named(label, b), at);
            let t = g.constructor_ref(vec![base.tru], at);
            let t = g.constructor_ref(vec![base.tru], at);
            let t = g.constructor_ref(vec![base.tru], at);
            let t = g.constructor_ref(vec![base.tru], at);
            let t = g.pat_con(PatHead::Con(vec![base.tru]), Vec::new(), at);
            let ta = g.universe(Level::num(0), at);
            let taken = Session::submit(&mut later, &w.names, &built);
            let ty = arrow(&mut g, d, c, at);
            let ty = arrow(&mut g, d, c, at);
            let ty = arrow(&mut g, dom, cod, at);
            let ty = arrow(g, d, inner, at);
            let ty = arrow(g, inner, c, at);
            let ty = g.pi(
            let ty = g.pi(vec![named(sig_a, ta)], inner, at);
            let ty = g.pi(vec![named(x, d)], c, at);
            let ty = g.pi(vec![named(x, d)], sub, at);
            let ty = g.pi(vec![named(x0, b), named(x1, n)], c, at);
            let ty = g.sibling(d, at);
            let ty = g.universe(Level::num(0), at);
            let ty = g.universe(Level::num(0), at);
            let ty = g.universe(Level::num(0), at);
            let under = |name: &Arc<str>| {
            let up = nth as u32;
            let v = seen.views.iter().find(|v| v.name == name);
            let value = g.local(x, at);
            let value = g.local(x, at);
            let views: Vec<_> = kernel.all().collect();
            let want = vec![
            let what = format!("made under {made_under:?}, read under {read_under:?}");
            let x = w.var("+", 0);
            let x = w.var("d", 0);
            let x = w.var("x", 0);
            let x = w.var("x", 0);
            let x = w.var("x", 0);
            let x = w.var("x", 0);
            let x = w.var("x", 0);
            let x = w.var("x", 0);
            let y = g.constructor_ref(vec![base.tru], at);
            let y = idh_true(g, at);
            let y = w.var("i", 0);
            let y = w.var("i", 0);
            let y = w.var(var, 0);
            Lhs::Alias,
            Lhs::Patterns {
            Lhs::Patterns {
            m.to_string(),
            marker: at,
            match m.kind {
            match name {
            members.push(g.function(own, ty).unwrap());
            message: "the front end's own refusal".into(),
            module: m.to_string(),
            modules: Vec<String>,
            name: gone,
            named(px, tx),
            names: NameTable::new(src, brand),
            nat: n[0],
            None => (s.reports.iter().flat_map(|r| r.errors.iter()))
            None,
            None,
            Ok(b) => self.submit(&b),
            Ok(s) => Came::Back(s),
            panic!("it came back")
            panic!("nothing came back")
            panic!("nothing came back")
            panic!("nothing came back")
            panic!("nothing came back")
            PatHead::Con(vec![base.suc]),
            PatHead::Con(vec![base.suc]),
            PatHead::Con(vec![ins[2]]),
            PatHead::Con(vec![outs[1]]),
            PatHead::Con(vec![outs[1]]),
            pats,
            pats: vec![ArgPat::explicit(p), ArgPat::explicit(Pat::var(y))],
            pats: vec![ArgPat::explicit(p), ArgPat::explicit(q)],
            pats: vec![ArgPat::explicit(p)],
            pats: vec![ArgPat::explicit(Pat::var(n)), ArgPat::explicit(p)],
            pats: vec![ArgPat::explicit(whole)],
            place(src, "alpha", 0),
            place(src, "alpha", 0),
            place(src, "alpha", 0),
            place(src, "count_0", 0),
            place(src, "«x»", 0),
            println!(
            private: false,
            refused[0] += usize::from(taken.refused.is_some());
            refused[1] += of_another(&b.group(&[], &[&block]));
            refused[2] += of_another(&g);
            return;
            return;
            return;
            return;
            return;
            return;
            s.minted.iter().map(|(_, g)| *g).collect()
            second,
            second.reports[0].status,
            self.wrong
            Some(e) => e.message.finding(),
            Some(early.clone()),
            span: w.at("gone", 0),
            Span::new(1000, 1005),
            Span::new(ah.start as usize, at.end as usize),
            Span::new(src.len() - 1, src.len()),
            Span::new(start, start + w.len())
            src,
            suc: n[2],
            t = g.app(t, Argument::Explicit(b), at);
            test,
            texts += 1;
            texts >= 40 && resting >= 80 && lists >= 50 && on_axioms >= 20,
            todo.extend(mentions);
            tru: b[1],
            true => g.universe(Level::num(0), at),
            truth(&mut w, &mut other.b, base, "e").unwrap(),
            truth(&mut w, &mut second, base, "d").unwrap(),
            ty: dom,
            u,
            u,
            u,
            u,
            u,
            u,
            u,
            u,
            u,
            u,
            u,
            u,
            u,
            u,
            u,
            u,
            u,
            u,
            u,
            u,
            u,
            u,
            u,
            u,
            u,
            u,
            u,
            u,
            u,
            u,
            u,
            use antt_elab::names::Name;
            v.unwrap_or_else(|| panic!("no view of {name}"))
            vec![ArgPat::explicit(inner)],
            vec![ArgPat::explicit(inner)],
            vec![ArgPat::explicit(Pat::var(iy))],
            vec![ArgPat::explicit(Pat::var(n))],
            vec![ArgPat::explicit(Pat::var(n))],
            vec![helper],
            vec![wf],
            Vec::from_iter(labels.into_iter().zip([a, b, c].map(Pat::var))).into(),
            Vec::new(),
            verdict(&came),
            verdict(&came),
            verdict(&came),
            verdict(&came),
            verdict(&came),
            verdict(&came),
            verdict(&came),
            verdict(&came),
            verdict(&came),
            verdict(&came),
            verdict(&came),
            verdict(&came),
            verdict(&came),
            verdict(&came),
            verdict(&came),
            verdict(&came),
            verdict(&came),
            verdict(&came),
            verdict(came),
            verdict(came),
            verdict(came),
            w.at("EqN", 0),
            w.b.module_group(&[l1])
            w.b.module_group(&[l1])
            w.b.module_group(&[l2])
            w.close(built)
            w.close(built)
            w.define((name, 0), |w, g, at| {
            w.define((word, 0), |_, g, at| {
            w.entry.kernel().named("good"),
            w.entry.kernel().named("M.Bool").expect("held").kind,
            w.entry.kernel().named(&early.name),
            w.entry.next_module(module).unwrap();
            w.name("c", 0),
            w.name("EqN", 0),
            w.name("rflN", 0),
            w.var("ex", 0),
            w.var("t24k", 0),
            w.var("t24n", 0),
            w.var("t24x", 0),
            w.var("t24xs", 0),
            words(&came)
            words(&came)
            words(&came)
            words(&came)
            words(&came)
            words(&came)
            words(&came)
            words(&came)
            words(&came)
            words(&came)
            words(&came)
            words(&came)
            words(&came)
            words(&came)
            words(&came)
            words(&came)
            words(&came)
            words(&came)
            words(came)
            words(came)
            words(came)
            words(came)
            words.join(" ")
            World::admitted(w.define((word, 0), |_, g, at| {
            wrong: Vec::new(),
            zero: n[1],
            {
            {
            |imported: bool, opts: CheckOptions, brand: Brand<'_>| -> (String, Vec<String>) {
            |w: &mut World<'_, 't>, word: &str, l: fn(&mut Group<'t>, Span) -> Level| -> Came<'t> {
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            } else {
            } else {
            } else {
            } else {
            } else {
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
            }))[0]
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
            }],
         -> Came<'t> {
         -> Came<'t> {
        "hole in the first member",
        "hole in the second member",
        "M",
        "over a holed definition",
        "private={} reused={}",
        "VERDICT kept | {case} | {name}: {:?}, rests on {:?} | wanted {want:?}",
        &[],
        &mut Held,
        &mut MemoryModules(Default::default()),
        &mut self,
        &src,
        (
        (
        (
        (0..self.rows())
        (0u32..)
        (Brand<'a>, Brand<'b>, Brand<'c>, Brand<'d>),
        (g.global(a_ty, at), g.constructor_ref(vec![a0], at))
        (g.global(base.bool_, at), g.global(f, at))
        (g.global(base.bool_, at), g.hole(None, None, at))
        (g.global(base.nat, at), g.app(f, Argument::Explicit(x), at))
        (g.global(base.nat, at), g.global(use_o, at))
        (g.global(base.nat, at), g.hole(None, None, at))
        (g.universe(Level::num(0), at), g.global(a_ty, at))
        (g.universe(Level::num(0), at), g.global(b_ty, at))
        (g.universe(Level::num(0), at), g.global(empty, at))
        (g.universe(Level::num(0), at), g.hole(None, None, at))
        (g.universe(Level::num(0), at), g.hole(None, None, at))
        (shown.split(&format!("{name}: ")).nth(1))
        )
        )
        )
        ) -> String {
        ));
        ));
        ));
        ))];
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
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .collect::<Vec<_>>()
        .enumerate()
        .extend(entry.kernel_views(&s.reports).into_iter().flatten());
        .filter(|d| d.name.starts_with(prefix))
        .filter(|w| *w == word)
        .find(|d| &*d.name == name)
        .into_iter()
        .join(" ")
        .map(|d| &*d.name)
        .map(|d| {
        .map(|m| ImportLine {
        .map(|r| r.bytes.expect("the pack reads back"))
        .map(|r| r.bytes.expect("the pack reads back"))
        .map(|r| r.bytes.expect("the pack reads back"))
        .map(|r| r.bytes.expect("the pack reads back"))
        .map(|w| {
        .nth(nth)
        .unwrap_or_else(|| format!("(the kernel holds no {name})"))
        .unwrap_or_else(|| panic!("the text has no {nth}th word {word}"))
        // (and on the left of a clause)
        // (asked again after the second submit, the first report still finds its item)
        // (every field is there, none is unknown and the body fits, so only the check for a repeated label can refuse this)
        // (it took ten seconds and more while the elaborator added all of it up first)
        // (so that whoever imports the module has at most one constructor of a data type under a name)
        // (src/tests/build.rs) fails with one, and pins that property.
        // (the control: a group's own node)
        // (the control: a second `six` in the module that has one)
        // (the control: it lists both)
        // (the first report stands by its signature alone, and still finds its item)
        // (the last number of a run is kept for the blocks past the others, which never close)
        // (the last part is `a`, which the body gives back; those before it are `b` and `c`)
        // (the very same NameRef twice on one line)
        // (were the two blocks one, `idA` would be applied to the block's parameter in silence)
        // (whether a call repeats an argument is read off its text: this one passes something else than `A`, on which the matched type hangs)
        // ---- a constructor named only in a NESTED PATTERN.  In = i0 | i1 : Bool' → In ; Out = o : In → Out | o2
        // ---- a definition's declared type, and its body
        // ---- a hole as the whole body: the declared type is what the kernel holds
        // ---- a recursive call's argument at a position that a match above has SOLVED: its own pattern is a variable.
        // ---- a recursive call's argument at an INDEX.
        // ---- a recursive call's arguments.  data List (A : Type 0) = lnil | lcons : A → List A → List A
        // ---- app on a constructor: a field's value.  data Bx = bx : Bool → Bx ; t23 = bx (idh true)
        // ---- app: a named argument.  data L {A : Type 0} (lx : A) : Type 0 where nil : L lx
        // ---- app: an explicit argument that the function throws away
        // ---- candidates: D1 = z1 ; D2 = z2 | w2 : T → D2.  The one picked is kept, THE OTHERS ARE NOT
        // ---- data: a parameter's type, a constructor's field type, an index in a constructor's result type, an index's type
        // ---- lam
        // ---- pi: a named and an unnamed domain, and the codomain
        // ---- record P : Type 0 where p q : Bool ; a literal's field ; what a projection is taken of
        // ---- record: a parameter's type, a field's type
        // ---- sibling: t14 zero = idh true ; t14 (suc n) = t14 n
        // ---- the kernel's DIRECT mentions, as `Entry::kernel_views` gave them after each case's `submit` …
        // ---- written clauses: a clause's body ; t13 true = idh true ; t13 false = false
        // a : (x : Bool) (x : Nat) → Nat ; a = λ y y. (the second y)
        // a : a
        // a : Bool ; a = (that definition) .f
        // a : Bool ; a = (that definition) .f
        // a : Bool → Bool ; a = λ x. (x as a dimension where a term stands)
        // a : Bool → Bool ; a = λ x. y, and y is bound nowhere
        // a : Type 0 ; a = Path Bool true true
        // a closed group
        // a closed group, its entry gone
        // a label is a written or a given name
        // a later field's type cites an earlier field
        // a node of one builder's group in the other's group made at the same turn
        // a recording session's builders likewise
        // a REJECTED data type whose type the kernel holds (a generated definition of its was refused)
        // address: with a bare address it passes as well. The unit test `an_identity_is_no_later_owners`
        // again: only the handles are left
        // an entry and a recording session that has the entry's rows, either way
        // and makes groups all the same
        // another session, in which `good` is a hole
        // antt is asked to read a term of the text into the other's group
        // antt's own report is worked out: `Globals::def`, `data`, `record` and the public field `mentions`
        // b : (x : Bool) → [x] → Bool: a term variable as a cofibration
        // b : (x : Bool) → Bool ; b = λ y. x: the binder is in the group, in the signature
        // b : ({A : Type 0} → Bool) → Bool
        // b : Bool ; b = b
        // b : Bool → Bool → Bool ; b = λ y z. y
        // b : Bool → Nat → Nat ; b x x = (the second x)
        // c : (x : Bool) → Bool [ x = 0 ↦ true ]
        // c : Bool ; c = absurd {y = Bool}: a label that is no implicit of the head
        // c : Bool = go where go : Bool = true
        // c : Path Bool true true → Path Bool true true ; c = λ d. Derive.sym d
        // c = λ x. λ x. x with ONE occurrence for both binders
        // c declared twice
        // d : Bool → Nat → Bool ; d = λ x. λ x. (the OUTER x): no text can say it so
        // data D : Bool where c : D  (rejected: its type is no universe)
        // data D : D where c : D
        // data D : Type 0 where c : D, the D of c's type a second token minted at the same place
        // data EqN (ex : Nat) : Nat → Type 0 where rflN : EqN ex ex
        // data Tri : Type 0 where p q r : Tri, and Bool's ap_ of r, the third constructor of another type
        // data Unit : Type 0 where tt : Unit
        // data Vc : Nat → Type 0 where vnil : Vc zero ; vcons : (k : Nat) → Bool → Vc k → Vc (suc k)
        // data Wx : Bool' → Type 0 where wc : Wx true
        // e = λ +. +   (a sign of antt's; in a text where _+_ is in scope, an operator's part)
        // Each thing that was kept from that entry is refused by 64 sessions made after the entry is gone.
        // f : Bool ; f = go where go : Bool ; go = a. The body names only the helper: what the helper
        // f : Bool → Nat ; f (true|false) = zero ; f (false|true) = suc zero
        // f {l} : Bool → Bool ; f = λ l. l: a binder spelled as the group's level parameter
        // go : Nat → Nat = inner where inner … ; then h : Nat → Nat = go where go …
        // h : Bool = go where go : Bool = true: go is the second builder's, h the first's
        // has one row, an admitted one, and keeps its view
        // in a type, and as the record of an open
        // mentions is folded in, and the helper itself is left out
        // mk : Bool → R ; mk = λ x. record { f = x }
        // mk : Bool → R ; mk = λ x. record { f = x }
        // module _ (n : Nat), and a group of this entry in it
        // no field: the unit type
        // one set of both constructors: the expected type picks
        // open mk ? use {f as v}
        // open mk true use {f as v}
        // open suc zero use {f as w}
        // outer : Bool → Bool ; outer x = helper where helper : Bool ; helper = x
        // pickN : Nat → Bool → Nat ; pickN n y = n
        // Prim.Axiom's private Empty {ℓ} : Type ℓ, with no import line for Prim.Axiom
        // record Bool : Type 0 (a name that is not fresh)
        // record P : Type 0 where fst : Bool
        // record R : Type 0 where f : Bool
        // record R : Type 0 where f : Bool
        // record R : Type 0 where f : Bool ; f : Bool  (two occurrences)
        // record S (p : Bool) : Type 0 where p : Bool
        // record T : Type 0 where _ : Bool
        // refused by the front end itself
        // refused by the session's checks
        // rejected by the elaborator: bad : Bool ; bad = zero
        // right for the group just submitted
        // session A declares first = true, then second = false; session B the other way round
        // t : Nat = n, a group of the first builder in the second's block: module _ (n : Nat)
        // T : Type 0 ; T = ?, and b : Type 0 ; b = T, each submitted twice
        // t19 : (A : Type 0) → List A → Nat ; t19 A lnil = zero ; t19 A (lcons x xs) = suc (t19 (first A T) xs)
        // t21 : Nat → Bool → Bool ; t21 zero y = y ; t21 (suc n) y = t21 n (idh y)
        // t22 : Bool → Nat → Bool ; t22 false zero = false ; t22 false (suc n) = t22 (idh false) n ; and the like at true
        // t24 : (n : Nat) → Vc n → Nat ; t24 n vnil = zero ; t24 n (vcons k x xs) = suc (t24 (pickN k a) xs)
        // t25 : (m n : Nat) → EqN m n → Nat → Bool ; t25 m n rflN zero = true ; t25 m n rflN (suc k) = t25 m (pickN m a) rflN k
        // the fields in the other order
        // the first 128 builders of an entry have block numbers (two are made); a later one has none,
        // the first block of a SECOND builder: module _ (n : Nat)
        // the first block of the first builder: module _ (A : Type 0), and in it idA : A → A = λ x. x
        // the id that the group's own name is about to get
        // the members of one mutual block
        // the members of one mutual block, in the two builders' first blocks
        // the other entry, its builder and its group are gone, and their memory is free to be given out
        // the same by a second name minted at the declaring one's place
        // the same of one module's own definitions
        // the two blocks declare two level parameters between them; the group lists ONE name
        // This does not show that what was kept holds a share of the entry's identity and no bare
        // two ADMITTED names at one place, in two modules of one entry: the later row answers, which is
        // what a text makes of the same
        // … are the lists that the finished module's kernel session holds, read by the calls from which
        /// what could tell the roads apart
        0 => g.hole(None, None, at1),
        2 => g.global(k, at1),
        ]
        ] as [(&[&str], &[&str], &str); 5]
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
        _ => false,
        _ => g.constructor_ref(vec![base.zero], at1),
        _ => panic!(
        _entry: std::mem::replace(&mut w.entry, first.0),
        a,
        arrow(g, dom, cod, at)
        assert!(
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        assert!(holed.reports[0].assumed && !again.reports[0].assumed);
        assert!(second.reports[0].depends_on_holes.is_empty());
        assert!(seen.unlike.is_empty(), "{}", seen.unlike.join("\n"));
        assert!(w.entry.kernel_views(&first.reports)[0].is_some());
        assert!(w.entry.kernel_views(&holed.reports)[0].is_some());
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
        assert_eq!(direct("M.D"), ["M.Bool'"], "a data declaration");
        assert_eq!(direct("M.R"), ["M.Bool", "M.Bool'"], "a record");
        assert_eq!(direct("M.t16"), ["M.D1"], "a candidate that is not picked");
        assert_eq!(first.reports[0].depends_on_holes, ["T"]);
        assert_eq!(theirs.kind, ItemKind::Definition { has_body: false });
        assert_eq!(verdict(&came), "admitted", "{}", words(&came));
        assert_eq!(w.entry.kernel().named("M.true"), None, "a constructor");
        assert_eq!(w.entry.kernel_views(&again.reports), [None]);
        assert_eq!(w.entry.kernel_views(&second.reports), [None]);
        at,
        at,
        at,
        at,
        at1,
        at2,
        b: std::mem::replace(&mut w.b, first.1),
        Base {
        base,
        bool2,
        brand,
        brand: Brand<'t>,
        branded(|a| branded(|b| branded(|c| branded(|d| body(&mut h, opts, (a, b, c, d))))));
        Came::Back(s) => (s.reports.iter())
        Came::Back(s) => match &s.refused {
        Came::Back(s) => s.reports.iter().all(|r| r.reused),
        Came::Back(s) => {
        Came::Back(s) if s.refused.is_some() => "malformed".into(),
        Came::Misuse(m) => format!(
        Came::Misuse(m) => m.to_string(),
        Came::Panic(_) => "panic".into(),
        Came::Panic(p) => p.clone(),
        CheckOptions {
        CheckOptions,
        cod,
        d.status, d.depends_on_holes
        drop((theirs, other));
        drop(other);
        Entry::open_recording(first, &lines, &mut lib, opts, records).expect("the entry opens");
        false => own,
        fared.push(format!("{word} {} reused={reused}", verdict(&came)));
        fate(
        fate(
        fate(
        fate(
        fate(
        fate(
        fate(
        fate(
        fate(
        fate(
        fate(
        fate(
        fate(
        fate(
        fate(
        fate(
        fate(
        fate(
        fate(
        fate(
        fate(
        fate(
        fate(
        fate(
        fate(
        fate(
        fate(
        fate(
        fate(
        fate(
        fate(
        Fate::Dropped => d.depends_on_holes.is_empty(),
        Fate::Kept(hole) => d.depends_on_holes == [hole],
        Fate::Refused => matches!(d.status, antt_elab::session::Status::Rejected),
        files.sort();
        find(&w, "E"),
        find(&w, "e0"),
        find(&w, "es"),
        find(&w, "O"),
        find(&w, "os"),
        first,
        fn told(
        for (b, word, by_name) in [(base.fls, "t22f", true), (base.tru, "t22t", false)] {
        for (k, (what, word)) in [
        for (k, expected) in [(0, "admitted"), (1, "")] {
        for (k, of_theirs) in kept.into_iter().enumerate() {
        for (made_under, read_under, expected) in [
        for (name, by_name, want) in [("t19", true, Fate::Refused), ("t20", false, Fate::Dropped)] {
        for (name, expected) in [
        for (name, mention) in [(Some(go), inner), (None, go)] {
        for (name, text) in [
        for (nth, module) in ["F.Facts", "G.Facts"].iter().enumerate() {
        for (what, above, expected) in [
        for (what, before_d, other_a, expected) in [
        for (what, entry) in [("one entry", &mut one), ("a second entry", &mut two)] {
        for (what, row) in [
        for (what, run) in [("without records", &fresh), ("with run 1's", &other)] {
        for (what, word, block) in [("the 128th", "c", "true"), ("the 129th", "d", "false")] {
        for (what, word, given, open) in cases {
        for (what, word, var, use_at) in [
        for (word, first) in [("ev", true), ("od", false)] {
        for (word, rec) in [("t25z", false), ("t25s", true)] {
        for (word, ty, body, expected) in [
        for (word, ty, con, expected) in [
        for _ in 3..128 {
        for cands in [vec![base.tru, base.fls], vec![base.fls, base.tru]] {
        for f in ["p", "q"] {
        for hole_in in 0..3 {
        for k in 0..2 {
        for k in 0..4 {
        for k in 0..w.rows() {
        for kept in helpers {
        for mode in [1, 2] {
        for name in ["M.d", "M.e"] {
        for over_a_hole_first in [true, false] {
        for path in files
        for v in seen.views.iter().filter(|v| v.auxiliaries.is_empty()) {
        format!("{BASE} E O e0 es os dE dO o e useE useO far T A B a0 ab bt overA overB va k");
        fs.push(World::first_id(&came));
        g.app(s, Argument::Explicit(call), at2)
        g.clause(
        g.clause(
        g.clause(
        g.clause(lhs(p1), b1, Vec::new(), at);
        g.clause(lhs(p1), b1, Vec::new(), at);
        g.clause(lhs(p2), b2, Vec::new(), w.at("x15", 0));
        g.clause(lhs(p3), b3, Vec::new(), w.at("y15", 0));
        g.clause(lhs(pf), body, Vec::new(), w.at("x13", 0));
        g.clause(lhs(ps), body, Vec::new(), w.at("y14", 0));
        g.clause(lhs(pt), body, Vec::new(), at);
        g.clause(lhs(pz), body, Vec::new(), at);
        g.clause(lhs, body, Vec::new(), at);
        g.clause(lhs, body, Vec::new(), at);
        g.clause(lhs, body, Vec::new(), at);
        g.clause(lhs2(n1, p), body, Vec::new(), at);
        g.clause(lhs2(n2, p), body, Vec::new(), w.at("t24n", 0));
        g.clause(lhs2(p, y1), body, Vec::new(), at);
        g.clause(lhs2(p, y2), body, Vec::new(), w.at("t21y", 0));
        g.clause(Lhs::Alias, body, vec![go_fn], at);
        g.clause(Lhs::Alias, body, vec![helper(&mut other.b)], at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        g.clause(Lhs::Alias, body, Vec::new(), at);
        g.clause(lhs_, body, Vec::new(), at);
        g.constructor_decl(&[c0], ty);
        g.constructor_decl(&[c0], ty);
        g.constructor_decl(&[c0], ty);
        g.constructor_decl(&[c0], ty);
        g.constructor_decl(&[c0], ty);
        g.constructor_decl(&[c1], ty);
        g.constructor_decl(&[c1], ty);
        g.constructor_decl(&[c1], ty);
        g.constructor_decl(&[c1], ty);
        g.constructor_decl(&[c1], ty);
        g.constructor_decl(&[c], ty);
        g.constructor_decl(&[c], ty);
        g.constructor_decl(&[c], ty);
        g.constructor_decl(&[c], ty);
        g.constructor_decl(&[c], ty);
        g.constructor_decl(&[c], ty);
        g.constructor_decl(&[c], ty);
        g.constructor_decl(&[c], ty);
        g.constructor_decl(&[c], ty);
        g.constructor_decl(&[c], ty);
        g.constructor_decl(&[c], ty);
        g.constructor_decl(&[c], ty);
        g.constructor_decl(&[k, k], ty);
        g.constructor_decl(&[s], ty);
        g.constructor_decl(&[t, f], ty);
        g.constructor_decl(&[z], ty);
        g.constructor_decl(&cons, ty);
        g.constructor_ref(vec![base.tru], at),
        g.field_decl(blank.var(), ty, None);
        g.field_decl(blank.var(), ty, None);
        g.field_decl(f, ty, None);
        g.field_decl(f, ty, None);
        g.field_decl(f, ty, None);
        g.field_decl(f, ty, None);
        g.field_decl(f, ty, None);
        g.field_decl(f, ty, None);
        g.global(base.bool_, at),
        g.hole(None, None, at2)
        g.record_type(fields, at)
        g0.constructor_ref(vec![base.zero], a0),
        g0.global(base.nat, a0),
        g1.constructor_ref(vec![base.suc], a1),
        g1.constructor_ref(vec![base.zero], a1),
        g2.clause(Lhs::Alias, of_g1, Vec::new(), at);
        g2.clause(Lhs::Alias, of_g1, Vec::new(), at);
        gw.clause(Lhs::Alias, body, Vec::new(), at);
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case(
        h.case("(the declaring occurrence: the control)", &came, "admitted");
        h.case("(the group that the session refuses)", &came, "malformed");
        h.case("(the record's own label: the control)", &came, "admitted");
        h.case("a binder spelled +", &came, "admitted");
        h.case("a block", &came, "misuse:OtherEntry");
        h.case("a closed group whose entry is gone", &came, "malformed");
        h.case("a closed group", &came, "malformed");
        h.case("a constructor named as a definition is", &came, "malformed");
        h.case("a data type among the candidates", &came, "malformed");
        h.case("a data type as a pattern's constructor", &came, "malformed");
        h.case("a function as its own alias", &came, "rejected:Unsupported");
        h.case("a group in the second builder's block", &came, "admitted");
        h.case("a group's own node", &came, "admitted");
        h.case("a hidden outer binder", &came, "admitted");
        h.case("a hole as the body", &came, "has-holes");
        h.case("a later group projects from it", &came, "admitted");
        h.case("a later group projects from it", &came, "admitted");
        h.case("a mutual block of the other's member", &came, "malformed");
        h.case("a record as a member", &came, "malformed");
        h.case("a recording session's closed group", &came, "malformed");
        h.case("a text that the group does not declare", &came, "malformed");
        h.case("a use of it", &came, "skipped:DependsOnUnadmitted");
        h.case("a variable that nothing binds", &came, "malformed");
        h.case("a where-function", &came, "misuse:OtherEntry");
        h.case("another occurrence of the same text", &came, "malformed");
        h.case("Bool's ap_ of Nat's constructor suc", &came, "malformed");
        h.case("derived of a constructor's row", &came, "malformed");
        h.case("f = λ record { y = b ; x = a }. a", &came, "admitted");
        h.case("left with the group, bound by nobody", &came, "malformed");
        h.case("Nat's tail_suc_7", &came, "rejected:Scope");
        h.case("no candidate", &came, "misuse:WrongShape");
        h.case("no clause", &came, "misuse:WrongShape");
        h.case("one constructor twice", &came, "malformed");
        h.case("one constructor twice, one line", &came, "malformed");
        h.case("one constructor twice, two lines", &came, "malformed");
        h.case("one place bound under itself", &came, "malformed");
        h.case("p : Nat ; p = v.y", &came, "admitted");
        h.case("Path Bool true true : Type 0", &came, "admitted");
        h.case("taken in the order left, and bound", &came, "admitted");
        h.case("the first submission", &came, "admitted");
        h.case("the first submission", &came, "admitted");
        h.case("the prelude's, as an operator's head", &came, "malformed");
        h.case("the same names, mended", &came, "admitted");
        h.case("the same set where a Nat is expected", &came, "admitted");
        h.case("the same, and the group lists both", &came, "admitted");
        h.case("the same, at another type", &came, "rejected:TypeMismatch");
        h.case("the second", &came, "rejected:DuplicateDefinition");
        h.case("the sort by a second token", &came, "malformed");
        h.case("the value has a hole", &came, "has-holes");
        h.case("the value is admitted", &came, "admitted");
        h.case("two clauses, true|false and false|true", &came, "malformed");
        h.case("two of one sort as an operator's head", &came, "malformed");
        h.case("two of one sort, false first", &came, "malformed");
        h.case("two of one sort, true first", &came, "malformed");
        h.case("Type (2^24 - 1) as a domain", &came, "admitted");
        h.case("Type 2^24 as a domain", &came, "admitted");
        h.case("Type u32::MAX", &came, "rejected:LevelTooLarge");
        h.case("U : Type 0 ; U = record {}", &came, "admitted");
        h.case("u32::MAX in a candidate set", &came, "malformed");
        h.case("u32::MAX", &came, "malformed");
        h.case("Use: e again, both mk as candidates", &came, "admitted");
        h.case("v = record { y = zero ; x = true }", &came, "admitted");
        h.case("which the entry takes", &came, "admitted");
        h.case("while the other entry lives", &came, "misuse:OtherGroup");
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said(
        h.said("each has numbers", &some.to_string(), "", "true");
        h.said("it is not admitted", &turned_away(&came), "", "true");
        h.said("it is not admitted", &turned_away(&came), "", "true");
        h.said("it is not admitted", &turned_away(&came), "", "true");
        h.said("it is not admitted", &turned_away(&came), "", "true");
        h.said("it is not admitted", &turned_away(&came), "", "true");
        h.said("it is not admitted", &turned_away(&came), "", "true");
        h.said("it is turned away", &turned_away(&came), "", "true");
        h.said("it is turned away", &turned_away(&came), "", "true");
        h.said("it is turned away", &turned_away(&came), "", "true");
        h.said("it is turned away", &turned_away(&came), "", "true");
        h.said("no panic, no admission", &turned_away(&came), "", "true");
        h.wrong
        head_parts: vec![at],
        head_parts: vec![at],
        head_parts: vec![at],
        head_parts: vec![at],
        head_parts: vec![at],
        idh,
        ids.insert(*module, World::admitted(came)[0]);
        ids.push(World::admitted(w.close(built))[0]);
        if got != expected {
        if k > 0 && !one_module {
        if seen.insert(k) {
        if verdict(&came) == "panic" {
        if verdict(&came) == "panic" {
        imports: &[&str],
        kind: BinderKind::Explicit,
        let ((six_f, inv_f, mk_f), (six_g, inv_g, mk_g)) = (ids[0], ids[1]);
        let (_, packs) =
        let (a, ty) = (w.var("A", 0), hd.universe(Level::num(0), at));
        let (again, _) = branded(|brand| recorded(brand, opts.clone(), &slices, false));
        let (ah, own) = (w.at("f", 0), w.name("f", 0));
        let (at, d) = (self.at("Bool", 0), self.name("Bool", 0));
        let (at, d) = (self.at("Nat", 0), self.name("Nat", 0));
        let (at, d) = (w.at("D2", 0), w.name("D2", 0));
        let (at, d) = (w.at("In", 0), w.name("In", 0));
        let (at, d) = (w.at("List", 0), w.name("List", 0));
        let (at, d) = (w.at("Out", 0), w.name("Out", 0));
        let (at, d) = (w.at("Tri", 0), w.name("Tri", 0));
        let (at, d) = (w.at("Vc", 0), w.name("Vc", 0));
        let (at, d, c) = (w.at("Bx", 0), w.name("Bx", 0), w.name("bx", 0));
        let (at, d, c) = (w.at("D", 0), w.name("D", 0), w.name("c", 0));
        let (at, d, c) = (w.at("D", 0), w.name("D", 0), w.name("c", 0));
        let (at, d, c) = (w.at("D", 0), w.name("D", 0), w.name("c", 0));
        let (at, d, c) = (w.at("D", 0), w.name("D", 0), w.name("dc", 0));
        let (at, d, c) = (w.at("D1", 0), w.name("D1", 0), w.name("z1", 0));
        let (at, d, c) = (w.at("E", 0), w.name("E", 0), w.name("ec", 0));
        let (at, d, c) = (w.at("L", 0), w.name("L", 0), w.name("nil", 0));
        let (at, d, c) = (w.at("Unit", 0), w.name("Unit", 0), w.name("tt", 0));
        let (at, d, c) = (w.at("Vx", 0), w.name("Vx", 0), w.name("vc", 0));
        let (at, d, c) = (w.at("Wx", 0), w.name("Wx", 0), w.name("wc", 0));
        let (at, d, c, px) = (
        let (at, dn, k) = (w.at("F", 0), w.name("F", 0), w.name("k", 0));
        let (at, n) = (w.at("n", 0), w.var("n", 0));
        let (at, n) = (w.at("n", 0), w.var("n", 0));
        let (at, name, field) = (w.at("v", 0), w.name("v", 0), w.name("f", 1));
        let (at, name, field) = (w.at("v", 0), w.name("v", 0), w.name("f", 1));
        let (at, name, field) = (w.at("w", 0), w.name("w", 0), w.name("f", 1));
        let (at, own) = (w.at("a", 0), w.name("a", 0));
        let (at, own) = (w.at("a", 0), w.name("a", 0));
        let (at, own) = (w.at("b", 0), w.name("b", 0));
        let (at, own) = (w.at("b", 0), w.name("b", 0));
        let (at, own) = (w.at("b", 0), w.name("b", 0));
        let (at, own) = (w.at("const", 0), w.name("const", 0));
        let (at, own) = (w.at("f", 0), w.name("f", 0));
        let (at, own) = (w.at("f", 0), w.name("f", 0));
        let (at, own) = (w.at("pickN", 0), w.name("pickN", 0));
        let (at, own) = (w.at("same", 0), w.name("same", 0));
        let (at, own) = (w.at("T", 0), w.name("T", 0));
        let (at, own) = (w.at("t", 0), w.name("t", 0));
        let (at, own) = (w.at("t", 0), w.name("t", 0));
        let (at, own) = (w.at("t13", 0), w.name("t13", 0));
        let (at, own) = (w.at("t14", 0), w.name("t14", 0));
        let (at, own) = (w.at("t15", 0), w.name("t15", 0));
        let (at, own) = (w.at("t18", 0), w.name("t18", 0));
        let (at, own) = (w.at("t21", 0), w.name("t21", 0));
        let (at, own) = (w.at("t22", 0), w.name("t22", 0));
        let (at, own) = (w.at("t24", 0), w.name("t24", 0));
        let (at, own) = (w.at("t25", 0), w.name("t25", 0));
        let (at, own) = (w.at("u", 0), w.name("u", 0));
        let (at, own) = (w.at(name, 0), w.name(name, 0));
        let (at, r) = (w.at("Bool", 1), w.name("Bool", 1));
        let (at, r) = (w.at("P", 0), w.name("P", 0));
        let (at, r) = (w.at("P", 0), w.name("P", 0));
        let (at, r) = (w.at("R", 0), w.name("R", 0));
        let (at, r) = (w.at("R", 0), w.name("R", 0));
        let (at, r) = (w.at("R", 0), w.name("R", 0));
        let (at, r) = (w.at("R", 0), w.name("R", 0));
        let (at, r) = (w.at("R", 0), w.name("R", 0));
        let (at, r) = (w.at("S", 0), w.name("S", 0));
        let (at, r) = (w.at("T", 0), w.name("T", 0));
        let (at, r, f) = (w.at("S", 0), w.name("S", 0), w.var("sf", 0));
        let (by_hand, exports_by_hand) = build(false, opts, brand);
        let (c, x) = (
        let (c0, c1) = (w.name("i0", 0), w.name("i1", 0));
        let (c0, c1) = (w.name("o", 0), w.name("o2", 0));
        let (c0, c1) = (w.name("z2", 0), w.name("w2", 0));
        let (c0, c1, kf) = (w.name("vnil", 0), w.name("vcons", 0), w.var("vk", 0));
        let (c0, c1, pa) = (w.name("lnil", 0), w.name("lcons", 0), w.var("lA", 0));
        let (came, Came::Back(again)) = (w.submit(&built), w.submit(&built)) else {
        let (Came::Back(first), Came::Back(second)) = (w.submit(&built), w.submit(&built)) else {
        let (d, c) = (g.global(base.bool_, at), g.global(base.bool_, at));
        let (d, c) = (g.global(base.bool_, at), g.global(base.nat, at));
        let (d, c) = (g.global(base.nat, at), g.global(base.bool_, at));
        let (d, c) = (g.local(a, at), g.local(a, at));
        let (d1, d2, c) = (
        let (d1, d2, c) = (part(&mut g), part(&mut g), part(&mut g));
        let (d2_, c2_) = (list_a(&mut g), list_a(&mut g));
        let (d2_, c_) = (g.global(base.bool_, at), g.global(base.nat, at));
        let (d2_, c_) = (g.global(base.nat, at), g.global(base.bool_, at));
        let (d3, c3) = (g.global(base.nat, at), g.global(base.bool_, at));
        let (dm, cd) = (g.global(d1[0], at), g.global(base.bool_, at));
        let (dm, cd) = (g.global(outs[0], at), g.global(base.bool_, at));
        let (dom, cod) = (g.global(base.bool_, at), g.sibling(d, at));
        let (dom, cod) = (g.global(base.bool_, at), g.universe(Level::num(0), at));
        let (dom, cod) = (g.global(base.nat, at), g.universe(Level::num(0), at));
        let (dom, cod) = (g.global(base.nat, at), g.universe(Level::num(0), at));
        let (dom, cod) = (g.global(ins[0], at), g.sibling(d, at));
        let (dom, cod) = (g.global(k.bool2, at), g.sibling(d, at));
        let (dom, cod) = (g.global(k.bool2, at), g.sibling(d, at));
        let (dom, cod) = (g.global(k.bool2, at), g.universe(Level::num(0), at));
        let (dom, cod) = (g.global(k.t, at), g.sibling(d, at));
        let (dom, cod) = (g.record_type(fields, at), g.global(base.bool_, at));
        let (dom, cod) = (g.sibling(d, at), g.sibling(d, at));
        let (entry, names) = (&mut self.entry, &self.names);
        let (f, tail) = (g.sibling(own, at), g.local(xs, at));
        let (f, ty) = (w.var("f", 0), g.global(base.bool_, at));
        let (f, ty) = (w.var("f", 0), g.global(base.bool_, at));
        let (f, ty) = (w.var("fst", 0), g.global(base.bool_, at));
        let (f, ty) = (w.var("p", 1), g.global(base.bool_, at));
        let (f, v) = (g.sibling(own, at), g.local(n, at));
        let (f, vn, h, vy) = (
        let (f, x) = (g.global(de, at), g.constructor_ref(vec![e0], at));
        let (f, x) = (g.sibling(nde, at2), g.local(e, at2));
        let (f, x, y) = (
        let (f, z) = (g.global(id_a, at), g.constructor_ref(vec![base.zero], at));
        let (fared, packs) = branded(|brand| recorded_double(brand, opts.clone(), &[], false));
        let (first, later) = (
        let (first, packs) =
        let (first, packs) = branded(|brand| recorded(brand, opts.clone(), &[], false));
        let (first, packs) = run(&[], false);
        let (fresh, _) = branded(|brand| recorded(brand, opts.clone(), &[], true));
        let (fresh, _) = branded(|brand| recorded_double(brand, opts.clone(), &[], true));
        let (go, at) = (w.name("go", 0), w.at("go", 0));
        let (h, v) = (g.global(vc[0], at), g.local(sn, at));
        let (h, vm, vn) = (g.global(eq[0], at), g.local(sm, at), g.local(sn, at));
        let (h, x1, x2) = (g.sibling(d, at), g.local(px, at), g.local(px, at));
        let (h, z) = (g.sibling(d, at), g.constructor_ref(vec![base.zero], at));
        let (h1, k1) = (g.sibling(d, at), g.local(kf, at));
        let (h2, s2, k2) = (
        let (head, arg) = (
        let (head, arg) = (g.global(mk, at), g.constructor_ref(vec![base.tru], at));
        let (head, arg) = (g.global(mk, at), g.hole(None, None, at));
        let (head, arg) = (g.sibling(d, at), g.constructor_ref(vec![base.tru], at));
        let (head, arg) = (g.sibling(d, at), g.local(px, at));
        let (head, arg) = (g.sibling(d, at), g.local(px, at));
        let (head, arg) = (g.sibling(d, at), idh_true(&mut g, at));
        let (honest, packs) = run(&[], false);
        let (inner, go, own) = (w.name("inner", 0), w.name("go", 0), w.name("h", 0));
        let (l1, at) = (w.name("l1", 0), w.at("l1", 0));
        let (l1, l2) = (w.name("l1", 0), w.name("l2", 0));
        let (lhs, x) = two_vars(&mut w, "cx", "cy", at);
        let (lhs, x) = two_vars(w, x, y, at);
        let (lhs_, x) = two_vars(&mut w, "pn", "pm", at);
        let (lp, lq) = (w.name("p", 1), w.name("q", 1));
        let (mut g, at) = (w.b.group(&[], &[]), w.at("m", 0));
        let (mut g1, mut g2) = (r1.group(&[], &[]), r2.group(&[], &[]));
        let (mut g1, mut g2) = (w.b.group(&[], &[]), b2.group(&[], &[]));
        let (mut one, mut two) = (open(), open());
        let (mut r1, mut r2) = (fake.builder(), fake.builder());
        let (mut texts, mut items, mut resting, mut lists, mut on_axioms) = (0, 0, 0, 0, 0);
        let (mut w, mut other, base) = twins(&src, &opts, brand);
        let (mut w, mut other, base) = twins(&src, &opts, brand);
        let (n, at) = (w.var("n", 0), w.at("h", 0));
        let (n, ty) = (w.var("n", 0), hd.global(base.nat, at));
        let (n, y2) = (w.var("x21", 0), w.var("t21y", 0));
        let (n1, n2) = (g.global(base.nat, at), g.global(base.nat, at));
        let (n2, kk, x, xs) = (
        let (next, end) = numbers_of(&late);
        let (of_g1, _) = (
        let (one, packs) = run(&[], 0);
        let (other, _) = branded(|brand| recorded(brand, opts, &slices, true));
        let (own, helper, x) = (w.name("outer", 0), w.name("helper", 0), w.var("x", 0));
        let (own, ty, body) = (
        let (p, pty) = (w.var("p", 0), g.global(base.bool_, at));
        let (pa, px) = (w.var("A", 0), w.var("lx", 0));
        let (pf, pk, pa_) = (g.global(pick_n, at), g.local(kk, at), g.global(k.a, at));
        let (px, f) = (w.var("rx", 0), w.var("rf", 0));
        let (second, _) = run(&[], true);
        let (sm, sn) = (w.var("x25", 0), w.var("y25", 0));
        let (t, f) = (self.name("true", 0), self.name("false", 0));
        let (ta, tx) = (g.universe(Level::num(0), at), g.local(pa, at));
        let (ta, ty) = (g.universe(Level::num(0), at), g.universe(Level::num(0), at));
        let (ty, body) = (
        let (ty, body) = (g.global(base.bool_, ah), g.where_ref(go, at));
        let (ty, body) = (g.global(base.bool_, at), g.sibling(own, at));
        let (ty, body) = (g.global(base.bool_, at), g.where_ref(go, at));
        let (ty, body) = (g.global(base.nat, at), g.local(n, at));
        let (ty, body) = (g.global(base.nat, at), g.local(n, at));
        let (ty, body) = (g.sibling(own, at), g.constructor_ref(vec![base.tru], at));
        let (ty, body) = (g.universe(Level::num(0), at), g.global(t, at));
        let (ty, body) = (g.universe(Level::num(0), at), g.hole(None, None, at));
        let (ty, body) = (g.universe(Level::num(1), at), g.universe(Level::num(0), at));
        let (ty, body) = (gw.global(base.bool_, at), gw.global(k.a, at));
        let (ty, body) = (the_type(&mut w, &mut g, base, at), g.local(a, at));
        let (ty, body) = (wg.global(base.bool_, at), wg.local(x, at));
        let (ty, body) = make(self, &mut g, at);
        let (ty, r) = (g.universe(Level::num(1), at), w.name("R", 0));
        let (with, _) = branded(|brand| recorded_double(brand, opts, &slices, true));
        let (with_line, exports_with) = branded(|brand| build(true, opts.clone(), brand));
        let (without, _) = run(&[], true);
        let (x, y) = (w.var("x", 0), w.var("y", 0));
        let (x, y) = (w.var("x", 0), w.var("y", 0));
        let (x, y) = (w.var("x11", 0), w.var("y11", 0));
        let (x0, x1) = (w.var("x", 0), w.var("x", 1));
        let (y, z) = (w.var("y", 0), w.var("z", 0));
        let (z, s) = (self.name("zero", 0), self.name("suc", 0));
        let [a, b, c] = ["a", "b", "c"].map(|x| w.var(x, 0));
        let _ = declare(&mut a, base_a, "second", base_a.fls);
        let _ = declare(&mut b, base_b, "first", base_b.tru);
        let _ = g.constructor_ref(vec![base.fls], at);
        let _ = w.base();
        let _ = w.base();
        let _ = w.base();
        let _ = w.base();
        let _ = w.base();
        let _ = w.base();
        let a = World::first_id(&came);
        let absurd = w.entry.prelude().named("absurd")[0].global;
        let again = w.name("D", 0);
        let all: Vec<&GlobalEntry> = (0..w.rows())
        let apart = runs.windows(2).all(|r| r[0].1 <= r[1].0);
        let arg = g.app(c, Argument::Explicit(x), at);
        let at = (checked.decls.iter())
        let at = self.at(name.0, name.1);
        let at = self.at(word, nth);
        let at = self.at(word, nth);
        let at = w.at("_", 0);
        let at = w.at("A", 0);
        let at = w.at("a", 0);
        let at = w.at("Bool", 0);
        let at = w.at("l1", 0);
        let at = w.at("outer", 0);
        let at_level =
        let b = entry.builder();
        let b = World::admitted(self.close(built));
        let b1 = g.constructor_ref(vec![base.tru], at);
        let b1 = g.constructor_ref(vec![base.tru], at);
        let b2 = g.constructor_ref(vec![base.fls], at);
        let b2b = |g: &mut Group<'t>, at| {
        let b3 = g.constructor_ref(vec![base.tru], at);
        let b_ = g.global(base.bool_, at);
        let bad = World::first_id(&came);
        let base = k.base;
        let base = w.base();
        let base = w.base();
        let base = w.base();
        let base = w.base();
        let base = w.base();
        let base = w.base();
        let base = w.base();
        let base = w.base();
        let base = w.base();
        let base = w.base();
        let base = w.base();
        let base = w.base();
        let base = w.base();
        let base = w.base();
        let base = w.base();
        let base = w.base();
        let base = w.base();
        let base = w.base();
        let base = w.base();
        let base = w.base();
        let base = w.base();
        let base = w.base();
        let base = w.base();
        let base = w.base();
        let base = w.base();
        let base = w.base();
        let base = w.base();
        let base = w.base();
        let base = w.base();
        let base = w.base();
        let base = w.base();
        let base = w.base();
        let base = w.base();
        let base = w.base();
        let base = w.base();
        let base = w.base();
        let base = w.base();
        let base_a = a.base();
        let base_b = b.base();
        let before = w.rows();
        let began = std::time::Instant::now();
        let big = include_str!(
        let blank = Blank::at(&mut w.names, at).unwrap();
        let blank = Blank::at(&mut w.names, place(&src, "_", 0)).unwrap();
        let blank = Blank::at(&mut w.names, place(&src, "_", 0)).unwrap();
        let block = "mutual\n  data Ev : Type 0 where\n    ez : Ev\n    es : Od → Ev\n  data Od : Type 0 where\n    os : Ev → Od\n";
        let block = hd.module_header(vec![named(n, ty)], at).unwrap();
        let body = g.app(f, Argument::Explicit(v), at);
        let body = g.app(f, Argument::Explicit(z), at);
        let body = g.app(fnn, Argument::Explicit(hy), at);
        let body = g.app(s, Argument::Explicit(call), at);
        let body = g.constructor_ref(vec![base.fls], at);
        let body = g.constructor_ref(vec![base.tru], at);
        let body = g.constructor_ref(vec![base.tru], at);
        let body = g.constructor_ref(vec![base.zero], at);
        let body = g.lam(vec![LamBind::Name(x)], body, at);
        let body = g.lam(vec![LamBind::Name(x)], body, at);
        let body = g.local(x, at);
        let body = g.local(x, at);
        let body = g.local(x, at);
        let body = g.local(x, at);
        let body = g.local(x, at);
        let body = g.local(x1, at);
        let body = g.local(y1, at);
        let body = g.universe(Level::num(0), at);
        let body = g.universe(Level::num(0), at);
        let body = g.where_ref(helper, at);
        let body = idh_true(&mut g, at);
        let body = idh_true(&mut g, at);
        let bottom = w.entry.prelude().named("⊥")[0].global;
        let build =
        let built = a_bool(&mut w, g, base, "a", of_theirs);
        let built = a_bool(&mut w, g, base, "b", body);
        let built = a_type(&mut names, &mut fake.builder(), "a");
        let built = g.data(d, params, ty);
        let built = g.data(d, vec![named(pa, ta)], ty);
        let built = g.data(d, vec![named(px, tx)], ty);
        let built = g.data(d, vec![named(px, tx)], ty);
        let built = g.data(d, Vec::new(), ty);
        let built = g.data(d, Vec::new(), ty);
        let built = g.data(d, Vec::new(), ty);
        let built = g.data(d, Vec::new(), ty);
        let built = g.data(d, Vec::new(), ty);
        let built = g.data(d, Vec::new(), ty);
        let built = g.data(d, Vec::new(), ty);
        let built = g.data(d, Vec::new(), ty);
        let built = g.data(d, Vec::new(), ty);
        let built = g.data(d, Vec::new(), ty);
        let built = g.data(d, Vec::new(), ty);
        let built = g.data(d, Vec::new(), ty);
        let built = g.data(d, Vec::new(), ty);
        let built = g.data(d, Vec::new(), ty);
        let built = g.data(d, Vec::new(), ty);
        let built = g.data(d, Vec::new(), ty);
        let built = g.data(dn, Vec::new(), ty);
        let built = g.function(own, ty).unwrap();
        let built = g.function(own, ty).unwrap();
        let built = g.function(own, ty).unwrap();
        let built = g.function(own, ty);
        let built = g.function(own, ty);
        let built = g.function(own, ty);
        let built = g.function(own, ty);
        let built = g.function(own, ty);
        let built = g.function(own, ty);
        let built = g.function(own, ty);
        let built = g.function(own, ty);
        let built = g.function(own, ty);
        let built = g.function(own, ty);
        let built = g.function(own, ty);
        let built = g.function(own, ty);
        let built = g.function(own, ty);
        let built = g.function(own, ty);
        let built = g.function(own, ty);
        let built = g.function(own, ty);
        let built = g.function(own, ty);
        let built = g.function(own, ty);
        let built = g.function(own, ty);
        let built = g.function(own, ty);
        let built = g.function(own, ty);
        let built = g.function(own, ty);
        let built = g.function(own, ty);
        let built = g.function(own, ty);
        let built = g.function(own, ty);
        let built = g.function(own, ty);
        let built = g.function(own, ty);
        let built = g.function(own, ty);
        let built = g.function(w.name("m", 0), ty);
        let built = g.record(r, vec![named(p, pty)], ty);
        let built = g.record(r, vec![named(px, tx)], ty);
        let built = g.record(r, Vec::new(), ty);
        let built = g.record(r, Vec::new(), ty);
        let built = g.record(r, Vec::new(), ty);
        let built = g.record(r, Vec::new(), ty);
        let built = g.record(r, Vec::new(), ty);
        let built = g.record(r, Vec::new(), ty);
        let built = g.record(r, Vec::new(), ty);
        let built = g.record(r, Vec::new(), ty);
        let built = g.record(r, Vec::new(), ty);
        let built = g2.function(own, ty);
        let built = g2.function(own, ty);
        let built = truth(&mut w, &mut other.b, base, "a").unwrap();
        let built = truth(&mut w, &mut other.b, base, "f").unwrap();
        let built = truth(&mut w, &mut recording, base, "g").unwrap();
        let built = truth(&mut w, &mut second, base, "c");
        let built = truth(&mut w, &mut second, base, "g").unwrap();
        let built = with_a_helper(&mut w, base, 0, true);
        let bx = World::admitted(w.close(built));
        let by_text = told(
        let call = g.app(f, Argument::Explicit(x), at2);
        let call = g.app(fi, Argument::Explicit(tail), at);
        let came = at_level(&mut w, "a", |_, _| Level::num((1 << 24) - 1));
        let came = at_level(&mut w, "b", |_, _| Level::num(1 << 24));
        let came = at_level(&mut w, "c", |_, _| Level::num((1 << 24) + 1));
        let came = at_level(&mut w, "d", |_, _| Level::num(u32::MAX));
        let came = at_level(&mut w, "e", |g, at| {
        let came = at_level(&mut w, "f", |g, at| {
        let came = b.define(("more", 0), |_, g, at| {
        let came = b.define(("use", 0), |_, g, at| {
        let came = data(&mut w, ("Bool", 1), &[("true", 1)], false);
        let came = data(&mut w, ("D", 0), &[("c", 0), ("c", 1)], false);
        let came = data(&mut w, ("E", 0), &[("k", 0), ("k", 0)], true);
        let came = data(&mut w, ("G", 0), &[("zero", 1)], false);
        let came = data(&mut w, ("H", 0), &[("H", 1)], false);
        let came = double(&mut w, base, |_, own| own);
        let came = double(&mut w, base, |w, _| w.name("double", 1));
        let came = double(&mut w, base, |w, _| w.name("other", 0));
        let came = lit(&mut w, "a", &[("fst", 1)]);
        let came = lit(&mut w, "b", &[("snd", 0)]);
        let came = lit(&mut w, "c", &[("fst", 1), ("fst", 1)]);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(built);
        let came = w.close(g.open_value(rec, value, &[Opened { field, name }], hidden));
        let came = w.close(g.open_value(rec, value, &[Opened { field, name }], hidden));
        let came = w.close(g.open_value(rec, value, &[Opened { field, name }], hidden));
        let came = w.close(mutual(&[], members, false));
        let came = w.close(mutual(&[], members, false));
        let came = w.close(mutual(&[], members, false));
        let came = w.close(mutual(&[], vec![rec], false));
        let came = w.close(mutual(&[], Vec::new(), false));
        let came = w.define(("a", 0), |_, g, at| {
        let came = w.define(("a", 0), |_, g, at| {
        let came = w.define(("a", 0), |_, g, at| {
        let came = w.define(("a", 0), |_, g, at| {
        let came = w.define(("a", 0), |_, g, at| {
        let came = w.define(("a", 0), |_, g, at| {
        let came = w.define(("a", 0), |_, g, at| {
        let came = w.define(("a", 0), |_, g, at| {
        let came = w.define(("a", 0), |_, g, at| {
        let came = w.define(("a", 0), |w, g, at| {
        let came = w.define(("a", 0), |w, g, at| {
        let came = w.define(("a", 0), |w, g, at| {
        let came = w.define(("a", 0), |w, g, at| {
        let came = w.define(("a", 0), |w, g, at| {
        let came = w.define(("a", 1), |w, g, at| {
        let came = w.define(("b", 0), |_, g, at| {
        let came = w.define(("b", 0), |_, g, at| {
        let came = w.define(("b", 0), |_, g, at| {
        let came = w.define(("b", 0), |_, g, at| {
        let came = w.define(("b", 0), |_, g, at| {
        let came = w.define(("b", 0), |_, g, at| {
        let came = w.define(("b", 0), |_, g, at| {
        let came = w.define(("b", 0), |w, g, at| {
        let came = w.define(("b", 0), |w, g, at| {
        let came = w.define(("b", 0), |w, g, at| {
        let came = w.define(("b", 0), |w, g, at| {
        let came = w.define(("bad", 0), |_, g, at| {
        let came = w.define(("c", 0), |_, g, at| {
        let came = w.define(("c", 0), |_, g, at| {
        let came = w.define(("c", 0), |_, g, at| {
        let came = w.define(("c", 0), |_, g, at| {
        let came = w.define(("c", 0), |_, g, at| {
        let came = w.define(("c", 0), |w, g, at| {
        let came = w.define(("c", 0), |w, g, at| {
        let came = w.define(("c", 0), |w, g, at| {
        let came = w.define(("c", 0), |w, g, at| {
        let came = w.define(("d", 0), |_, g, at| {
        let came = w.define(("d", 0), |_, g, at| {
        let came = w.define(("d", 0), |_, g, at| {
        let came = w.define(("d", 0), |_, g, at| {
        let came = w.define(("D", 0), |w, g, at| {
        let came = w.define(("d", 0), |w, g, at| {
        let came = w.define(("d", 0), |w, g, at| {
        let came = w.define(("e", 0), |_, g, at| {
        let came = w.define(("e", 0), |_, g, at| {
        let came = w.define(("e", 0), |_, g, at| {
        let came = w.define(("e", 0), |_, g, at| {
        let came = w.define(("e", 0), |w, g, at| {
        let came = w.define(("f", 0), |_, g, at| {
        let came = w.define(("f", k), |_, g, at| {
        let came = w.define(("g", 0), |_, g, at| {
        let came = w.define(("h", 0), |_, g, at| {
        let came = w.define(("i", 0), |_, g, at| {
        let came = w.define(("mk", 0), |_, g, at| {
        let came = w.define(("p", 0), |w, g, at| {
        let came = w.define(("r", 0), |_, g, at| {
        let came = w.define(("six", 2), |_, g, at| {
        let came = w.define(("T", 0), |w, g, at| {
        let came = w.define(("t0", 0), |_, g, at| {
        let came = w.define(("t1", 0), |_, g, at| {
        let came = w.define(("t10", 0), |_, g, at| {
        let came = w.define(("t11", 0), |_, g, at| {
        let came = w.define(("t12", 0), |_, g, at| {
        let came = w.define(("t16", 0), |_, g, at| {
        let came = w.define(("t17", 0), |_, g, at| {
        let came = w.define(("t2", 0), |_, g, at| {
        let came = w.define(("t23", 0), |_, g, at| {
        let came = w.define(("t3", 0), |_, g, at| {
        let came = w.define(("t4", 0), |_, g, at| {
        let came = w.define(("t5", 0), |_, g, at| {
        let came = w.define(("t6", 0), |_, g, at| {
        let came = w.define(("t7", 0), |_, g, at| {
        let came = w.define(("t8", 0), |_, g, at| {
        let came = w.define(("t9", 0), |_, g, at| {
        let came = w.define(("U", 0), |_, g, at| {
        let came = w.define(("v", 0), |w, g, at| {
        let came = w.define(("W", 0), |w, g, at| {
        let came = w.define(("worse", 0), |_, g, at| {
        let came = w.define((&word, 0), |_, g, at| {
        let came = w.define((word, 0), |_, g, at| {
        let came = w.submit(&built);
        let came = w.submit(&built);
        let came = w.submit(&built);
        let came = w.submit(&built);
        let came = w.submit(&built);
        let came = w.submit(&built);
        let came = w.submit(&built);
        let came = w.submit(&built);
        let came = w.submit(&ill);
        let came = w.submit(&mended);
        let came = with(&mut w, "f", &["y", "x"]);
        let came = with(&mut w, "g", &["y", "x", "x"]);
        let came = with(&mut w, "k", &["x", "y"]);
        let came = with_head(&mut w, "f", |_, own| PatHead::Sibling(own));
        let came = with_head(&mut w, "g", |b, _| PatHead::Con(vec![b.bool_]));
        let Came::Back(back) = &came else {
        let Came::Back(back) = &came else {
        let Came::Back(back) = &came else {
        let Came::Back(holed) = came else {
        let Came::Back(s) = &came else { unreachable!() };
        let Came::Back(s) = w.close(built) else {
        let cases: [(&str, &str, usize, usize); 4] = [
        let checked = antt_elab::session::check_file_with("_ : Type 1\n_ = Type 0\n", opts);
        let checked = antt_elab::session::check_file_with(big, opts.clone());
        let checked = antt_elab::session::check_file_with(block, opts.clone());
        let checked = antt_elab::session::check_file_with(text, opts.clone());
        let cod = arrow(&mut g, n1, n2, at);
        let cod = g.global(base.nat, at);
        let con = s.minted[1].1;
        let cons = [w.name("p", 0), w.name("q", 0), w.name("r", 0)];
        let d1 = World::admitted(w.close(built));
        let d1_ = g.global(base.bool_, at);
        let d1_ = g.global(base.nat, at);
        let d1_ = g.local(pa, at);
        let d2 = World::admitted(w.close(built));
        let data = |w: &mut World<'_, 't>,
        let declare = |w: &mut World<'_, '_>, base: Base, word: &str, con: GlobalId| -> GlobalId {
        let declared = [Declared {
        let direct = |name: &str| -> Vec<String> {
        let dom = g.app(h, Argument::Explicit(v), at);
        let dom = g.global(base.bool_, at);
        let dom = g.global(base.nat, at);
        let e_ty = g.app(hm, Argument::Explicit(vn), at);
        let early = w.entry.kernel().named("M.good").expect("held");
        let empty = w.row("Empty", |e| e.site.file == AXIOM_FILE);
        let entry = Entry::open("F.Facts", &[], &mut lib, opts).expect("the entry opens");
        let entry = Entry::open("M", &lines, &mut lib, opts).expect("the entry opens");
        let eq = World::admitted(w.close(built));
        let err = ScopeError {
        let exported = w.entry.import("Lib").unwrap().clone().unwrap();
        let f = g.global(d_o, at);
        let fi = g.app(f, Argument::Explicit(index), at);
        let fields = vec![(x, g.global(base.bool_, at)), (y, g.global(base.nat, at))];
        let fields = vec![(x, g.global(base.bool_, at)), (y, g.global(base.nat, at))];
        let fin = b.finish();
        let fin = w.finish();
        let fin = w.finish();
        let fin = w.finish();
        let fin = w.finish();
        let fin = w.finish();
        let fin = w.finish();
        let fin = w.finish();
        let fin = w.finish();
        let fin = w.finish();
        let fin = w.finish();
        let fin = w.finish();
        let fin = w.finish();
        let fin = w.finish();
        let fin = w.finish();
        let fin = w.finish();
        let fin = w.finish();
        let fin = w.finish();
        let fin = w.finish();
        let first_in_a = declare(&mut a, base_a, "first", base_a.tru);
        let fnn = g.app(f, Argument::Explicit(vn), at);
        let fx = g.app(f, Argument::Explicit(x), at);
        let go = w.name("go", 0);
        let go = w.name("go", 0);
        let go_fn = g.where_function(go, ty).unwrap();
        let gone = s.minted[0].1;
        let gone = w.name("gone", 0);
        let helper = gw.where_function(go, ty).unwrap();
        let helper = |b: &mut Builder<'t>| {
        let helpers: Vec<&str> = view.auxiliaries.iter().map(|a| a.0.as_str()).collect();
        let helpers: Vec<_> = (0..64).map(|_| helper(&mut other.b)).collect();
        let hidden =
        let hidden =
        let hidden =
        let hm = g.app(h, Argument::Explicit(vm), at);
        let hx = g.app(h, Argument::Explicit(x1), at);
        let hy = g.app(h, Argument::Explicit(vy), at);
        let id = ids[of];
        let id_a = World::admitted(w.close(built))[0];
        let idh_true = |g: &mut Group<'t>, at: Span| {
        let ill = with_a_helper(&mut w, base, 0, false);
        let index = g.app(pfk, Argument::Explicit(pa_), at);
        let inner = arrow(&mut g, b_, inner, at);
        let inner = arrow(&mut g, d2, c, at);
        let inner = arrow(&mut g, d2, c, at);
        let inner = arrow(&mut g, d2_, c2_, at);
        let inner = arrow(&mut g, d2_, c_, at);
        let inner = arrow(&mut g, d2_, c_, at);
        let inner = arrow(&mut g, d3, c3, at);
        let inner = arrow(&mut g, dom, cod, at);
        let inner = arrow(&mut g, e_ty, inner, at);
        let inner = arrow(&mut g, tail, res, at);
        let inner = g.pat_con(
        let inner = g.pat_con(PatHead::Con(vec![ins[1]]), Vec::new(), at);
        let inner = to_bool(&mut g, at);
        let inner_fn = where_go(&mut w, base, inner, inner, n, at);
        let ins = World::admitted(w.close(built));
        let iy = w.var("iy", 0);
        let k = over_holes(&mut w);
        let kept: Vec<Node> = (0..32)
        let kernel = antt_elab::items::KernelItems::of(&checked.globals);
        let kg = &fin.globals;
        let konst = World::admitted(w.close(built))[0];
        let l = w.name("l", 0);
        let l = World::admitted(w.close(built))[0];
        let label = w.name("A", 1);
        let labels = ["x", "y", "x"].map(|x| w.name(x, 1));
        let last = runs.last().expect("128 runs").1;
        let lhs = Lhs::Patterns {
        let lhs = |p| Lhs::Patterns {
        let lhs2 = |n: Var<'t>, p| Lhs::Patterns {
        let lhs2 = |p, q| Lhs::Patterns {
        let lhs2 = |p, y: Var<'t>| Lhs::Patterns {
        let lifted: Vec<String> = (fin.globals.defs().iter().flatten())
        let lines: Vec<ImportLine> = (imports.iter())
        let list = World::admitted(w.close(built));
        let list_a = |g: &mut Group<'t>| {
        let lit = |w: &mut World<'_, 't>, word: &str, labels: &[(&str, usize)]| -> Came<'t> {
        let lp = w.name("p", 2);
        let m = hd.module_header(vec![named(n, ty)], at).unwrap();
        let m1 =
        let m1 =
        let m1 = hd.module_header(vec![named(a, ty)], at).unwrap();
        let m2 =
        let m2 = hd.module_header(vec![named(n, ty)], at).unwrap();
        let members = vec![
        let members = vec![truth(&mut w, &mut other.b, base, "e").unwrap()];
        let mended = with_a_helper(&mut w, base, 1, true);
        let mk = World::admitted(w.define(("mk", 0), |w, g, at| {
        let mk = World::admitted(w.define(("mk", 0), |w, g, at| {
        let mk = World::first_id(&came);
        let more_in_a = declare(&mut a, base_a, "more", base_a.fls);
        let mut a = World::open(&src, opts.clone(), brand_a);
        let mut b = World::open(&src, opts, brand_b);
        let mut b2 = w.entry.builder();
        let mut b2 = w.entry.builder();
        let mut dirs = vec![std::path::PathBuf::from(concat!(
        let mut fake = antt_elab::session::entry::testing::RecordingSession::on_stack(stack);
        let mut fake = RecordingSession::on_stack(opts.limits.stack);
        let mut fake = RecordingSession::on_stack(opts.limits.stack);
        let mut files = Vec::new();
        let mut g = b2.group(&[], &[&m2]);
        let mut g = b2.group(&[], &[&m2]);
        let mut g = b2.group(&[], &[]);
        let mut g = other.b.group(&[], &[]);
        let mut g = self.b.group(&[], &[]);
        let mut g = self.b.group(&[], &[]);
        let mut g = self.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[&block]);
        let mut g = w.b.group(&[], &[&m1]);
        let mut g = w.b.group(&[], &[&m1]);
        let mut g = w.b.group(&[], &[&m]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[], &[]);
        let mut g = w.b.group(&[l1, l2], &[&m1, &m2]);
        let mut g = w.b.group(&[l1], &[&m1, &m2]);
        let mut g = w.b.group(&[l], &[]);
        let mut gw = w.b.group(&[], &[]);
        let mut h = Held {
        let mut hd = b2.module_group(&[]);
        let mut hd = b2.module_group(&[]);
        let mut hd = other.b.module_group(&[]);
        let mut hd = w.b.module_group(&[]);
        let mut ids = Vec::new();
        let mut last = w.entry.builder();
        let mut late = w.entry.builder();
        let mut lib = MemoryModules(
        let mut lib = MemoryModules(Default::default());
        let mut members = Vec::new();
        let mut names = NameTable::new(&src, brand);
        let mut names = NameTable::new(src, brand);
        let mut recording = fake.builder();
        let mut refused = [0; 3];
        let mut runs: Vec<(u32, u32)> = (std::iter::once(numbers_of(&w.b)))
        let mut second = w.entry.builder();
        let mut second = w.entry.builder();
        let mut seen = Seen::default();
        let mut theirs = other.b.group(&[], &[]);
        let mut theirs = other.b.group(&[], &[]);
        let mut try_name = |h: &mut Held, what: &str, text: &str, at: Span, expected: &str| {
        let mut w = World::open(
        let mut w = World::open(
        let mut w = World::open(
        let mut w = World::open(
        let mut w = World::open(&src, opts, brand);
        let mut w = World::open(&src, opts, brand);
        let mut w = World::open(&src, opts, brand);
        let mut w = World::open(&src, opts, brand);
        let mut w = World::open(&src, opts, brand);
        let mut w = World::open(&src, opts, brand);
        let mut w = World::open(&src, opts, brand);
        let mut w = World::open(&src, opts, brand);
        let mut w = World::open(&src, opts, brand);
        let mut w = World::open(&src, opts, brand);
        let mut w = World::open(&src, opts, brand);
        let mut w = World::open(&src, opts, brand);
        let mut w = World::open(&src, opts, brand);
        let mut w = World::open(&src, opts, brand);
        let mut w = World::open(&src, opts, brand);
        let mut w = World::open(&src, opts, brand);
        let mut w = World::open(&src, opts, brand);
        let mut w = World::open(&src, opts, brand);
        let mut w = World::open(&src, opts, brand);
        let mut w = World::open(&src, opts, brand);
        let mut w = World::open(&src, opts, brand);
        let mut w = World::open(&src, opts, brand);
        let mut w = World::open(&src, opts, brand);
        let mut w = World::open(&src, opts, brand);
        let mut w = World::open(&src, opts, brand);
        let mut w = World::open(&src, opts, brand);
        let mut w = World::open(&src, opts, brand);
        let mut w = World::open(&src, opts, brand);
        let mut w = World::open(&src, opts, brand);
        let mut w = World::open(&src, opts, brand);
        let mut w = World::open(&src, opts, brand);
        let mut w = World::open(&src, opts, brand);
        let mut w = World::open(&src, opts, brand);
        let mut w = World::open(&src, opts, brand);
        let mut w = World::open(&src, opts.clone(), brand);
        let mut w = World::open(&src, opts.clone(), brand);
        let mut w = World::open(&src, opts.clone(), first);
        let mut w = World::open(&src, opts.clone(), fourth);
        let mut w = World::open(&src, opts.clone(), second);
        let mut w = World::open(&src, opts.clone(), third);
        let mut w = World::open_with(&src, opts, &["Lib"], &[("Lib", LIB)], brand);
        let mut w = World::open_with(&src, opts, &["Lib"], &[("Lib", LIB)], brand);
        let mut w = World::over(src, entry, brand);
        let mut wg = w.b.group(&[], &[]);
        let mut wheres = vec![inner_fn];
        let n = self.name(name.0, name.1);
        let n = w.var("x14", 0);
        let n = World::admitted(self.close(built));
        let n1 = w.var("y24", 0);
        let n_ = g.global(base.nat, at);
        let n_ = g.global(base.nat, at);
        let n_ = g.global(base.nat, at);
        let name_of = |r: &ItemRef| match *r {
        let names: Vec<String> = (fin.exports.names.iter())
        let not = World::admitted(w.define(("not", 0), |w, g, at| {
        let not_a_sort = World::admitted(w.define(("v", 0), |_, g, at| {
        let of_g1 = g1.constructor_ref(vec![base.tru], at);
        let of_theirs = theirs.constructor_ref(vec![base.tru], at);
        let open = || {
        let opts = CheckOptions {
        let opts = CheckOptions {
        let opts = CheckOptions::on(stack);
        let outs = World::admitted(w.close(built));
        let own = GlobalId(w.rows());
        let own = w.name("a", 0);
        let own = w.name("b", 0);
        let own = w.name("h", 0);
        let own = w.name("idA", 0);
        let own = w.name("met", 0);
        let own = w.name("own", 0);
        let own = w.name("t", 0);
        let own: Vec<String> = (fin.globals.defs().iter().flatten())
        let p = g.pat_con(
        let p = g.pat_con(PatHead::Con(vec![base.zero]), Vec::new(), at);
        let p = g.pat_con(PatHead::Con(vec![vc[1]]), Vec::new(), at);
        let p = g.pat_con(PatHead::Con(vec![vc[2]]), pats, at);
        let p = World::admitted(w.close(built))[0];
        let p = World::admitted(w.close(built))[0];
        let p1 = g.pat_con(
        let p1 = g.pat_con(PatHead::Con(vec![d1[1], d2[1]]), Vec::new(), at);
        let p2 = g.pat_con(
        let p3 = g.pat_con(PatHead::Con(vec![outs[2]]), Vec::new(), at);
        let packs: Vec<&[u8]> = packs.iter().map(|p| &**p).collect();
        let packs: Vec<&[u8]> = packs.iter().map(|p| &**p).collect();
        let packs: Vec<&[u8]> = packs.iter().map(|p| &**p).collect();
        let packs: Vec<&[u8]> = packs.iter().map(|p| &**p).collect();
        let packs: Vec<&[u8]> = packs.iter().map(|p| &**p).collect();
        let params = vec![
        let part = |g: &mut Group<'t>| match of_types {
        let past = GlobalId(w.rows() + 100);
        let path = w.row("Path", |e| e.site.file != DERIVE_FILE);
        let pats = [kk, x, xs]
        let pf = g.pat_con(PatHead::Con(vec![base.fls]), Vec::new(), at);
        let pfk = g.app(pf, Argument::Explicit(pk), at);
        let pick_n = World::admitted(w.close(built))[0];
        let place = w.at("Bool", 0);
        let ps = g.pat_con(
        let pt = g.pat_con(PatHead::Con(vec![base.tru]), Vec::new(), at);
        let px = w.var("dx", 0);
        let pz = g.pat_con(PatHead::Con(vec![base.zero]), Vec::new(), at);
        let read = w.entry.term(&mut w.names, &mut g, place, &scope);
        let read = w.entry.term(&mut w.names, &mut g, place, &scope);
        let rec = g.record(r, Vec::new(), ty).unwrap();
        let rec = World::admitted(w.close(built))[0];
        let rec = World::admitted(w.close(built))[0];
        let res = g.app(h2, Argument::Explicit(sk), at);
        let reused = match &came {
        let row = |n: &str, assumed: bool, on: &[&str]| -> Row {
        let rows: Vec<String> = (0..w.rows())
        let run = |earlier: &[&[u8]], crossed| {
        let run = |earlier: &[&[u8]], mode| {
        let run = |earlier: &[&[u8]], second| {
        let s = g.constructor_ref(vec![base.suc], at);
        let s = g.constructor_ref(vec![base.suc], at);
        let s = g.constructor_ref(vec![base.suc], at2);
        let s = w.entry.submit_refused(&w.names, &declared, err);
        let scope = GuestScope {
        let second_in_b = declare(&mut b, base_b, "second", base_b.fls);
        let secret = w.row("secret", |e| e.kind == GlobalKind::Def);
        let sk = g.app(s2, Argument::Explicit(k2), at);
        let slices: Vec<&[u8]> = packs.iter().map(|p| &p[..]).collect();
        let slices: Vec<&[u8]> = packs.iter().map(|p| &p[..]).collect();
        let sn = w.var("x24", 0);
        let some = runs.iter().all(|(next, end)| next + 1 < *end);
        let Some(&(_, opened)) = back.generated.first() else {
        let Some(&(_, opened)) = back.generated.first() else {
        let src = "alpha beta count_0 open a.b «x» where in é";
        let src = "six Inv mk six Inv mk a b c d e six";
        let src = format!(
        let src = format!("{BASE} _ R");
        let src = format!("{BASE} a b c d e f A x");
        let src = format!("{BASE} a b c d e f g h i Unit tt");
        let src = format!("{BASE} a b c d e f g v w Tri p q r");
        let src = format!("{BASE} a b c d e f x x y then l + i");
        let src = format!("{BASE} a b c d e");
        let src = format!("{BASE} a b c d x x y y A");
        let src = format!("{BASE} a b c d");
        let src = format!("{BASE} a b c d");
        let src = format!("{BASE} a b c x i");
        let src = format!("{BASE} a b c");
        let src = format!("{BASE} a b x x c c _ d");
        let src = format!("{BASE} a b x y z");
        let src = format!("{BASE} a b");
        let src = format!("{BASE} a b");
        let src = format!("{BASE} A n idA x own met ev od a b c d");
        let src = format!("{BASE} a");
        let src = format!("{BASE} bad worse gone a b c d R f");
        let src = format!("{BASE} D c a");
        let src = format!("{BASE} D c c E k F Bool true G zero H H");
        let src = format!("{BASE} D c");
        let src = format!("{BASE} double n double other a b a D c D");
        let src = format!("{BASE} f g x");
        let src = format!("{BASE} f m go n go k c1 c2");
        let src = format!("{BASE} f x y x y a b c g k m");
        let src = format!("{BASE} f y g z z _ _");
        let src = format!("{BASE} f");
        let src = format!("{BASE} first second use more");
        let src = format!("{BASE} good");
        let src = format!("{BASE} h go go n k zz");
        let src = format!("{BASE} h go go");
        let src = format!("{BASE} h go h go");
        let src = format!("{BASE} h go inner n");
        let src = format!("{BASE} h go");
        let src = format!("{BASE} l1 l2 t u");
        let src = format!("{BASE} l1 t");
        let src = format!("{BASE} n a b c d e f g go");
        let src = format!("{BASE} n t h go");
        let src = format!("{BASE} not x a b c d");
        let src = format!("{BASE} outer x helper");
        let src = format!("{BASE} P fst a b c d snd fst p");
        let src = format!("{BASE} R f f S p p T g _ U Bool");
        let src = format!("{BASE} R f mk x f v a");
        let src = format!("{BASE} R f mk x f v w a b");
        let src = format!("{BASE} R");
        let src = format!("{BASE} same");
        let src = format!("{BASE} T b");
        let src = format!("{BASE} T x y v x y p r A a D _ U W");
        let stack = antt_terms::StackBudget::UNLIMITED;
        let subst = w.row("subst", |e| e.site.file == DERIVE_FILE);
        let sym = w.row("sym", |e| e.site.file == DERIVE_FILE);
        let t = World::first_id(&came);
        let tail = g.app(h1, Argument::Explicit(k1), at);
        let taken = Session::submit(&mut fake, &w.names, &built);
        let taken = Session::submit(&mut fake, &w.names, &built);
        let text = "from Prim.Axiom use Lem\n\nabbrev «use» : Type 1\n«use» = Lem {0}\n";
        let theirs = w.entry.kernel().named(&early.name).expect("held");
        let third = World::admitted(w.close(built))[3];
        let to_bool = |g: &mut Group<'t>, at: Span| {
        let twice: Vec<String> = (fin.exports.names.iter())
        let tx = g.global(base.nat, at);
        let tx = g.global(k.bool2, at);
        let tx = g.global(k.bool2, at);
        let ty = arrow(&mut g, d, c, at);
        let ty = arrow(&mut g, d, c, at);
        let ty = arrow(&mut g, d, c, at);
        let ty = arrow(&mut g, d, c, at);
        let ty = arrow(&mut g, d1, inner, at);
        let ty = arrow(&mut g, d1, inner, at);
        let ty = arrow(&mut g, d1_, inner, at);
        let ty = arrow(&mut g, d1_, inner, at);
        let ty = arrow(&mut g, d1_, inner, at);
        let ty = arrow(&mut g, dm, cd, at);
        let ty = arrow(&mut g, dm, cd, at);
        let ty = arrow(&mut g, dom, cod, at);
        let ty = arrow(&mut g, dom, cod, at);
        let ty = arrow(&mut g, dom, cod, at);
        let ty = arrow(&mut g, dom, cod, at);
        let ty = arrow(&mut g, dom, cod, at);
        let ty = arrow(&mut g, dom, cod, at);
        let ty = arrow(&mut g, dom, cod, at);
        let ty = arrow(&mut g, dom, cod, at);
        let ty = arrow(&mut g, dom, cod, at);
        let ty = arrow(&mut g, dom, cod, at);
        let ty = arrow(&mut g, dom, cod, at);
        let ty = arrow(&mut g, dom, inner, at);
        let ty = b2b(&mut g, at);
        let ty = g.app(h, Argument::Explicit(z), at);
        let ty = g.app(head, Argument::Explicit(arg), at);
        let ty = g.app(head, Argument::Explicit(arg), at);
        let ty = g.app(head, Argument::Explicit(arg), at);
        let ty = g.app(head, Argument::Explicit(arg), at);
        let ty = g.app(hx, Argument::Explicit(x2), at);
        let ty = g.global(base.bool_, at);
        let ty = g.global(base.bool_, at);
        let ty = g.global(base.bool_, at);
        let ty = g.global(base.bool_, at);
        let ty = g.global(base.bool_, at);
        let ty = g.global(base.nat, at);
        let ty = g.global(k.bool2, at);
        let ty = g.pi(vec![named(kf, n_)], inner, at);
        let ty = g.pi(vec![named(sm, n_), Bind::Again { name: sn }], inner, at);
        let ty = g.pi(vec![named(sn, n_)], inner, at);
        let ty = g.sibling(again, at);
        let ty = g.sibling(d, at);
        let ty = g.sibling(d, at);
        let ty = g.sibling(d, at);
        let ty = g.sibling(d, at);
        let ty = g.sibling(d, at);
        let ty = g.sibling(d, at);
        let ty = g.sibling(d, at);
        let ty = g.sibling(d, at);
        let ty = g.sibling(d, at);
        let ty = g.sibling(d, at);
        let ty = g.sibling(d, at);
        let ty = g.sibling(dn, at);
        let ty = g.universe(Level::num(0), at);
        let ty = g.universe(Level::num(0), at);
        let ty = g.universe(Level::num(0), at);
        let ty = g.universe(Level::num(0), at);
        let ty = g.universe(Level::num(0), at);
        let ty = g.universe(Level::num(0), at);
        let ty = g.universe(Level::num(0), at);
        let ty = g.universe(Level::num(0), at);
        let ty = g.universe(Level::num(0), at);
        let ty = g.universe(Level::num(0), at);
        let ty = g.universe(Level::num(0), at);
        let ty = g.universe(Level::num(0), at);
        let ty = g.universe(Level::num(0), at);
        let ty = g.universe(Level::num(0), at);
        let ty = g.universe(Level::num(0), at);
        let ty = g.universe(Level::num(0), at);
        let ty = g.universe(Level::num(0), at);
        let ty = g.universe(Level::num(0), at);
        let ty = g.universe(Level::num(0), at);
        let ty = g.universe(Level::num(0), at);
        let ty = g.universe(Level::num(0), at);
        let ty = g.universe(Level::num(0), at);
        let ty = g.universe(Level::num(0), at);
        let ty = g.universe(Level::num(0), at);
        let ty = g.universe(Level::num(0), at);
        let ty = g.universe(Level::num(0), at);
        let ty = g.universe(Level::num(1), at);
        let ty = g.universe(Level::num(1), at);
        let ty = g2.global(base.bool_, at);
        let ty = g2.global(base.bool_, at);
        let ty = hd.global(base.nat, at);
        let ty = hd.global(base.nat, at);
        let ty = list_a(&mut g);
        let ty = to_bool(&mut g, at);
        let u = &mut seen;
        let unit = World::admitted(w.close(built))[0];
        let up = u32::from(other_a && *module == "A");
        let v = World::first_id(&came);
        let value = g.app(head, Argument::Explicit(arg), at);
        let value = g.app(head, Argument::Explicit(arg), at);
        let value = g.app(head, Argument::Explicit(arg), at);
        let vc = World::admitted(w.close(built));
        let view = antt_elab::report::kernel_views(&checked)
        let view = w
        let w = World::open("x", opts, brand);
        let w = World::open(BASE, opts, brand);
        let wf = wg.where_function(helper, ty).unwrap();
        let whole = g.pat_record(
        let whole = World::first_id(&came);
        let with = |w: &mut World<'_, 't>, name: &str, labels: &[&str]| -> Came<'t> {
        let with_head = |w: &mut World<'_, 't>,
        let word = module.to_lowercase();
        let words: Vec<String> = (0..40)
        let worse = World::first_id(&came);
        let x = w.var("l", 0);
        let x = w.var("x", 0);
        let x = w.var("x", 0);
        let x = w.var("x10", 0);
        let x = w.var("x4", 0);
        let x = w.var("x8", 0);
        let y1 = w.var("y21", 0);
        let yes = "use admitted reused=true, too admitted reused=true";
        let yes = w.entry.prelude().named("yes")[0].global;
        Lhs::Patterns {
        make: impl FnOnce(&mut World<'s, 't>, &mut Group<'t>, Span) -> (Node, Node),
        match built {
        match came {
        match came {
        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| entry.submit(names, built)))
        modules: &[(&str, &str)],
        name,
        name: (&str, usize),
        opts.clone(),
        opts: CheckOptions,
        out.push(format!("f#{k}={}", verdict(&came)));
        PatHead::Con(vec![base.suc]),
        PatHead::Con(vec![base.suc]),
        PatHead::Con(vec![base.suc]),
        PatHead::Con(vec![es]),
        PatHead::Con(vec![os]),
        pats: vec![ArgPat::explicit(p)],
        pats: vec![ArgPat::explicit(p)],
        pats: vec![ArgPat::explicit(p)],
        pats: vec![ArgPat::explicit(p)],
        pats: vec![ArgPat::explicit(Pat::var(x))],
        place(self.src, word, nth)
        println!(
        println!(
        println!(
        println!(
        println!(
        println!(
        println!(
        println!(
        println!(
        println!(
        println!(
        println!(
        println!(
        println!(
        println!(
        println!(
        println!(
        println!(
        println!(
        println!(
        println!(
        println!(
        println!(
        println!(
        println!(
        println!("VERDICT axiom_unimported | the builder, by hand | {by_hand} |");
        println!("VERDICT axiom_unimported | the builder, with the line | {with_line} |");
        println!("VERDICT axiom_unimported | the text | {by_text} |");
        println!("VERDICT data | the export set | {twice:?} |");
        println!("VERDICT function | the export set | {names:?} |");
        println!("VERDICT global_lifted | the kernel's definitions of those names | {lifted:?} |");
        println!("VERDICT one_name_ref_twice | one NameRef for both | {one} |");
        println!("VERDICT records | no records, use = the SECOND f (unadmitted) | {fresh:?} |");
        println!("VERDICT records | run 1, no records, use = the FIRST f | {first:?} |");
        println!("VERDICT records | run 2, run 1's records, the same groups | {again:?} |");
        println!("VERDICT {} | {what} | {got} | {words}", self.test);
        return;
        return;
        reused(&came)
        runs.sort_unstable();
        self.close(g.function(n, ty))
        self.entry.finish(&self.names)
        self.names
        self.said(what, &verdict(came), &words(came), expected);
        src: &'s str,
        std::mem::replace(&mut w.b, b),
        std::mem::replace(&mut w.entry, second),
        t = g.app(s, Argument::Explicit(t), at);
        t,
        true => w.name("double", 0),
        try_name(
        try_name(
        try_name(
        try_name(
        try_name(
        try_name(
        try_name(
        try_name(h, "a dotted text", "a.b", place(src, "a.b", 0), "");
        try_name(h, "in, bare", "in", place(src, "in", 0), "a name");
        try_name(h, "open, bare", "open", place(src, "open", 0), "a name");
        try_name(h, "where", "where", place(src, "where", 0), "a name");
        ty,
        unlike.push(format!(
        unlike.push(format!(
        unlike.push(format!(
        use antt_terms::globals::{DataName, ItemRef};
        Var::named(&mut self.names, &nm(word), at).unwrap_or_else(|e| panic!("{e}"))
        vec![ArgPat::explicit(Pat::var(e))],
        vec![ArgPat::explicit(Pat::var(m))],
        vec![ArgPat::explicit(Pat::var(n))],
        vec![ArgPat::explicit(Pat::var(o))],
        vec![ArgPat::explicit(Pat::var(v))],
        vec![Bind::Domain {
        verdict(&came),
        w.base();
        w.define(("good", 0), |_, g, at| {
        w.define(("good", 0), |_, g, at| {
        w.entry.next_module("D").unwrap();
        w.entry.next_module("Use").unwrap();
        wg.clause(Lhs::Alias, body, Vec::new(), at);
        while let Some(dir) = dirs.pop() {
        World {
        World::open_with(src, opts, &[], &[], brand)
        World::over(src, entry, brand)
        x,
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
        })
        })
        })
        }))[0];
        }))[0];
        }))[0];
        }))[0];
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
        });
        });
        });
        });
        });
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
        }],
        }];
    (
    (fared, packs)
    (fared.join(", "), packs)
    (field("next_module"), field("end"))
    (fin.globals.defs().iter().flatten())
    (fin.globals.defs().iter().flatten())
    (format!("{fared}; {held}"), packs)
    (Name::read(text).or_else(|_| Name::atom(text))).unwrap_or_else(|e| panic!("{e}"))
    (out, packs)
    (src.split_whitespace())
    (v != "panic" && !v.split(' ').any(|d| d == "admitted")).to_string()
    (w, other, base)
    )
    )
    )
    ) + Send
    ) -> Came<'t> {
    ) -> World<'s, 't> {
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
    + 'static,
    .expect("the entry opens");
    // idh : Bool → Bool ; idh x = pick x a
    // k : Nat ; k = ?      T : Type 0 ; T = ?
    // mutual data A = a0 | ab : B → A ; data B = bt : T → A → B   (T is holed, and only B's constructor names it)
    // mutual data E = e0 | es : O → E ; data O = os : E → O
    // mutual dE : E → Nat ; dE e0 = … ; dE (es o) = suc (dO o) ; dO : O → Nat ; dO (os e) = …
    // pick : Bool → Bool → Bool ; pick x y = x      first : Type 0 → Type 0 → Type 0 ; first A B = A
    // useE = dE e0 ; useO = dO (os e0) ; far = useO
    /// `data Bool : Type 0 where true false : Bool` and `data Nat : Type 0 where zero : Nat; suc : Nat → Nat`.
    /// `name : ty ; name = body`, every node at the place of the name.
    /// A row by its name and whatever else, by going through the numbers: an id WRITTEN BY HAND,
    /// every number.
    /// How many rows the session's table has, found as any caller can: `Entry::global` answers for
    /// It is in the kernel's term: the declaration's `depends_on_holes` names this hole.
    /// It was compared, or passed over, and is not in the kernel's term: the list is empty.
    /// taken from no export set.
    /// The declaration is refused for it, so there is no term.
    /// The id minted for the first name of a group that came back.
    ][hole_in as usize];
    _entry: Entry<'t>,
    a: GlobalId,
    a_bool(w, g, base, word, body)
    all.chars().take(330).collect::<String>().replace('\n', " ")
    ArgPat, Argument, Bind, Blank, Builder, Cof, Dim, Face, Group, LamBind, Level, Lhs, Misuse,
    assert!(wrong.is_empty(), "{test}:\n{}", wrong.join("\n"));
    assert_eq!(ids.len(), 5, "{case}: the data block's names");
    at: Span,
    b: &mut Builder<'t>,
    b: Builder<'t>,
    b: Builder<'t>,
    Back(Submitted<'t>),
    base: Base,
    base: Base,
    base: Base,
    base: Base,
    base: Base,
    base: Base,
    before_d: &[&str],
    before_d: &[&str],
    Bind::Named {
    body: impl for<'a, 'b, 'c, 'd> FnOnce(
    body: impl for<'t> FnOnce(&mut Held, CheckOptions, Brand<'t>) + Send + 'static,
    body: Node,
    bool2: GlobalId,
    bool_: GlobalId,
    brand: Brand<'_>,
    brand: Brand<'_>,
    brand: Brand<'_>,
    brand: Brand<'t>,
    brand: Brand<'t>,
    brand: Brand<'t>,
    build: impl FnOnce(&mut World<'_, 't>, Base) -> Result<Built<'t>, Misuse>,
    Built, Declared, DeclaredKind, Entry, Finished, GuestScope, ImportLine, Records, Session,
    call: impl FnOnce(&mut World<'_, 't>, NameRef<'t>) -> NameRef<'t>,
    call: NameRef<'t>,
    came: &Came<'t>,
    case: &str,
    Dropped,
    earlier: &[&[u8]],
    earlier: &[&[u8]],
    earlier: &[&[u8]],
    earlier: &[&[u8]],
    entry: &Entry<'t>,
    entry: Entry<'t>,
    first: GlobalId,
    fls: GlobalId,
    fn admitted(came: Came<'t>) -> Vec<GlobalId> {
    fn at(&self, word: &str, nth: usize) -> Span {
    fn base(&mut self) -> Base {
    fn case(&mut self, what: &str, came: &Came<'_>, expected: &str) {
    fn close(&mut self, built: Result<Built<'t>, Misuse>) -> Came<'t> {
    fn define(
    fn finish(self) -> Finished {
    fn first_id(came: &Came<'t>) -> GlobalId {
    fn name(&mut self, word: &str, nth: usize) -> NameRef<'t> {
    fn open(src: &'s str, opts: CheckOptions, brand: Brand<'t>) -> World<'s, 't> {
    fn open_with(
    fn over(src: &'s str, entry: Entry<'t>, brand: Brand<'t>) -> World<'s, 't> {
    fn row(&self, name: &str, pick: impl Fn(&GlobalEntry) -> bool) -> GlobalId {
    fn rows(&self) -> u32 {
    fn said(&mut self, what: &str, got: &str, words: &str, expected: &str) {
    fn submit(&mut self, built: &Built<'t>) -> Came<'t> {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
    fn test(h: &mut Held, opts: CheckOptions, brand: Brand<'_>) {
    fn test<'t>(_: &mut Held, opts: CheckOptions, brand: Brand<'t>) {
    fn test<'t>(h: &mut Held, opts: CheckOptions, brand: Brand<'t>) {
    fn test<'t>(h: &mut Held, opts: CheckOptions, brand: Brand<'t>) {
    fn test<'t>(h: &mut Held, opts: CheckOptions, brand: Brand<'t>) {
    fn test<'t>(h: &mut Held, opts: CheckOptions, brand: Brand<'t>) {
    fn test<'t>(h: &mut Held, opts: CheckOptions, brand: Brand<'t>) {
    fn test<'t>(h: &mut Held, opts: CheckOptions, brand: Brand<'t>) {
    fn test<'t>(h: &mut Held, opts: CheckOptions, brand: Brand<'t>) {
    fn test<'t>(h: &mut Held, opts: CheckOptions, brand: Brand<'t>) {
    fn test<'t>(h: &mut Held, opts: CheckOptions, brand: Brand<'t>) {
    fn the_type<'t>(w: &mut World<'_, 't>, g: &mut Group<'t>, base: Base, at: Span) -> Node {
    fn the_type<'t>(w: &mut World<'_, 't>, g: &mut Group<'t>, base: Base, at: Span) -> Node {
    fn var(&mut self, word: &str, nth: usize) -> Var<'t> {
    for (k, module) in before_d.iter().enumerate() {
    for (name, x, y, of_types) in [("pick", "px", "py", false), ("first", "fA", "fB", true)] {
    for (word, of) in [("use", "A"), ("too", "C")] {
    for _ in 0..2 {
    for k in 0..2 {
    format!("{}.{name}", antt_elab::session::TEXT_MODULE)
    found
    from: K,
    g.clause(lhs(p), body, vec![w0], w.at("c1", 0));
    g.clause(lhs(p), body, vec![w1], w.at("c2", 0));
    g.clause(lhs(p), body, Vec::new(), at);
    g.clause(lhs(p), body, Vec::new(), at);
    g.clause(lhs(p), t, Vec::new(), at);
    g.clause(lhs(p), t, Vec::new(), w.at("n", 0));
    g.clause(lhs(p, at1), body, Vec::new(), at1);
    g.clause(lhs(p, at1), body, Vec::new(), w.at("o", 0));
    g.clause(lhs(p, at2), body, Vec::new(), w.at("e", 0));
    g.clause(lhs, body, Vec::new(), at);
    g.clause(Lhs::Alias, body, vec![go_fn], at);
    g.clause(Lhs::Alias, body, vec![w0, w1], at);
    g.clause(Lhs::Alias, body, vec![w0, w1], whole);
    g.clause(Lhs::Alias, body, Vec::new(), at);
    g.clause(Lhs::Alias, body, Vec::new(), at);
    g.clause(Lhs::Alias, body, Vec::new(), at);
    g.constructor_decl(&[c0], ty);
    g.constructor_decl(&[c0], ty);
    g.constructor_decl(&[c1], ty);
    g.constructor_decl(&[c2], ty);
    g.constructor_decl(&[co], ty);
    g.constructor_decl(&[cs], ty);
    g.function(own, ty)
    g.function(own, ty)
    g.function(own, ty)
    g.function(own, ty)
    g.function(own, ty).unwrap()
    g.function(own, ty).unwrap()
    g.pi(
    g.where_function(own, ty).unwrap()
    g0.clause(Lhs::Alias, body, Vec::new(), a0);
    g1.clause(Lhs::Alias, body, Vec::new(), a1);
    held("a_node_of_another_entry", |h, opts, brand| {
    held("axiom_unimported", |h, opts, brand| {
    held("block_levels", test);
    held("block_levels_control", test);
    held("closed_by_another_entry", test);
    held("constructor_ref", test);
    held("constructor_unadmitted", test);
    held("data", test);
    held("derived_open", test);
    held("empty_elim", test);
    held("function", test);
    held("global_constructor", test);
    held("global_derive", test);
    held("global_lifted", test);
    held("global_past_the_end", test);
    held("global_private", test);
    held("global_unadmitted", test);
    held("hoisted", |h, opts, brand| {
    held("hole", test);
    held("item_views", |_, opts, _| {
    held("kept", test);
    held("kernel_four", test);
    held("labels", test);
    held("local", test);
    held("local_sorts", test);
    held("module_names", test);
    held("mutual", test);
    held("mutual_holes", |_, opts, _| {
    held("names", |h, _, brand| {
    held("nested_where", test);
    held("one_name_ref_twice", |h, opts, _| {
    held("one_table", |h, opts, brand| {
    held("op_app", test);
    held("open_value", test);
    held("open_value_with_a_hole", test);
    held("parts_of_two_builders", test);
    held("pat_candidates", test);
    held("pat_head", test);
    held("record", test);
    held("record_pattern", test);
    held("record_type", test);
    held("records", |h, opts, _| {
    held("records_imports", |h, opts, _| {
    held("records_join", |h, opts, _| {
    held("records_sibling", |h, opts, _| {
    held("rejected_then_mended", test);
    held("runs", test);
    held("sibling_sort", test);
    held("telescopes", test);
    held("twice", test);
    held("twice_with_a_helper", test);
    held("twin_wheres", |h, opts, _| {
    held("two_builders", test);
    held("two_gos", |h, opts, _| {
    held("underscore", |h, opts, brand| {
    held("universe", test);
    held_with_four("global_foreign", |h, opts, (brand_a, brand_b, ..)| {
    held_with_four("item_names", |_, opts, (brand, another, ..)| {
    held_with_four("one_place", |_, opts, (_, second, ..)| {
    held_with_four("sibling", |h, opts, (first, second, third, fourth)| {
    held_with_four(test, |h, opts, (brand, ..)| body(h, opts, brand));
    idh: GlobalId,
    if !is || (!stands && want != Fate::Refused) {
    if !one_module {
    imports: &[&str],
    Kept(&'static str),
    let (a0, a1) = (w.at("go", 0), w.at("go", 1));
    let (a0, a1) = (w.at("go", 0), w.at("go", 1));
    let (a_ty, b_ty, a0) = (find(&w, "A"), find(&w, "B"), find(&w, "a0"));
    let (ah, own) = (w.at("h", 0), w.name("h", 0));
    let (at, own) = (w.at("double", 0), w.name("double", 0));
    let (at, own) = (w.at("f", 0), w.name("f", 0));
    let (at, own) = (w.at("h", 0), w.name("h", 0));
    let (at, own) = (w.at("idh", 0), w.name("idh", 0));
    let (at, own) = (w.at(word, 0), w.name(word, 0));
    let (at, own, go) = (w.at("h", nth), w.name("h", nth), w.name("go", nth));
    let (at1, at2) = (w.at("dE", 0), w.at("dO", 0));
    let (at_a, at_b) = (w.at("A", 0), w.at("B", 0));
    let (at_e, at_o) = (w.at("E", 0), w.at("O", 0));
    let (c0, c1) = (w.name("a0", 0), w.name("ab", 0));
    let (c0, cs) = (w.name("e0", 0), w.name("es", 0));
    let (d, c) = (g.global(base.bool_, at), g.global(base.bool_, at));
    let (d, c) = (g.global(base.nat, ah), g.global(base.nat, ah));
    let (d, c) = (g.global(base.nat, at), g.global(base.nat, at));
    let (d, c) = (g.global(base.nat, at), g.global(base.nat, at));
    let (d, c) = (g.global(base.nat, at), g.global(base.nat, at));
    let (d, c) = (g.global(e_ty, at1), g.global(base.nat, at1));
    let (d, c) = (g.global(o_ty, at2), g.global(base.nat, at2));
    let (d, c) = (g.sibling(na, at_b), g.sibling(nb, at_b));
    let (d, c) = (g.sibling(nb, at_a), g.sibling(na, at_a));
    let (d, c) = (g.sibling(ne, at_o), g.sibling(no, at_o));
    let (d, c) = (g.sibling(no, at_e), g.sibling(ne, at_e));
    let (de, d_o) = (find(&w, "dE"), find(&w, "dO"));
    let (e_ty, o_ty, e0, es, os) = (
    let (f, x) = (g.sibling(call, at), g.local(v, at));
    let (f, x) = (g.sibling(called, at), g.local(n, at));
    let (f, x) = (g.sibling(ndo, at1), g.local(o, at1));
    let (f, x) = (g.where_ref(go0, a0), g.constructor_ref(vec![base.zero], a0));
    let (f, x) = (g.where_ref(go1, a1), g.local(m, a1));
    let (f, x1, y1) = (g.global(pick, at), g.local(x, at), g.global(a, at));
    let (go0, go1) = (w.name("go", 0), w.name("go", 1));
    let (go0, go1) = (w.name("go", 0), w.name("go", 1));
    let (mut seen, mut found, mut todo) = (BTreeSet::from([from]), BTreeSet::new(), step(from).0);
    let (n, k) = (w.var("n", 0), w.var("k", 0));
    let (n, k, m) = (w.var("n", 0), w.var("k", 0), w.var("m", 0));
    let (na, nb) = (w.name("A", 0), w.name("B", 0));
    let (nde, ndo) = (w.name("dE", 0), w.name("dO", 0));
    let (ne, no) = (w.name("E", 0), w.name("O", 0));
    let (pick, first) = (ids[0], ids[1]);
    let (s, z) = (
    let (ty, body) = (
    let (ty, body) = (
    let (ty, body) = (g.universe(Level::num(1), at), g.universe(Level::num(0), at));
    let (x, y) = (w.var(x, 0), w.var(y, 0));
    let _ = w.base();
    let a = World::first_id(&w.define(("a", 0), |_, g, at| {
    let all = match c {
    let at = place(names.source(), word, 0);
    let at = w.at("go", 0);
    let b = second.builder();
    let base = w.base();
    let base = w.base();
    let base = w.base();
    let base = w.base();
    let base = w.base();
    let base = w.base();
    let body = g.app(f, Argument::Explicit(x), a0);
    let body = g.app(f, Argument::Explicit(x), a1);
    let body = g.app(fx, Argument::Explicit(y1), at);
    let body = g.app(s, Argument::Explicit(call), at1);
    let body = g.constructor_ref(vec![base.tru], w.at(word, 0));
    let body = g.constructor_ref(vec![base.zero], at);
    let body = g.constructor_ref(vec![base.zero], at);
    let body = g.where_ref(go, at);
    let body = g.where_ref(if second { go1 } else { go0 }, at);
    let body = g.where_ref(mention, at);
    let body = g1.app(s, Argument::Explicit(z), a1);
    let body = if hole_in == 1 {
    let body = match hole_in {
    let bool2 = World::first_id(&w.define(("Bool'", 0), |_, g, at| {
    let built = build(&mut w, base);
    let built = g.function(own, ty);
    let built = g.function(own, ty);
    let c2 = w.name("bt", 0);
    let call = g.app(f, Argument::Explicit(x), at1);
    let called = call(w, own);
    let came = double(&mut w, base, |w, own| match second {
    let came = w.close(built);
    let came = w.close(mutual(&[], vec![f1, f2], false));
    let came = w.close(mutual(&[], vec![m1, m2], false));
    let came = w.close(mutual(&[], vec![m1, m2], false));
    let came = w.define(("far", 0), |_, g, at| {
    let came = w.define(("k", 0), |_, g, at| {
    let came = w.define(("overA", 0), |_, g, at| {
    let came = w.define(("overB", 0), |_, g, at| {
    let came = w.define(("private", 0), |_, g, at| {
    let came = w.define(("T", 0), |_, g, at| {
    let came = w.define(("use", 0), |_, g, at| {
    let came = w.define(("useE", 0), |_, g, at| {
    let came = w.define(("useO", 0), |_, g, at| {
    let came = w.define(("va", 0), |_, g, at| {
    let Came::Back(s) = came else {
    let case = [
    let co = w.name("os", 0);
    let d = g.global(t, at_b);
    let e = w.var("e", 0);
    let empty = w.row("Empty", |e| e.site.file == AXIOM_FILE);
    let entry =
    let entry = Entry::open_recording("M", &[], &mut lib, opts, records).expect("the entry opens");
    let entry = Entry::open_recording("M", &[], &mut lib, opts, records).expect("the entry opens");
    let entry = Entry::open_recording("M", &[], &mut lib, opts, records).expect("the entry opens");
    let f = fs[usize::from(second_f)];
    let f1 = g.function(nde, ty).unwrap();
    let f2 = g.function(ndo, ty).unwrap();
    let fared = verdict(&came);
    let fared = verdict(&came);
    let field = |name: &str| -> u32 {
    let fin = w.finish();
    let fin = w.finish();
    let fin = w.finish();
    let find = |w: &World<'_, 't>, n: &str| w.row(n, |_| true);
    let first = (
    let first = if one_module { "M" } else { before_d[0] };
    let fx = g.app(f, Argument::Explicit(x1), at);
    let go_fn = g.where_function(go, ty).unwrap();
    let held = kernel_def(&fin, &format!("M.{name}"));
    let idh = World::first_id(&w.close(built));
    let ids = rows_of(rows, case, &came);
    let inner = arrow(&mut g, d, c, at_b);
    let is = match want {
    let k = rows_of(rows, case, &came)[0];
    let lhs = Lhs::Patterns {
    let lhs = |p, at| Lhs::Patterns {
    let lhs = |p| Lhs::Patterns {
    let lhs = |p| Lhs::Patterns {
    let lhs = |p| Lhs::Patterns {
    let lines: Vec<ImportLine> = (imports.iter())
    let m1 = g.data(na, Vec::new(), ty).unwrap();
    let m1 = g.data(ne, Vec::new(), ty).unwrap();
    let m2 = g.data(nb, Vec::new(), ty).unwrap();
    let m2 = g.data(no, Vec::new(), ty).unwrap();
    let mention = if mode == 2 { t1 } else { t0 };
    let mut fared = Vec::new();
    let mut fs = Vec::new();
    let mut g = b.group(&[], &[]);
    let mut g = b.group(&[], &[]);
    let mut g = w.b.group(&[], &[]);
    let mut g = w.b.group(&[], &[]);
    let mut g = w.b.group(&[], &[]);
    let mut g = w.b.group(&[], &[]);
    let mut g = w.b.group(&[], &[]);
    let mut g = w.b.group(&[], &[]);
    let mut g = w.b.group(&[], &[]);
    let mut g = w.b.group(&[], &[]);
    let mut g = w.b.group(&[], &[]);
    let mut g = w.b.group(&[], &[]);
    let mut g = w.b.group(&[], &[]);
    let mut g = w.b.group(&[], &[]);
    let mut g = w.b.group(&[], &[]);
    let mut g = w.b.group(&[], &[]);
    let mut g0 = w.b.group(&[], &[]);
    let mut g1 = w.b.group(&[], &[]);
    let mut ids = std::collections::BTreeMap::new();
    let mut ids = Vec::new();
    let mut lib = MemoryModules(Default::default());
    let mut lib = MemoryModules(Default::default());
    let mut lib = MemoryModules(Default::default());
    let mut lib = MemoryModules(imports.iter().map(text).collect());
    let mut out = Vec::new();
    let mut rows = Vec::new();
    let mut t = g.app(f, Argument::Explicit(x), at);
    let mut w = World::open(
    let mut w = World::open(src, opts.clone(), brand);
    let mut w = World::over(&src, entry, brand);
    let mut w = World::over(&src, entry, brand);
    let mut w = World::over(src, entry, brand);
    let mut w = World::over(src, entry, brand);
    let n = w.var("n", 0);
    let o = w.var("o", 0);
    let other = Other {
    let own = names.name(&nm(word), at).unwrap();
    let p = g.pat_con(
    let p = g.pat_con(
    let p = g.pat_con(
    let p = g.pat_con(
    let p = g.pat_con(
    let p = g.pat_con(PatHead::Con(vec![base.zero]), Vec::new(), at);
    let p = g.pat_con(PatHead::Con(vec![base.zero]), Vec::new(), at);
    let p = g.pat_con(PatHead::Con(vec![base.zero]), Vec::new(), at);
    let p = g.pat_con(PatHead::Con(vec![e0]), Vec::new(), at1);
    let packs = (fin.records.into_iter())
    let packs = (fin.records.into_iter())
    let packs = (fin.records.into_iter())
    let packs = (w.finish().records.into_iter())
    let pats = vec![ArgPat::explicit(Pat::var(x)), ArgPat::explicit(Pat::var(y))];
    let print = antt_text::print::Printer::of(&fin.globals, antt_terms::StackBudget::UNLIMITED);
    let records = Records { earlier };
    let records = Records { earlier };
    let records = Records { earlier };
    let records = Records { earlier };
    let reused = |c: &Came<'t>| match c {
    let rows = &mut rows;
    let s = g.constructor_ref(vec![base.suc], at1);
    let second = Entry::open(
    let shown = format!("{b:?}");
    let Some(d) = s.reports.iter().find(|d| d.name == name) else {
    let src =
    let src = "a b c use too";
    let src = format!("{BASE} double n");
    let src = format!("{BASE} f f private use");
    let stands = matches!(d.status, antt_elab::session::Status::Admitted) || d.assumed;
    let t = g.app(f, Argument::Explicit(x), at);
    let t = rows_of(rows, case, &came)[0];
    let t = World::first_id(&w.define(("T", 0), |_, g, at| {
    let t0 = w.name("go", 0);
    let t1 = if mode == 0 { t0 } else { w.name("go", 1) };
    let text = |m: &&str| {
    let ty = arrow(&mut g, d, c, ah);
    let ty = arrow(&mut g, d, c, at);
    let ty = arrow(&mut g, d, c, at);
    let ty = arrow(&mut g, d, c, at);
    let ty = arrow(&mut g, d, c, at);
    let ty = arrow(&mut g, d, c, at1);
    let ty = arrow(&mut g, d, c, at2);
    let ty = arrow(&mut g, d, c, at_a);
    let ty = arrow(&mut g, d, c, at_e);
    let ty = arrow(&mut g, d, c, at_o);
    let ty = arrow(&mut g, d, inner, at_b);
    let ty = g.global(base.bool_, at);
    let ty = g.global(base.nat, at);
    let ty = g.global(if well_typed { base.bool_ } else { base.nat }, at);
    let ty = g.sibling(na, at_a);
    let ty = g.sibling(ne, at_e);
    let ty = g.universe(Level::num(0), at_a);
    let ty = g.universe(Level::num(0), at_b);
    let ty = g.universe(Level::num(0), at_e);
    let ty = g.universe(Level::num(0), at_o);
    let ty = g1.global(base.nat, a1);
    let unlike = &mut seen.unlike;
    let use_o = rows_of(rows, case, &came)[0];
    let v = verdict(c);
    let w0 = g0.where_function(go0, ty).unwrap();
    let w0 = where_go(w, base, go0, go0, n, a0);
    let w0 = where_go(w, base, t0, mention, n, at);
    let w1 = g1.where_function(go1, ty).unwrap();
    let w1 = where_go(w, base, go1, if crossed { go0 } else { go1 }, k, a1);
    let w1 = where_go(w, base, t1, mention, k, at);
    let whole = Span::new(ah.start as usize, w.at("zz", 0).end as usize);
    let wrong = antt_terms::with_large_stack(move |stack| {
    let x = w.var("ix", 0);
    match c {
    match came {
    Misuse(Misuse),
    MisuseKind, Node, OpHead, Opened, Pat, PatHead, TuplePattern, Var, mutual,
    mode: u8,
    mut g: Group<'t>,
    name: &str,
    name: &str,
    names: NameTable<'s, 't>,
    nat: GlobalId,
    one_module: bool,
    one_module: bool,
    opts: &CheckOptions,
    opts: CheckOptions,
    opts: CheckOptions,
    opts: CheckOptions,
    opts: CheckOptions,
    opts: CheckOptions,
    other_a: bool,
    other_a: bool,
    out.push(format!(
    out.push(format!("use={} reused={}", verdict(&came), reused(&came)));
    OverHoles {
    own: NameRef<'t>,
    Panic(String),
    println!(
    recorded_join_importing(brand, opts, records, &[], before_d, other_a, one_module)
    records: Records<'_>,
    Refused,
    rows_of(rows, case, &came);
    rows_of(rows, case, &came);
    rows_of(rows, case, &came);
    rows_of(rows, case, &came);
    rows_of(rows, case, &came);
    rows_of(rows, case, &came);
    rows_of(rows, case, &came);
    second: bool,
    second_f: bool,
    seen.views
    seen: &mut Seen,
    src: &'s str,
    src: &'s str,
    src: &str,
    std::mem::take(rows)
    step: &dyn Fn(K) -> (Vec<K>, Option<String>),
    Submitted,
    suc: GlobalId,
    t: GlobalId,
    test: &'static str,
    test: &'static str,
    test: &'static str,
    tru: GlobalId,
    unlike: Vec<String>,
    use antt_elab::items::ItemKind;
    use antt_elab::items::{ItemKind, KernelItems};
    use antt_elab::names::Name;
    use antt_terms::globals::ItemRef;
    use std::sync::Arc;
    v: Var<'t>,
    views: Vec<antt_elab::report::KernelView>,
    w.close(built)
    w: &mut World<'_, 't>,
    w: &mut World<'_, 't>,
    w: &mut World<'_, 't>,
    w: &mut World<'_, 't>,
    w: &mut World<'_, 't>,
    want: Fate,
    while let Some(k) = todo.pop() {
    word: &str,
    word: &str,
    wrong: Vec<String>,
    zero: GlobalId,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    }));
    }));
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
#![allow(clippy::too_many_lines, clippy::type_complexity)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Debug, PartialEq)]
#[derive(Default)]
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
) -> (String, Vec<Vec<u8>>) {
) -> (String, Vec<Vec<u8>>) {
) -> (String, Vec<Vec<u8>>) {
) -> (String, Vec<Vec<u8>>) {
) -> (Vec<String>, Vec<Vec<u8>>) {
) -> (World<'s, 't>, Other<'t>, Base) {
) -> antt_elab::build::WhereFunction<'t> {
) -> BTreeSet<String> {
) -> Came<'t> {
) -> Result<Built<'t>, Misuse> {
) -> Result<Built<'t>, Misuse> {
) -> Result<Built<'t>, Misuse> {
) {
) {
) {
//
// ------------------------------------------------------------------------------ constructor_ref
// ------------------------------------------------------------------------------ data, record
// ------------------------------------------------------------------------------ every item of the kernel's
// ------------------------------------------------------------------------------ function
// ------------------------------------------------------------------------------ Group::global
// ------------------------------------------------------------------------------ hoisting
// ------------------------------------------------------------------------------ local
// ------------------------------------------------------------------------------ mutual blocks and holes
// ------------------------------------------------------------------------------ names
// ------------------------------------------------------------------------------ records
// ------------------------------------------------------------------------------ sibling
// ------------------------------------------------------------------------------ the harness
// ------------------------------------------------------------------------------ two declared names of one text
// ------------------------------------------------------------------------------ universe
// ------------------------------------------------------------------------------ what becomes of a written reference
// ------------------------------------------------------------------------------ what the page does not name
// ------------------------------------------------------------------------------ whose a name is
// ------------------------------------------------------------------------------ whose a thing is
// block. The elaborator tells them apart by their tokens, so a group's key does too. Each test here
// builds two trees over one text that differ only in which token a mention is by, and holds that
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// the second fares with the first's records as it fares without.
// Two of a group's declared names can share a text: `go` under two clauses, or twice in one `where`
//!
//!
//!
//!   (`Submitted::refused` is `Some`);
//!   each declaration that the group reports, in order;
//! (`antt_elab::build`) and the session entry (`antt_elab::session::entry`) something that antt's own
//! - `admitted`, `rejected:<error kinds>`, `skipped:<error kinds>`, `has-holes`, `unsolved`: the status of
//! - `malformed`: `Entry::submit` refused the group before anything of it was admitted
//! - `misuse:<kind>`: a former or a closer of the builder refused (`build::Misuse`);
//! - `name-refused`: the name table refused the name (`names::NameRefused`);
//! - `panic`: the call unwound.
//! `VERDICT <test> | <case> | <what came back> | <the first words of the first message>`,
//! and is held to the KIND of what came back, never to a message or a line number:
//! One test a claim, named for it. Each case prints one line,
//! only to be no admission and no panic, so that nothing wrong is pinned.
//! scope checker would never make of a text. It uses what is public, and the tests' rig for records.
//! The surface builder held against a text: what comes back when a front end hands the builder
//! Where what comes back is a refusal whose words are untrue or odd, the case is printed and held
///
/// (`crossed`) the first clause's.
/// [`held`] for a test of several name tables: with four [`Brand`]s.
/// [`recorded_join`] by an entry opened with import lines for `imports`, each a module of one
/// `a : Bool = ?` and `T : Type 0 = ?`, and over each a name that COMPUTES to something clean:
/// `Bool' = first Bool T` is `Bool`, and `idh x = pick x a` is `x`. So either can be written wherever
/// `Bool`, or the argument itself, would do, and only a term that KEEPS it rests on the hole.
/// `dE`'s first clause is `k`. Every report comes back, in order.
/// `depends_on_holes` and `depends_on_axioms` say between them: on every surface fixture that is one file and in which the kernel comes
/// `dO : O → Nat` call each other. Only `B`'s constructor names `T`, in the block of `A` and `B`.
/// `double : Nat → Nat ; double zero = zero ; double (suc n) = suc (suc (double n))`, the recursive call
/// `f zero = go zero where go … ; f (suc m) = go m where go …`: the second `go` calls itself, or
/// `h = go where go : Nat = zero ; go : Nat = suc zero`: the body names the first or the second.
/// `h = go where go … ; go …`, each `go` recursive. Mode 0: ONE `NameRef` declares both and makes every
/// `hole_in`: 0 = `dE`'s first clause is a hole; 1 = `dO`'s clause is; 2 = the block has no hole, and
/// `Inv` and its constructor `mk`, and a third module uses all of them by their ids.
/// `name : Bool ; name = go where go : Bool = true`, or with `go : Bool` as the body of `name : Nat`, which
/// `NameRef` minted at the very same place.
/// `own : Nat → Nat ; own zero = zero ; own (suc v) = call v`, as a `where`-function.
/// `testing::RecordingSession`.)
/// `where`-function hold global ids, block numbers and a nesting that another entry would read as its own.
/// `word : Bool ; word = body`, closed in `g`.
/// `word : Bool ; word = true`, by a group of `b`.
/// `word : Type 1 ; word = Type 0`, its name minted in `names`.
/// A block of data types is ONE item of the kernel's: both members, and whatever uses either, list what
/// A candidate set holds constructors, at most one of a data type, and the expected type picks among them.
/// A front end gives two declaring names ONE place, in two modules or by submitting one group twice. The refused
/// A front end opens a value that is more than a name: [`Group::open_value`], under a name that its own table
/// A front end that walks EVERY item by [`KernelItems`], closes over the mentions and finds the
/// A front end's tree may hold a hole in the value that it opens, which antt's own parser refuses. It is a hole in a body: the value's
/// A front end: its text, its names, the entry and the module's one builder.
/// A group goes into the kernel whole or not at all. Submitted a second time it is
/// A group's declared names are its `where`-functions' at ANY depth.
/// A kernel definition as the plain printer writes it: `type = body`.
/// A later module's records, handed to a run whose text joins other modules before it. A module that
/// A node is placed in the group that made it and in no other, also where the group in hand has a node
/// A pattern's candidate set is held as a term's is.
/// A record type with no name, its value and its projection, said through the builder: `record { x : Bool ; y : Nat }`. What the kernel holds is what it
/// A record's pattern said through the builder: `λ record { y = b ; x = a }. a` at `record { x : Bool ; y : Nat } → Bool`. One label twice, which the scope
/// A rejected group leaves nothing in the kernel, so the same names can be submitted again, mended.
/// A report as [`mutual_blocks`] holds it: name, `assumed`, `depends_on_holes`.
/// A second entry that the first's name table serves, and its first builder.
/// a use of a private and of a lifted row of Prim.Axiom's, and `use = f`, by the first or the second id.
/// A variable that is left with the group is for whoever takes it to bind. What nobody takes is dropped
/// An entry's import lines are in no key. Records made with no line serve an entry
/// at the same place and is its entry's group of the same turn. The handle says `true`, and the node of
/// budget, as a front end does, and a [`Brand`] for one name table.
/// builder's caller that gives the import line and takes the id from the export set, and one that
/// checker refuses of a text, is the elaborator's to refuse here.
/// Declared names are scoped to the module: two modules of one entry each declare `six`, a data type
/// definition `M.<name>` if there is one, and the run's packs.
/// definition that nothing here mentions.
/// definition with no body, its name.
/// definitions with no body gets what a walk over the kernel's own structs gets, and what
/// each case's reports ([`Entry::kernel_views`], asked right after the case's `submit`).
/// each declare one definition. `D`, always the last, declares `use = a` and `too = c`. With `other_a`
/// each other. With a hole in one member EVERY member is admitted by its signature alone, so what uses
/// elaborated again.
/// entry reads them there.
/// Every builder that an entry makes has block numbers of its own, and every group is told from every
/// first builder is its third, and the rows of `World::base` have the same ids in both. So nothing but
/// front end's own guard works out. `step` gives an item's direct mentions and, if it is a
/// generates to declare by. The id comes back among `generated`; a later group projects a field from it; a value of another
/// gives no line and writes the id by hand.
/// hand, so another session answers for its own item of the name, or has none.
/// holds for the text. A later field's type cites an earlier field by its binder. A field's name is its label: a generated name, or a written `_`, is a misuse.
/// hole in the block both members hold both members' cases, so both list what only one clause names.
/// is, and a later group projects from it.
/// kept, so that one run shows them all.
/// made from `call`.
/// mention. Mode 1: two, and every mention is by the first's. Mode 2: two, every mention by the second's.
/// module is begun: all are the first module's own definitions. Says how `D`'s two fared.
/// name's row does not hide the admitted one's, and the refused name's report is not given the admitted one's item.
/// No check reads the text under a use of a local variable: a clause whose whole body is `elim y [ ]`
/// No front end declares an item by a written `_`, as no text does. It is shut by the types: a front end comes by a
/// on one of its own pattern variables is admitted whatever word stands at `y`'s place.
/// One name table may serve several entries and recording sessions: the names are the table's, and each
/// One run that records `double`, its recursive call made from the declaring occurrence or from a second
/// One run that records, over several modules of one entry, begun in the order given. `A`, `B` and `C`
/// One run that records: Bool, then `f` twice (the second is refused by the kernel, its row unadmitted),
/// only one member names. A block of functions is a definition for each member, and they do not name
/// only the hole-free sibling lists THAT SIBLING and not the member where the hole is written. With no
/// other, so what two of them made is told apart. (Nothing else makes a builder but
/// past the last.
/// private constants there, and a row's site is public).
/// Rattle opened: several modules and `allow_holes`.
/// RATTLE'S MAINTAINERS ARE TOLD BEFORE THIS TEST HAS TO CHANGE, with the form and the text. Its words are in
/// rejected for its name, and its helper is not admitted again under another name.
/// Run `body` on a thread with the kernel's large stack, under the default limits and that stack's
/// takes a binder: there a `_` is a misuse.
/// that imports, and the other way round, and so do records made under the same lines in another order: conversion takes
/// The block numbers that a builder has left, as its `Debug` form shows them: the next one, and one
/// The cases of one test: each is printed, and those that came back otherwise than expected are
/// The elaborator finds a sibling by its TOKEN. (A group's key held it by its TEXT alone.)
/// The file ids that the built-in texts' rows carry (AXIOM_FILE in `session.rs`, DERIVE_LIB_FILE in `session/texts.rs`; they are
/// the group in hand at that place says `false`.
/// The ids of `World::base`.
/// the imported modules' definitions by the modules' numbers. Opened as
/// the kernel refuses after it has taken `go`.
/// The kernel's name for the item `name` of a text that `session::check_file_with` checks.
/// the module named `A` is another file: its `a` has another type and body. With `one_module` no second
/// The name that `text` spells in antt's own notation, or else the atom of those characters.
/// The names of the definitions with no body that `from` rests on, `from` itself left out: what a
/// The names of the kernel's definitions that begin with `prefix`, in the order of their ids.
/// The place of the `nth` (from 0) word `word` of `src`, a text of words between white space.
/// the recording run did not have constrains nothing. Nor do two that it had, in the other order,
/// The report of `name` in what came back, held to `want`. One line is printed for each case.
/// The reports of what came back go onto `rows`; the ids minted come back.
/// The words `World::base` declares: every test's text begins with them.
/// to hold a definition with no body, for a hole or for an axiom.
/// Two entries over one text and one name table, each brought as far as the other: the next group of each
/// Two mutual blocks of data types and one of functions, made by the builder's own formers, with what
/// type is refused.
/// type stands without it. So with the option the definition is admitted by its type alone, as a function with a hole in its body
/// under its first sort's name; a constructor's name finds nothing; a name is asked of the session at
/// uses each member. `k : Nat` and `T : Type 0` are holes. `E` and `O` are clean; `dE : E → Nat` and
/// What [`fate`] gathers: the cases that came out otherwise than wanted, and the kernel's view of
/// What a builder closed is for the entry that made the builder: a group, a `mod _` block and a
/// What a name finds, through the entry and after its end: any sort of a `mutual` block finds the block,
/// What a recording run over `src` gives: how the one group that `build` makes fared, with the kernel's
/// What becomes of a reference that a front end writes in one place and nowhere else.
/// What came back.
/// What is reported of `use : Type 1 ; use = Lem {0}` by three roads: a text that imports Prim.Axiom, a
/// What rests on a hole in or under a `mutual` block, for blocks that a front end of its own makes.
/// what the kernel holds, item by item.
/// What two builders of one entry made goes together, and the kernel holds what was built.
/// when the group is closed, and the session refuses the use of a variable that nothing binds.
/// where nothing compared their definitions. Another file under a module's name is an edit of that module: what read it is
/// Whether nothing of the group was admitted and the call came back.
/// whose it is tells what the second's builder makes from the first's own.
/// written `_` as a `Blank` alone (`NameTable::underscore` is not public), a `Blank` gives a binder, and that binder has no occurrence to declare by. A record's field
const AXIOM_FILE: FileId = FileId(u32::MAX - 3);
const BASE: &str = "Bool true false Nat zero suc ";
const DERIVE_FILE: FileId = FileId(u32::MAX - 2);
const LIB: &str = "abbrev secret : Type 1\nsecret = Type 0\n\nabbrev pub shown : Type 1\nshown = secret\n\nabbrev pub outer : Type 1 → Type 1\nouter A = inner\n  where\n    inner : Type 1\n    inner = A\n";
enum Came<'t> {
enum Fate {
fn a_bool<'t>(
fn a_constructor_of_a_data_type_that_was_not_admitted() {
fn a_data_declarations_names_are_held_to_be_fresh_and_distinct() {
fn a_function_has_a_clause_and_one_spelling_twice_on_a_side_is_two_binders() {
fn a_group_submitted_twice_leaves_its_helper_once() {
fn a_hoisted_variable_is_bound_by_whoever_takes_it() {
fn a_hole_in_an_opened_value_is_a_hole_in_a_body() {
fn a_hole_is_not_admitted_without_the_option() {
fn a_joins_records_under_other_import_lines() {
fn a_later_modules_records_in_another_join() {
fn a_mutual_block_of_nothing_or_of_a_record() {
fn a_names_place_holds_its_text() {
fn a_node_of_another_entrys_group_is_refused() {
fn a_pattern_head_that_is_no_constructor() {
fn a_pattern_of_two_candidates_of_one_sort() {
fn a_record_type_with_no_name_is_said_through_the_builder() {
fn a_records_fields_are_held_to_be_distinct_and_no_parameters() {
fn a_records_pattern_is_said_through_the_builder() {
fn a_reference_written_in_one_place_alone_is_kept_or_is_known_to_be_dropped() {
fn a_refused_name_at_an_admitted_names_place_does_not_hide_it() {
fn a_rejected_group_leaves_nothing_and_can_be_submitted_again() {
fn a_row_of_another_session_is_this_sessions_row_of_that_number() {
fn a_sibling_by_another_token_fares_alike_with_and_without_records() {
fn a_sort_named_by_another_token_in_a_constructors_type() {
fn a_type<'t>(names: &mut NameTable<'_, 't>, b: &mut Builder<'t>, word: &str) -> Built<'t> {
fn a_universe_level_is_at_most_two_to_the_24() {
fn a_use_of_an_unadmitted_row_is_skipped_with_and_without_the_records_of_its_admitted_namesake() {
fn a_variable_of_one_sort_used_as_another_is_refused() {
fn a_walk_over_the_item_views_finds_what_a_walk_over_the_kernels_structs_finds() {
fn a_where_function_called_by_the_token_of_another_of_its_text() {
fn a_where_function_of_a_where_function_calls_itself() {
fn an_empty_elim_on_a_pattern_variable_whose_use_stands_at_another_place() {
fn an_items_identity_is_its_kernel_name() {
fn an_open_admits_its_value_under_a_generated_name() {
fn an_operator_application_with_other_arguments_than_holes() {
fn arrow(g: &mut Group<'_>, dom: Node, cod: Node, at: Span) -> Node {
fn binders_of_one_spelling_in_one_telescope_and_a_misplaced_implicit() {
fn bodiless_under<K: Copy + Ord>(
fn constructor_ref_is_held_to_constructors_at_most_one_of_a_data_type() {
fn derived_and_open_record_are_held_to_rows_of_their_kind() {
fn double<'t>(
fn fate<'t>(
fn global_of_an_unadmitted_row_is_a_dependency_on_it() {
fn global_refuses_a_constructors_row() {
fn global_refuses_a_number_past_the_tables_end() {
fn global_takes_a_private_row_and_types_it_as_what_it_is() {
fn global_takes_a_row_of_prim_derive_and_types_it_as_what_it_is() {
fn held(
fn held_with_four(
fn kernel_def(fin: &Finished, name: &str) -> String {
fn kernel_names(fin: &Finished, prefix: &str) -> String {
fn labels_of_a_record_literal_and_of_a_projection_are_the_elaborators_to_refuse() {
fn local_is_held_to_an_enclosing_binder_and_a_place_never_binds_under_itself() {
fn module_blocks_level_counts_are_held_together() {
fn mutual_blocks<'t>(brand: Brand<'t>, hole_in: u8, opts: CheckOptions) -> Vec<Row> {
fn mutual_blocks_made_by_the_formers_say_what_rests_on_their_holes() {
fn named<'t>(name: Var<'t>, ty: Node) -> Bind<'t> {
fn nm(text: &str) -> antt_elab::names::Name {
fn no_row_is_a_lifted_one_so_global_cannot_name_a_where_function() {
fn nothing_is_declared_by_a_written_underscore() {
fn numbers_of(b: &Builder<'_>) -> (u32, u32) {
fn one_block_whose_level_the_group_does_not_list_is_refused() {
fn one_built_submitted_twice() {
fn one_name_ref_that_declares_two_where_functions() {
fn one_name_ref_twice<'t>(
fn one_name_table_serves_many_entries() {
fn over_holes<'t>(w: &mut World<'_, 't>) -> OverHoles {
fn own_item(name: &str) -> String {
fn parts_that_two_builders_of_one_entry_made_go_together() {
fn place(src: &str, word: &str, nth: usize) -> Span {
fn prim_axiom_named_without_an_import_is_reported_as_with_one() {
fn recorded<'t>(
fn recorded_double(
fn recorded_group<'t>(
fn recorded_join(
fn recorded_join_importing(
fn rows_of(rows: &mut Vec<Row>, case: &str, came: &Came<'_>) -> Vec<GlobalId> {
fn sibling_is_held_to_the_groups_own_names() {
fn the_kernels_own_kan_definitions_have_no_row() {
fn the_runs_of_numbers_of_an_entrys_builders_do_not_meet() {
fn truth<'t>(
fn turned_away(c: &Came<'_>) -> String {
fn twin_wheres<'t>(w: &mut World<'_, 't>, base: Base, second: bool) -> Result<Built<'t>, Misuse> {
fn twins<'s, 't>(
fn two_builders_of_one_entry_give_no_number_twice() {
fn two_gos<'t>(w: &mut World<'_, 't>, base: Base, crossed: bool) -> Result<Built<'t>, Misuse> {
fn two_modules_of_one_entry_each_declare_the_same_names() {
fn two_vars<'t>(w: &mut World<'_, 't>, x: &str, y: &str, at: Span) -> (Lhs<'t>, Var<'t>) {
fn two_where_functions_of_one_text_in_one_clause() {
fn verdict(c: &Came<'_>) -> String {
fn what_another_entrys_builder_closed_is_refused() {
fn where_go<'t>(
fn with_a_helper<'t>(w: &mut World<'_, 't>, base: Base, nth: usize, well_typed: bool) -> Built<'t> {
fn words(c: &Came<'_>) -> String {
impl Held {
impl<'s, 't> World<'s, 't> {
struct Base {
struct Held {
struct Other<'t> {
struct OverHoles {
struct Seen {
struct World<'s, 't> {
type Row = (String, bool, Vec<String>);
use antt_elab::ast::{BinderKind, Derived, GlobalId};
use antt_elab::build::{
use antt_elab::names::{Brand, NameRef, NameTable, branded};
use antt_elab::scope::{FileId, GlobalEntry, GlobalKind, Import, ScopeError, ScopeErrorKind};
use antt_elab::session::entry::testing::RecordingSession;
use antt_elab::session::entry::{
use antt_elab::session::{CheckOptions, MemoryModules};
use antt_elab::span::Span;
use antt_text::digest::Hashed as _;
use std::collections::BTreeSet;
use super::internal;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
