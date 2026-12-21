




























                    "cap {cap:?}: a call was read, and nothing is shown of it"
                    .flatten(),
                    .then(|| name_of(copy.node(id)))
                    args.push(Some(antt_text::copy::ShownArg::new(u, 0, Vec::new())));
                    head = f;
                    wrong.push(format!("{}: {}: {how}", path.display(), def.name));
                "cap {cap:?}, written {}:\n  kernel: {kernels}\n  copy:   {ours}",
                "cap {cap:?}: another copy when referents are asked for"
                "cap {cap:?}: the plain copy beside a term that shows calls is not the copy that shows none"
                "cap {cap:?}: {} referents, {named} names",
                ));
                ..Home::default()
                .expect("t");
                .find(|name| name == "t" || name.ends_with(".t"))
                .map(|d| d.name.to_string())
                .next()
                .split(['(', ' '])
                .to_string()
                .unwrap_or_default()
                // (no node refers to one)
                // (these terms are closed, so each variable is one that the term binds: all that is held of it is
                // that its position is past the caller's names)
                args.reverse();
                if let Some(how) = differs(&s, &def.level_names, t, &mut forms) {
                let (ts, mut head, mut args) = (g.terms(), t, Vec::new());
                let first = antt_terms::syntax::DefId(0);
                operators: ["◌▸◌".into()].into(),
                Referent::Con(c) => g.data(c.data).map(|d| &*d.cons[c.con as usize].name),
                Referent::Def(d) => g.def(d).map(|d| &*d.name),
                Referent::Field(..) | Referent::ConOfParameters(_) => None,
                Referent::Record(r) => g.record(r).map(|r| &*r.name),
                Referent::Sort(s) => (g.data(s.data)).map(|d| &*d.sorts[s.sort as usize].name),
                Referent::Variable(position) => (position >= floor)
                referents.len()
                return Some(format!(
                return Some(format!("cap {cap:?}, written {}: {how}", write.is_some()));
                return Some(format!("cap {cap:?}: {referent:?} at {:?}", copy.node(id)));
                Some(antt_text::copy::ShownCall::new(first, Vec::new(), args, 0))
                terms += 1;
                while let antt_terms::syntax::Tm::App(f, u) = ts.get(head) {
                write.is_some()
                }
                }
             x : L B\nx = cons (cons nil)\n",
            "(f : Type 1 → Type 1) → f record {x : Type 0}",
            "(f : Type 1 → Type 1) → f {x : Type 0}",
            "(r : record {x : Type 0}) → r.x",
            "(r : {x : Type 0}) → r.x",
            "(x : Type 0) → record {x : Type 0} → x → x",
            "(x : Type 0) → {x : Type 0} → x → x",
            "cons (cons nil)",
            "data B : Type 0 where\n  f : B\n  t : B\nx : B\nx = f\n",
            "data B : Type 0 where\n  f : B\ndata L (A : Type 0) : Type 0 where\n  nil : L A\n  cons : L A → L A\n\
            "data M : Type 0 where\n  z : M\n  s : M → M\n  o : M\nx : M\nx = s (s z)\n",
            "f",
            "Implicit",
            "ImplicitPi",
            "Lit",
            "Parted",
            "record {0 : Type 0; x : Type 0}",
            "record {1 : Type 0; 0 : Type 0}",
            "record {x : Type 0; y : Type 0} → Type 0",
            "s (s z)",
            "Sibling",
            "the core format"
            "TooLong",
            "Type 0 → record {x : Type 0} → Type 0",
            "Type 0 → {x : Type 0} → Type 0",
            "Uncopied"
            "Written",
            "{0 : Type 0; x : Type 0}",
            "{1 : Type 0; 0 : Type 0}",
            "{bytes}: {text}"
            "{x : Type 0; y : Type 0} → Type 0",
            &[],
            &copier.term_under(&mut taken, 0, &[], NOTHING_WRITTEN, open),
            (&copy, layout(&copy, write.map(|w| w.0), write.map(|w| w.1))),
            (&written_out, ours),
            (core.to_string(), surface.to_string())
            ));
            ));
            ));
            ));
            .any(|node| matches!(node, show::Node::Uncopied))
            .any(|node| matches!(node, show::Node::Uncopied))
            .at_home(Home {
            .at_home(home.clone())
            .inside_blocks(Box::new(silent))
            .knowing_implicits(Box::new(|_| None))
            .map(|term| layout_as(Syntax::Surface, term, None, None))
            .nodes()
            .nodes()
            .showing_calls(Box::new(|t, _| {
            .unwrap_or_else(|e| panic!("{core}: {}", e.message));
            .with_level_names(levels.to_vec())
            1,
            1,
            1,
            1,
            1,
            1,
            2,
            _ => None,
            _ => None,
            _ => {}
            antt_text::show::layout_as(antt_text::show::Syntax::Surface, &copy, None, None);
            asked = asked.with_output_cap(bytes);
            asked = asked.writing_names(names);
            assert!(c.accepted(), "{text}");
            assert_eq!(differs(&s, &[], t, &mut Default::default()), None);
            assert_eq!(differs(&s, &[], t, &mut forms), None);
            CALLS_READ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            context,
            copier = copier.with_output_cap(bytes);
            copier = copier.writing_names(names);
            copier.term_under_with_referents(&mut taken, floor, &[], NOTHING_WRITTEN, t);
            Copier::of(g, antt_terms::StackBudget::UNLIMITED).with_level_names(levels.to_vec());
            core_texts(&path, out);
            Default::default(),
            for t in [Some(def.ty), def.body.term()].into_iter().flatten() {
            if its_name.is_none() || its_name != name_of(copy.node(id)) {
            if let Some(how) = names_misplaced(copy, write, cap.is_none(), &text) {
            if shown == copy {
            implicit("A", &[2]),
            implicit("A", a_told_by),
            implicit("B", b_told_by),
            implicit("z", z_told_by),
            Item::BySort(_, c) => c,
            Item::BySort(sort, c) => format!("{}.{}", reference(sort), name(c)),
            Item::Known(r) => &r.name,
            Item::Known(r) => reference(r),
            Item::Lost(_) => return None,
            Item::Lost(text) => text.to_string(),
            laid_out(&c.globals, &whole)
            laid_out(s.globals(), "t"),
            layout(&term, None, None),
            leading,
            let c = antt_elab::session::check_file(&text, stack);
            let def = s.globals().def(d).expect("admitted");
            let Item::Def(d) = *item else { continue };
            let its_name = match referent {
            let shown = format!("{n:?}");
            let whole = (c.globals.defs().iter().flatten())
            module: false,
            node: "lib.M.S.g".into(),
            None
            None,
            out.push(path);
            panic!("a definition")
            Position::Explicit,
            Position::Explicit,
            Position::Explicit,
            Position::Explicit,
            printer = printer.with_output_cap(bytes);
            printer = printer.writing_names(names).writing_labels(labels);
            Printer::of(g, antt_terms::StackBudget::UNLIMITED).with_level_names(levels.to_vec());
            Printer::of(s.globals(), stack).term(&scope, t),
            Referent::Def(d) if d == f => Some(telescope.clone()),
            Referent::Def(d) if d == h => Some(telescope.clone()),
            return Some(format!(
            return Some(format!(
            return Some(format!(
            return Some(format!(
            return Some(format!("at {at:?} of {text}: expected {expected:?}"));
            scope,
            show::Node::Cut => cut += 1,
            show::Node::Pi(..) => arrows_copied += 1,
            show::Node::Uncopied => uncopied += 1,
            shown
            t,
            taken.push(n.clone());
            text == whole || text.ends_with(antt_text::print::CUT_MARKER),
            text: "g".into(),
            ts.add(Tm::App(t, a))
            ts.add(Tm::App(t, a))
            }
            }
            }
            }
            })
            }));
            };
         \"lib.N.f\" : Type 1\n\"lib.N.f\" = Type 0\n",
        !copied
        !shown(&Home::default()).contains('@'),
        "((n : lib.N.f) → lib.M.f n) → lib.N.f"
        "(A : Type 0) → (B : Type 0) → A → A"
        "(A : Type 0) → A → (B : Type 0) → ((C : Type 0) → C → B) → B → (D : Type 0) → D → A"
        "(A : Type 0) → Type 0 → A → A"
        "(w : T) → f {B = U} w y g"
        "\"lib.M.f\" : Type 1\n\"lib.M.f\" = Type 0\n\"lib.M.S.g\" : Type 1\n\"lib.M.S.g\" = Type 0\n\
        "f (λ z. z) y g"
        "f {A = T} (λ z. z) y g"
        "f {A = T} {B = U} x y g"
        "f {B = T} x y (λ z. z)"
        "lib.M.f f"
        "lib.M.f f"
        "lib.M.f lib.N.f"
        "lib.M.f"
        "lib.M.f@1 m"
        "lib.M.S.g g"
        "lib.M.S.g"
        "record {z as z' : f; y : f («in» z.w)}"
        "the core format"
        "{A : Type 0} → A → {B : Type 0} → ((C : Type 0) → C → B) → B → (D : Type 0) → D → A"
        "{A : Type 0} → {B : Type 0} → A → A"
        "{arrows_copied} {uncopied} {cut}"
        "{in_full}"
        "{text}"
        "{} of {terms} terms differ, the first:\n{}",
        "{}",
        "{}",
        "{}",
        "λ f'. lib.M.f f'"
        "λ g'. g g'"
        "λ w. f {A = T} {B = U} w y g"
        &["f".into()],
        &copier.term_under(&mut Names::default(), 0, &[], NOTHING_WRITTEN, t),
        &mut Names::default(),
        &whole.with_every_implicit_written(),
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
        ("g", "lib.M.S.g")
        (0, "{}", "record {}"),
        (1, "Type 0 × Type 0", "Type 0 × Type 0"),
        (1, "Type 0 → {x : Type 0}", "Type 0 → record {x : Type 0}"),
        (1, "{0 : Type 0} → Type 0", "record {0 : Type 0} → Type 0"),
        (1, "{A : Type 0; a : A}", "record {A : Type 0; a : A}"),
        (1, "{x : Type 0} → Type 0", "record {x : Type 0} → Type 0"),
        (1, "{x : Type 0}", "record {x : Type 0}"),
        (1, "{} → Type 0", "record {} → Type 0"),
        (2..30).contains(&arrows_copied) && uncopied > 0 && cut == 0,
        (args.into_iter()).fold(head, |t, a| ts.add(Tm::App(t, a)))
        (brings.written("lib.M.S.g"), brings.short("lib.M.S.g")),
        (layout(&copy, None, None), surface)
        (layout(&term, None, None), term)
        (ts.name("y"), ts.add(Tm::App(f, escaped))),
        (ts.name("z"), f),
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
        ..Default::default()
        ..Default::default()
        ..Default::default()
        ..home.clone()
        .at_home(home.clone())
        .collect()
        .collect();
        .collect();
        .expect("a data type and a definition");
        .expect("a data type");
        .expect("a definition");
        .expect("a definition");
        .expect("a second definition");
        .expect("read");
        .expect("two definitions");
        .expect("two definitions");
        .filter(|f| !forms.contains(*f) && !BY_HAND.contains(f))
        .filter(|l| l.starts_with(|c: char| c.is_ascii_uppercase()))
        .filter_map(|l| l.strip_prefix("    "))
        .fold(f, |t, x| ts.add(Tm::App(t, x)));
        .fold(ts.add(Tm::Def(f, ts.level_args(&[]))), |t, a| {
        .fold(ts.add(Tm::Def(h, ts.level_args(&[]))), |t, a| {
        .hidden_by([std::sync::Arc::from("f")].into());
        .into()
        .into();
        .into_iter()
        .into_iter()
        .into_iter()
        .map(|e| e.expect("an entry").path())
        .map(|l| l.split(['(', ',']).next().expect("a name"))
        .term(&[], def(own));
        .unfolding_what_cannot_be_named(Box::new(move |t| (t == name).then_some(arrows)));
        // (a rejected text's items before the one refused are in the session)
        // (an extension type's layers end in no body)
        // (the plain printer recurses as deep as the number is large, so only the small ones are held to it)
        // (under an application too, for the parentheses)
        // A copier that shows calls keeps the plain copy beside what it shows (`Copier::showing_calls`, `show::Term::plain`). Here one reads
        // a later field means an earlier one
        // EVERY application of an eliminator as a call, of whatever definition comes first: what it shows is nonsense, and the copy beside
        // in order, two or more: a product
        // it must be, node for node, the copy of the copier that is asked nothing.
        // the labels \`0\`, \`1\` in another order, and mixed with a name
        0 => name(&r.name),
        0,
        [
        [
        ["f x y g", "f {A = T} {B = U} x y g"]
        [&term, &term.with_every_implicit_written()]
        ]
        ]
        ]
        ] {
        _ => return None,
        _ => return None,
        antt_elab::session::check_file(&text, stack).accepted()
        antt_text::show::Syntax::Core,
        assert!(
        assert!(before.starts_with(kept.trim_end()), "cap {cap}: {text}");
        assert!(forms.contains(form), "{form}: {forms:?}");
        assert_eq!(
        assert_eq!(
        assert_eq!(copy.nodes().count(), 1, "{value}");
        assert_eq!(read_back, (core.to_string(), surface.to_string()));
        assert_eq!(shown(&copier(&[later], &[3]), all)[0], "f {A = T} x y g");
        assert_eq!(shown(&s, body, None), written);
        assert_eq!(shown(&s, t, None), value.to_string());
        assert_eq!(surface, layout(&term, None, None), "the two syntaxes");
        beneath: vec!["lib.M.S.".into()],
        beneath: Vec::new(),
        copier = copier.with_output_cap(bytes);
        copier.term_under_with_referents(&mut Names::default(), 0, &[], NOTHING_WRITTEN, deep);
        Copier::of(s.globals(), antt_terms::StackBudget::UNLIMITED)
        Copier::of(s.globals(), antt_terms::StackBudget::UNLIMITED)
        Copier::of(s.globals(), stack).knowing_implicits(Box::new(move |item| match item {
        Copier::of(s.globals(), stack).knowing_implicits(Box::new(move |item| match item {
        copy,
        core_texts(&root.join(dir), &mut texts);
        def(own),
        differs(&s, &[], successors(&s, suc, 3, x), &mut Default::default()),
        end = at.end;
        for (copy, text) in [
        for (id, referent) in referents {
        for item in s.items() {
        for n in levels {
        for t in [t, ts.add(Tm::App(t, t))] {
        forms.extend(copy.nodes().map(|n| {
        if *shown.plain() != copy {
        if again != copy {
        if at.start < end || text.get(at.clone()) != expected.as_deref() {
        if let Some((names, _)) = write {
        if let Some((names, labels)) = write {
        if let Some(bytes) = cap {
        if let Some(bytes) = cap {
        if ours != kernels {
        if path.is_dir() {
        if referents.len() != named {
        if shown.shows_a_call_that_was_read() {
        if value <= 10 {
        implicit("A"),
        implicit("B"),
        in_full.starts_with("f {A = ") && in_full.ends_with(antt_text::print::CUT_MARKER),
        k => format!("{}@{k}", name(&r.name)),
        layout(
        layout(&at_home().term(&[], bound), None, None),
        layout(&at_home().term(&scope, g_of_a_variable), None, None),
        layout(&copier.term(&[], record), None, None)
        layout(&copier.term(&scope, under), None, None),
        layout(&hidden.term(&[], def(beneath)), None, None),
        layout(&named, None, None),
        layout(&term, None, None)
        layout(&term, None, None)
        layout(&term, None, None),
        layout_as(Syntax::Surface, &named, None, None),
        layout_as(Syntax::Surface, &plain, None, None),
        layout_as(Syntax::Surface, &term, None, None)
        layout_as(Syntax::Surface, &term, None, None)
        layout_as(Syntax::Surface, &term, None, None),
        layout_as(Syntax::Surface, &term, None, None),
        let (again, referents) =
        let _ = s.load(&src);
        let body = (g.def(t).expect("admitted").body.term()).expect("a body");
        let body = (s.globals().def(x).expect("admitted").body.term()).expect("a body");
        let body = ts.add(Tm::App(ts.add(Tm::App(f, escaped)), ts.add(Tm::Var(Ix(0)))));
        let copier = Copier::of(g, antt_terms::StackBudget::UNLIMITED);
        let copier = Copier::of(s.globals(), antt_terms::StackBudget::UNLIMITED);
        let copier = Copier::of(s.globals(), stack).at_home(home.clone());
        let copy = copier.term_under(&mut Names::default(), 0, &[], NOTHING_WRITTEN, body);
        let copy = copier.term_under(&mut Names::default(), 0, &[], NOTHING_WRITTEN, t);
        let copy = copier.term_under(&mut taken, floor, &[], NOTHING_WRITTEN, t);
        let cut = copier().with_output_cap(bytes).term(&[], t);
        let expected = spelled(copy.node(*id), write.map(|w| w.0));
        let f = ts.add(Tm::Var(antt_terms::syntax::Ix(0)));
        let floor = taken.len();
        let head = ts.add(Tm::Def(f, ts.level_args(&[])));
        let kept = (text.strip_suffix(antt_text::print::CUT_MARKER)).expect("a cut text");
        let kernels = printer.term_under(&mut taken, floor, t);
        let mut asked = Copier::of(g, antt_terms::StackBudget::UNLIMITED)
        let mut copier =
        let mut printer =
        let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
        let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
        let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
        let mut taken = Names::default();
        let named = copy.nodes().filter(|n| name_of(n).is_some()).count();
        let ours = layout(&written_out, write.map(|w| w.0), write.map(|w| w.1));
        let read_back = antt_terms::with_large_stack(move |stack| {
        let shown = asked.term_under(&mut taken, floor, &[], NOTHING_WRITTEN, t);
        let silent = move |item| (0, u32::from(item == Referent::Def(own)));
        let Some(Item::Def(x)) = s.items().last().copied() else {
        let src = std::fs::read_to_string(path).expect("a text");
        let stack = antt_terms::StackBudget::UNLIMITED;
        let stack = antt_terms::StackBudget::UNLIMITED;
        let surface =
        let surface = layout_as(Syntax::Surface, &term, None, None);
        let t = g.lookup(name).expect("t");
        let t = successors(&s, suc, value, z);
        let t = ts.add(Tm::Lam(ts.name(hint), body));
        let telescope = telescope(z_told_by);
        let telescope: std::sync::Arc<[Position]> = [
        let term = (Copier::of(s.globals(), stack).at_home(home.clone())).term(&[], t);
        let term = (Copier::of(s.globals(), stack).showing_as_written(texts.clone())).term(&[], t);
        let term = as_checked.term_under(names, 0, &[], written, all);
        let term = copier.term_of_a_context(&scope, &[true; 5], &[], t);
        let term = copier.term_of_a_context(&scope, &[true; 5], &[], t);
        let term = inside(&home).term_over_a_telescope(
        let term = told().term(&[], t);
        let text = format!("abbrev t : Type {level}\nt = {surface}\n");
        let text = layout_as(Syntax::Surface, &cut, None, None);
        let text = shown(&s, t, Some(cap));
        let written_out = copy.with_numerals_written_out();
        match node {
        name: name.into(),
        name: name.into(),
        names.push(n.into());
        Node::Def(item, _) | Node::PathCon(item, _) | Node::Con(item, _) => match item {
        Node::Def(item, _) | Node::PathCon(item, _) | Node::Con(item, _) => match item {
        Node::Elim(sort, _) => &sort.name,
        Node::Elim(sort, _) => name(&sort.name),
        Node::Var(_, r) | Node::DataTy(r, _) | Node::RecordTy(r, _) => &r.name,
        Node::Var(_, r) | Node::DataTy(r, _) | Node::RecordTy(r, _) => reference(r),
        None
        None,
        None,
        None,
        None,
        None,
        NOTHING_WRITTEN,
        over(&[], 1, 1, within),
        panic!("a definition")
        panic!("a definition")
        panic!("a sibling")
        panic!("one data type")
        panic!("one definition")
        panic!("three definitions")
        panic!("two definitions")
        panic!("two definitions")
        panic!("two definitions")
        panic!("two items")
        plain(ts.add(Tm::Lam(ts.name("w"), body))),
        plain(ts.add(Tm::Pi(ts.name("w"), var(0), body))),
        Position::Explicit,
        Position::Explicit,
        Position::Explicit,
        prefix: "lib.M.".into(),
        prefix: "lib.M.".into(),
        prefix: "lib.M.".into(),
        printer.collect_fixed_names(t, &mut taken);
        Printer::of(s.globals(), stack).term(&[], ty),
        Printer::of(s.globals(), stack).term(&[], unused),
        return Some(format!("another text when names are noted: {noting}"));
        s.load(&format!("t : Type {level}\nt = {core}\n"))
        s.load(text).expect("a definition of a closed term");
        shown(&as_checked, all),
        shown(&as_checked, checked_first)[0],
        shown(&as_checked, checked_last)[0],
        shown(&copier(&[2, 3], &[3]), checked_first)[0],
        shown(&home)
        shown(&home).contains("g : lib.M.f") && !shown(&home).contains('@'),
        shown(&Home::default())
        shown(&inside(&home), &[n], at(def(other))),
        shown(&inside(&home), &[ts.name("f")], at(var(0))),
        shown(&inside(&Home::default()), &[n, m], at(var(0))),
        shown(&inside(&Home::default()), &[n], at(var(0))),
        shown(&s, t, None)
        shown(&s, t, None).ends_with(" 2730 2731"),
        Some(0),
        Some(1),
        Some(17),
        Some(400),
        Some(5),
        Some(80),
        surface
        Syntax::Surface,
        t = ts.add(Tm::App(t, arg));
        text.starts_with("f {A = T} {B = U} x ") && text.ends_with(antt_text::print::CUT_MARKER),
        told_by: (later.iter()).fold(Told::BY_NONE, |told, later| told.and_by(*later)),
        told_by: Default::default(),
        ts.add(antt_terms::syntax::Tm::Con(suc, ts.args(&[t])))
        ts.add(Tm::App(head, ts.add(Tm::I0))),
        ts.add(Tm::App(ts.add(Tm::App(f, a)), b))
        ts.add(Tm::App(ts.add(Tm::App(f, words)), ts.add(Tm::Var(Ix(0))))),
        ts.add(Tm::Ext(ts.name("i"), i)),
        ts.add(Tm::ExtBody(i, no_faces)),
        ts.add(Tm::Meta(MetaId(3))),
        ts.add(Tm::Prf),
        ts.add(Tm::Var(Ix(5))),
        ts.name("x"),
        under(&mut names, NOTHING_WRITTEN),
        unmet,
        ways: antt_text::show::Ways::new(vec![antt_text::show::Start {
        whole
        write.map(|w| w.0),
        write.map(|w| w.1),
        wrong.is_empty(),
        wrong.len(),
        wrong[0]
        || Copier::of(s.globals(), antt_terms::StackBudget::UNLIMITED).at_home(brings.clone());
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if path.to_string_lossy().ends_with(".core.antt") {
        }))
        }))
        }));
        });
        });
        });
        },
        },
        };
        }]),
    (0..count).fold(under, |t, _| {
    (body.lines())
    (s, con(1), con(0))
    (whole && noted.len() != named).then(|| format!("{} of {named} names in {text}", noted.len()))
    )
    )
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
    .expect("three definitions");
    .flat_map(|cap| writers.map(|w| (cap, w)))
    .into();
    .into_iter()
    // (a binder of the term itself is no variable of the block, though it stands where one would)
    // (a metavariable's telescope: of its entries only the leading ones are known to be the context's first)
    // (A name is weighed as one node, and what it is unfolded to may have any number: the copy's own nodes are counted, and it stops where they use the room up.)
    // (a scope that is given by its hints: each variable keeps such a hint; a binder of the term still keeps off it)
    // (a variable of the context that its namer let keep the spelling `f`)
    // (a variable of the item's spelling hides the name, so the application stays whole)
    // (a variable that can be written, and is primed in this print)
    // (a variable that is in scope where the term is shown and not where it stands)
    // (a Π in the type of a binder of the telescope is none of the telescope's)
    // (An item of another module that the module's header brings is written by its own name too, and the
    // (by a loop: a recursion this deep would end the thread)
    // (one that has room among what is left out is copied)
    // (the copier asks no type: all that counts is the name, and what it is applied to)
    // (the copy holds the whole application too)
    // (the forms that no text can state are in the test below; a native literal is met by neither, nor is the mark for one that is too long to be written:
    // (told nothing, the copy has no such binder)
    // (two nodes of one form: the first two are marks, the third is not)
    // (what is no variable and no item: a `where`-bound function)
    // (whole, it has 41 arrows)
    // (with no module beneath it, what lies under `lib.M.S.` is the module's own too)
    // (with no module there is no other name to write: the mark of a hidden name)
    // a binder whose hint is a word of the text keeps off it
    // a copier that is told of a `mod _` block: a_copy_at_home_holds_whole_names_and_its_layout_writes_the_modules_own_short,
    // a label that is a word of the text gives up its binder
    // a record that names no explicit position after the implicit one is not believed
    // a record type with binders apart from its labels only by a copier at home: antt-elab's a_goal_shows_a_record_type_with_no_name_as_it_is_written,
    // a text only by a copier that is told a node's text: a_copier_that_is_told_a_nodes_text_shows_the_text,
    // a λ at the position that determines `A`: the variable after it is asked only if its position is recorded too
    // a λ at the position that determines `B` tells nothing of it
    // alone, and as arguments
    // an application that stops before the argument that could tell
    // An argument that is left out takes none of a capped copy's room, however large it is. One that is larger than the cap is not copied: whoever
    // an implicit argument only by one that is told the telescopes: a_copier_that_knows_the_implicit_positions_marks_them,
    // an implicit binder only by a copy that is told that it is a signature's: a_copy_of_a_signature_marks_its_implicit_binders,
    // an implicit binder that nothing mentions
    // and what was not copied only by a capped copier that is told the telescopes: a_copier_that_knows_the_implicit_positions_marks_them)
    // as an argument it takes no parentheses, and two numbers that differ by one are told apart
    // At a place inside a `mod _` block with one variable, under which `f` was declared: its name alone means `f` at
    // cli_native_flag's a_numeral_too_long_for_its_display_is_shown_as_a_mark; a sibling only by
    // copy still holds it whole. Under a variable that was let keep the spelling, or a `where`-bound function, it is whole.)
    // display's own, and another text may give it to something else. Whoever does not know gets everything written.
    // has the term written in full finds the text cut there.
    // nothing is recorded for `B`
    // Of the binders that the text itself shows, one whose type it shows tells, and a λ's does not.
    // Of the scope's variables only one that is printed by the very name that the reader writes it by tells: any other name is the
    // over the scope T U x y g
    // so does one whose hint is an escaped name of the text, or a segment of a dotted one; and one whose hint is an item of the term, as ever
    // that variable, the first of the scope. At anything else the item is not what the name means there.
    // the cut takes away `g`, which tells `B`: nothing is left out of a text that is cut
    // variables everywhere: both are told
    // Where nothing hides it the item is bare; a label of its spelling hides it in the fields after.
    // without the texts the marks are what they are
    ]
    ]
    ] {
    ] {
    ];
    ];
    antt_terms::syntax::ConRef,
    antt_terms::syntax::ConRef,
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(accepted);
    assert!(all.len() > 50, "{all:?}");
    assert!(matches!(copy.node(*whole), show::Node::App(..)));
    assert!(matches!(copy.node(*written), show::Node::Def(..)));
    assert!(read > 1_000, "a call was read in {read} copies only");
    assert!(shown(&as_checked, far)[0].starts_with("f x ("));
    assert!(term.nodes().any(|n| name_of(n) == Some("lib.M.f")));
    assert!(term.nodes().any(|n| name_of(n) == Some("lib.M.S.g")));
    assert!(terms > 5_000, "{terms} terms");
    assert!(texts.len() > 1_000, "{} core texts", texts.len());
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
    assert_eq!(at(&alone).0, "λ f'. f S.g lib.N.f f'");
    assert_eq!(at(&Home::default()).0, "λ f. lib.M.f lib.M.S.g lib.N.f f");
    assert_eq!(both(applied), "f (g x y) h 0");
    assert_eq!(both(under), "λ x'. f (g x y) x'");
    assert_eq!(both(words), "g x y");
    assert_eq!(copy.nodes().count(), 1_000_001);
    assert_eq!(differs(&s, &[], t, &mut Default::default()), None);
    assert_eq!(differs(&s, &[], t, &mut Default::default()), None);
    assert_eq!(lam("f"), "λ f'. f («in» z.w) f'");
    assert_eq!(lam("i"), "λ i. f («in» z.w) i");
    assert_eq!(lam("in"), "λ in'. f («in» z.w) in'");
    assert_eq!(lam("w"), "λ w'. f («in» z.w) w'");
    assert_eq!(layout(&bare, None, None), "f");
    assert_eq!(layout(&closed, None, None), "lib.M.f");
    assert_eq!(layout(&copier.term(&scope, open), None, None), "lib.M.f f");
    assert_eq!(layout(&copy, None, None), "{1 : Type 0; 0 : \"1\"}");
    assert_eq!(layout(&copy, None, None), "{_ : Type 0; z : _}");
    assert_eq!(layout(&hidden.term(&[], def(own)), None, None), "lib.M.f");
    assert_eq!(layout(&untold, None, None), "f 0 0 0");
    assert_eq!(layout_as(Syntax::Surface, &copied, None, None), "f x y g");
    assert_eq!(layout_as(Syntax::Surface, &stopped, None, None), "f x y g");
    assert_eq!(layout_as(Syntax::Surface, &whole, None, None), "f x y g");
    assert_eq!(over(&[], 0, 1, closed), "(n : lib.N.f) → lib.M.f n");
    assert_eq!(over(&[], 1, 0, closed), "(n : lib.N.f) → lib.M.f n");
    assert_eq!(over(&[], 1, 1, closed), "(n : lib.N.f) → f");
    assert_eq!(over(&[n], 0, 0, at(var(0))), "lib.M.f n");
    assert_eq!(over(&[n], 0, 1, at(var(0))), "f");
    assert_eq!(plain(all), "f {A = T} {B = U} x y g");
    assert_eq!(referents.len(), 1_000_000);
    assert_eq!(shown(&as_checked, long)[0], "f x y g");
    assert_eq!(shown(&as_checked, short)[0], "f {A = T} {B = U}");
    assert_eq!(shown(&copier(&[2], &[]), all)[0], "f {B = U} x y g");
    assert_eq!(shown(&inside(&home), &[], opened), "λ n. lib.M.f n");
    assert_eq!(shown(&inside(&home), &[n, m], applied), "f m");
    assert_eq!(shown(&inside(&home), &[n, m], at(var(0))), "lib.M.f m");
    assert_eq!(shown(&inside(&home), &[n, m], at(var(1))), "f");
    assert_eq!(shown(&inside(&home), &[n], at(var(0))), "f");
    assert_eq!(shown(&inside(&home), &[n], def(own)), "lib.M.f");
    assert_eq!(shown(&s, t, Some(whole.len())), whole);
    assert_eq!(surface(&of_h(&[1]), call_h), "h y");
    assert_eq!(surface(&of_h(&[]), call_h), "h {z = x} y");
    assert_eq!(surface, "record {1 : Type 0; 0 : «1»}");
    assert_eq!(surface, "record {_ : Type 0; z : _@0}");
    assert_eq!(term.home(), &home);
    assert_eq!(term.nodes().filter(written).count(), 2);
    assert_eq!(text, "λ f'. f g lib.N.f f'");
    assert_eq!(text, "λ f'. f lib.M.S.g lib.N.f f'");
    assert_eq!(text.matches("s (").count(), 2, "{text}");
    assert_eq!(under(&mut names, &as_spelled), "f x y g");
    assert_eq!(under(&mut names, &as_spelled), "f {A = T} x' y g");
    assert_eq!(under(&mut names, &but_x), "f {A = T} x y g");
    assert_eq!(whole, "◌▸◌ 0");
    copy: &show::Term,
    entries.sort();
    for (cap, write) in [
    for (id, at) in &noted {
    for (level, core, surface) in [
    for (text, written) in [
    for arg in [d, d, d, y] {
    for bytes in 0..=whole.len() + 4 {
    for cap in 0..whole.len() {
    for dir in ["accept", "reject", "native"] {
    for form in BY_HAND {
    for later in [0, 1, 9, 40] {
    for n in ["T", "U", "x", "y", "g"] {
    for node in stopped.nodes() {
    for path in &texts {
    for path in entries {
    for t in built {
    for value in [0u32, 1, 2, 9, 10, 2730, 2731, 100_000] {
    forms: &mut std::collections::BTreeSet<String>,
    if let Some(bytes) = cap {
    if noting != text {
    layout(
    let (_, after) = source.split_once("pub enum Node {\n").expect("the enum");
    let (body, _) = after.split_once("\n}\n").expect("its end");
    let (copy, referents) =
    let (d, y) = (ts.add(Tm::Def(empty, none)), ts.add(Tm::Def(y, none)));
    let (mut arrows_copied, mut uncopied, mut cut) = (0, 0, 0);
    let (mut terms, mut wrong) = (0, Vec::new());
    let (noting, noted) = layout_noting_names(
    let (s, _, suc) = numbers();
    let (s, zero, suc) = numbers();
    let (s, zero, suc) = numbers();
    let (text, term) = at(&brings);
    let (text, term) = at(&home);
    let (words, word, plain) = (ts.add(Tm::I0), ts.add(Tm::I0), ts.add(Tm::I0));
    let [_, Item::Def(g)] = *s.items() else {
    let [Item::Data(data), Item::Def(g)] = *s.items() else {
    let [Item::Data(data)] = *s.items() else {
    let [Item::Def(empty), Item::Def(y)] = *s.items() else {
    let [Item::Def(f), Item::Def(h)] = *s.items() else {
    let [Item::Def(f)] = *s.items() else {
    let [Item::Def(f)] = *s.items() else {
    let [Item::Def(op)] = *s.items() else {
    let [Item::Def(own), Item::Def(beneath), Item::Def(other)] = *s.items() else {
    let [n, m] = ["n", "m"].map(|x| ts.name(x));
    let accepted = antt_terms::with_large_stack(move |stack| {
    let all = call([var(0), var(1), var(2), var(3), var(4)]);
    let all = forms_of_a_node();
    let alone = Home {
    let applied = [words, word, plain]
    let applied = ts.add(Tm::App(at(var(1)), var(0)));
    let args = [def(beneath), def(other), ts.add(Tm::Var(Ix(0)))];
    let arrows = (0..40).fold(var(0), |t, _| ts.add(Tm::Pi(ts.name("_"), var(0), t)));
    let as_checked = copier(&[2], &[3]);
    let as_spelled = |level: usize, name: &str| ["T", "U", "x", "y", "g"][level] == name;
    let at = |home: &Home| {
    let at = |ix: u32| ts.add(Tm::Var(Ix(ix)));
    let at = |x| ts.add(Tm::App(def(own), x));
    let at_home =
    let bare = (Copier::of(s.globals(), antt_terms::StackBudget::UNLIMITED).at_home(home.clone()))
    let before = whole.strip_suffix(" 2731").expect("the number comes last");
    let body = (args.into_iter()).fold(def(own), |t, a| ts.add(Tm::App(t, a)));
    let body = (g.def(t).expect("admitted").body.term()).expect("a body");
    let body = call([at(5), at(4), at(0), at(2), at(1)]);
    let body = ts.add(Tm::RecTy(fields));
    let both = |t: TmId| {
    let bound = ts.add(Tm::Lam(ts.name("g"), g_of_a_variable));
    let brings = Home {
    let built = [
    let but_x = |level: usize, _: &str| level != 2;
    let call = |args: [antt_terms::syntax::TmId; 5]| {
    let call_h = [var(0), var(2), var(3)]
    let capped = copier(&[2], &[3]).with_output_cap(24);
    let checked_first = call([var(0), var(1), id, var(3), var(4)]);
    let checked_last = call([var(0), var(0), var(2), var(3), id]);
    let closed = copier.term_under(
    let closed = pi(n, def(other), at(var(0)));
    let con = |con| antt_terms::syntax::ConRef { data, con };
    let copied = roomy.term_of_a_context(&scope, &[true; 5], &[], long);
    let copier = Copier::of(g, antt_terms::StackBudget::UNLIMITED);
    let copier = Copier::of(g, antt_terms::StackBudget::UNLIMITED);
    let copier = Copier::of(s.globals(), antt_terms::StackBudget::UNLIMITED).at_home(home.clone());
    let copier = Copier::of(s.globals(), antt_terms::StackBudget::UNLIMITED);
    let copier = Copier::of(s.globals(), stack).showing_as_written(texts);
    let copier = |a_told_by: &[usize], b_told_by: &[usize]| {
    let copier = || {
    let copy = copier.term_under(&mut Names::default(), 0, &[], NOTHING_WRITTEN, body);
    let copy = copier.term_under(&mut Names::default(), 0, &[], NOTHING_WRITTEN, body);
    let copy = inside(&home).term(&[n], at(var(0)));
    let cut = capped.term_of_a_context(&scope, &[true; 5], &[], far);
    let deep = successors(&s, suc, 1_000_000, x);
    let def = |d| ts.add(Tm::Def(d, none));
    let escaped = ts.add(Tm::I0);
    let f = ts.add(Tm::Def(f, ts.level_args(&[])));
    let f = ts.add(Tm::Var(Ix(0)));
    let far = call([var(0), var(1), var(2), arrows, var(4)]);
    let fields = [
    let fields = ts.fields(&[(ts.name("1"), universe), (ts.name("0"), first)]);
    let first = ts.add(Tm::Var(Ix(0)));
    let g = s.globals();
    let g = s.globals();
    let g = s.globals();
    let g = ts.add(Tm::Def(g, ts.level_args(&[])));
    let g_of_a_variable = ts.add(Tm::App(def(beneath), ts.add(Tm::Var(Ix(0)))));
    let head = ts.add(Tm::Def(op, ts.level_args(&[])));
    let hidden = at_home().hidden_by([std::sync::Arc::from("g")].into());
    let hidden = Copier::of(s.globals(), antt_terms::StackBudget::UNLIMITED)
    let holds_it = ts.add(Tm::Pi(ts.name("_"), var(0), name));
    let home = antt_text::show::Home {
    let home = Home {
    let i = ts.add(Tm::IType);
    let id = ts.add(Tm::Lam(ts.name("z"), ts.add(Tm::Var(Ix(0)))));
    let implicit = |name: &str, later: &[usize]| Position::Implicit {
    let implicit = |name: &str| Position::Implicit {
    let in_full = layout_as(
    let inside = |home: &Home| {
    let labeled = [(ts.name("f"), def(other)), (ts.name("g"), def(own))];
    let laid_out = |g: &antt_terms::Globals, name: &str| {
    let lam = |hint: &str| {
    let long = call([arrows, var(1), var(2), var(3), var(4)]);
    let mut copier = Copier::of(s.globals(), antt_terms::StackBudget::UNLIMITED);
    let mut end = 0;
    let mut entries: Vec<PathBuf> = (std::fs::read_dir(dir).expect("a directory"))
    let mut forms = std::collections::BTreeSet::new();
    let mut forms = std::collections::BTreeSet::new();
    let mut names = antt_text::print::Names::default();
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    let mut s = core_session(antt_terms::StackBudget::UNLIMITED);
    let mut t = d;
    let mut taken = Names::default();
    let mut texts = Vec::new();
    let name = ts.add(Tm::Def(h, ts.level_args(&[])));
    let name = |n: &str| write.unwrap_or(antt_text::print::as_it_is)(n).into_owned();
    let named = call([holds_it, var(1), var(2), var(3), var(4)]);
    let named = Copier::of(s.globals(), stack).term_of_a_signature(telescope, unused);
    let named = copy.nodes().filter(|n| spelled(n, None).is_some()).count();
    let no_faces = ts.add(Tm::Sys(ts.args(&[])));
    let none = ts.level_args(&[]);
    let none = ts.level_args(&[]);
    let number = successors(&s, suc, 2731, z);
    let of_h = |z_told_by| {
    let open = ts.add(Tm::App(def(own), ts.add(Tm::Var(Ix(0)))));
    let opened = ts.add(Tm::Lam(n, at(var(0))));
    let over = |scope: &[_], context, leading, t| {
    let pair = |a, b| {
    let pi = |x, a, b| ts.add(Tm::Pi(x, a, b));
    let plain = Copier::of(s.globals(), stack).term(&[], ty);
    let plain = |t| layout_as(Syntax::Surface, &as_checked.term(&scope, t), None, None);
    let read = CALLS_READ.load(std::sync::atomic::Ordering::Relaxed);
    let record = ts.add(Tm::RecTy(ts.fields(&labeled)));
    let reference = |r: &show::Ref| match r.past {
    let roomy = copier(&[2], &[3]).with_output_cap(200);
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures");
    let s = core_session(antt_terms::StackBudget::UNLIMITED);
    let s = core_session(antt_terms::StackBudget::UNLIMITED);
    let scope = ["T", "U", "x", "y", "g"].map(|n| ts.name(n));
    let scope = [ts.name("f")];
    let scope = [ts.name("g")];
    let short = [var(0), var(1)]
    let show::Node::Sibling(written, whole) = copy.node(copy.root()) else {
    let shown = |copier: &Copier<'_>, scope: &[_], t| layout(&copier.term(scope, t), None, None);
    let shown = |copier: &Copier<'_>, t| {
    let shown = |home: &Home| {
    let source = include_str!("../../antt-text/src/show.rs");
    let stack = antt_terms::StackBudget::UNLIMITED;
    let stack = antt_terms::StackBudget::UNLIMITED;
    let stack = antt_terms::StackBudget::UNLIMITED;
    let stopped = unfolding.term_of_a_context(&scope, &[true; 5], &[], named);
    let surface = antt_elab::message::antt_syntax::term(&copy);
    let surface = antt_text::show::layout_as(antt_text::show::Syntax::Surface, &copy, None, None);
    let surface = |copier: &Copier<'_>, t| {
    let t = g.lookup("t").expect("t");
    let t = pair(successors(&s, suc, 2730, z), successors(&s, suc, 2731, z));
    let t = ts.add(Tm::App(
    let t = ts.add(Tm::App(f, number));
    let t = ts.add(Tm::App(ts.add(Tm::App(ts.add(Tm::App(g, z)), z)), g));
    let t = ts.add(Tm::Lam(ts.name("f"), body));
    let telescope = [implicit("A"), implicit("B"), Position::Explicit].into();
    let telescope = |z_told_by| -> std::sync::Arc<[Position]> {
    let telescope: std::sync::Arc<[Position]> = [
    let term = (copier.at_home(home)).term(&[], ts.add(Tm::RecTy(ts.fields(&fields))));
    let term = Copier::of(s.globals(), stack).term_of_a_signature(telescope, ty);
    let term = told().term(&[], applied);
    let text = format!("t : Type 1\nt = {surface}\n");
    let text = layout_as(Syntax::Surface, &cut, None, None);
    let text = shown(&s, successors(&s, suc, 3, x), None);
    let texts: antt_text::copy::Texts = [(escaped, "«in» z.w".into())].into();
    let texts: antt_text::copy::Texts = [(words, "g x y".into()), (word, "h".into())].into();
    let told = || Copier::of(s.globals(), stack).showing_as_written(texts.clone());
    let ts = g.terms();
    let ts = s.globals().terms();
    let ts = s.globals().terms();
    let ts = s.globals().terms();
    let ts = s.globals().terms();
    let ts = s.globals().terms();
    let ts = s.globals().terms();
    let ts = s.globals().terms();
    let ts = s.globals().terms();
    let ts = s.globals().terms();
    let ts = s.globals().terms();
    let ts = s.globals().terms();
    let ty = s.globals().def(f).expect("admitted").ty;
    let under = ts.add(Tm::Lam(
    let under = ts.add(Tm::Lam(ts.name("f"), open));
    let under = |names: &mut antt_text::print::Names, written: antt_text::copy::Written<'_>| {
    let unfolding = (copier(&[2], &[3]).with_output_cap(24))
    let universe = ts.add(Tm::Type(ts.level(antt_terms::level::Level::constant(0))));
    let unmet: Vec<&str> = (all.into_iter())
    let untold = Copier::of(s.globals(), stack).term(&[], applied);
    let unused = s.globals().def(g).expect("admitted").ty;
    let var = |i| ts.add(Tm::Var(Ix(i)));
    let var = |k: u32| ts.add(Tm::Var(Ix(4 - k)));
    let whole = capped.term_of_a_context(&scope, &[true; 5], &[], long);
    let whole = layout_as(Syntax::Surface, &copier().term(&[], t), None, None);
    let whole = shown(&s, t, None);
    let within = pi(m, closed, def(other));
    let writers: [Option<(NameWriter, NameWriter)>; 2] = [None, Some((text_name, text_label))];
    let written = |n: &&Node| matches!(n, Node::Written(_));
    let x = ts.add(Tm::Var(Ix(0)));
    let z = ts.add(Tm::Con(ConRef { data, con: 0 }, ts.args(&[])));
    let z = ts.add(Tm::Con(zero, ts.args(&[])));
    let z = ts.add(Tm::Con(zero, ts.args(&[])));
    levels: &[std::sync::Arc<str>],
    names.rename(2, "x'".into());
    None
    s.load(
    s.load("\"\" : Type 1\n\"\" = Type 0\ny : Type 1\ny = Type 0\n")
    s.load("data N : Type 0 where\n  \"\" : N\n  s : N → N\ng : Type 1\ng = Type 0\n")
    s.load("data N : Type 0 where\n  s : N → N\n  z : N\n")
    s.load("f : (A : Type 0) → (B : Type 0) → A → A → (A → B) → Type 0\nf = λ A B x y g. A\nh : (A : Type 0) → (z : A) → A → Type 0\nh = λ A z x. A\n")
    s.load("f : (A : Type 0) → (x : A) → (B : Type 0) → ((C : Type 0) → C → B) → B → (D : Type 0) → D → A\nf = λ A x B g b D d. x\n")
    s.load("f : Type 1\nf = Type 0\n").expect("a definition");
    s.load("g : (A : Type 0) → (B : Type 0) → A → A\ng = λ A B x. x\n")
    s.load("t : Type 1\nt = {_ : Type 0; z : _}\n")
    s.load("◌▸◌ : Type 1\n◌▸◌ = Type 0\n")
    s: &Session,
    Session,
    Some(match node {
    Some(match node {
    t: TmId,
    taken.push("f".into());
    text: &str,
    use antt_terms::syntax::Tm;
    use antt_terms::syntax::Tm;
    use antt_terms::syntax::Tm;
    use antt_terms::syntax::{ConRef, Tm};
    use antt_terms::syntax::{Ix, MetaId, Tm};
    use antt_terms::syntax::{Ix, Tm};
    use antt_terms::syntax::{Ix, Tm};
    use antt_terms::syntax::{Ix, Tm};
    use antt_terms::syntax::{Ix, Tm};
    use antt_terms::syntax::{Ix, Tm};
    use antt_terms::syntax::{Ix, Tm};
    use antt_text::copy::Position;
    use antt_text::copy::{Position, Told};
    use antt_text::show::Home;
    use antt_text::show::{Home, Syntax, layout_as};
    use antt_text::show::{Node, Syntax, layout_as};
    use antt_text::show::{Syntax, layout_as};
    use antt_text::show::{Syntax, layout_as};
    use show::{Item, Node};
    use show::{Item, Node};
    whole: bool,
    write: Option<(NameWriter, NameWriter)>,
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
    })
    })
    })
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
) -> Option<String> {
) -> Option<String> {
) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! `antt_text::show::layout` spells the copy. Here both print the type and the body of
//! A term is shown in two steps: `antt_text::copy::Copier` copies it out of the arena, and
//! and cut at several caps. `layout_noting_names` is held to the same text, and each place that it gives to
//! every definition that the core fixtures hold, and the text is held to the plain printer's, whole
//! numeral, and the plain printer writes its constructors out. So the copy is held to that printer's text
//! One difference is meant: the copy holds a closed term of a type shaped like the natural numbers as a
//! the name that stands there. `Copier::term_under_with_referents` is held to the same copy, and each referent
//! to the name that its node has.
//! with its numerals written out again, and the numerals have tests of their own at the end.
/// (`Copier::knowing_implicits`), marks the arguments there. The core text format prints the copy as the plain
/// `_` as something to be found out, and has no spelling for such a field: there it is still `_@0`, which is refused.
/// `count` successors on `under`.
/// A bare `1` is a numeral in the surface language, so the mention of a field whose label is a number is laid out in marks, `«1»`, and reads back.
/// A bare use of an item whose name is the empty string writes nothing where names are written as they
/// a binder stands in braces. The core text format prints the copy as the plain printer prints the term, with one difference: an implicit binder is
/// A copier that is told the text of a node (`Copier::showing_as_written`) copies that node as the text and does not enter it. The node
/// A copier that is told which positions of an item are implicit, and which explicit position determines each exactly
/// A copy made for a reader of a module (`Copier::at_home`) holds every name whole. Its layout
/// A copy that is told that it is a signature's, and which positions of the telescope are implicit (`Copier::term_of_a_signature`),
/// A label `_` that a later field means: in core text the copy is laid out as the plain printer prints it, `_`. The surface language reads a bare
/// A record type that is no product (named labels, one field, none) is laid out in surface syntax as the surface language writes it, `record {x : A; y : B x}`, an atom.
/// A session that holds `N`, a type shaped like the natural numbers with its successor declared first, and
/// accepted, and what it was elaborated to is laid out as the core text that was read. Core text is laid out as before.
/// always named, since an argument is given to it by its name, and the plain printer names a binder only if the codomain mentions it.
/// An operator one of whose places takes a face's proof has fewer written arguments than places, since a proof is not written,
/// and stays prefix. So it does under every cap: a capped copy may hold a cut where the proof stood, and then
/// are, so the copy may not count it toward the cap.
/// as core text writes them.
/// Each print goes round: core text is read, laid out in surface syntax, that print is pasted into a finished surface text, which is
/// Every form of `antt_text::show::Node`, read from its source so that a new one is not left out.
/// How a node that refers to something by name spells that name; `None` for any other node.
/// In how many copies [`differs`] has seen a call read.
/// is one whose type is synthesized.
/// is told by its handle: another node of the same form is copied as what it is. Both syntaxes write the text as it is, in parentheses where it is
/// its two constructors.
/// layout ran out of arguments.)
/// marks the Π at each of those, and no other: not one in a binder's own type, and not one past the telescope. For a reader of the surface such
/// nested and is more than one word. A binder of the term keeps off each word of the text, which it would otherwise capture.
/// node that has such a name has a place.
/// printer prints the term. For a reader of the surface an argument is left out if the argument at a position that determines it
/// refers to nothing, and for an item that the tables do not hold.
/// text's order without overlap, and at each stands its node's name; and where the text is `whole`, every
/// the argument counts as written both for the operator form and for the layout. (It once counted for the one alone, and the
/// The first difference between the two prints of `t`, if any: under each cap, with names as they are and
/// The first digits of a number read as another number, so a display that is cut shows a number whole or not at all.
/// The name by which a node refers to something (a constructor's own, however it is written); `None` for a node that
/// Those that only a term built by hand has.
/// Two constants, a type with a parameter and a type with a third constructor have no numerals.
/// What is wrong with `layout_noting_names` on `copy`, if anything. Its text is `text`; its places come in the
/// Where a variable of the term's context that was given that spelling, or a label, hides the item, the item is
/// writes the module's own items without the module's prefix, and a binder of the term keeps off that short spelling.
/// Written out, a zero whose name is the empty string writes nothing, so the copy may not count it toward the cap.
/// written whole. An item of a module beneath, or of any other module, is written whole unless the module's header brings it.
const BY_HAND: [&str; 4] = ["ExtBody", "ExtLayer", "Meta", "Unbound"];
fn a_closed_number_is_shown_in_digits_and_copied_as_one_node() {
fn a_copier_that_is_told_a_nodes_text_shows_the_text() {
fn a_copier_that_knows_the_implicit_positions_marks_them() {
fn a_copy_at_home_holds_whole_names_and_its_layout_writes_the_modules_own_short() {
fn a_copy_of_a_signature_marks_its_implicit_binders() {
fn a_field_whose_label_is_a_number_is_not_laid_out_as_a_numeral() {
fn a_label_underscore_that_is_meant_is_laid_out_by_the_syntax() {
fn a_name_that_is_empty_does_not_cut_the_copy_short() {
fn a_number_is_not_cut_inside_its_digits() {
fn a_record_type_that_is_no_product_is_laid_out_as_the_surface_language_writes_it() {
fn a_type_of_another_shape_has_no_numerals() {
fn a_zero_whose_name_is_empty_does_not_cut_the_copy_short() {
fn an_operator_with_a_proof_at_a_place_is_laid_out_under_every_cap() {
fn core_texts(dir: &Path, out: &mut Vec<PathBuf>) {
fn differs(
fn every_definition_of_the_core_fixtures_prints_alike() {
fn forms_of_a_node() -> Vec<&'static str> {
fn name_of(node: &show::Node) -> Option<&str> {
fn names_misplaced(
fn numbers() -> (
fn shown(s: &Session, t: TmId, cap: Option<usize>) -> String {
fn spelled(node: &show::Node, write: Option<NameWriter>) -> Option<String> {
fn successors(s: &Session, suc: antt_terms::syntax::ConRef, count: u32, under: TmId) -> TmId {
fn successors_on_something_else_are_written_out_however_many() {
fn the_forms_that_no_text_can_state_print_alike() {
static CALLS_READ: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
use antt_elab::session::kernel::core_session;
use antt_terms::syntax::TmId;
use antt_text::copy::{Copier, NOTHING_WRITTEN, Referent};
use antt_text::names::{text_label, text_name};
use antt_text::print::{Names, Printer};
use antt_text::show::{self, NameWriter, layout, layout_noting_names};
use antt_text::{Item, Session};
use std::path::{Path, PathBuf};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
