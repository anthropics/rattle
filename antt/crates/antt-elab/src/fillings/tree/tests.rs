



















































                "{:?}",
                "{whose}: data {}",
                "{whose}: record {}",
                "{whose}: {}'s interface",
                (pinned.definitions, copied_both_ways(tree, &g).0)
                continue;
                d.name
                d.sorts[0].name
                digest(&unrenamed, t),
                digest(one_name, t),
                exchanged.swap(k, k + 1);
                false => {}
                false if p.extension().is_some_and(|x| x == "antt") => files.push(p),
                g.data_hash(d.id),
                g.iface_hash(id),
                g.record_hash(r.id),
                let (g, mut pinned) = (library(tree, stack), Pinned::default());
                let mut exchanged = kids.clone();
                out.extend(b);
                Part::Bytes(b) => Todo::Bytes(b.to_vec()),
                Part::Term(k) => Todo::Node(k),
                pinned.take(tree, &g);
                println!("{tree}: {pinned:?}");
                r.name
                Some(interface),
                Some(whole),
                Some(whole),
                terms.push(make.make(form, &exchanged));
                true => dirs.push(p),
                ts.get(t)
            "  one : A\n  two : A\n",
            "  suc : ℕ → ℕ\n  zero : ℕ\n",
            "  two : A\n  one : A\n",
            "  zero : ℕ\n  suc : ℕ → ℕ\n",
            "",
            "",
            "(A : Type ℓ) : Type (ℓ + 1) where",
            "(A : Type ℓ) : Type ℓ where",
            "(A : Type ℓ) : Type ℓ where\n  one : A\n  two : A",
            "(A : Type ℓ) → A → A → A → A\nf A x y = λ _. x",
            "(A : Type ℓ) → A → A → A\nf A x y = x",
            "(A : Type ℓ) → A → A → A\nf A x y = x",
            "(B : Type ℓ) : Type ℓ where\n  one : B\n  two : B",
            "(B : Type ℓ) → B → B → B\nf C u v = u",
            "data Before : Type 0 where\n  before : Before\n\ndata ℕ : Type 0",
            "data S",
            "data ℕ : Type 0",
            "data ℕ",
            "definition f",
            "i = 0 ↦ pt | i = 1 ↦ pt",
            "i = 1 ↦ pt | i = 0 ↦ pt",
            "record R",
            "record R",
            "record R",
            && fixtures.constructors_with_dimensions > 30
            && fixtures.data_declarations > 300
            && fixtures.of_them_without_a_body > 10
            && fixtures.record_declarations > 30,
            && matches!(verdict, Verdict::Accepted | Verdict::AcceptedWithAxioms),
            );
            );
            );
            );
            .collect();
            .collect();
            .map(|(k, &kid)| (ts.field(like, k).0, kid))
            .map(|k| self.copy(k))
            antt_terms::with_large_stack(move |stack| {
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(same, item != moves, "{item}, with {to:?} for {from:?}");
            assert_eq!(Some(body), g.body_hash(id), "{whose}: {}'s body", d.name);
            continue;
            continue;
            d.status,
            fixtures.take(&whose, &g);
            format!("c{}", c.con).into(),
            format!("definition {}", rename(&d.name)),
            format!("s{}", c.data.0).into(),
            if k + 1 < kids.len() {
            known.insert(t, size);
            left_out += 1;
            let (one, other) = (ts.get(terms[j]), ts.get(t));
            let body = as_the_kernel(source, forms, |m| def_body(d, m));
            let g = taken_whole(check_path(path, &src, options(stack)), &whose);
            let id = g.lookup(&d.name).expect("held");
            let interface = as_the_kernel(source, forms, |m| def_interface(d, m));
            let mut replaced = kids.clone();
            let p = e.expect("an entry").path();
            let same = base[&whole(item)] == changed[&whole(item)];
            let size = kids.iter().fold(1u64, |n, k| n.saturating_add(known[k]));
            let src = std::fs::read_to_string(path).expect("readable");
            let whole = as_the_kernel(source, forms, |m| data(d, m));
            let whole = as_the_kernel(source, forms, |m| record(g.terms(), r, m));
            let whose = path.display().to_string();
            match p.is_dir() {
            names: g,
            None => ts.add(node),
            None => ts.args(kids),
            None => ts.fields(&fs),
            None => ts.level_args(&ls),
            out.extend(ordinal.to_le_bytes());
            out.push(0);
            panic!("one digest for two terms: number {j}, {one:?}, and number {k}, {other:?}");
            rename: &unrenamed,
            replaced[k] = other;
            return copy;
            s.copies.insert(t, copy);
            self.constructors_with_dimensions += d.cons.iter().filter(|c| c.dims > 0).count();
            self.data_declarations += 1;
            self.definitions += 1;
            self.of_them_without_a_body += usize::from(d.body.is_assumed());
            self.record_declarations += 1;
            Some(s) => *(s.args.entry(kids.to_vec())).or_insert_with(|| ts.args(kids)),
            Some(s) => *(s.fields.entry(fs.clone())).or_insert_with(|| ts.fields(&fs)),
            Some(s) => *(s.levels.entry(ls.clone())).or_insert_with(|| ts.level_args(&ls)),
            Some(s) => *s.nodes.entry(node).or_insert_with(|| ts.add(node)),
            Status::Admitted | Status::Axiom | Status::HasHoles
            terms.push(make.make(form, &replaced));
            Tm::App(..) => Tm::App(k(), k()),
            Tm::Bind(x, _) => Tm::Bind(x, k()),
            Tm::Bind(x, a),
            Tm::Box(_) => Tm::Box(self.args(kids)),
            Tm::Cap(_) => Tm::Cap(self.args(kids)),
            Tm::CLam(x, _) => Tm::CLam(x, k()),
            Tm::CLam(x, a),
            Tm::Coe(..) => Tm::Coe(k(), k(), k(), k()),
            Tm::CofAnd(..) => Tm::CofAnd(k(), k()),
            Tm::CofEq(..) => Tm::CofEq(k(), k()),
            Tm::CofOr(..) => Tm::CofOr(k(), k()),
            Tm::Con(c, _) => Tm::Con(c, self.args(kids)),
            Tm::Con(con(i, j), run(&[])),
            Tm::DataTy(s, ls) => Tm::DataTy(s, self.levels(ls)),
            Tm::DataTy(sort(0, 0), ls),
            Tm::DataTy(sort(i, j), none),
            Tm::Def(d, ls) => Tm::Def(d, self.levels(ls)),
            Tm::Def(DefId(0), ls),
            Tm::Elim(s, ls) => Tm::Elim(s, self.levels(ls)),
            Tm::Elim(sort(0, 0), ls),
            Tm::Elim(sort(i, j), none),
            Tm::Ext(x, _) => Tm::Ext(x, k()),
            Tm::Ext(x, a),
            Tm::ExtApp(_) => Tm::ExtApp(self.args(kids)),
            Tm::ExtBody(..) => Tm::ExtBody(k(), k()),
            Tm::ExtLam(x, _) => Tm::ExtLam(x, k()),
            Tm::ExtLam(x, a),
            Tm::FCoe(..) => Tm::FCoe(k(), k(), k(), k()),
            Tm::HCom(_) => Tm::HCom(self.args(kids)),
            Tm::ILam(x, _) => Tm::ILam(x, k()),
            Tm::ILam(x, a),
            Tm::InS(_) => Tm::InS(k()),
            Tm::Lam(x, _) => Tm::Lam(x, k()),
            Tm::Lam(x, a),
            Tm::LamP(..) => Tm::LamP(k(), k()),
            Tm::Let(x, ..) => Tm::Let(x, k(), k(), k()),
            Tm::Let(x, a, b, c),
            Tm::OutS(..) => Tm::OutS(k()),
            Tm::PathCon(c, ls) => Tm::PathCon(c, self.levels(ls)),
            Tm::PathCon(con(0, 0), ls),
            Tm::PathCon(con(i, j), none),
            Tm::Pi(x, ..) => Tm::Pi(x, k(), k()),
            Tm::Pi(x, a, b),
            Tm::PrfType(_) => Tm::PrfType(k()),
            Tm::Proj(_, f) => Tm::Proj(k(), f),
            Tm::Rec(fs) => Tm::Rec(self.fields(fs, kids)),
            Tm::RecordTy(r, ls) => Tm::RecordTy(r, self.levels(ls)),
            Tm::RecordTy(RecordId(0), ls),
            Tm::RecTy(fs) => Tm::RecTy(self.fields(fs, kids)),
            Tm::Spec(_) => Tm::Spec(self.args(kids)),
            Tm::SubTy(..) => Tm::SubTy(k(), k(), k()),
            Tm::Sys(_) => Tm::Sys(self.args(kids)),
            Tm::TCoe(_) => Tm::TCoe(self.args(kids)),
            Tm::The(..) => Tm::The(k(), k()),
            Tm::V(..) => Tm::V(k(), k(), k(), k()),
            Tm::Var(_)
            Tm::VIn(_) => Tm::VIn(self.args(kids)),
            Tm::VProj(_) => Tm::VProj(self.args(kids)),
            todo.pop();
            todo.push(match part {
            Todo::Bytes(b) => {
            Todo::Node(t) => t,
            tree,
            ts: g.terms(),
            u32::try_from(met.len()).expect("fewer than 2³² nodes"),
            walk.definition(d),
            | Tm::CofBot
            | Tm::CofSym(_)
            | Tm::CofTop
            | Tm::CofType
            | Tm::I0
            | Tm::I1
            | Tm::IType
            | Tm::Lit(_)
            | Tm::Meta(_)
            | Tm::Prf => like,
            | Tm::Type(_)
            }
            }
            }
            })
            })
         share more than their copy that shares nothing and {packed_apart} less than the one that shares all",
         {left_out} left out as too large (the largest tree: {largest} nodes); {spread_apart} \
        "d1" => Cow::Borrowed("aux"),
        "d2" => Cow::Owned("aux".to_string()),
        "for these tests"
        "{fixtures:?}"
        "{lib:?}"
        "{tree} is not admitted in full"
        "{whose}: {} roots, {hashed} nodes hashed in {took:?}; {copied} roots copied both ways, \
        &[(x, a), (x, a)],
        &[(x, a), (y, a)],
        &[(x, a), (y, b)],
        &[(x, a)],
        &[(y, a), (x, a)],
        &[(y, a), (x, b)],
        &[(y, a)],
        &[][..],
        (
        (
        (
        (
        (
        (
        (
        (
        (
        ("data S", "i = 0 ↦ pt | i = 1 ↦ pt", "i = 0 ↦ pt"),
        ("data ℕ", "  zero : ℕ\n", "  naught : ℕ\n"),
        ("data ℕ", "data ℕ : Type 0", "data ℕ : Type 1"),
        ("data ℕ", "suc : ℕ → ℕ", "suc : ℕ → ℕ → ℕ"),
        ("definition f", "f A x y = x", "f A x y = ?"),
        ("definition f", "f A x y = x", "f A x y = y"),
        ("definition f", "f {ℓ} :", "f {ℓ ℓ'} :"),
        ("record R", "  two : A\n", "  three : A\n"),
        ("record R", "  two : A\n", "  two : A → A\n"),
        (fixtures, lib)
        )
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
        ..CheckOptions::on(stack)
        .flatten()
        .for_each(|r| record(ts, r, &mut m));
        .iter()
        .map(|form| ts.add(form))
        // (one session at a time: each reserves much address space)
        // (pushed in reverse, so that they are popped in order)
        // (the copies go with the region, and so does the walk that knows their handles)
        // a data declaration: a constructor's name, its type, the constructors' order, the universe
        // a definition: its level arity, its type, its body, whether it has one
        // a record: a field's name, its type, a parameter's name (which the content hash covers), the
        // binders' names; a declaration before the others, which moves every id
        // the faces: their order, their number
        // universe, the fields' order
        [
        ]
        ]);
        ]);
        _ => Cow::Borrowed(name),
        _ => Cow::Borrowed(name),
        all.insert(
        all.insert(format!("data {}", d.sorts[0].name), walk.data(d));
        all.insert(format!("record {}", r.name), walk.record(r));
        all.len(),
        allow_holes: true,
        antt_terms::with_large_stack(|stack| copied_both_ways("lib", &library("lib", stack)));
        assert!(definitions > 700 && copied > 700, "{definitions}, {copied}");
        assert!(nodes(ts, packed) <= nodes(ts, root), "{whose}");
        assert!(taken, "{whose}: {} is {:?}", d.name, d.status);
        assert!(texts.len() > 300, "only {} accept fixtures", texts.len());
        assert_eq!(hash_term(ts, g, packed), kernels, "{whose}");
        assert_eq!(hash_term(ts, g, spread), kernels, "{whose}");
        assert_eq!(nodes(ts, spread), size, "{whose}: a copy shares something");
        assert_eq!(ours, hash_term(ts, &Numbered, t), "{:?}", ts.get(t));
        assert_eq!(TEXT.matches(from).count(), 1, "{from}");
        assert_eq!(walk.term(one), walk.term(other), "{:?}", ts.get(one));
        assert_eq!(walk.term(packed), digest, "{whose}");
        assert_eq!(walk.term(spread), digest, "{whose}");
        Bytes(Vec<u8>),
        checked.unusable.is_empty()
        con,
        copied += 1;
        Copier { ts, shared }
        Copier { ts, shared: None }
        copy
        data: DataId(data),
        data: DataId(data),
        def_body(d, &mut m);
        def_interface(d, &mut m);
        digests.len()
        fixtures.definitions > 10_000
        for d in g.datas().iter().flatten() {
        for d in g.defs().iter().flatten() {
        for e in std::fs::read_dir(d).expect("a directory") {
        for item in four {
        for k in 0..kids.len() {
        for path in &texts {
        for r in g.records().iter().flatten() {
        format!("d{}", d.0).into()
        format!("r{}", r.0).into()
        format!("s{}.{}", s.data.0, s.sort).into()
        forms.extend([
        forms.extend([
        forms.extend(["one", "two"].map(|ext| literal(ts, ext, bytes)));
        forms.extend([Tm::RecTy(fields(fs)), Tm::Rec(fields(fs))]);
        forms.extend([Tm::Var(Ix(i)), Tm::Meta(MetaId(i))]);
        forms.insert(record.bytes[0]);
        forms.push(Tm::Con(con(0, 0), run(kids)));
        g.defs().len() + g.datas().len() + g.records().len()
        hash_term(ts, &Numbered, small),
        hash_term(ts, &Numbered, spread)
        if !matches!(ts.get(t), Tm::Def(..)) {
        if let Some(&copy) = self.shared.as_ref().and_then(|s| s.copies.get(&t)) {
        if let Some(j) = met.insert(walk.term(t), k) {
        if let Some(ordinal) = met.get(&tree) {
        if let Some(s) = &mut self.shared {
        if size > TOO_LARGE {
        if todo.len() == before {
        largest = largest.max(size);
        let (definitions, copied) = port.join().unwrap_or_else(|p| std::panic::resume_unwind(p));
        let (form, kids) = (ts.get(t), ts.children(t));
        let (mut fixtures, mut lib) = (Pinned::default(), Pinned::default());
        let _region = ts.scratch();
        let before = todo.len();
        let changed = items(&session(&TEXT.replacen(from, to, 1)), &unrenamed);
        let copy = self.make(self.ts.get(t), &kids);
        let forms = &mut self.forms;
        let from = todo.len();
        let fs: Vec<(Name, TmId)> = (kids.iter().enumerate())
        let kernels = hash_term(ts, g, root);
        let kids = ts.children(t);
        let kids: Vec<TmId> = (self.ts.children(t).into_iter())
        let ls: Vec<LevelId> = (0..like.len()).map(|k| ts.level_arg_id(like, k)).collect();
        let mut k = || rest.next().expect("as many children as the form takes");
        let mut rest = kids.iter().copied();
        let mut walk = Walk::new(g, &unrenamed);
        let node = match like {
        let ours = as_the_kernel(source, &mut forms, |m| m.term(t));
        let packed = Copier::sharing_all(ts).copy(root);
        let shared = Some(Shared::default());
        let size = tree_size(ts, root, &mut sizes);
        let source = Source {
        let spread = Copier::sharing_nothing(ts).copy(root);
        let t = match next {
        let taken = matches!(
        let texts = texts_under(&antt().join("fixtures/surface/accept"));
        let tree = trees.term(t);
        let ts = self.ts;
        let ts = self.ts;
        let ts = self.ts;
        let ts = self.ts;
        Level::constant(0),
        Level::constant(1),
        Level::constant(256),
        Level::param(alpha, 0),
        Level::param(alpha, 0).max(&Level::constant(1)),
        Level::param(alpha, 0).max(&Level::param(beta, 0)),
        Level::param(alpha, 0).max(&Level::param(beta, 1)),
        Level::param(alpha, 1),
        Level::param(alpha, 1).max(&Level::param(beta, 0)),
        Level::param(beta, 0),
        lib.definitions > 300 && lib.data_declarations > 10 && lib.record_declarations > 0,
        lib.take("lib", &library("lib", stack));
        lists.push(ts.level_args(list));
        literal(ts, "one", &[1, 2, 3]),
        match &mut self.shared {
        match &mut self.shared {
        match &mut self.shared {
        match &mut self.shared {
        met.insert(
        names: &Numbered,
        Node(TmId),
        packed_apart += usize::from(nodes(ts, packed) != nodes(ts, root));
        Part::Bytes(b) => bytes.extend_from_slice(b),
        Part::Term(root) => stream(source, root, &mut bytes, forms),
        record.clear();
        record.in_order(|part| {
        rename: &unrenamed,
        self.0
        sort,
        source.node(t, &mut record);
        spread_apart += usize::from(size != nodes(ts, root));
        std::thread::spawn(move || {
        taken_whole(check_file_with(&src, options(stack)), &src)
        Tm::App(a, b),
        Tm::Bind(x, a),
        Tm::Box(four),
        Tm::Box(run(&[a, b, c, d, e, f, g])),
        Tm::Box(run(&[a; 7])),
        Tm::Cap(four),
        Tm::Cap(run(&[a, b, c, d, e, f])),
        Tm::Cap(six),
        Tm::CLam(x, a),
        Tm::Coe(a, b, c, d),
        Tm::CofAnd(a, b),
        Tm::CofBot,
        Tm::CofEq(a, b),
        Tm::CofOr(a, b),
        Tm::CofTop,
        Tm::CofType,
        Tm::Con(con, run(&[a, b])),
        Tm::DataTy(sort, ls),
        Tm::Def(DefId(1), ls),
        Tm::Elim(sort, ls),
        Tm::Ext(x, a),
        Tm::ExtApp(four),
        Tm::ExtApp(run(&[a, b, c])),
        Tm::ExtApp(six),
        Tm::ExtBody(a, b),
        Tm::ExtLam(x, a),
        Tm::FCoe(a, b, c, d),
        Tm::HCom(four),
        Tm::HCom(run(&[a, b, c, d, e, f])),
        Tm::HCom(six),
        Tm::I0,
        Tm::I1,
        Tm::ILam(x, a),
        Tm::InS(a),
        Tm::IType,
        Tm::Lam(x, a),
        Tm::LamP(a, b),
        Tm::Let(x, a, b, c),
        Tm::Meta(MetaId(3)),
        Tm::OutS(a),
        Tm::PathCon(con, ls),
        Tm::Pi(x, a, b),
        Tm::Prf,
        Tm::PrfType(a),
        Tm::Proj(a, x),
        Tm::Rec(fields),
        Tm::RecordTy(RecordId(1), ls),
        Tm::RecTy(fields),
        Tm::Spec(four),
        Tm::Spec(run(&[a, b])),
        Tm::Spec(six),
        Tm::SubTy(a, b, c),
        Tm::Sys(four),
        Tm::Sys(run(&[])),
        Tm::Sys(run(&[a, b])),
        Tm::Sys(six),
        Tm::TCoe(four),
        Tm::TCoe(run(&[a, b, c, d, e])),
        Tm::TCoe(six),
        Tm::The(a, b),
        Tm::Type(levels[1]),
        Tm::V(a, b, c, d),
        Tm::Var(Ix(7)),
        Tm::VIn(run(&[a, b, c, d, e, f])),
        Tm::VIn(six),
        Tm::VProj(run(&[a, b, c, d, e])),
        todo.extend(kids.iter().filter(|k| !known.contains_key(k)));
        todo[from..].reverse();
        TOYS[x.index()].name()
        ts,
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        };
        };
        };
    (1..=17).chain(20..=52).chain([54])
    (copied, spread_apart, packed_apart)
    );
    );
    );
    );
    );
    );
    .map(|l| ts.level(l));
    // (a b) a and a (b a)
    // (so that the test cannot come to hold nothing of a kind)
    // every list of levels that is told apart: each level alone, then by number and by order
    // the forms whose number of children varies, at two numbers
    // under a renaming that sends every name to one, only references to definitions read alike
    /// (nodes as a tree)
    /// A copy of the term at `t`, no node of which is a node of `t`. It recurses as deep as the term, and
    /// A node of `like`'s form, carrying what `like` carries, with the children `kids`.
    /// Every item of `g`: each message, read as `antt_text::digest` writes it, hashes to the item's content hash.
    /// one that shares nothing makes as many nodes as the tree has.
    /// the copy of each node copied
    /// the tags of the forms in them
    ]
    ] {
    ]);
    ];
    ];
    all
    all_differ(ts, &terms);
    all_differ(ts, &terms);
    antt_terms::with_large_stack(move |stack| {
    args: Map<Vec<TmId>, Args>,
    assert!(
    assert!(
    assert!(
    assert!(checked.stopped.is_none(), "{whose}: stopped");
    assert!(copied > 1000, "only {copied} roots copied");
    assert!(held_to_the_kernel(ts, &terms).into_iter().eq(every_tag()));
    assert!(spread_apart > 0 && packed_apart > 0);
    assert!(terms.len() > 150, "{}", terms.len());
    assert!(terms.len() >= 190, "{}", terms.len());
    assert_eq!(
    assert_eq!(
    assert_eq!((nodes(ts, small), nodes(ts, spread)), (11, 2047));
    assert_eq!(digest(&unrenamed, d2), digest(first, d2));
    assert_eq!(digest(first, d1), digest(second, d2));
    assert_eq!(digest(one_name, d1), digest(one_name, d2));
    assert_eq!(walk.term(small), walk.term(spread));
    assert_ne!(digest(&unrenamed, d1), digest(first, d1));
    assert_ne!(digest(first, d2), digest(second, d2));
    checked.globals
    checked.globals
    CheckOptions {
    CheckOptions, Checked, Status, Verdict, check_file_with, check_library, check_path,
    ConRef, DataId, DefId, Ix, LevelId, Lit, MetaId, Name, RecordId, SortRef,
    const TOO_LARGE: u64 = 20_000;
    constructors_with_dimensions: usize,
    copies: Map<TmId, TmId>,
    data_declarations: usize,
    definitions: usize,
    enum Todo {
    fields: Map<Vec<(Name, TmId)>, Fields>,
    files
    files.sort();
    fn args(&mut self, kids: &[TmId]) -> Args {
    fn con_key(&self, c: ConRef) -> (Arc<str>, Arc<str>) {
    fn copy(&mut self, t: TmId) -> TmId {
    fn def_name(&self, d: DefId) -> Arc<str> {
    fn ext_name(&self, x: ExtIx) -> &'static str {
    fn fields(&mut self, like: Fields, kids: &[TmId]) -> Fields {
    fn levels(&mut self, like: LevelArgs) -> LevelArgs {
    fn make(&mut self, like: Tm, kids: &[TmId]) -> TmId {
    fn name(&self) -> &'static str {
    fn record_name(&self, r: RecordId) -> Arc<str> {
    fn sharing_all(ts: &'a Terms) -> Copier<'a> {
    fn sharing_nothing(ts: &'a Terms) -> Copier<'a> {
    fn sort_name(&self, s: SortRef) -> Arc<str> {
    fn summary(&self) -> &'static str {
    fn take(&mut self, whose: &str, g: &Globals) {
    for &(moves, from, to) in changes {
    for &(root, digest) in &digests {
    for &ls in &lists {
    for &t in terms {
    for (i, j) in [(0, 1), (1, 0), (1, 1)] {
    for (k, &t) in terms.iter().enumerate() {
    for (one, other) in named(ts.name("x")).into_iter().zip(named(ts.name("y"))) {
    for bytes in [&[][..], &[0], &[1], &[0, 0], &[0, 1], &[1, 0]] {
    for d in &checked.decls {
    for d in g.datas().iter().flatten() {
    for d in g.defs().iter().flatten() {
    for d in g.defs().iter().flatten() {
    for fs in [
    for i in [0, 1, 256, u32::MAX] {
    for kids in [&[][..], &[a], &[b], &[a, a], &[a, b], &[a, a, a]] {
    for list in [&[][..], &[l0, l0], &[l0, l1], &[l1, l0], &[l0, l0, l0]] {
    for port in ports {
    for r in g.records().iter().flatten() {
    for t in one_of_each_form(ts) {
    for t in terms.clone() {
    format!("{kind} {}", crate::tests::own(name))
    forms
    forms.extend([
    forms.extend([Tm::App(ab, a), Tm::App(a, ba)]);
    forms.extend([Tm::Def(DefId(1), none), Tm::RecordTy(RecordId(1), none)]);
    forms.extend([Tm::Proj(a, x), Tm::Proj(a, y)]);
    forms.extend(levels.iter().map(|&l| Tm::Type(l)));
    forms.map(|form| ts.add(form)).to_vec()
    forms: &mut BTreeSet<u8>,
    forms: BTreeSet<u8>,
    g.datas().iter().flatten().for_each(|d| data(d, &mut m));
    g.records()
    hash_term(ts, &Numbered, deep);
    hash_term(ts, &Numbered, doubled(200));
    held_to_the_kernel(ts, terms);
    known[&root]
    let (ab, ba) = (ts.add(Tm::App(a, b)), ts.add(Tm::App(b, a)));
    let (alpha, beta) = (LevelParam(0), LevelParam(1));
    let (copied, spread_apart, packed_apart) =
    let (data, fields) = (DataId(1), ts.fields(&[(x, a), (y, b)]));
    let (fixtures, lib) = antt_terms::with_large_stack(|stack| {
    let (four, six) = (run(&[a; 4]), run(&[a; 6]));
    let (kind, name) = item.split_once(' ').expect("a kind and a name");
    let (mut copied, mut left_out, mut largest) = (0, 0, 0);
    let (mut dirs, mut files) = (vec![dir.to_path_buf()], Vec::new());
    let (mut m, mut bytes) = (Parts::default(), Vec::new());
    let (mut spread_apart, mut packed_apart) = (0, 0);
    let (sort, con) = (SortRef { data, sort: 2 }, ConRef { data, con: 2 });
    let (took, hashed) = (started.elapsed(), walk.known.len());
    let (x, y) = (ts.name("x"), ts.name("y"));
    let (x, y) = (ts.name("x"), ts.name("y"));
    let [a, b, c, d, e, f, g] = vars(ts);
    let [a, b, c] = vars(ts);
    let [a, b] = vars(ts);
    let [d1, d2] = [1, 2].map(|d| ts.add(Tm::Def(DefId(d), none)));
    let [l0, l1] = [levels[0], levels[1]];
    let [leaf] = vars(ts);
    let base = items(&session(TEXT), &unrenamed);
    let bytes = bytes.into();
    let changes: &[(&str, &str, &str)] = &[
    let checked = check_library(&project, 0, options(stack)).expect("checked");
    let con = |data, con| ConRef {
    let deep = (0..1_000_000).fold(leaf, |t, _| ts.add(Tm::Lam(x, t)));
    let digest = |rename, t| Walk::over(ts, &Numbered, rename).term(t);
    let digests: Vec<(TmId, TreeDigest)> = m.terms().map(|t| (t, walk.term(t))).collect();
    let doubled = |n: usize| (0..n).fold(leaf, |t, _| ts.add(Tm::App(t, t)));
    let ext = toy(ext);
    let fields = |fs: &[(Name, TmId)]| ts.fields(fs);
    let first: &Renaming<'_> = &|name| match name {
    let forms = [
    let four = ["data ℕ", "data S", "record R", "definition f"];
    let g = Globals::on(antt_terms::StackBudget::UNLIMITED);
    let g = Globals::on(antt_terms::StackBudget::UNLIMITED);
    let g = Globals::on(antt_terms::StackBudget::UNLIMITED);
    let g = Globals::on(antt_terms::StackBudget::UNLIMITED);
    let g = Globals::on(antt_terms::StackBudget::UNLIMITED);
    let g = Globals::on(antt_terms::StackBudget::UNLIMITED);
    let levels = [
    let levels = [Level::constant(1), Level::param(LevelParam(0), 2)].map(|l| ts.level(l));
    let ls = ts.level_args(&levels);
    let mut all = BTreeMap::new();
    let mut forms = BTreeSet::new();
    let mut forms: Vec<Tm> = Vec::new();
    let mut lists: Vec<LevelArgs> = levels.iter().map(|&l| ts.level_args(&[l])).collect();
    let mut m = Parts::default();
    let mut make = Copier::sharing_nothing(ts);
    let mut met: BTreeMap<TreeDigest, usize> = BTreeMap::new();
    let mut met: Map<TreeDigest, u32> = Map::new();
    let mut n = 0;
    let mut record = Parts::default();
    let mut sizes = Map::new();
    let mut terms = one_of_each_form(ts);
    let mut terms = one_of_each_form(ts);
    let mut todo = vec![root];
    let mut todo = vec![Todo::Node(root)];
    let mut trees = Walk::over(source.ts, source.names, source.rename);
    let mut walk = Walk::new(g, &unrenamed);
    let mut walk = Walk::new(g, rename);
    let mut walk = Walk::over(ts, &Numbered, &unrenamed);
    let mut walk = Walk::over(ts, &Numbered, &unrenamed);
    let mut walk = Walk::over(ts, &Numbered, &unrenamed);
    let named = |x: Name| {
    let none = ts.level_args(&[]);
    let none = ts.level_args(&[]);
    let one_name: &Renaming<'_> = &|_| Cow::Borrowed("one");
    let other = ts.add(Tm::Var(Ix(99)));
    let ports = ["port/cubical", "port/collections", "port/seplogic"].map(|tree| {
    let project = Project::read(&antt().join(tree).join(PROJECT_FILE)).expect("a project file");
    let run = |kids: &[TmId]| ts.args(kids);
    let run = |kids: &[TmId]| ts.args(kids);
    let second: &Renaming<'_> = &|name| match name {
    let small = doubled(10);
    let sort = |data, sort| SortRef {
    let source = Source {
    let spread = Copier::sharing_nothing(ts).copy(small);
    let src = src.to_string();
    let started = std::time::Instant::now();
    let terms: Vec<TmId> = forms.into_iter().map(|form| ts.add(form)).collect();
    let ts = g.terms();
    let ts = g.terms();
    let ts = g.terms();
    let ts = g.terms();
    let ts = g.terms();
    let ts = g.terms();
    let ts = g.terms();
    let verdict = Verdict::of_file(&[], None, &checked.modules);
    let x = ts.name("x");
    levels: Map<Vec<LevelId>, LevelArgs>,
    m.in_order(|part| match part {
    n
    NativeRegistry::new(&TOYS).get(name).expect("registered").0
    nodes: Map<Tm, TmId>,
    of_them_without_a_body: usize,
    out.push(255);
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
    println!(
    println!("lib: {lib:?}");
    println!("the accept fixtures (each session's prelude counted anew): {fixtures:?}");
    record_declarations: usize,
    Sha256::digest(&bytes)
    shared: Option<Shared>,
    source: Source<'_>,
    std::array::from_fn(|i| ts.add(Tm::Var(Ix(i as u32))))
    terms.push(ts.add(Tm::Sys(ts.args(&[&terms[..], &terms[..]].concat()))));
    Tm::Lit(ts.lit(Lit { ext, bytes }).0)
    ts.for_each_reachable(&[root], |_, _| n += 1);
    ts: &'a Terms,
    walk.term(deep);
    walk.term(doubled(200));
    while let Some(&t) = todo.last() {
    while let Some(d) = dirs.pop() {
    while let Some(next) = todo.pop() {
    write(&mut m);
    write: impl FnOnce(&mut Parts),
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    };
    };
    };
    };
    };
    };
  loop : (i : 𝕀) → S [ i = 0 ↦ pt | i = 1 ↦ pt ]
  one : A
  pt : S
  suc : ℕ → ℕ
  two : A
  zero : ℕ
";
#[derive(Debug)]
#[derive(Default)]
#[derive(Default, Debug)]
#[ignore = "a minute or more: devloop.sh runs it without --landing"]
#[ignore = "it elaborates the ported libraries"]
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
) -> Digest {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! of them.
//! The writers of `tree.rs` held to the items' content hashes (`antt_text::digest`), and its digests to what the module says
/// (Holes allowed, so that the fixtures with holes give definitions without a body, as those with axioms do.)
/// `definition f` with the kernel's name for `f`, an item of a text that [`session`] checks.
/// A term a million binders deep, on a test's small stack; and one of over 2²⁰⁰ nodes as a tree that is 201
/// an encoder reads one node at a time. (A form added to the kernel stops [`Copier::make`] from
/// An extension that only has a name, for literals to belong to.
/// and of how many the first copy, and the second, has another number of nodes than the original.
/// antt's own directory.
/// children exchanged. No two of all these have one digest.
/// compiling: add it there, here, and to the tags that the tests below expect.)
/// declaration's its first sort's).
/// Each alone, and all under one root twice over, so that each is also met as a back-reference. A form
/// each node's record where it is first reached, its children's streams at their places in it; a tree
/// Every `.antt` file under `dir`, sorted.
/// Every root of every item of `g` whose tree is not too large is copied so that nothing is shared and
/// Fails unless each of `terms`, read as the kernel reads it, hashes to the kernel's public hash of a
/// Fails, naming the two, if two of `terms` have one digest, or if one is not written as the kernel
/// hashes it.
/// holes.
/// How many nodes of the arena the term at `root` reaches.
/// How many nodes the term at `root` has as a tree (at most `u64::MAX`); `known` keeps each node's answer.
/// It moves none of the other three's. A change of binders' names alone, or a declaration put before
/// keeps by content.)
/// Makes nodes in an arena, sharing nothing, or all that can be shared: then equal nodes (binders'
/// met again as tag 0 and the ordinal of its first occurrence. `forms` takes the tags written.
/// names and all) are made once.
/// Names for references to items that do not exist: by number.
/// nodes of the arena. A small one of that shape has the digest of its copy that shares nothing.
/// Of each form: the term, the term with each child in turn replaced, and with each two neighboring
/// One term of each form, its children different variables. They are not well typed, and need not be:
/// reference, a field's name, a literal), in how many children it has, or in how they are nested.
/// SHA-256 of the message `write` writes, with each root's stream at its place: the content hash, if
/// so that all is: the three have one tree digest and one content hash. Gives how many were copied,
/// term. Gives the tags of the forms in them.
/// Terms that differ in what a form carries besides children (an index, a level, a list of levels, a
/// that no text of the tests above holds is held to the kernel here alone.
/// The digest of every item that `g` holds, by its kind and name (a definition's as renamed, a data
/// The kernel's stream of the term at `root` and its closing byte (`docs/export-format.md`, section 2):
/// the message and the records are the kernel's.
/// The same over the three ported libraries, side by side, and [`copied_both_ways`] over them.
/// The tags of all the forms there are.
/// The variables of indices 0 to N − 1, each a node of its own.
/// them all, moves none at all.
/// This fails if a byte of a node's record or of an item's message is not the kernel's.
/// What a [`Copier`] that shares has made, by content. (Levels, names and literals the arena itself
/// What has been held to the content hashes.
/// What one session holds of the first library of the project file in `tree`, admitted in full.
/// What the session holds, if the text was read to its end and each declaration was admitted, is an axiom or has
/// What the session of a text alone holds.
abbrev f {ℓ} : (A : Type ℓ) → A → A → A
const TEXT: &str = "\
data S : Type 0 where
data ℕ : Type 0 where
f A x y = x
fn a_binders_name_does_not_move_the_digest() {
fn a_child_replaced_or_two_exchanged_move_the_digest() {
fn a_term_of_every_form_is_written_as_the_kernel_hashes_it() {
fn all_differ(ts: &Terms, terms: &[TmId]) {
fn antt() -> PathBuf {
fn as_the_kernel(
fn copied_both_ways(whose: &str, g: &Globals) -> (usize, usize, usize) {
fn depth_costs_no_stack_and_sharing_no_time() {
fn every_item_of_the_accept_fixtures_and_of_lib_is_written_as_the_kernel_hashes_it() {
fn every_tag() -> impl Iterator<Item = u8> {
fn held_to_the_kernel(ts: &Terms, terms: &[TmId]) -> BTreeSet<u8> {
fn however_a_term_of_lib_shares_its_subterms_its_digest_is_the_same() {
fn items(g: &Globals, rename: &Renaming<'_>) -> BTreeMap<String, TreeDigest> {
fn library(tree: &str, stack: StackBudget) -> Globals {
fn literal(ts: &Terms, ext: &str, bytes: &[u8]) -> Tm {
fn nodes(ts: &Terms, root: TmId) -> u64 {
fn one_of_each_form(ts: &Terms) -> Vec<TmId> {
fn one_thing_changed_in_a_declaration_moves_its_digest_and_no_other() {
fn options(stack: StackBudget) -> CheckOptions {
fn session(src: &str) -> Globals {
fn stream(source: Source<'_>, root: TmId, out: &mut Vec<u8>, forms: &mut BTreeSet<u8>) {
fn taken_whole(checked: Checked, whose: &str) -> Globals {
fn texts_under(dir: &Path) -> Vec<PathBuf> {
fn the_ported_libraries_are_written_as_the_kernel_hashes_them_and_sharing_does_not_count() {
fn the_renaming_is_of_definitions_and_of_nothing_else() {
fn toy(name: &str) -> ExtIx {
fn tree_size(ts: &Terms, root: TmId, known: &mut Map<TmId, u64>) -> u64 {
fn vars<const N: usize>(ts: &Terms) -> [TmId; N] {
fn what_a_form_carries_moves_the_digest() {
fn whole(item: &str) -> String {
impl NativeExtension for Toy {
impl Pinned {
impl RefNames for Numbered {
impl<'a> Copier<'a> {
record R {ℓ} (A : Type ℓ) : Type ℓ where
static TOYS: [ExtensionRef; 2] = [&Toy("one"), &Toy("two")];
struct Copier<'a> {
struct Numbered;
struct Pinned {
struct Shared {
struct Toy(&'static str);
use antt_terms::level::LevelParam;
use antt_terms::native::{ExtIx, ExtensionRef, NativeExtension, NativeRegistry};
use antt_terms::StackBudget;
use antt_terms::syntax::{
use antt_text::digest::hash_term;
use antt_text::digest::Hashed as _;
use crate::project::{PROJECT_FILE, Project};
use crate::session::{
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::sync::Arc;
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
};
};
