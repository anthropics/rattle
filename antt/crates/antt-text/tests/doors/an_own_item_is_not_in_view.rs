





































































                        after_a_mention(g.terms(), two, constant, names, then)
                        mentioning(ts, universe(ts, zero()), named(ts, later), then)
                    "{what}: D stands first and is to be refused, so the load is to install nothing"
                    "{what}: the twin: both items were admitted, so the load installs both"
                    (two, g.add_data(&e).expect("E"))
                    .add(&mut g)
                    .unwrap_or_else(twin_refused);
                    family_with(g, "D", two, place, |then| {
                    family_with(g, "D", two, place, |then| {
                    installed, 0,
                    installed, 2,
                    let e = family(g, "E", two, &|_, as_it_is| as_it_is);
                    let names = (of, if alone { earlier } else { of });
                    let of = whose.of(g.next_data_id(), earlier);
                    let ts = g.terms();
                    let two = two(g);
                    record("D", mention, two_ty)
                    record("D", two_ty, mention)
                    verdict.unwrap_or_else(twin_refused);
                    })
                    })
                "a load of one item installs it exactly when it was admitted; {road:?}"
                &format!("a later {second:?} at {place:?}"),
                &format!("the declaration's own {constant:?}, beside {beside}, at {place:?}"),
                &format!("{first:?} that holds a later {second:?}"),
                (first, second),
                (Kind::Data, second),
                (two, ItemRef::Def(e.expect("E")))
                (two, ItemRef::Record(e))
                );
                );
                ..constant("c")
                ..empty_record(name)
                assert_eq!(
                assert_eq!(
                body: held,
                continue; // (its mention has no other name)
                doms: vec![("y".into(), own_sort_or_two(g, two, whose))],
                e.add(g).expect("E");
                earlier
                false => l(g).prepare(g),
                fields: vec![("f".into(), held)],
                fields: vec![r],
                for verdict in verdicts {
                indices,
                indices: vec![],
                installed,
                Item::Record(if in_the_parameter {
                kind,
                kind.holding(g.terms(), "D", held)
                l(&g).add(&mut g).unwrap_or_else(twin_refused);
                let ([of_l, of_d], installed) = load(&mut g, by, items, [1, 0]);
                let (type0, two_ty) = (universe(ts, zero()), two_ty(ts, two));
                let (verdicts, installed) = load(&mut g, by, items, [0, 1]);
                let e = g.add_definition("E", &[], universe(ts, zero()), two_ty(ts, two));
                let e = g.add_record(&record("E", two_ty, two_ty)).expect("E");
                let e = kind.holding(g.terms(), "E", two_ty(g.terms(), two));
                let earlier = kind.next(g);
                let former = arrow(ts, two_ty, universe(ts, zero()));
                let held = named(g.terms(), whose.of(kind.next(g), earlier));
                let it = named(ts, whose.of(Kind::Definition.next(g), earlier));
                let it = named(ts, whose.of(Kind::Record.next(g), earlier));
                let items = in_order(&mut g, false, next);
                let items = in_order(&mut g, false, next);
                let items = in_order(&mut g, true, later);
                let items = in_order(&mut g, true, later);
                let mention = mentioning(ts, former, it, two_ty);
                let ts = g.terms();
                let ts = g.terms();
                let ts = g.terms();
                let two = two(g);
                let two = two(g);
                let two = two(g);
                let two_ty = two_ty(g.terms(), two);
                let two_ty = two_ty(ts, two);
                loaded(&mut g, items)
                loaded(&mut g, items).unwrap_or_else(twin_refused);
                name,
                name: "r".into(),
                name: name.into(),
                of_d
                of_l.unwrap_or_else(|e| panic!("{what}: L, which names only Two, is refused: {e}"));
                PreparedItem::Def(g.prepare_assumed_definition(name, &[], ty))
                PreparedItem::Def(g.prepare_definition(name, &[], ty, body))
                sort: 0,
                true => write(g, two, named).prepare(g),
                ty: universe(ts, zero()),
                usize::from(verdict.is_ok()),
                write(&g, two, next)
                write(type0, two_ty, &|then| mentioning(ts, type0, it, then))
                |g, &(two, earlier), whose| {
                |g, _, later| first.holding(g.terms(), "D", named(g.terms(), later)),
                |g, two, later| {
                |g| {
                }
                } else {
                })
                },
                },
                },
            "ap",
            "{kind:?}: the item got another id than these tests write as its own"
            "{what}: the twin was admitted, yet no D is installed"
            &format!("a definition mentioned in its own {place}"),
            &format!("a record mentioned in the type of its own {place}"),
            &format!("{kind:?}: an item that holds itself"),
            (former, sort(ts, of, &[], &[]))
            (sort(ts, beside, &[], &[a, a]), at_0)
            (two_ty, apps(ts, elim, &run))
            );
            );
            );
            );
            ..empty_record(name)
            // (`L` is listed, and not checked when `D` is)
            // (there is no later item yet: the id names nothing at all)
            a_later_name_is_refused(
            a_later_name_is_refused(
            apps(ts, var(ts, 1), &[in_a_face(External::ArgumentOfAField)]),
            assert_eq!(
            assert_eq!(l_is, named, "{what}: L got another id than D names");
            assert_names_nothing(&mut g, later, &what);
            body: after(two),
            body: two,
            By::Fresh => checking.worker(StackBudget::UNLIMITED).check(item).verdict,
            By::Worker => worker.check(item).verdict,
            ErrorKind::UnknownData,
            ErrorKind::UnknownDefinition,
            fields: vec![("f".into(), field)],
            g.name_taken("D"),
            if alone && constant == Constant::Sort {
            item.prepare(&mut g).item(),
            Item::Assumed { name, ty } => g.add_assumed_definition(name, &[], ty).map(drop),
            Item::Assumed { name, ty } => {
            Item::Data(_) => Kind::Data,
            Item::Data(data(vec![named("D", vec![]), named("F", over)], vec![]))
            Item::Data(plain("D", vec![c]))
            Item::Data(plain("D", vec![taking("c", to_empty)]))
            Item::Data(sig) => g.add_data(&sig).map(drop),
            Item::Data(sig) => PreparedItem::Data(g.prepare_data(sig)),
            Item::Def { .. } | Item::Assumed { .. } => Kind::Definition,
            Item::Def { name, ty, body } => g.add_definition(name, &[], ty, body).map(drop),
            Item::Def { name, ty, body } => {
            Item::Record(_) => Kind::Record,
            Item::Record(sig) => g.add_record(&sig).map(drop),
            Item::Record(sig) => PreparedItem::Record(g.prepare_record(&sig)),
            items
            its_own_name_is_refused(
            kind.unknown(),
            Kind::Data => Item::Data(plain(name, vec![taking("c", held)])),
            Kind::Data => ItemRef::Data(g.next_data_id()),
            Kind::Data | Kind::Record => ErrorKind::UnknownData,
            Kind::Definition => ErrorKind::UnknownDefinition,
            Kind::Definition => Item::Def {
            Kind::Definition => ItemRef::Def(DefId(id(g.defs().len()))),
            Kind::Record => Item::Record(RecordSig {
            Kind::Record => ItemRef::Record(RecordId(id(g.records().len()))),
            let ([verdict], installed) = load(g, by, [prepared], [0]);
            let at_0 = apps(ts, lp, &[a, ts.add(Tm::I0)]);
            let c = ConSig {
            let elim = ts.add(Tm::Elim(SortRef { data: of, sort: 0 }, into_type_0));
            let empty = sort(ts, empty, &[], &[]);
            let former = arrow(ts, two_ty, arrow(ts, two_ty, universe(ts, zero())));
            let into_type_0 = levels(ts, &[zero()]);
            let items = [prepare(d_first), prepare(!d_first)];
            let l_is = items[usize::from(d_first)].item();
            let line = on_j(a);
            let lp = ts.add(Tm::PathCon(ConRef { data: of, con: 2 }, levels(ts, &[])));
            let methods = [a, on_mk, line, line, on_ap, line, on_ln, line, line];
            let motive = lam("i", lam("x", two_ty));
            let mut prepare = |is_d: bool| match is_d {
            let named = |name: &str, indices| SortSig {
            let on_ap = lam("r", lam("h", on_j(apps(ts, var(ts, 1), &[a]))));
            let on_j = |body| ts.add(Tm::ExtLam(ts.name("j"), body));
            let on_ln = lam("e", line);
            let on_mk = lam("e", lam("r", lam("h", a)));
            let over = vec![("x".into(), own_sort_or_two(g, two, whose))];
            let prepared = item.prepare(g);
            let prepared = item.prepare(g);
            let pt = point(ts, beside, 0, &[]);
            let r = FieldSig::Rec {
            let run = [&[a, motive], &methods[..], &[a, pt]].concat();
            let to_empty = arrow(ts, own_sort_or_two(g, two, whose), empty);
            let ts = g.terms();
            loaded(g, [prepared])
            name: "D",
            name: "D",
            name: "D",
            next
            next,
            params: vec![("p".into(), parameter)],
            Road::InOrder => {
            Road::InOrder => {
            Road::InOrder | Road::Load(_) => &[first, second][..],
            Road::Load(by) => {
            Road::Load(by) => {
            Road::OneShot => &[first][..],
            Road::OneShot => write(&g, two, later).add(&mut g),
            Road::OneShot => {
            the_one_after(next)
            ty: after(type0),
            ty: after(type0),
            ty: type0,
            verdict
            Whose::Earlier => earlier,
            Whose::Own => own,
            |g, &(two, earlier), whose| {
            |g, &(two, earlier), whose| {
            |g, &earlier, whose| {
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
            }),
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
        "data D : Type 0, F : (x : D) → Type 0",
        "data D = c (e : D → Empty)",
        "data D = c (r : (y : D) → D)",
        &format!("{what}: Z, which holds {id:?}"),
        ("body", |type0, two, after| Item::Def {
        ("type", |type0, two, after| Item::Def {
        ("type, with no body", |type0, _, after| Item::Assumed {
        )
        );
        );
        );
        );
        );
        *next = the_one_after(*next);
        ..at_a(name)
        ..at_j_0(
        ..constant("mk")
        ..constant(name)
        ..constant(name)
        ..data(sorts, cons)
        ..on_j("ln", ends.to_vec())
        ap,
        assert!(
        assert_eq!(
        assert_eq!(held(&g), before, "{what}: refused, yet the session changed");
        assert_eq!(held(&g), before, "{what}: refused, yet the session changed");
        assert_ids_after_a_refusal(&g, ids, &[of_kind], &what);
        assert_ids_after_a_refusal(&g, ids, prepared, &what);
        assert_names_nothing(&mut g, own, &what);
        assert_names_nothing(&mut g, own, &what);
        assert_refused(submit(&mut g, road, item), kind, &what);
        assert_refused(verdict, second.unknown(), &what);
        at_a("pt"),
        at_j_0("cm", composite),
        at_j_0("fc", ts.add(Tm::FCoe(i0, i1, along, pt))),
        at_j_0("sq", point(ts, own, 1, &mk_a)),
        at_j_0("vl", apps(ts, ln_p, &ln_p_a_j)),
        body: TmId,
        boundary,
        Constant::Eliminator => {
        Constant::PathConstructor => {
        Constant::PointConstructor => (sort(ts, beside, &[], &[a, a]), point(ts, of, 0, &[])),
        Constant::Sort => {
        constructors: constructors.map(|name| g.cons_named(name).len()),
        dims: vec!["j".into()],
        doms: vec![("y".into(), domain)],
        Err(e) => assert_eq!(e.kind, kind, "{what}: {}", e.words()),
        ErrorKind::UnknownData,
        ErrorKind::UnknownData,
        ErrorKind::UnknownData,
        false => as_it_is,
        fields: vec![e],
        fields: vec![external_field(two_ty)],
        fields: vec![external_field(ty(Place::ExternalField)), r],
        fields: vec![into_the_sort(two_ty, a)],
        for (alone, beside) in [(false, "its own other names"), (true, "E's names")] {
        for second in KINDS {
        for second in KINDS {
        if !matches!(road, Road::OneShot) {
        in_a_face(External::ArgumentOfAPathConstructor),
        indices: vec![("i".into(), ty(Place::IndexTelescope))],
        indices: vec![index],
        ItemRef::Data(_) => Kind::Data,
        ItemRef::Data(data) => Tm::DataTy(SortRef { data, sort: 0 }, none),
        ItemRef::Data(x) => ItemRef::Data(DataId(x.0 + 1)),
        ItemRef::Def(_) => Kind::Definition,
        ItemRef::Def(d) => ItemRef::Def(DefId(d.0 + 1)),
        ItemRef::Def(d) => Tm::Def(d, none),
        ItemRef::Record(_) => Kind::Record,
        ItemRef::Record(r) => ItemRef::Record(RecordId(r.0 + 1)),
        ItemRef::Record(r) => Tm::RecordTy(r, none),
        items: g.item_refs().collect(),
        its_own_name_is_refused(
        its_own_name_is_refused(
        its_own_name_is_refused(
        kind.unknown(),
        let (before, ids) = (held(&g), next_ids(&g));
        let (before, ids) = (held(&g), next_ids(&g));
        let (own, next) = (first.next(&g), second.next(&g));
        let id = |items: usize| u32::try_from(items).expect("few items");
        let in_order = |g: &mut Globals, d_first: bool, named: ItemRef| {
        let item = items[k].take().expect("each position once");
        let item = kind.holding(g.terms(), "D", two_ty(g.terms(), two));
        let item = write(&g, &s, Whose::Own);
        let l = |g: &Globals| second.holding(g.terms(), "L", two_ty(g.terms(), two));
        let later = if first == second {
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let next = &mut expected[KINDS.iter().position(|&k| k == kind).expect("a kind")];
        let next = kind.next(&g);
        let next = second.next(&g);
        let of_kind = item.kind();
        let own = of_kind.next(&g);
        let prepared = match road {
        let s = session(&mut g);
        let twin = write(&g, &s, Whose::Earlier);
        let twin_refused = |e: Error| panic!("{what}: the twin is refused: {e}");
        let two = two(&mut g);
        let two = two(&mut g);
        let verdict = match road {
        let what = format!("{what}, by {road:?}");
        let what = format!("{what}, by {road:?}");
        ln,
        load_in_flight: g.load_in_flight(),
        match by {
        match road {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        match self {
        mk,
        name: "e".into(),
        name: "e".into(),
        name: "r".into(),
        name: &'static str,
        name: &'static str,
        name: name.into(),
        names_taken: ["D", "F", "L"].map(|name| g.name_taken(name)),
        no_constant_of_the_declaration_at(place, ErrorKind::InvalidSignature);
        Ok(()) => panic!("ADMITTED: {what}"),
        on_j("lp", ends.to_vec()),
        params: vec![("p".into(), ty(Place::Parameter))],
        RecordSig {
        Road::InOrder => {
        Road::Load(by) => {
        Road::OneShot => item.add(g),
        sort: 0,
        submit(&mut g, road, twin).unwrap_or_else(|e| panic!("{what}: the twin is refused: {e}"));
        target_indices: vec![a],
        target_indices: vec![tm(Place::TargetIndex)],
        true => mention(as_it_is),
        two_and_empty,
        two_and_empty,
        two_and_empty,
        ty,
        ty,
        ty: TmId,
        ty: TmId,
        var(ts, 0),
        var(ts, 1),
        z.add(g),
        |g, &(two, _), whose| {
        |g, &(two, _), whose| {
        |g, &(two, empty), whose| {
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
        }),
        }),
        }),
        },
        },
        },
        };
        };
        };
        };
    (first, second): (Kind, Kind),
    (of, beside): (DataId, DataId),
    (two(g), g.add_data(&plain("Empty", vec![])).expect("Empty"))
    (verdicts, g.finish_checking(checking))
    );
    );
    );
    );
    // (a face's context is the parameter, the fields and `j`: `p, r, j` in `ap`, else `p, j`)
    // (under the line's `z` the context is `p, j, z`)
    /// `add_definition`, `add_assumed_definition`, `add_data`, `add_record`.
    /// `D`, from `Type 0`, `Two`, and what puts the mention before a term.
    /// `name : ty`, with no body. Its type is checked as a definition's is.
    /// `name : Type 0 = held`, `data name : Type 0 = c (e : held)`, with `e` an EXTERNAL field, or
    /// `prepare_…`, `begin_checking`, a check of each item, `finish_checking`.
    /// `prepare_…`, then a load that is checked in order ([`loaded`]).
    /// `record name (p : parameter) : Type 0 {f : field}`.
    /// `record name : Type 0 {f : held}`.
    /// `Worker::check`, with one worker for the whole load.
    /// A new worker for each item.
    /// An item of this kind that is a type in `Type 0` and holds the closed type `held`:
    /// and holds an item.
    /// B1: an argument of a recursive field.
    /// B2: the argument at an external field of an earlier point constructor.
    /// B3: the same of an earlier path constructor.
    /// B5: an index of the sort at which a face is composed.
    /// B6: an index of the line along which a face is coerced.
    /// first: an id is in view if it was issued before the item was prepared (`published::Bound`)
    /// How many constructors bear each name that a case gives a constructor.
    /// How the kernel refuses an id of this kind that names nothing in view. The scope pass answers
    /// That of an item installed before.
    /// The id of every installed item.
    /// The id that the next item of this kind gets, in a session where nothing is prepared.
    /// The item's own: the id that it is about to get.
    /// Whether each name that a case gives an item is taken: `D`, `F`, `L`.
    ];
    ];
    ];
    ArgumentOfAField,
    ArgumentOfAPathConstructor,
    ArgumentOfAPointConstructor,
    assert_eq!(next_ids(g), expected, "{what}: the ids issued next");
    assert_refused(
    Assumed {
    by: By,
    ConSig {
    constant: Constant,
    Constant::Eliminator,
    Constant::PathConstructor,
    Constant::PointConstructor,
    Constant::Sort,
    constructors: [usize; 10],
    Data(DataSig),
    Data,
    DataSig {
    Def {
    Definition,
    drop(worker);
    Earlier,
    Eliminator,
    ExternalField,
    fn add(self, g: &mut Globals) -> Result<(), Error> {
    fn holding(self, ts: &Terms, name: &'static str, held: TmId) -> Item {
    fn kind(&self) -> Kind {
    fn next(self, g: &Globals) -> ItemRef {
    fn of<T>(self, own: T, earlier: T) -> T {
    fn prepare(self, g: &mut Globals) -> PreparedItem {
    fn record(name: &str, parameter: TmId, field: TmId) -> RecordSig {
    fn unknown(self) -> ErrorKind {
    for &kind in prepared {
    for (place, in_the_parameter) in [("parameter", true), ("field", false)] {
    for (place, write) in places {
    for constant in CONSTANTS {
    for first in KINDS {
    for kind in KINDS {
    for kind in KINDS {
    for place in IN_THE_FACES {
    for place in OUTSIDE_THE_FACES.into_iter().chain(IN_THE_FACES) {
    for road in ROADS {
    for road in ROADS {
    Fresh,
    g: &Globals,
    g: &mut Globals,
    Held {
    InAFace(External),
    IndexOfACoercion,
    IndexOfAComposite,
    IndexTelescope,
    InfinitaryDomain,
    InOrder,
    InstanceIndex,
    Item::Data(family(g, name, two, &|at, as_it_is| match at == place {
    items: [PreparedItem; N],
    items: Vec<ItemRef>,
    its_own_name_is_refused(
    its_own_name_is_refused(
    its_own_name_is_refused(
    kind: ErrorKind,
    KINDS.map(|kind| kind.next(g))
    let (i0, i1) = (ts.add(Tm::I0), ts.add(Tm::I1));
    let (its_type, it) = match constant {
    let (ts, own) = (g.terms(), g.next_data_id());
    let (two_ty, a) = (two_ty(ts, two), point(ts, two, 0, &[]));
    let (two_ty, a) = (two_ty(ts, two), point(ts, two, 0, &[]));
    let along = [var(ts, 2), in_a_face(External::IndexOfACoercion)];
    let along = ts.add(Tm::Bind(ts.name("z"), sort(ts, own, &[], &along)));
    let always_pt = ts.add(Tm::Lam(ts.name("y"), pt));
    let ap = ConSig {
    let at_a = |name: &str| ConSig {
    let at_j_0 = |name: &str, face| on_j(name, vec![(at_end(ts, 0, Tm::I0), face)]);
    let checking = g.begin_checking(&items.iter().collect::<Vec<_>>());
    let composed_at = [var(ts, 1), in_a_face(External::IndexOfAComposite)];
    let composed_at = sort(ts, own, &[], &composed_at);
    let composite = ts.add(Tm::HCom(ts.args(&[i0, i1, composed_at, pt])));
    let cons = vec![
    let constructors = ["c", "pt", "mk", "lp", "sq", "ap", "cm", "ln", "vl", "fc"];
    let e = FieldSig::Ext {
    let ends = [Tm::I0, Tm::I1].map(|end| (at_end(ts, 0, end), pt));
    let external_field = |ty| FieldSig::Ext {
    let in_a_face = |external| put(Place::InAFace(external), a);
    let into_the_sort = |domain, index| FieldSig::Rec {
    let kind = match id {
    let lam = |x: &str, body| ts.add(Tm::Lam(ts.name(x), body));
    let ln = ConSig {
    let ln_p = ts.add(Tm::PathCon(ConRef { data: own, con: 6 }, levels(ts, &[])));
    let ln_p_a_j = [
    let mk = ConSig {
    let mk_a = [in_a_face(External::ArgumentOfAPointConstructor), always_pt];
    let mut expected = before;
    let mut items = items.map(Some);
    let mut worker = checking.worker(StackBudget::UNLIMITED);
    let none = levels(ts, &[]);
    let on_j = |name: &str, boundary| ConSig {
    let places: [(&str, Write); 3] = [
    let pt = point(ts, own, 0, &[]);
    let r = into_the_sort(ty(Place::InfinitaryDomain), tm(Place::InstanceIndex));
    let sorts = vec![SortSig {
    let tm = |place| put(place, a);
    let ty = |place| put(place, two_ty);
    let verdicts = order.map(|k| {
    let z = Kind::Definition.holding(g.terms(), "Z", named(g.terms(), id));
    Load(By),
    load_in_flight: bool,
    match item {
    match road {
    match verdict {
    mention: impl Fn(TmId) -> TmId,
    mentioning(ts, its_type, it, then)
    name: &str,
    names_taken: [bool; 3],
    no_constant_of_the_declaration_at(Place::ExternalField, ErrorKind::UnknownData);
    no_constant_of_the_declaration_at(Place::IndexTelescope, ErrorKind::UnknownData);
    no_constant_of_the_declaration_at(Place::InfinitaryDomain, ErrorKind::UnknownData);
    no_constant_of_the_declaration_at(Place::InstanceIndex, ErrorKind::UnknownData);
    no_constant_of_the_declaration_at(Place::Parameter, ErrorKind::UnknownData);
    no_constant_of_the_declaration_at(Place::TargetIndex, ErrorKind::UnknownData);
    OneShot,
    order: [usize; N],
    Own,
    Parameter,
    PathConstructor,
    place: Place,
    Place::ExternalField,
    Place::InAFace(External::ArgumentOfAField),
    Place::InAFace(External::ArgumentOfAPathConstructor),
    Place::InAFace(External::ArgumentOfAPointConstructor),
    Place::InAFace(External::IndexOfACoercion),
    Place::InAFace(External::IndexOfAComposite),
    Place::IndexTelescope,
    Place::InfinitaryDomain,
    Place::InstanceIndex,
    Place::Parameter,
    Place::TargetIndex,
    PointConstructor,
    Record(RecordSig),
    Record,
    Road::InOrder,
    Road::Load(By::Fresh),
    Road::Load(By::Worker),
    Road::OneShot,
    session: impl Fn(&mut Globals) -> S,
    sort(g.terms(), whose.of(g.next_data_id(), two), &[], &[])
    sort(ts, two, &[], &[])
    Sort,
    TargetIndex,
    then: TmId,
    ts.add(match item {
    ts.add(Tm::Let(ts.name("_"), its_type, it, then))
    ts.add(Tm::Pi(ts.name("_"), from, to))
    ts: &Terms,
    two: DataId,
    two: DataId,
    type Write = fn(TmId, TmId, &dyn Fn(TmId) -> TmId) -> Item;
    what: &str,
    what: &str,
    Worker,
    write: impl Fn(&Globals, &S, Whose) -> Item,
    write: impl Fn(&Globals, DataId, ItemRef) -> Item,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    }))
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
    }];
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, PartialEq, Debug)]
#[derive(Clone, Copy, PartialEq, Debug)]
#[derive(Clone, Copy, PartialEq, Debug)]
#[derive(Clone, Copy, PartialEq, Debug)]
#[derive(PartialEq, Debug)]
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
) -> ([Result<(), Error>; N], usize) {
) -> Item {
) -> TmId {
) {
) {
// ---- a data declaration: each of its constants, at each place ----
// ---- a data declaration: the cases as one would write them ----
// ---- a definition ----
// ---- a later item ----
// ---- a record ----
// ---- the roads ----
// ---- the three kinds of item, each holding one type ----
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//! (`Globals::next_data_id` announces it). These tests do that.
//! `api_refusals.rs` asks it about a definition that names itself and about a later item.
//! `data D = c (e : D)` with `e` external is admitted (`PreparedData::admit_trusted`).
//! After every refusal the session holds what it held: the same items under the same ids, and the
//! caller in Rust writes ids, and can write the id that an item is about to get
//! Every case is submitted by every [`Road`]. Admission on trust is not among them. It types
//! exception: see the last test.) The front end (`crates/antt-text`) resolves names, and refuses an
//! item's own name or a later one before the kernel is asked. So does its reader of binary files. A
//! items in view: not its own names, and not a later item's.
//! kernel finds no `Bad`. Each test names the rule that it holds: Δ1 (`docs/kernel/theory.md`,
//! Nothing else keeps `data Bad = mk (f : Bad → Empty)` out. "There is no positivity check, because
//! nothing, and its scope pass has a data declaration's own names in view on purpose, so there
//! Only a caller in Rust can put these cases to the kernel. (An item's own names in a face are the
//! refusal is about whose name it is, and not about how the case is spelled.
//! same names. The refused item's id is spent, by every road ([`assert_ids_after_a_refusal`]). Then a
//! section 8) for a definition, a row of Δ3a's S1 to S8 for a data declaration, Δ4a for a record.
//! The kernel checks an item (a definition, a data declaration or a record) with only the EARLIER
//! the same code writes it, naming an EARLIER item where the case named its own or a later one. So a
//! there is nothing to check" (`docs/kernel/theory-data.md`, 17.2): asked about `Bad → Empty`, the
//! twin is admitted, in the same session, by the same road:
///
///
///
///   ap (r : (y : Two) → name p a) [j]       : name p a   [j = 0 ↦ r a]
///   cm [j]                                  : name p a   [j = 0 ↦ hcom 0 1 (name p a) [] pt]
///   fc [j]                                  : name p a   [j = 0 ↦ fcoe 0 1 (z. name p a) pt]
///   ln (e : Two) [j]                        : name p a   [j = 0 ↦ pt | j = 1 ↦ pt]
///   lp [j]                                  : name p a   [j = 0 ↦ pt | j = 1 ↦ pt]
///   mk (e : Two) (r : (y : Two) → name p a) : name p a
///   pt                                      : name p a
///   sq [j]                                  : name p a   [j = 0 ↦ mk a (λy. pt)]
///   vl [j]                                  : name p a   [j = 0 ↦ ln p a j]
/// "Each admitted over the earlier ones" (`theory.md`, section 8): `D` holds `L`, for each pair of
/// [`family`] with `mention` of what stands at `place` written there, and all else as it is.
/// ```
/// ```
/// ```text
/// ```text
/// `c (e : Two → Empty)`.
/// `c (r : (y : Two) → D)`.
/// `cm`, `vl` and `fc`.
/// `D : Type 0 = let _ : Type 0 = D in Two`; and in its type where it has no body. The twin
/// `from → to`, both closed.
/// `item` alone, down `road`.
/// `item` as a term: a definition, the first sort of a data declaration, or a record.
/// `kind`. Each is tried twice. Once every name in the mention is `D`'s own: that would be well
/// `L` had, though in a load `L` was admitted. (By the one-shot doors there was no `L` in the case: the id
/// `let _ : its_type = it in then`: a term that mentions `it` and is `then`. All three are closed.
/// `let _ : Two → Type 0 = D in Two` for `Two`. (With `D` in view that would be well typed, in the
/// `let _ : Type 0 = L in …`. The faces are the reason for this test. They are typed under a second
/// `name (e : ty)`: a constructor of sort #0 with one external field.
/// `put` is given each place with what stands there (`Two`, or its constructor `a`), and says what
/// `record D (p : Two) : Type 0 {f : Two}`, mentioned in the parameter's type and in the field's:
/// `record D {f : D}`. The twin holds `E`, an earlier item of the same kind.
/// `then`, after a mention of the constant `constant` of the family `of`. Where the mention needs
/// `Two`, as a type.
/// A constant that a [`family`] adds.
/// A declaration that has every place, and a constant of every kind:
/// A place in a data declaration where a term stands that is judged over Σ.
/// A text can get this far, since in a face the front end does resolve the declaration's names. The
/// A way to have an item checked and installed: the doors called, in order.
/// An external term in a face, by its row in the grammar of boundary terms (17.3).
/// an id never issued is.
/// An item as a caller holds it before any call. None has a level parameter.
/// another constant of a family too, to be well typed, that one is `beside`'s:
/// are here so that the list is whole.
/// Asserts that `verdict` is a refusal of the kind `kind`.
/// Asserts that the kernel finds nothing at `id`: `Z : Type 0 = id` is refused as a term that names
/// be, and its infinitary domain is the sort, which is negative again. The twin:
/// By each road, after `Two`: the item `D`, of the kind `first`, that `write` makes with the name
/// By each road, in a session that `session` has filled: the item `D` that `write` makes with its
/// constructor.
/// data name (p : Two) : (i : Two) → Type 0
/// declaration provisionally installed" (17.2), so there every one of its constants is found. What
/// declared before.
/// Each constant of the family `D`, mentioned at `place` in `D`'s own declaration, is refused with
/// family declared before, so that the refusal is of that one constant. (With `D` in view this one
/// fixtures `reject/hits/…NotExternal` have the sort there, each time beside a recursive field,
/// follows asks more: an item left outstanding, or a load left open, would stop it.)
/// for `ln`, and `⟨j⟩ a` for each of the rest.
/// gets.
/// grammar of boundary terms has them (17.3). Its other parts are external terms, and "An external
/// has been checked by then.
/// id of its kind lies past it.
/// in the arena that it used for the first, emptied.
/// It has another id than the case had, and that one names nothing.
/// kinds. What is in view for an item is fixed when it is prepared (`published::Bound`), whatever
/// let _ : beside a a         = of.lp a 0                             in then
/// let _ : beside a a         = of.pt                                 in then
/// let _ : Two                = elim_of a (λi x. Two) m̄ a beside.pt   in then
/// let _ : Two → Two → Type 0 = of                                    in then
/// listed in that order, and how many items the load's end installed.
/// load `L` is checked FIRST, so that it is on the load's board when `D` is checked, and the load
/// mentioned in its type, `D : (let _ : Type 0 = D in Type 0) = Two`; in its body,
/// mentions `E : Type 0 = Two`.
/// more, and no more than one. The places outside the faces share the view of the tests above. They
/// names the declaration's id (`BdryScope::mentions`). Nothing stands behind that test.
/// of `L`, the item after it, is refused. `L` is a type in `Type 0`, of the kind `second`. In a
/// of a signature. The scope pass and the typing rules have one arm for a sort or an eliminator,
/// of each item that the case submitted. By every road an id is issued once: each item that was
/// one for a point constructor and one for a path constructor. The one-shot and split calls check
/// own name is refused with `kind`, and the session holds what it held. Then the twin is admitted.
/// parameter's type too: the type is `Two` by computation.) The twin mentions `E`, the same record
/// prepared and not installed, by the caller or inside a one-shot door, has spent its id, so the next
/// refuses is a test on the face's syntax, made before any face is typed: no external term in it
/// S1 to S5 and S8: a LATER item, of each kind, mentioned at each place of the family `D`:
/// S1: `· ⊢_Σ Γ_P tele`.
/// S2's `⊢_Σ Δ_σ tele`. `data D : Type 0, F : (x : D) → Type 0`: the second sort is indexed over
/// S2: `p̄ : Γ_P ⊢_Σ Δ_σ tele`.
/// S3, and the reason for it. `data D : Type 0 = c (e : D → Empty)`, the field external: the
/// S3: `p̄ : Γ_P, ext(f_{<k}) ⊢_Σ A : tp_ν`.
/// S4's `⊢_Σ Ψ tele`. `data D : Type 0 = c (r : (y : D) → D)`: the field is recursive, as it may
/// S4: `p̄ : Γ_P, ext(f_{<k}) ⊢_Σ Ψ tele`.
/// S4: `p̄ : Γ_P, ext(f_{<k}), v̄ : Ψ ⊢_Σ ē′ : Δ_τ`.
/// S5: `p̄ : Γ_P, ext(Φ) ⊢_Σ ē : Δ_σ`.
/// S7. A face may name the declaration's sort and its earlier constructors, but only where the
/// session where nothing is prepared.
/// term is a term over Σ […]". The test tries each [`External`].
/// textbook negative occurrence, from which `Empty` has an element. The twin:
/// that `D` named had not been issued, and the twin's `L` gets it.)
/// The cases are a product because the kernel's lines are. Each place has its own call in the check
/// The declaration's own first sort, or `Two`.
/// the first ("Not expressible: sorts indexed over sorts […] of the same declaration", 17.2). The
/// The id after `item`'s, of the same kind.
/// The ids that the next definition, data declaration and record get ([`KINDS`]' order), in a
/// The kind is another here, for another reason. "The kernel types the faces with the WHOLE
/// The methods `m̄` are `a` for `pt`, `λe r h. a` for `mk`, `λr h. ⟨j⟩ h a` for `ap`, `λe. ⟨j⟩ a`
/// the type of `mk`'s `r`, the `a` of `mk`'s target, and the last `a` in the face of `sq`, `ap`,
/// The verdicts of a load of `items`, checked in the order `order` (positions in `items`) and
/// then installs nothing, because it stops at the first item refused. The twin: the same two items
/// to write instead. The places are the types of `p`, of `i` and of `mk`'s `e` and `y`, the `a` in
/// twin: `F : (x : Two) → Type 0`.
/// typed if `D` were in view. Once the constant stands alone among the names of `E`, the same
/// under the session's view, a load under its own.
/// view, which has the declaration in it and so a bound of its own (`View::with_own_data`): one id
/// What a refusal does to the ids. `before` is [`next_ids`] before the case, and `prepared` the kind
/// What every case here rests on: the id that it writes as the item's own is the id that the item
/// What the three tests below have before the declaration: `Two`, and `data Empty : Type 0` with no
/// What these tests compare of a session before a case and after its refusal. (The twin that
/// which is refused on its own account. Here no field stands beside the constant.
/// Who checks the items of a load. The two part ways at a load's second item, which a worker meets
/// Whose name a case writes.
/// with `L` before `D`. The id that `D` had in the case names nothing afterward. Nor does the id that
/// With it a constant can be mentioned, well typed, wherever a term or a type stands.
/// would be ill typed, so a fault shows as another kind.) The twin's names are all `E`'s.
/// Δ1, S3 and Δ4a at their plainest: `D : Type 0 = D`, `data D = c (e : D)` with `e` external, and
/// Δ1: `· ⊢ J form` and `· ⊢ t : J` are over the table before `d`. The definition's own id,
/// Δ4a: `· ⊢_Σ Γ_P tele` and `p̄ : Γ_P ⊢_Σ Θ tele`. The type former `D` of
];
];
];
];
const CONSTANTS: [Constant; 4] = [
const IN_THE_FACES: [Place; 5] = [
const KINDS: [Kind; 3] = [Kind::Definition, Kind::Data, Kind::Record];
const OUTSIDE_THE_FACES: [Place; 6] = [
const ROADS: [Road; 4] = [
enum By {
enum Constant {
enum External {
enum Item {
enum Kind {
enum Place {
enum Road {
enum Whose {
fn a_definition_is_not_mentioned_in_its_type_or_its_body() {
fn a_field_does_not_take_the_sort_as_its_domain() {
fn a_later_name_is_refused(
fn a_record_is_not_mentioned_in_its_parameters_or_its_fields() {
fn a_sort_is_not_indexed_over_a_sort_of_its_declaration() {
fn after_a_mention(
fn an_infinitary_domain_is_not_the_sort() {
fn an_item_does_not_hold_a_later_item() {
fn an_item_does_not_hold_itself() {
fn arrow(ts: &Terms, from: TmId, to: TmId) -> TmId {
fn assert_ids_after_a_refusal(g: &Globals, before: [ItemRef; 3], prepared: &[Kind], what: &str) {
fn assert_names_nothing(g: &mut Globals, id: ItemRef, what: &str) {
fn assert_refused(verdict: Result<(), Error>, kind: ErrorKind, what: &str) {
fn family(g: &Globals, name: &str, two: DataId, put: &dyn Fn(Place, TmId) -> TmId) -> DataSig {
fn family_with(
fn held(g: &Globals) -> Held {
fn its_own_name_is_refused<S>(
fn load<const N: usize>(
fn mentioning(ts: &Terms, its_type: TmId, it: TmId, then: TmId) -> TmId {
fn named(ts: &Terms, item: ItemRef) -> TmId {
fn next_ids(g: &Globals) -> [ItemRef; 3] {
fn no_constant_of_the_declaration_at(place: Place, kind: ErrorKind) {
fn no_constant_of_the_declaration_in_a_parameters_type() {
fn no_constant_of_the_declaration_in_a_recursive_fields_index() {
fn no_constant_of_the_declaration_in_a_target_index() {
fn no_constant_of_the_declaration_in_an_external_fields_type() {
fn no_constant_of_the_declaration_in_an_external_term_in_a_face() {
fn no_constant_of_the_declaration_in_an_index_telescope() {
fn no_constant_of_the_declaration_in_an_infinitary_domain() {
fn no_later_item_at_any_place_of_a_data_declaration() {
fn own_sort_or_two(g: &Globals, two: DataId, whose: Whose) -> TmId {
fn submit(g: &mut Globals, road: Road, item: Item) -> Result<(), Error> {
fn taking(name: &str, ty: TmId) -> ConSig {
fn the_next_id_is_the_id_given() {
fn the_one_after(item: ItemRef) -> ItemRef {
fn two_and_empty(g: &mut Globals) -> (DataId, DataId) {
fn two_ty(ts: &Terms, two: DataId) -> TmId {
impl Item {
impl Kind {
impl Whose {
struct Held {
use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
use antt_terms::globals::{ItemRef, PreparedItem};
use antt_terms::record::RecordSig;
use antt_terms::syntax::{ConRef, DataId, DefId, RecordId, SortRef, Terms, Tm, TmId};
use antt_terms::{Error, ErrorKind, Globals, StackBudget};
use common::*;
use common::Words;
use crate::common;
use crate::judged::judged;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
