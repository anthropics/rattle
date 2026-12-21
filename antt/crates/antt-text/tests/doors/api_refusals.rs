








































































































































































                        "{place}, {what}: a door panicked where both should refuse with {said:?} (its words are above)"
                        "{place}, {what}: both doors should refuse with {said:?}, but {doors:?}"
                        "{place}: the door on trust panicked at the twin with {what} (its words are above)"
                        "{place}: the twin with {what} is refused on trust: {e:?}"
                        ts.add(Tm::Def(DefId(99), levels(ts, &[])))
                        ts.add(Tm::Var(unbound))
                    "a worker's check" => worker.check(item).verdict,
                    "check" => fresh().check(item).verdict,
                    "on trust" => fresh().admit_trusted(grant(), item),
                    )),
                    )),
                    )),
                    )),
                    + usize::from(g.lookup_data("N").is_some());
                    .collect();
                    .map(|item| judge(item).map_err(|e| e.kind))
                    .map_or(1, |n| n.checked_add(1).expect("below 256")),
                    _ => twins.push(placed),
                    _ => worker.admit_trusted(grant(), item),
                    assert_eq!(why, ReserveError::NoRoom, "{:?}", sized(size));
                    Class::Proof => faults.push((placed, ErrorKind::IllSorted)),
                    con: 1,
                    data: self.data,
                    Err(_) => wrong.push(format!(
                    Err(_) => wrong.push(format!(
                    ErrorKind::MetaInKernel,
                    ErrorKind::UnboundVariable,
                    ErrorKind::UnknownDefinition,
                    expected[items.len() - 1] = Err(ErrorKind::DuplicateDefinition);
                    false
                    faults.push((bare, ErrorKind::IllSorted));
                    faults.push((text, ErrorKind::IllSorted));
                    items.push(holder(&mut g, "M", "2"));
                    let bare = planted(name, move |ts| ts.add(Tm::Var(x)));
                    let name = format!("index {}, of the class {class:?}", x.0);
                    mentioning(ts, ts.add(Tm::Var(x)), class, asked)
                    Ok(doors) => wrong.push(format!(
                    Ok(doors) if doors == refused_alike(*said) => {}
                    Ok(Err(e)) => wrong.push(format!(
                    Ok(Ok(())) => {}
                    planted("a hole", |ts| ts.add(Tm::Meta(MetaId(0)))),
                    planted("definition #99", |ts| {
                    planted("the first index that is not bound", move |ts| {
                    ts.add(Tm::CofEq(ts.add(Tm::I0), ts.add(Tm::I0))),
                    twins.push(text);
                    }),
                    }),
                "installed #{i}, loaded #{j}"
                "{case}: installed"
                "{case}: late got another id than early names"
                "{what}, {name}: the twin with the last bound index"
                (
                (
                (
                ))
                ),
                ),
                ),
                ..ArenaCapacity::with_nodes(0)
                ..ArenaCapacity::with_nodes(0)
                ..ArenaCapacity::with_nodes(0)
                ..constant("b")
                ..constant("c")
                ..empty_record("R")
                .as_ref()
                .expect("the definition N");
                .map_or_else(|| will_be(&g), PreparedItem::item);
                0
                1
                [&early, &late]
                [&late, &early]
                ADMITTED
                args,
                assert_eq!(bearers, 1 + usize::from(two_constructors), "{which}");
                assert_eq!(doors(&ls), refused_alike(said), "{constant}, argument {k}");
                assert_eq!(g.finish_checking(checking), admitted, "{which}");
                assert_eq!(said, expected, "{which}");
                bytes: payload(2).into(),
                Candidate::Definition { ty, body }
                Candidate::Definition { ty: type0, body }
                ConRef {
                data: DataId(0),
                data: self.data,
                doms: vec![("y".into(), place(1, two))],
                Err(why) => {
                expected,
                ext: one,
                false => fresh().check(item).verdict,
                fields: vec![("f".into(), arrow)],
                fields: vec![r],
                g.add_data(&plain("D0", vec![constant("c0")])).expect("D0");
                g.add_record(&empty_record("R0")).expect("R0");
                g.bind_native_literals(one, nat).expect("nat binds to ℕ");
                g.prepare_data(plain("D", vec![constant("c")])),
                if !two_constructors {
                if between {
                if class != asked {
                if class == asked || (class, asked) == (Class::Term, Class::Pretype) {
                if late_first { 2 } else { 0 },
                in_a_load(install, load),
                indices: vec![("k".into(), place(0, two))],
                indices: vec![],
                indices: vec![place(2, a)],
                installed,
                interned,
                ItemRef::Data(data) => Tm::DataTy(SortRef { data, sort: 0 }, none),
                ItemRef::Def(d) => Tm::Def(d, none),
                ItemRef::Record(r) => Tm::RecordTy(r, none),
                items.push(taker(&mut g, "N", "3"));
                late.item(),
                late_is,
                let (ty, body) = (universe(ts, Level::constant(1)), universe(ts, zero()));
                let admitted = expected.iter().filter(|v| v.is_ok()).count();
                let bearers = held + g.cons_named("N").len();
                let body = ts.add(form(ts, if fault { nowhere } else { type0 }, type0));
                let body = universe(g.terms(), zero());
                let checking = g.begin_checking(&items.iter().collect::<Vec<_>>());
                let door = || on_trust_of(new, |g| form.with(g, part, twin));
                let doors = || at_both_doors(|g| form.with(g, part, fault));
                let fresh = || checking.worker(StackBudget::UNLIMITED);
                let grant = TrustedAdmission::granted_by_the_user;
                let held = usize::from(g.lookup("N").is_some())
                let mut expected = vec![Ok(()); items.len()];
                let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
                let mut items = vec![holder(&mut g, "N", "1")];
                let mut judge = |item| match door {
                let mut ls = in_bounds.clone();
                let mut said: Vec<_> = (items.into_iter().rev())
                let mut worker = checking.worker(StackBudget::UNLIMITED);
                let name = format!("index {} at a place for the class {class:?}", x.0);
                let name = format!("plain text of the class {class:?}");
                let new = || judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
                let nowhere = ts.add(Tm::Def(DefId(99), levels(ts, &[])));
                let placed = planted(name, move |ts| {
                let text = planted(name, move |ts| plain_text(ts, class));
                let ts = g.terms();
                let ts = g.terms();
                let two_constructors = (i, j) == (3, 3);
                let ty = over_two_levels(g).at(g.terms(), constant, ls);
                let type0 = universe(ts, zero());
                let which = format!("#{i}, then #{j}; between: {between}; {door}");
                let x = Ix(x as u32);
                level: Level::constant(1),
                ls[k] = bad.clone();
                match catch_unwind(AssertUnwindSafe(door)) {
                match catch_unwind(AssertUnwindSafe(doors)) {
                match class {
                n.first()
                name: "D".into(),
                name: "r".into(),
                name: "x".into(),
                name: name.into(),
                nodes,
                Ok(()) => true,
                Ok(()),
                PreparedItem::Def(g.prepare_definition("late", &[], ty, body))
                refused_alike(ErrorKind::DuplicateDefinition)
                runs,
                said.reverse();
                sort: 0,
                sort: 0,
                sort: 0,
                sort: 1,
                target_indices: vec![a],
                true => fresh().admit_trusted(TrustedAdmission::granted_by_the_user(), item),
                ts.add(Tm::PrfType(
                twin,
                ty: two_ty,
                with(place, |_, bound| Tm::Var(Ix(bound - 1))),
                || judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
                }
                }
                }
                }
                }
                }
                }
                }
                } else {
                });
                },
                };
            "[0 = 0]",
            "a system of one",
            "a system of three",
            "a system where a pretype may stand",
            "bad : {name}, the one-shot door"
            "bad : {name}: installed"
            "box, three sides",
            "box, two sides",
            "cap, three tubes",
            "coe",
            "definition #99",
            "e @ r s t",
            "elim S" => Tm::Elim(sort, args),
            "Ext (i j k), three faces",
            "Ext (i j), two faces",
            "Ext (i), one face",
            "fcoe",
            "hcom, three tubes",
            "idle"
            "ln" => Tm::PathCon(
            "nothing"
            "R" => Tm::RecordTy(self.r, args),
            "S" => Tm::DataTy(sort, args),
            "Sub",
            "T" => Tm::Def(self.t, args),
            "the first index that is not bound",
            "the first level that is not bound",
            "Type" => Tm::Type(ts.level_arg_id(args, 0)),
            "V",
            "vin",
            "vproj",
            "{}: CUBICAL has an entry that is no cubical form with parts",
            "λ i over 𝕀",
            "λ α over 𝔽",
            &[F, K],
            &[F, T, F, T, F, T],
            &[F, T],
            &[K, F, T],
            &[R, R, T, T, F, T1, F, T1, F, T1],
            &[R, R, T, T, F, T1, F, T1, F, T1],
            &[R, R, T, T, F, T1, T, F, T1, T, F, T1, T],
            &[R, R, T, T, F, T1, T, F, T1, T],
            &[R, R, T1, T],
            &[R, R, T1, T],
            &[R, T, T, T, T, T],
            &[R, T, T, T, T],
            &[R, T, T, T],
            &[T, R, R, R],
            &[T1, F1, T1],
            &[T1],
            &[T2, F2, T2, F2, T2],
            &[T3, F3, T3, F3, T3, F3, T3],
            &[TA],
            (0, []) => vec![],
            (_, [n]) => payload(
            (g, r)
            ))
            ),
            ),
            );
            );
            );
            );
            );
            ..constant("c")
            ..constant("c")
            ..constant("c")
            ..constant("c")
            ..constant("c")
            ..constant("c")
            ..constant("last")
            ..constant("last")
            ..constant("last")
            ..constant("line")
            ..constant("mk")
            ..constant("node")
            ..constant("s")
            ..constant("seg")
            ..data(vec![d], vec![c])
            ..empty_record("R")
            ..empty_record("S")
            ..plain("Two", vec![constant("a"), constant("b")])
            ..plain(name, cons)
            .admit_trusted(TrustedAdmission::granted_by_the_user(), item)
            .admit_trusted(TrustedAdmission::granted_by_the_user(), item);
            .admit_trusted(TrustedAdmission::granted_by_the_user(), item);
            .collect()
            .expect("the least size that a flag can ask for opens");
            .expect_err("refused");
            .find(|&size| match opened(sized(size)) {
            .map(|&(class, _)| plain_text(ts, class))
            .map(|_| ())
            .with_natives(both.expect("both are in the registry")),
            .with_natives(registry.select(name).expect("in the registry")),
            .worker(StackBudget::UNLIMITED)
            .worker(StackBudget::UNLIMITED)
            // (`late`, admitted and published, is not installed where `early` before it was refused)
            // (a definition `late` is `Type 0`, which is in `Type 1`; a sort or a record is in `Type 0`)
            // (a panic is one more wrong answer, and the places after it are still asked)
            ];
            _ => panic!("constructor #{con} with {} fields", fields.len()),
            a,
            a,
            a: point(ts, two, 0, &[]),
            a_box,
            a_box,
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(doors, *said, "{what}, {name}: {fault}");
            assert_eq!(doors, refused_alike(ErrorKind::IllSorted), "{what}");
            assert_eq!(verdict, due, "{case}: what the door says of early");
            at_both_doors(move |g| {
            at_both_doors(|g| {
            Body,
            Body,
            Body,
            Body,
            Body,
            Body,
            Body,
            Body,
            Body,
            Body,
            Body,
            Body,
            Body,
            Body,
            Body,
            Body,
            Body,
            body: ts.add(Tm::Lam(x, var(ts, 0))),
            boundary: vec![(at_end(ts, 0, Tm::I0), face)],
            boundary: vec![(at_end(ts, 0, Tm::I0), m(&pieces))],
            boundary: vec![(at_end(ts, 0, Tm::I0), m(&scope))],
            boundary: vec![(at_end(ts, 0, Tm::I0), pt), (at_end(ts, 0, Tm::I1), pt)],
            boundary: vec![(face, point(ts, own, 0, &[]))],
            build,
            bytes: bytes.into(),
            Candidate::Data(data(vec![d], vec![c]))
            Candidate::Data(sig)
            Candidate::Definition { ty, body }
            Candidate::Definition { ty, body }
            Candidate::Definition { ty, body }
            Candidate::Definition { ty: t, body }
            Candidate::Record(sig)
            cap,
            con: 0,
            declare(ts, &filled)
            dims: vec!["i".into()],
            dims: vec!["i".into()],
            dims: vec!["i".into()],
            dims: vec!["i".into()],
            dims: vec!["i".into()],
            Domain,
            Domain,
            doms: vec![("x".into(), sort(ts, two, &[], &[]))],
            doms: vec![("y".into(), at[4])],
            doms: vec![("y".into(), w.f_lit)],
            doms: vec![],
            door(late).unwrap_or_else(|e| panic!("{case}: late is refused: {e:?}"));
            due,
            Err(ErrorKind::IllSorted),
            ErrorKind::UnknownData,
            ErrorKind::UnknownData,
            ErrorKind::UnknownDefinition,
            ext: one,
            f: var(ts, 1),
            false => apps(ts, head, &parts[1..]),
            fields,
            fields: vec![("f".into(), at[2]), ("g".into(), at[3])],
            fields: vec![],
            fields: vec![branches("f")],
            fields: vec![branches("g")],
            fields: vec![external("x", at[3]), r, external("z", at[5])],
            fields: vec![f],
            fields: vec![FieldSig::Ext {
            fields: vec![FieldSig::Ext { name, ty }],
            fields: vec![from_two],
            fields: vec![x],
            filled[place] = ts.add(planted(ts, bound));
            first_of(g.add_data(&both).expect("A and B"), g)
            for ((what, fault), said) in &faults {
            for (between, door) in doors.iter().flat_map(|d| [(false, *d), (true, *d)]) {
            for (what, twin) in &twins {
            for (x, &class) in binders.iter().rev().enumerate() {
            for class in CLASSES {
            for k in 0..arity {
            fresh().admit_trusted(TrustedAdmission::granted_by_the_user(), item)
            fresh().check(item).verdict
            g.add_data(&d).expect("the constructor N");
            g.add_data(&n).expect("the sort N");
            g.add_definition("A", &[], ty, body).expect("A");
            g.add_definition("N", &[], ty, body)
            g.add_record(&empty_record("N")).expect("the record N");
            g.add_record(&empty_record("R")).expect("R");
            g.finish_checking(checking),
            g.set_limits(limits);
            g.terms().add(Tm::Def(d(a), levels(g.terms(), &[])))
            g.terms().add(Tm::RecordTy(r, levels(g.terms(), &ls)))
            hcom,
            i,
            i: var(ts, 0),
            if bound {
            indices: vec![("k".into(), at[2])],
            indices: vec![("n".into(), sort(g.terms(), nat.data, &[], &[]))],
            indices: vec![("x".into(), two_ty)],
            indices: vec![],
            indices: vec![],
            indices: vec![],
            indices: vec![var(ts, 3)],
            indices: vec![w.lit],
            is_cubical_with_parts(form),
            least.interned,
            least.nodes,
            least.runs,
            let (interval, type0) = (ts.add(Tm::IType), universe(ts, zero()));
            let (lit, _) = ts.lit(Lit {
            let (r, t) = (plain_text(ts, Class::Dim), plain_text(ts, Class::Term));
            let (two, a) = (sort(ts, two, &[], &[]), point(ts, two, 0, &[]));
            let (two_constructors, nothing_installed) = ((i, j) == (3, 3), i == 4);
            let (ty, body) = (sort(g.terms(), s1, &[], &[]), base(g.terms(), s1));
            let (ty, body) = (sort(ts, nat.data, &[], &[]), ts.add(Tm::Lit(lit)));
            let (ty, body) = type0_in_type1(g);
            let (ty, body) = type0_in_type1(g);
            let (ty, body) = type0_in_type1(g);
            let (ty, body) = type0_in_type1(g);
            let (type0, two) = (universe(g.terms(), zero()), sort(g.terms(), two, &[], &[]));
            let a = g.add_definition("A", &[], type0, two).expect("A");
            let arrow = ts.add(Tm::Pi(ts.name("_"), type0, type0));
            let b = ConSig {
            let before = late_first.then(|| prepare_late(&mut g));
            let body = ts.add(match late_is {
            let body = ts.add(Tm::Lam(ts.name("x"), var(ts, i)));
            let body = ts.add(written(ts, r, t));
            let both = data(sorts.into(), vec![constant("a"), b]);
            let c = ConSig {
            let case = format!("{late_is:?}, on trust: {on_trust}, late first: {late_first}");
            let checking = g.begin_checking(&order);
            let d = plain("D", vec![constant("N")]);
            let d = SortSig {
            let data = two(g);
            let door = |item| match on_trust {
            let doors = at_both_doors(with(place, *planted));
            let doors = at_both_doors(|g| along(g, Some(head), given, true));
            let due = if late_first { Ok(()) } else { Err(said) };
            let early = PreparedItem::Def(g.prepare_definition("early", &[], ty, body));
            let expected = if two_constructors || nothing_installed {
            let fresh = || checking.worker(StackBudget::UNLIMITED);
            let installed = g.finish_checking(checking);
            let late = before.unwrap_or_else(|| prepare_late(&mut g));
            let late_is = before
            let level = if matches!(late_is, ItemRef::Def(_)) {
            let line = ts.add(Tm::Bind(ts.name("z"), apps(ts, ix, &vec![a; indices])));
            let ls: Vec<Level> = ls.iter().map(|l| Level::constant(*l)).collect();
            let ls: Vec<Level> = ls.iter().map(|l| Level::constant(*l)).collect();
            let mut faults = vec![
            let mut filled = vec![universe(ts, zero()); n];
            let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
            let mut g = judged(Globals::with_limits(usual));
            let mut sig = empty_record("R");
            let mut sig = plain("D", vec![constant("c")]);
            let mut twins = Vec::new();
            let n = plain("N", vec![constant("c")]);
            let nat = naturals(g);
            let none = levels(ts, &[]);
            let nowhere = ts.add(Tm::Def(DefId(99), levels(ts, &[])));
            let order = if late_first {
            let place = format!("{}, part {part}", form.name);
            let place = |k: usize, good: TmId| if fault == Some(k) { nowhere } else { good };
            let r = FieldSig::Rec {
            let r = g.add_record(&empty_record("R")).expect("R");
            let r = RecordSig {
            let s1 = circle(g);
            let sort = SortRef {
            let sorts = ["A", "B"].map(|name| SortSig {
            let ts = g.terms();
            let ts = g.terms();
            let ts = g.terms();
            let ts = g.terms();
            let ts = g.terms();
            let ts = g.terms();
            let ts = g.terms();
            let ts = g.terms();
            let twin = on_trust_of(
            let two = sort(ts, two, &[], &[]);
            let two = two(g);
            let two = two(g);
            let two = two(g);
            let two = two(g);
            let ty = ts.add(Tm::Pi(ts.name("_"), two, two));
            let ty = universe(ts, Level::constant(level));
            let type0 = universe(ts, zero());
            let unbound = Ix(binders.len() as u32);
            let verdict = door(early).map_err(|e| e.kind);
            level: alpha(),
            level: alpha(),
            level: alpha_plus_two(),
            level: alpha_plus_two(),
            level_names: vec!["α".into()],
            level_names: vec!["α".into()],
            level_names: vec!["α".into()],
            level_names: vec!["ℓ".into()],
            levels(ts, ls),
            name,
            name: "At".into(),
            name: "D".into(),
            name: "f".into(),
            name: "Ix".into(),
            name: "r".into(),
            name: "x".into(),
            name: called.into(),
            name: name.into(),
            name: name.into(),
            None
            None
            None
            of_an_unbound_index,
            one_shot.map_err(|e| e.kind),
            opened(sized(more)).unwrap_or_else(|why| panic!("{:?}: {why}", sized(more)));
            other => unreachable!("{other}"),
            other,
            own,
            own,
            params: vec![("A".into(), universe(g.terms(), alpha()))],
            params: vec![("p".into(), at[0]), ("q".into(), at[1])],
            params: vec![("p".into(), at[0]), ("q".into(), at[1])],
            parts,
            places += 1;
            PreparedItem::Def(g.prepare_definition("bad", &[], ty, body))
            PreparedItem::Def(g.prepare_definition("N", &[], ty, body))
            pt,
            refused_alike(ErrorKind::LevelScope),
            refused_alike(ErrorKind::UnknownDefinition),
            self.name
            sig.level = bad.clone();
            sig.level = bad.clone();
            Some(PreparedItem::Data(
            Some(PreparedItem::Def(g.prepare_definition("A", &[], ty, body)))
            sort(g.terms(), d(two), &[], &[])
            sort(ts, s.own, &[alpha()], &[var(ts, 2)]),
            sort(ts, s.own, &[alpha()], &[var(ts, 2)]),
            sort(ts, s1, &[], &[]),
            sort: 0,
            sort: 0,
            sort: 0,
            sort: 0,
            SortRef {
            stands,
            Stands::Body => (type0, form),
            Stands::Domain => (ts.add(Tm::Pi(ts.name("_"), form, type0)), type0),
            Stands::Face => (type0, ts.add(Tm::LamP(form, type0))),
            target_indices: vec![a],
            target_indices: vec![a],
            target_indices: vec![universe(ts, zero())],
            target_indices: vec![var(ts, 3)],
            target_indices: vec![w.lit],
            target_indices: vec![w.zero],
            Tm::Box(ts.args(&[r, r, t, t, top(ts), t, t]))
            Tm::Cap(ts.args(&[r, r, t, t, top(ts), t]))
            Tm::Coe(r, r, line(ts, line(ts, t)), t)
            Tm::Def(DefId(0), levels(ts, &[zero()]))
            Tm::Elim(sort, levels(ts, &[zero()]))
            Tm::Ext(ts.name("i"), ts.add(Tm::ExtBody(t, t)))
            Tm::ExtApp(ts.args(&[t, line(ts, r)]))
            Tm::ExtApp(ts.args(&[x, ts.add(Tm::I0)]))
            Tm::ExtBody(t, none(ts))
            Tm::HCom(ts.args(&[r, r, t, t, top(ts), t]))
            Tm::Let(ts.name("x"), o, x, o)
            Tm::Proj(x, ts.name("f"))
            Tm::Rec(ts.fields(&[(ts.name("f"), o), (ts.name("g"), x)]))
            Tm::RecTy(ts.fields(&[(ts.name("f"), o), (ts.name("g"), x)]))
            Tm::Spec(ts.args(&[t]))
            Tm::Sys(ts.args(&[ts.add(Tm::CofTop), x]))
            true => ts.add(Tm::Spec(ts.args(&parts))),
            ts,
            ts,
            ts.add(Tm::DataTy(SortRef { data, sort: 1 }, levels(ts, &ls)))
            ts.add(Tm::FCoe(ts.add(Tm::I0), ts.add(Tm::I1), line, mk))
            ts.add(Tm::IType),
            ts.add(Tm::Pi(f, arrow, result)),
            ts.add(Tm::Pi(ts.name("_"), interval, type0))
            ts.name("i"),
            ts.name("z"),
            ts.name("z"),
            two(g);
            ty,
            ty: ts.add(Tm::Pi(x, at_n, at_n)),
            universe(ts, zero()),
            usize::from(due.is_ok()),
            with(place, |ts, _| Tm::Type(ts.level(alpha()))),
            with_indexed_face(|ts, [ix, a, mk]| hcom(ts, apps(ts, ix, &vec![a; indices]), mk));
            |_, bound| Tm::Var(Ix(bound)),
            |_, p| Tm::SubTy(p[0], p[1], p[2]),
            |_, p| Tm::V(p[0], p[1], p[2], p[3]),
            |g| ItemRef::Data(g.next_data_id()),
            |g| ItemRef::Def(DefId(g.defs().len() as u32 + 1)),
            |g| ItemRef::Record(RecordId(g.records().len() as u32)),
            |g| PreparedItem::Data(g.prepare_data(plain("late", vec![constant("c")]))),
            |g| PreparedItem::Record(g.prepare_record(&empty_record("late"))),
            |g| {
            |interned| ArenaCapacity {
            |nodes| ArenaCapacity {
            |runs| ArenaCapacity {
            |ts, _| Tm::Def(DefId(99), levels(ts, &[])),
            |ts, _| Tm::Type(ts.level(Level::param(LevelParam(1), 0))),
            |ts, p| ext(ts, 1, p),
            |ts, p| ext(ts, 2, p),
            |ts, p| ext(ts, 3, p),
            |ts, p| Tm::CLam(ts.name("α"), p[0]),
            |ts, p| Tm::Coe(p[0], p[1], line(ts, p[2]), p[3]),
            |ts, p| Tm::ExtApp(ts.args(p)),
            |ts, p| Tm::FCoe(p[0], p[1], line(ts, p[2]), p[3]),
            |ts, p| Tm::ILam(ts.name("i"), p[0]),
            |ts, p| Tm::Sys(ts.args(p)),
            |ts, p| Tm::Sys(ts.args(p)),
            |ts, p| Tm::Sys(ts.args(p)),
            |ts, p| Tm::VIn(ts.args(p)),
            |ts, p| Tm::VProj(ts.args(p)),
            |ts| {
            || judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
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
            })
            })
            })
            });
            });
            });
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
            }],
        "a faulty pair"
        "a worker's check",
        "a worker, on trust",
        "check",
        "field 1 of constructor `s` is not what the extension peels into",
        "has no scalar literals",
        "must carry literals or be an enumeration",
        "on trust",
        "refused, but not in the words {words:?}: {}",
        "small naturals"
        "the cubical forms that have parts, as CUBICAL has them"
        "the kind of a refusal due in the words {words:?}; it says: {}",
        "{an_index_too_many}"
        "ℕ"
        &["op"; COMPARE + 1]
        &[&[], &[Field::Own]]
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
        ("a codomain", |ts, x, o| Tm::Pi(ts.name("x"), o, x)),
        ("a definition", |ts, _, _| {
        ("a domain", |ts, x, o| Tm::Pi(ts.name("x"), x, o)),
        ("a function applied", |_, x, o| Tm::App(x, o)),
        ("a let", |ts, x, t| Tm::Let(ts.name("y"), t, t, x)),
        ("a let's body", |ts, x, o| Tm::Let(ts.name("x"), o, o, x)),
        ("a let's definiens", |ts, x, o| {
        ("a let's type", |ts, x, o| Tm::Let(ts.name("x"), x, o, o)),
        ("a path's end", |ts, x, _| {
        ("a record type's later field", |ts, x, o| {
        ("a record's later field", |ts, x, o| {
        ("a split", |ts, x, _| {
        ("a variable", |_, _, _| Tm::Var(Ix(1))),
        ("a λ", |ts, x, _| Tm::Lam(ts.name("n"), x)),
        ("a λ's body", |ts, x, _| Tm::Lam(ts.name("x"), x)),
        ("an argument", |_, x, o| Tm::App(o, x)),
        ("an ascription", |_, x, t| Tm::The(t, x)),
        ("an ascription's term", |_, x, o| Tm::The(o, x)),
        ("an ascription's type", |_, x, o| Tm::The(x, o)),
        ("an eliminator", |ts, _, _| {
        ("box r r t [⊤ ↦ t t] t", |ts, r, t| {
        ("cap r r t [⊤ ↦ t] t", |ts, r, t| {
        ("coe r r (z. z. t) t", |ts, r, t| {
        ("coe r r t t", |_, r, t| Tm::Coe(r, r, t, t)),
        ("Ext (i). t t, whose boundary is no system", |ts, _, t| {
        ("Ext (i). t", |ts, _, t| Tm::Ext(ts.name("i"), t)),
        ("fcoe r r t t", |_, r, t| Tm::FCoe(r, r, t, t)),
        ("hcom r r t [⊤ ↦ t] t", |ts, r, t| {
        ("t (z. t)", |ts, _, t| Tm::App(t, line(ts, t))),
        ("t @ (z. r)", |ts, r, t| {
        ("t [], the body of an extension type", |ts, _, t| {
        ("tcoe r r t t", |ts, r, t| Tm::TCoe(ts.args(&[r, r, t, t]))),
        ("the domain y of the recursive field r", 3),
        ("the external field x", 2),
        ("the external field z", 3),
        ("the field f", 2),
        ("the field g", 3),
        ("the index k", 2),
        ("the line of a tcoe as a term", |ts, _, t| {
        ("the parameter p", 0),
        ("the parameter p", 0),
        ("the parameter q", 1),
        ("the parameter q", 1),
        ("Type 0", |ts| universe(ts, zero()), Ok(())),
        ("what is projected from", |ts, x, _| {
        ("z. t", |ts, _, t| Tm::Bind(ts.name("z"), t)),
        ("𝔽", |ts| ts.add(Tm::CofType), Err(ErrorKind::IllSorted)),
        ("𝕀", |ts| ts.add(Tm::IType), Err(ErrorKind::IllSorted)),
        (alpha(), ErrorKind::LevelScope),
        (Class::Cof, Class::Term) => ts.add(Tm::LamP(x, type0)),
        (Class::Dim, Class::Cof) => ts.add(Tm::CofEq(x, x)),
        (Class::Dim, Class::Term) => ts.add(Tm::LamP(ts.add(Tm::CofEq(x, x)), type0)),
        (Class::Proof, Class::Term) => ts.add(Tm::App(type0, x)),
        (data, record)
        (data.level_names, data.level) = (vec!["u".into()], alpha());
        (record.level_names, record.level) = (vec!["u".into()], alpha());
        (self.construct)(con, fields)
        (self.parts.iter())
        (self.peel)(bytes)
        (sort(ts, two, &[], &[]), ins)
        (sort(ts, two, &[zero()], &[]), point(ts, two, 0, &[]))
        (Tm::I0, "always holds", "its face everywhere"),
        (Tm::I1, "never holds", "never be reached"),
        (too_large(), ErrorKind::LevelTooLarge),
        (ty, under(call), under(ts.add(Tm::Proj(call, ts.name("g")))))
        (usual, Ok(())),
        (usual.with_max_steps(0), Err(ErrorKind::ResourceLimit)),
        ));
        ));
        ));
        ));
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
        ..constant("c")
        ..constant("ln")
        ..constant("suc")
        ..empty_record("R")
        ..plain("S", vec![constant("pt"), ln])
        .admit_trusted(TrustedAdmission::granted_by_the_user(), item);
        .worker(StackBudget::UNLIMITED)
        // (the sweep met refusals: no table can be next to nothing)
        // (these stand only inside another form, and are written in its entry)
        // (under p q x y, and under p q x z, `p` is 3)
        // the twins: the last level and the last index that are bound. On trust alone: some are ill typed.
        23,
        [] => (0, vec![]),
        [n, ..] => (1, vec![payload(n - 1)]),
        _ => panic!("no text of the class {asked:?} mentions a variable of the class {of:?}"),
        _ if of == asked => x,
        ADMITTED
        an_index_too_many.contains("wrong number of indices"),
        as_a_type(move |g| {
        as_a_type(move |g| {
        as_a_type(move |g| {
        as_a_type(move |g| {
        assert!(
        assert!(!g.holds_only_prelude());
        assert!(catch_unwind(AssertUnwindSafe(|| g.with_natives(both))).is_err());
        assert!(enough > 8, "{:?}", sized(enough));
        assert!(g.holds_only_prelude());
        assert!(said.checked.is_err() && said.on_trust.is_err());
        assert!(words.contains(said) && words.contains(why), "{words}");
        assert_eq!(
        assert_eq!(
        assert_eq!((at_once, g.name_taken("R")), (expected, expected.is_ok()));
        assert_eq!((in_a_load, g.name_taken("R")), (expected, expected.is_ok()));
        assert_eq!(an_operation_into(result), Err(ErrorKind::InvalidSignature));
        assert_eq!(coerced, refused(ErrorKind::InvalidSignature), "{indices}");
        assert_eq!(composed, refused(ErrorKind::InvalidSignature), "{indices}");
        assert_eq!(data, refused_alike(said), "data D : Type {bad:?}");
        assert_eq!(doors(&in_bounds).on_trust, Ok(()), "{constant}");
        assert_eq!(doors, refused_alike(ErrorKind::IllSorted), "{name}");
        assert_eq!(g.finish_checking(checking), installs);
        assert_eq!(g.finish_checking(checking), usize::from(verdict.is_ok()));
        assert_eq!(next, refused_alike(ErrorKind::UnknownData));
        assert_eq!(on_trust.map_err(|e| e.kind), due, "bad : {name}, on trust");
        assert_eq!(record, refused_alike(said), "record R : Type {bad:?}");
        assert_eq!(refused.kind, ErrorKind::InvalidSignature);
        assert_eq!(refused.kind, ErrorKind::InvalidSignature);
        assert_eq!(said, refused(ErrorKind::InvalidSignature), "argument {k}");
        assert_eq!(said, refused(ErrorKind::InvalidSignature), "face {k}");
        assert_eq!(spec.on_trust, Ok(()));
        assert_eq!(term, refused_alike(ErrorKind::IllSorted));
        assert_eq!(twin, Ok(()), "{what}, {name}: the twin with Type α");
        assert_eq!(verdict.is_ok(), installs == 1);
        assert_eq!(verdict.map_err(|e| e.kind), due, "bad : {name}, in a load");
        assert_eq!(with(false).on_trust, Ok(()), "{place}");
        assert_eq!(with(Some(place)), said, "place {place}");
        assert_eq!(with(true), said, "{place}");
        at_both_doors(move |g| {
        at_both_doors(move |g| {
        at_both_doors(move |g| {
        at_both_doors(|_| Candidate::Record(record.clone())),
        at_both_doors_of(with_extensions, |g| {
        body: TmId,
        bound_to_x(&IDLE_ALONE, |_| vec![constant("z")]),
        build: fn(&Terms, &[TmId]) -> Tm,
        bytes.first().copied().unwrap_or(0).to_string()
        bytes: bytes.into(),
        Candidate::Data(data(vec![ix], vec![mk, last]))
        Candidate::Data(DataSig {
        Candidate::Data(over_a(g, "T", vec![constant("pt"), seg, last]))
        Candidate::Data(plain("D", vec![c]))
        Candidate::Data(plain("W", vec![constant("leaf"), node, last]))
        Candidate::Data(sig) => g.add_data(&sig).map(|_| ()),
        Candidate::Data(sig) => PreparedItem::Data(g.prepare_data(sig)),
        Candidate::Definition {
        Candidate::Definition { ty, body }
        Candidate::Definition { ty, body }
        Candidate::Definition { ty, body }
        Candidate::Definition { ty, body }
        Candidate::Definition { ty, body }
        Candidate::Definition { ty, body } => g.add_definition("bad", &[], ty, body).map(|_| ()),
        Candidate::Definition { ty, body } => {
        Candidate::Definition { ty: t, body }
        Candidate::Record(RecordSig {
        Candidate::Record(RecordSig {
        Candidate::Record(sig) => g.add_record(&sig).map(|_| ()),
        Candidate::Record(sig) => PreparedItem::Record(g.prepare_record(&sig)),
        checked: at(false),
        checked: checked.map_err(|e| e.kind),
        checked: Err(said),
        checked: Err(said),
        Class::Cof => ts.add(Tm::CofTop),
        Class::Dim => ts.add(Tm::I0),
        Class::Pretype => {
        Class::Proof => ts.add(Tm::Prf),
        Class::Sort => ts.add(Tm::IType),
        Class::Term => universe(ts, zero()),
        construct: |_, _| vec![],
        Cubical {
        data: data.expect("ℕ"),
        dims: vec!["i".into()],
        doms,
        doms: vec![],
        e.kind,
        e.words()
        e.words()
        e.words().contains(words),
        Err(e) => e.kind,
        ErrorKind,
        ErrorKind::Internal
        ErrorKind::Internal,
        ErrorKind::InvalidSignature,
        ErrorKind::InvalidSignature,
        ext,
        f_lit: sort(ts, f, &[], &[lit]),
        family("X", over_nat(w), vec![c])
        family("X", over_nat(w), vec![c])
        family("X", vec![], vec![c])
        fields: vec![n],
        first_of(g.add_data(&plain("Three", cons)).expect("Three"), g)
        fn name(&self) -> &'static str {
        fn summary(&self) -> &'static str {
        fn(&Globals) -> ItemRef,
        fn(&mut Globals) -> PreparedItem,
        for (bad, said) in out_of_bounds() {
        for (fault, planted, said) in &faults {
        for (j, load) in loads.into_iter().enumerate() {
        for (j, taker) in BEARERS.into_iter().enumerate() {
        for (on_trust, late_first) in [(false, false), (false, true), (true, false), (true, true)] {
        for (part, &(asked, binders)) in form.parts.iter().enumerate() {
        for (what, head) in others {
        for more in enough..enough + 16 {
        form(
        form(
        form(
        form(
        form(
        form(
        form(
        form(
        form(
        form(
        form(
        form(
        form(
        form(
        form(
        form(
        form(
        form(
        form(
        form("[φ]", Domain, |_, p| Tm::PrfType(p[0]), &[F]),
        form("box, no side", Body, a_box, &[R, R, T, T]),
        form("box, one side", Body, a_box, &[R, R, T, T, F, T1, T]),
        form("cap, no tube", Body, cap, &[R, R, T, T]),
        form("cap, one tube", Body, cap, &[R, R, T, T, F, T1]),
        form("cap, two tubes", Body, cap, &[R, R, T, T, F, T1, F, T1]),
        form("e @ r s", Body, |ts, p| Tm::ExtApp(ts.args(p)), &[T, R, R]),
        form("e @ r", Body, |ts, p| Tm::ExtApp(ts.args(p)), &[T, R]),
        form("Ext (i), no face", Body, |ts, p| ext(ts, 1, p), &[T1]),
        form("hcom, no tube", Body, hcom, &[R, R, T, T]),
        form("hcom, one tube", Body, hcom, &[R, R, T, T, F, T1]),
        form("hcom, two tubes", Body, hcom, &[R, R, T, T, F, T1, F, T1]),
        form("in_s", Body, |_, p| Tm::InS(p[0]), &[T]),
        form("out_s", Body, |_, p| Tm::OutS(p[0]), &[T]),
        form("r = s", Face, |_, p| Tm::CofEq(p[0], p[1]), &[R, R]),
        form("tcoe, no index", Body, tcoe, &[R, R, T1, T]),
        form("tcoe, one index", Body, tcoe, &[R, R, T1, T, T]),
        form("tcoe, three indices", Body, tcoe, &[R, R, T1, T, T, T, T]),
        form("λ [φ]", Body, |_, p| Tm::LamP(p[0], p[1]), &[F, TP]),
        form("φ ∧ ψ", Face, |_, p| Tm::CofAnd(p[0], p[1]), &[F, F]),
        form("φ ∨ ψ", Face, |_, p| Tm::CofOr(p[0], p[1]), &[F, F]),
        form("⟨i⟩ t", Body, |ts, p| Tm::ExtLam(ts.name("i"), p[0]), &[T1]),
        format!("{bytes:?}")
        forms.insert(std::mem::discriminant(&built));
        forms.len(),
        g.add_data(&plain("X", vec![])).expect("X");
        g.add_definition("d", &[], above, t).expect("d");
        g.bind_native_literals(one, nat).expect("nat binds to ℕ");
        g.finish_checking(checking);
        g.finish_checking(checking);
        Globals::on(antt_terms::StackBudget::UNLIMITED)
        Globals::on(antt_terms::StackBudget::UNLIMITED)
        Globals::try_with_limits(Limits::on(antt_terms::StackBudget::UNLIMITED).with_arena(arena))
        if bound > 0 {
        indices: vec![],
        indices: vec![],
        install(&mut g);
        judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
        judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
        kind(g.bind_native_literals(other, nat)),
        let (a, i) = (var(ts, 1), var(ts, 0));
        let (a, two_ty) = (point(ts, two, 0, &[]), sort(ts, two, &[], &[]));
        let (at_n, x) = (sort(ts, at, &[], &[ts.add(Tm::Lit(n))]), ts.name("x"));
        let (f, x) = (var(s.ts, 2), var(s.ts, 0));
        let (form, type0) = (ts.add(form), universe(ts, zero()));
        let (i0, line) = (ts.add(Tm::I0), line(ts, body));
        let (mut g, r) = session();
        let (mut g, r) = session();
        let (n, _) = ts.lit(Lit {
        let (name, ty) = ("x".into(), ty(g));
        let (r, t) = if k == clauses { (r, t) } else { (I, X) };
        let (sort, args) = (
        let (ts, own) = (g.terms(), DefId(g.defs().len() as u32));
        let (ts, own) = (g.terms(), g.next_data_id());
        let (ts, own) = (g.terms(), g.next_data_id());
        let (ts, own) = (g.terms(), g.next_data_id());
        let (ts, own) = (g.terms(), g.next_data_id());
        let (ts, x) = (g.terms(), x(g.terms()));
        let (ty, body) = (sort(ts, two, &[], &[]), body(ts, two));
        let (ty, body) = match self.stands {
        let (ty, body) = type0_in_type1(g);
        let [a, f, x] = ["A", "f", "x"].map(|name| ts.name(name));
        let [spec, term] = [true, false].map(|spec| at_both_doors(|g| along(g, None, given, spec)));
        let [t, above] = [0, 1].map(|l| universe(g.terms(), Level::constant(l)));
        let _held = touch(&mut g);
        let arrow = ts.add(Tm::Pi(x, var(ts, 0), var(ts, 1)));
        let at = g.add_data(&data(vec![at], vec![])).expect("At");
        let at = SortSig {
        let at_once = g.add_record(&r).map(drop).map_err(|e| e.kind);
        let body = c(ts, s1);
        let body = match spec {
        let body = ts.add(Tm::Def(own, levels(ts, &[])));
        let body = ts.add(Tm::Lam(ts.name("y"), tcoe));
        let body = ty(g);
        let body = universe(g.terms(), zero());
        let both = both.expect("both are in the registry");
        let both = NativeRegistry::new(&EXTENSIONS).select("nat,other");
        let bound = places[place].1;
        let branches = |name: &str| FieldSig::Rec {
        let built = (form.build)(&ts, &form.plain_parts(&ts));
        let c = ConSig {
        let c = ConSig {
        let c = ConSig {
        let c = ConSig {
        let c = ConSig {
        let c = ConSig {
        let call = ts.add(Tm::App(var(ts, 1), var(ts, 0)));
        let checking = g.begin_checking(&[&item]);
        let checking = g.begin_checking(&[&item]);
        let checking = g.begin_checking(&[&item]);
        let checking = g.begin_checking(&[&item]);
        let checking = g.begin_checking(&[&item]);
        let checking = g.begin_checking(&[&item]);
        let coerced = with_indexed_face(|ts, [ix, a, mk]| {
        let composed =
        let cons = ["lt", "eq", "gt"].map(constant).into();
        let cons = vec![constant(&format!("c{tag}")), constant(name)];
        let d = SortSig {
        let data = at_both_doors(|_| {
        let doors = at_both_doors(|g| {
        let doors = |ls: &[Level]| {
        let enough = (0..=ample)
        let external = |name: &str, ty| FieldSig::Ext {
        let f = FieldSig::Rec {
        let face = m(ts, [sort(ts, own, &[], &[]), a, point(ts, own, 0, &[])]);
        let face = ts.add(Tm::CofEq(ts.add(Tm::I0), ts.add(end)));
        let fields = vec![("f".into(), ty(g))];
        let form = (self.build)(ts, &parts);
        let fresh = || checking.worker(StackBudget::UNLIMITED);
        let from_two = recursive(vec![("y".into(), sort(g.terms(), two, &[], &[]))]);
        let head = head.map_or(x, |head| ts.add(head(ts, x, t)));
        let in_a_load = checking.worker(StackBudget::UNLIMITED).check(item).verdict;
        let in_a_load = in_a_load.map_err(|e| e.kind);
        let in_bounds = vec![zero(); arity];
        let ins = ts.add(Tm::InS(point(ts, two, 0, &[])));
        let item = prepare(&mut g);
        let item = PreparedItem::Data(g.prepare_data(sig));
        let item = PreparedItem::Def(g.prepare_assumed_definition("bad", &[], t));
        let item = PreparedItem::Def(g.prepare_assumed_definition("bad", &[], t));
        let item = PreparedItem::Def(g.prepare_definition("bad", &[], ty, body));
        let item = PreparedItem::Record(g.prepare_record(&r));
        let ix = SortSig {
        let last = ConSig {
        let last = ConSig {
        let last = ConSig {
        let line = ConSig {
        let line = line(ts, ts.add(Tm::App(ix, a)));
        let line = ts.add(Tm::Bind(
        let line = ts.add(Tm::Bind(
        let mk = ConSig {
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let mut p = p.to_vec();
        let mut parts = self.plain_parts(ts);
        let n = places.len();
        let nat = naturals(g);
        let next = as_a_loop(|ts, s1| path(ts, DataId(s1.0 + 1), 1, ls, &[]));
        let node = ConSig {
        let o = over_a(g, "O", vec![constant("o")]);
        let on_trust = checking
        let one_shot = g.add_assumed_definition("bad", &[], t).map(|_| ());
        let other = g.add_data(&o).expect("O");
        let over_a = |g: &Globals, name: &str, cons| DataSig {
        let over_a_level = DataSig {
        let parts = [vec![head], vec![t; given]].concat();
        let pieces = Branching {
        let pt = point(ts, own, 0, &[]);
        let r = FieldSig::Rec {
        let record = at_both_doors(|_| {
        let refused = (checking.worker(StackBudget::UNLIMITED))
        let refused = (g.add_data(&plain("X", vec![constant("pt"), line]))).expect_err(said);
        let result = ts.add(Tm::Pi(x, var(ts, 1), var(ts, 2)));
        let s = ConSig {
        let s1 = circle(g);
        let said = refused_alike(ErrorKind::UnknownDefinition);
        let said = refused_alike(ErrorKind::UnknownDefinition);
        let said = with_branching_face(face);
        let said = with_branching_face(|s| apps(s.ts, s.f, &[argument(s)]));
        let scope = Scope {
        let seg = ConSig {
        let session = || {
        let sig = sig(g.terms());
        let sort = |called: &str| SortSig {
        let sorts = vec![sort(&format!("S{tag}")), sort(name)];
        let t = ty(g.terms());
        let t = ty(g.terms());
        let t = ty(g.terms());
        let tcoe = ts.add(Tm::TCoe(ts.args(&[i0, i0, line, t])));
        let ts = g.terms();
        let ts = g.terms();
        let ts = g.terms();
        let ts = g.terms();
        let ts = g.terms();
        let ts = g.terms();
        let ts = s.ts;
        let ts = s.ts;
        let ts = Terms::new();
        let twin = on_trust_of(
        let two = g.add_data(&over_a_level).expect("Two {ℓ}");
        let two = two(g);
        let two = two(g);
        let two = two(g);
        let two = two(g);
        let ty = declared.at(g.terms(), "T", &[first, zero()]);
        let ty = ts.add(Tm::Pi(
        let ty = ts.add(Tm::Pi(
        let ty = universe(g.terms(), zero());
        let ty = universe(ts, Level::constant(1));
        let under = |t| ts.add(Tm::Lam(a, ts.add(Tm::Lam(f, ts.add(Tm::Lam(x, t))))));
        let verdict = checking
        let verdict = checking.worker(StackBudget::UNLIMITED).check(item).verdict;
        let verdict = if on_trust {
        let with = |fault: bool| {
        let words = refused.words();
        let x = FieldSig::Rec {
        let x = g.add_data(&plain("X", vec![])).expect("X");
        let x = sort(ts, DataId(0), &[], &[]);
        let x = sort(ts, x, &[], &[]);
        level_names: over(),
        level_names: over(),
        lit,
        literal_when(false),
        make,
        match (con, fields) {
        matches!(bytes, [] | [1..=255])
        move |g: &mut Globals| {
        name,
        name: "n".into(),
        name: "r".into(),
        name: &'static str,
        nat: sort(ts, nat.data, &[], &[]),
        None
        Ok(_) => panic!("accepted, but a refusal was expected"),
        on_trust: at(true),
        on_trust: Err(ErrorKind::InvalidSignature),
        on_trust: Err(said),
        on_trust: on_trust_of(new, make),
        p[2] = ts.add(Tm::Spec(ts.args(&[x, p[2]])));
        panic!("admitted, where a refusal in the words {words:?} is due")
        parts.push(at_end(ts, r, Tm::I0));
        parts.push(var(ts, t));
        parts: &'static [Part],
        parts[part] = x;
        peel: |_| Peeled {
        peeled(bytes)
        plain("X", vec![c])
        point(self.ts, self.own, 0, &[])
        point(self.ts, self.own, 1, &[g])
        PreparedItem::Data(g.prepare_data(data(sorts, vec![constant(&format!("c{tag}"))])))
        PreparedItem::Data(g.prepare_data(plain(&format!("D{tag}"), cons)))
        PreparedItem::Data(g.prepare_data(plain(name, vec![constant(&format!("c{tag}"))])))
        PreparedItem::Def(g.prepare_definition(name, &[], ty, body))
        refused.words()
        refused_alike(ErrorKind::InvalidLiteral)
        refused_alike(ErrorKind::InvalidLiteral)
        s.node(s.lam(apps(s.ts, f, &[x])))
        said,
        self.0
        self.name
        self.shape
        self.sort
        self.ts.add(Tm::Lam(self.ts.name("x"), m))
        self.witness.to_vec()
        shape,
        Some(self)
        Some(self)
        sort,
        sort: 0,
        sort: 0,
        sort: 0,
        sort: 1,
        stands: Stands,
        text.parse().ok().map(payload)
        Tm::Bind(..) | Tm::ExtBody(..) | Tm::Spec(_) => false,
        Tm::CofEq(..)
        Tm::CofSym(_) => false,
        Tm::IType | Tm::I0 | Tm::I1 | Tm::CofType | Tm::CofTop | Tm::CofBot | Tm::Prf => false,
        Tm::TCoe(with_lines(ts, &p, |k| k == 2))
        Tm::Var(_)
        true
        ts.add(match constant {
        ts.add(Tm::Coe(ts.add(Tm::I0), ts.add(Tm::I1), line, s.pt))
        ts.add(Tm::CofTop)
        ts.add(Tm::FCoe(r(ts), ts.add(Tm::I1), line, mk))
        ts.add(Tm::FCoe(ts.add(Tm::I0), ts.add(Tm::I1), line, s.pt))
        ts.add(Tm::Sys(ts.args(&[])))
        ty: TmId,
        universe(g.terms(), Level::constant(1)),
        universe(g.terms(), zero()),
        vec![]
        vec![constant("z"), s]
        verdict,
        verdict,
        verdict.map_err(|e| e.kind)
        with_a_literal_in_the_type(&[5, 0]),
        with_two_and_with_two_padded(|w| family("X", vec![("k".into(), w.f_lit)], vec![]));
        witness: &[],
        zero: point(ts, nat.data, 0, &[]),
        | Tm::App(..)
        | Tm::Box(_)
        | Tm::Cap(_) => true,
        | Tm::CLam(..)
        | Tm::Coe(..)
        | Tm::CofAnd(..)
        | Tm::CofOr(..)
        | Tm::Con(..)
        | Tm::DataTy(..)
        | Tm::Def(..)
        | Tm::Elim(..)
        | Tm::Ext(..)
        | Tm::ExtApp(_)
        | Tm::ExtLam(..)
        | Tm::FCoe(..)
        | Tm::HCom(_)
        | Tm::ILam(..)
        | Tm::InS(_)
        | Tm::Lam(..)
        | Tm::LamP(..)
        | Tm::Let(..)
        | Tm::Lit(_)
        | Tm::Meta(_)
        | Tm::OutS(..)
        | Tm::PathCon(..)
        | Tm::Pi(..)
        | Tm::PrfType(_)
        | Tm::Proj(..)
        | Tm::Rec(_)
        | Tm::RecordTy(..) => false,
        | Tm::RecTy(_)
        | Tm::SubTy(..)
        | Tm::Sys(_)
        | Tm::TCoe(_)
        | Tm::The(..)
        | Tm::Type(_)
        | Tm::V(..)
        | Tm::VIn(_)
        | Tm::VProj(_)
        |_| {},
        |g| a_long_system(g, I, X),
        |g| first_of(circle(g), g),
        |g| PreparedItem::Data(g.prepare_data(plain("E", vec![constant("N")]))),
        |g| PreparedItem::Data(g.prepare_data(plain("N", vec![constant("d")]))),
        |g| PreparedItem::Record(g.prepare_record(&empty_record("N"))),
        |g| Some(PreparedItem::Record(g.prepare_record(&empty_record("R")))),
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
        |s| apps(s.ts, s.f, &[s.a, s.a]),
        |s| s.f,
        |s| s.i,
        |s| s.node(apps(s.ts, s.f, &[s.a])),
        |s| s.ts.add(Tm::CofTop),
        |s| s.ts.add(Tm::I0),
        |s| s.ts.add(Tm::Prf),
        || judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
        || judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
        }
        }
        }
        }
        }
        }
        }
        }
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
        })
        })
        })
        }),
        }),
        }),
        }),
        }),
        }),
        }),
        }),
        }),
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
    #[derive(Debug)]
    (0..dims).fold(body, |t, _| Tm::Ext(ts.name("i"), ts.add(t)))
    (declared(&[2], &sig), declared(&[2, 0], &sig))
    (name.into(), Box::new(text))
    (Ok(()), Err(ErrorKind::InvalidLiteral));
    (sort(ts, data, &[], &[]), point(ts, data, 0, &[]))
    (universe(ts, Level::constant(1)), universe(ts, zero()))
    )
    )
    ) -> Cubical {
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    // (`Two`, `in_s a`), built anew for each definition
    // (A : Type 0) (x : A) (i : 𝕀) → [i = 0] → A
    // (its third part is the parameter of the session's first sort)
    // (to have an operation to bind; no test applies it to a literal, so there is no `reduce`)
    // `c : (x : _) (r : (y : _) → D p) (z : _) → D p`. The recursive field `r` is not bound in the type of `z`.
    // `λ y. tcoe 0 0 (z. head t … t) ⟨⟩ t`
    // declaration's eliminator is derived, and on trust what has no such shape is an invalid signature.)
    // The two index terms `p` are not among the places. (Scope is a condition of the shape from which a
    // under a cofibration variable, and under a proof variable
    // under one, two and three dimensions
    /// `a : Two`.
    /// `bad : ty = body`
    /// `F lit`, for `data F : (n : ℕ) → Type 0`.
    /// `O`, an earlier one over the same `{α} (A : Type α)`.
    /// `T`, the declaration being written.
    /// `W`, the declaration being written.
    /// `λ x. m`
    /// `ℕ`, which the extension is bound to.
    /// `𝕀`, `𝔽` or `[φ]`, which stand as a Π's domain alone.
    /// A cofibration: `bad : Type 0 = λ [form]. Type 0`.
    /// A pretype by its shape. A part that asks for one takes a term too: it is the grammar's K.
    /// A term: `bad : Type 0 = form`.
    /// A type's name, the type, and what is due for an assumption at it.
    /// is said of its id where it does not exist.
    /// Plain text of its class for each part.
    /// The constant of that name at those levels; `Type` is the universe at the first of them.
    /// The constructor `pt`.
    /// The dimension `i`.
    /// The dimension `i`.
    /// The field `f`.
    /// The form over these parts. It writes the binders over them.
    /// The form with `x` as its part `part` and plain text in the others, at a place where it may stand.
    /// The id that the item will get if one definition is prepared before it; how to prepare it; what
    /// The literal under test.
    /// The parameter `A`.
    /// What is no term: `bad : form → Type 0 = Type 0`.
    [
    [
    [definition, constructor, record]
    ]
    ]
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
    a: TmId,
    a: TmId,
    apps(ts, c, xs)
    Args, ConRef, DataId, DefId, Ix, Lit, MetaId, RecordId, SortRef, Terms, Tm, TmId,
    assert!(
    assert!(
    assert!(!ts.ext_cof_closed(no_dimension, 1));
    assert!(alpha_plus(Level::LIMIT + 1).is_none());
    assert!(alpha_plus(Level::LIMIT).is_some());
    assert!(g.add_definition("bad", &[], ty, ins).is_err());
    assert!(g.add_definition("bad", &[], ty, lp).is_err());
    assert!(g.add_definition("t", &[], ty, body).is_err());
    assert!(g.add_definition("twin", &[], ty, twin).is_ok());
    assert!(no_sort.contains("declares no sort"), "{no_sort}");
    assert!(said.checked.is_err());
    assert!(ts.ext_cof_closed(at_end(ts, 0, Tm::I0), 1));
    assert!(twice_wrong.checked.is_err() && twice_wrong.on_trust.is_err());
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(an_operation_into(three), Ok(()));
    assert_eq!(as_a_loop(|ts, s1| path(ts, s1, 1, &[], &[])), ADMITTED);
    assert_eq!(as_a_two(|ts, _| var(ts, 0)), said);
    assert_eq!(as_a_two(|ts, two| point(ts, two, 1, &[])), ADMITTED);
    assert_eq!(at(&[0]), [said; 3].map(refused_alike));
    assert_eq!(at(&[]), [ADMITTED; 3]);
    assert_eq!(at(&[]), [ErrorKind::UnknownData; 3].map(refused_alike));
    assert_eq!(at(|_| DataId(99)), [said; 3].map(refused_alike));
    assert_eq!(at(|_| DefId(99)), [said; 3].map(refused_alike));
    assert_eq!(at(|a| a), [ADMITTED; 3]);
    assert_eq!(at(|two| two), [ADMITTED; 3]);
    assert_eq!(at_both_doors(|_| Candidate::Data(data.clone())), ADMITTED);
    assert_eq!(bare, refused(ErrorKind::InvalidSignature));
    assert_eq!(composed, ADMITTED);
    assert_eq!(composed, ADMITTED);
    assert_eq!(doors, refused_alike(ErrorKind::IllSorted));
    assert_eq!(doors, refused_alike(ErrorKind::UnboundVariable));
    assert_eq!(doors, refused_alike(ErrorKind::UnknownDefinition));
    assert_eq!(elsewhere, refused(ErrorKind::InvalidSignature));
    assert_eq!(expanded, ADMITTED);
    assert_eq!(installed, usize::from(on_trust.is_ok()));
    assert_eq!(kind(verdict), ErrorKind::DuplicateDefinition);
    assert_eq!(kind(verdict), ErrorKind::DuplicateDefinition);
    assert_eq!(kind(verdict), ErrorKind::InvalidSignature);
    assert_eq!(kind(verdict), ErrorKind::InvalidSignature);
    assert_eq!(literal_when(true), ADMITTED);
    assert_eq!(ninth, refused_alike(ErrorKind::UnknownData));
    assert_eq!(no_fault, ADMITTED, "{what}: with no fault");
    assert_eq!(no_sort, refused(ErrorKind::InvalidSignature));
    assert_eq!(nowhere, refused_alike(ErrorKind::UnknownData));
    assert_eq!(of_a_recursive_field, ONLY_THE_PADDED_IS_REFUSED);
    assert_eq!(of_the_target, ONLY_THE_PADDED_IS_REFUSED);
    assert_eq!(places, 181, "the parts of CUBICAL");
    assert_eq!(said, refused(ErrorKind::ConstructorArity));
    assert_eq!(said, refused(ErrorKind::ConstructorArity));
    assert_eq!(said, refused(ErrorKind::ConstructorArity));
    assert_eq!(said, refused(ErrorKind::InvalidSignature));
    assert_eq!(said, refused(ErrorKind::InvalidSignature));
    assert_eq!(said, refused(ErrorKind::InvalidSignature));
    assert_eq!(said, refused(ErrorKind::InvalidSignature));
    assert_eq!(said, refused(ErrorKind::InvalidSignature));
    assert_eq!(said, refused(ErrorKind::InvalidSignature));
    assert_eq!(said, refused(ErrorKind::InvalidSignature));
    assert_eq!(said, refused(ErrorKind::InvalidSignature));
    assert_eq!(said, refused(ErrorKind::InvalidSignature));
    assert_eq!(said, refused(ErrorKind::LevelArity));
    assert_eq!(said, refused_alike(ErrorKind::ConstructorArity));
    assert_eq!(said, refused_alike(ErrorKind::LevelArity));
    assert_eq!(said.on_trust, Err(ErrorKind::InvalidSignature));
    assert_eq!(second, refused_alike(ErrorKind::UnknownData));
    assert_eq!(second, refused_alike(ErrorKind::UnknownData));
    assert_eq!(seg, ADMITTED);
    assert_eq!(short, refused(ErrorKind::InvalidSignature));
    assert_eq!(tubed, ADMITTED);
    assert_eq!(twice, refused(ErrorKind::InvalidSignature));
    assert_eq!(twin, Ok(()), "the twin");
    assert_eq!(under(0), ADMITTED);
    assert_eq!(under(1), said);
    assert_eq!(verdicts, ONLY_THE_PADDED_IS_REFUSED);
    assert_eq!(verdicts, ONLY_THE_PADDED_IS_REFUSED);
    assert_eq!(with(None), ADMITTED);
    assert_eq!(with_a_literal_in_the_type(&[5]), ADMITTED);
    assert_eq!(with_branching_face(|s| apps(s.ts, s.f, &[s.a])), ADMITTED);
    assert_eq!(with_branching_face(|s| s.node(s.f)), ADMITTED);
    assert_eq!(with_branching_face(|s| s.node(s.lam(s.leaf()))), ADMITTED);
    assert_eq!(with_coercion_from(|ts| ts.add(Tm::I0)), ADMITTED);
    assert_eq!(with_face(|s| s.pt), ADMITTED);
    assert_eq!(written(|ts, s1| point(ts, s1, 0, &[])), ADMITTED);
    at_both_doors(|g| {
    at_both_doors(|g| {
    at_both_doors(|g| {
    at_both_doors(|g| {
    at_both_doors(|g| {
    at_both_doors_of(
    at_both_doors_of(with_extensions, |g| {
    at_each_place("a data type", &places, said, |ts, at| {
    at_each_place("a record", &places, said, |_, at| {
    b.finish_checking(checking);
    Body,
    build: fn(&Terms, &[TmId]) -> Tm,
    Candidate::Definition { ty, body }
    checked: Ok(()),
    checked: Result<(), ErrorKind>,
    Class::Cof,
    Class::Dim,
    Class::Pretype,
    Class::Proof,
    Class::Sort,
    Class::Term,
    Cof,
    cons: impl Fn(&mut Globals) -> Vec<ConSig>,
    const F1: Part = (Cof, &[Dim]);
    const F2: Part = (Cof, &[Dim; 2]);
    const F3: Part = (Cof, &[Dim; 3]);
    const F: Part = (Cof, &[]);
    const fn form(
    const K: Part = (Pretype, &[]);
    const R: Part = (Dim, &[]);
    const T1: Part = (Term, &[Dim]);
    const T2: Part = (Term, &[Dim; 2]);
    const T3: Part = (Term, &[Dim; 3]);
    const T: Part = (Term, &[]);
    const TA: Part = (Term, &[Cof]);
    const TP: Part = (Term, &[Proof]);
    construct: fn(u32, &[&[u8]]) -> Vec<u8>,
    Data(DataSig),
    data(vec![SortSig { name, indices }], cons)
    data: DataId,
    declare: fn(&Terms, &[TmId]) -> Candidate,
    declared_over(g, &["v", "u"])
    Definition {
    Dim,
    Domain,
    Doors {
    Doors {
    Doors {
    Doors {
    ExtensionRef, Field, NativeExtension, NativeRegistry, Peeled, ScalarLiterals,
    extensions: &'static [ExtensionRef; 1],
    f: TmId,
    f_lit: TmId,
    Face,
    Faulty {
    FieldSig::Rec {
    fn at(&self, ts: &Terms, constant: &str, ls: &[Level]) -> TmId {
    fn construct(&self, con: u32, fields: &[&[u8]]) -> Vec<u8> {
    fn construct(&self, con: u32, fields: &[&[u8]]) -> Vec<u8> {
    fn is_canonical(&self, _: &[u8]) -> bool {
    fn is_canonical(&self, bytes: &[u8]) -> bool {
    fn lam(&self, m: TmId) -> TmId {
    fn leaf(&self) -> TmId {
    fn name(&self) -> &'static str {
    fn name(&self) -> &'static str {
    fn node(&self, g: TmId) -> TmId {
    fn none(ts: &Terms) -> TmId {
    fn ops(&self) -> &'static [&'static str] {
    fn parse(&self, _: &str) -> Option<Vec<u8>> {
    fn parse(&self, text: &str) -> Option<Vec<u8>> {
    fn peel(&self, bytes: &[u8]) -> Peeled {
    fn peel(&self, bytes: &[u8]) -> Peeled {
    fn plain_parts(&self, ts: &Terms) -> Vec<TmId> {
    fn print(&self, bytes: &[u8]) -> String {
    fn print(&self, bytes: &[u8]) -> String {
    fn scalar(&self) -> Option<&dyn ScalarLiterals> {
    fn scalar(&self) -> Option<&dyn ScalarLiterals> {
    fn shape(&self) -> &'static [&'static [Field]] {
    fn shape(&self) -> &'static [&'static [Field]] {
    fn sort(&self) -> &'static str {
    fn sort(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    fn summary(&self) -> &'static str {
    fn top(ts: &Terms) -> TmId {
    fn with(&self, g: &mut Globals, part: usize, x: &dyn Fn(&Terms) -> TmId) -> Candidate {
    fn witness(&self) -> Vec<u8> {
    fn witness(&self) -> Vec<u8> {
    for (bad, said) in out_of_bounds() {
    for (constant, arity) in CONSTANTS.into_iter().chain([("Type", 1)]) {
    for (end, said, why) in [
    for (first, installs) in [(too_large(), 0), (zero(), 1)] {
    for (i, holder) in BEARERS.into_iter().enumerate() {
    for (i, install) in installs.into_iter().enumerate() {
    for (k, argument) in arguments.into_iter().enumerate() {
    for (k, face) in faces.into_iter().enumerate() {
    for (limits, expected) in [
    for (name, ty, due) in at {
    for (name, written) in shapes {
    for (place, &(name, bound)) in places.iter().enumerate() {
    for (place, form) in forms {
    for (sized, ample) in tables {
    for (will_be, prepare_late, said) in kinds {
    for form in &CUBICAL {
    for given in [0, 1, 2] {
    for indices in [0, 2] {
    for k in 1..=clauses {
    for ls in [&[][..], &[zero()][..]] {
    for place in 0..3 {
    for result in none {
    for said in at(&[0]) {
    for touch in touches {
    g.add_data(&sig).map(|_| ()).map_err(|e| e.kind)
    g.add_definition("D", &[], type1, type0).expect("D");
    g.add_definition("ok", &[], line, at_each).expect("ok");
    g.add_definition("R", &[], type1, type0).expect("R");
    g.bind_native_literals(ext, nat).expect("nat binds to ℕ");
    g.bind_native_literals(ext, SortRef { data, sort: 0 })
    g.bind_native_literals(one, nat).expect("nat binds to ℕ");
    g.bind_native_literals(one, nat).expect("nat binds to ℕ");
    g.bind_native_op(one, COMPARE, op.expect("op"))
    i: TmId,
    i: TmId,
    if n == 0 { vec![] } else { vec![n] }
    impl NativeExtension for Idle {
    judged(
    let ((ty, ins), i) = (parts(ts), ts.name("i"));
    let (con, fields) = match bytes {
    let (data, record) = over_u(plain("D", vec![constant("c")]), empty_record("R"));
    let (ext, _) = NativeRegistry::new(&EXTENSIONS).get("nat").expect("nat");
    let (ext, _) = registry.get(name).expect("in the registry");
    let (lit, _) = ts.lit(Lit {
    let (mut a, mut b) = (
    let (one, _) = NativeRegistry::new(&EXTENSIONS).get("nat").expect("nat");
    let (one, _) = NativeRegistry::new(&EXTENSIONS).get("nat").expect("nat");
    let (one, _) = NativeRegistry::new(&EXTENSIONS).get("nat").expect("nat");
    let (one, _) = registry.get("nat").expect("nat");
    let (other, _) = registry.get("other").expect("other");
    let (r_ty, r) = result(&mut g);
    let (registry, name) = (NativeRegistry::new(extensions), extensions[0].name());
    let (ty, body) = (
    let (ty, body) = (from_nat(from_nat(r_ty)), lam(lam(r)));
    let (ty, ins) = parts(g.terms());
    let (ty, lp) = (sort(ts, s1, &[], &[]), point(ts, s1, 1, &[]));
    let (ty, twin, body) = {
    let (type1, type0) = (universe(ts, Level::constant(1)), universe(ts, zero()));
    let (type1, type0) = (universe(ts, Level::constant(1)), universe(ts, zero()));
    let a_box: fn(&Terms, &[TmId]) -> Tm = |ts, p| Tm::Box(with_tubes(ts, p, 3));
    let along = |g: &mut Globals, head: Option<Line>, given: usize, spec: bool| {
    let alpha_plus = |k| Level::from_summands(0, &[(LevelParam(0), k)]);
    let an_index_too_many = words(|ts| {
    let an_operation_into = |it: Declares| binding_an_operation_into(it).map_err(|e| e.kind);
    let arguments: [fn(&Branching<'_>) -> TmId; 4] = [
    let at = |d: fn(DataId) -> DataId| {
    let at = |d: fn(DefId) -> DefId| {
    let at = |ls: &'static [u32]| {
    let at = |ls: &'static [u32]| {
    let at = |on_trust: bool| {
    let at: [At; 4] = [
    let at_each = ts.add(Tm::ILam(i, ins));
    let bare = with_branching_face(|s| s.lam(s.leaf()));
    let body = Tm::ExtBody(p[0], ts.add(Tm::Sys(ts.args(&p[1..]))));
    let body = ts.add(Tm::ILam(ts.name("i"), body));
    let body = ts.add(Tm::Lam(ts.name("A"), body));
    let body = ts.add(Tm::Lam(ts.name("x"), body));
    let body = ts.add(Tm::LamP(at_end(ts, 0, Tm::I0), system));
    let both = NativeRegistry::new(&EXTENSIONS).select("nat,other");
    let c = ConSig {
    let c = ts.add(Tm::PathCon(ConRef { data, con }, levels(ts, ls)));
    let cap: fn(&Terms, &[TmId]) -> Tm = |ts, p| Tm::Cap(with_tubes(ts, p, 2));
    let checked = match make(&mut g) {
    let checking = a.begin_checking(&[&item]);
    let checking = g.begin_checking(&[&item]);
    let clauses = (1 << 15) + 1;
    let composed = with_face(|s| hcom(s.ts, sort(s.ts, s.own, &[alpha()], &[s.a]), s.pt));
    let composed = with_indexed_face(|ts, [ix, a, mk]| hcom(ts, apps(ts, ix, &[a]), mk));
    let cons = cons(&mut g);
    let constructor = at_both_doors(|g| {
    let data = g.add_data(&plain("X", cons)).expect("X");
    let data = g.add_data(&plain("ℕ", vec![constant("zero"), suc]));
    let data = g.add_data(&s).expect("S");
    let declared = over_two_levels(&mut g);
    let definition = at_both_doors(|g| {
    let doors = [
    let doors = at_both_doors(|g| a_long_system(g, I, UNBOUND));
    let doors = at_both_doors(|g| a_long_system(g, X, X));
    let doors = at_both_doors(|g| {
    let elsewhere = with_face(|s| hcom(s.ts, sort(s.ts, s.other, &[alpha()], &[s.a]), s.pt));
    let Err(e) = verdict else {
    let expanded = with_branching_face(|s| {
    let f = g.add_data(&family("F", over_nat, vec![])).expect("F");
    let faces: [fn(&Branching<'_>) -> TmId; 3] = [
    let faults: [(&str, InAPlace, Doors); 3] = [
    let forms: [(&str, Form); 13] = [
    let from_nat = |ty| ts.add(Tm::Pi(ts.name("n"), sort(ts, nat.data, &[], &[]), ty));
    let g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let hcom: fn(&Terms, &[TmId]) -> Tm = |ts, p| Tm::HCom(with_tubes(ts, p, 2));
    let installed = g.finish_checking(checking);
    let installs: [fn(&mut Globals); 5] = [
    let item = match make(&mut g) {
    let item = PreparedItem::Data(a.prepare_data(plain("D", vec![constant("c")])));
    let kinds: [Late; 3] = [
    let lam = |t| ts.add(Tm::Lam(ts.name("n"), t));
    let least = ArenaCapacity::with_nodes(0);
    let line = ts.add(Tm::Pi(i, ts.add(Tm::IType), subtype));
    let lit = ts.add(Tm::Lit(lit));
    let literal_when = |bound: bool| {
    let ln = ConSig {
    let loads: [fn(&mut Globals) -> PreparedItem; 4] = [
    let mut forms = std::collections::HashSet::new();
    let mut g = judged(
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = new();
    let mut g = new();
    let mut g = with_extensions();
    let mut g = with_extensions();
    let mut g = with_extensions();
    let mut parts = Vec::with_capacity(2 * clauses);
    let mut places = 0;
    let mut wrong = Vec::new();
    let n = FieldSig::Rec {
    let name = name.into();
    let nat = naturals(&mut g);
    let nat = naturals(&mut g);
    let nat = naturals(&mut g);
    let ninth = as_a_loop(|ts, s1| path(ts, s1, 9, &[], &[]));
    let no_dimension = ts.add(Tm::CofEq(universe(ts, zero()), ts.add(Tm::I0)));
    let no_fault = at_both_doors(with(0, |ts, _| Tm::Type(ts.level(zero()))));
    let no_sort = with_face(|s| hcom(s.ts, s.a, s.pt));
    let no_sort = words(|_| data(vec![], vec![]));
    let none: [Declares; 2] = [
    let nowhere = as_a_loop(|ts, _| path(ts, DataId(99), 1, &[], &[]));
    let of_a_recursive_field = with_two_and_with_two_padded(|w| {
    let of_the_target = with_two_and_with_two_padded(|w| {
    let on = at_end(ts, 0, Tm::I0);
    let on_trust = checking
    let op = g.add_definition("op", &[], ty, body);
    let opened = |arena| {
    let others: [(&str, Line); 8] = [
    let outcome = checking.worker(StackBudget::UNLIMITED).check(item);
    let over = || names.iter().map(|n| (*n).into()).collect();
    let over_nat = vec![("n".into(), sort(g.terms(), nat.data, &[], &[]))];
    let over_nat = |w: &Written| vec![("n".into(), w.nat)];
    let over_u = |mut data: DataSig, mut record: RecordSig| {
    let part = |(k, &t)| if lines(k) { line(ts, t) } else { t };
    let parts = |ts: &Terms| {
    let places = [
    let places = [
    let prepared = g.prepare_data(plain("D", vec![constant("c")]));
    let prepared = g.prepare_record(&empty_record("R"));
    let proofs = ts.add(Tm::PrfType(at_end(ts, 0, Tm::I0)));
    let r = g.add_record(&r).expect("R");
    let r = RecordSig {
    let record = at_both_doors(|g| {
    let registry = NativeRegistry::new(&EXTENSIONS);
    let run = [ts.add(Tm::I0), ts.add(Tm::I1), ty, cap];
    let run = [ts.add(Tm::I0), ts.add(Tm::I1), ty, s.pt, on, tube];
    let s = DataSig {
    let s1 = circle(&mut g);
    let said = as_a_loop(|ts, s1| path(ts, s1, 1, &[zero()], &[]));
    let said = ErrorKind::LevelArity;
    let said = ErrorKind::UnknownData;
    let said = ErrorKind::UnknownDefinition;
    let said = refused(ErrorKind::UnboundVariable);
    let said = refused_alike(ErrorKind::UnboundVariable);
    let said = refused_alike(ErrorKind::UnboundVariable);
    let said = with_branching_face(|s| s.node(s.leaf()));
    let said = with_coercion(|ts| ts.add(Tm::I0), |_, ix_a| ix_a);
    let said = with_coercion_from(|ts| var(ts, 1));
    let said = with_face(|s| hcom(s.ts, sort(s.ts, s.own, &[], &[s.a]), s.pt));
    let said = with_face(|s| hcom(s.ts, sort(s.ts, s.own, &[zero()], &[s.a]), s.pt));
    let said = with_face(|s| hcom_with_tube(s, s.pt));
    let said = with_face(|s| path(s.ts, s.own, 0, &[alpha()], &[s.a]));
    let said = with_face(|s| path(s.ts, s.own, 1, &[alpha()], &[s.a, var(s.ts, 2)]));
    let said = with_face(|s| path(s.ts, s.own, 1, &[zero()], &[s.a, s.i]));
    let said = with_face(|s| path(s.ts, s.own, 2, &[alpha()], &[s.a, s.i]));
    let said = with_face(|s| point(s.ts, s.own, 0, &[s.a]));
    let said = with_face(|s| point(s.ts, s.own, 1, &[]));
    let said = with_face(|s| {
    let said = with_face(|s| {
    let said = written(|ts, s1| path(ts, s1, 0, &[], &[]));
    let second = as_a_loop(|ts, s1| path(ts, s1, 2, &[], &[]));
    let second = as_a_two(|ts, two| point(ts, two, 2, &[]));
    let seg = with_face(|s| path(s.ts, s.own, 1, &[alpha()], &[s.a, s.i]));
    let shapes: [(&str, Written); 14] = [
    let short = with_face(|s| hcom(s.ts, sort(s.ts, s.own, &[alpha()], &[]), s.pt));
    let sig = sig(&Written {
    let subtype = ts.add(Tm::SubTy(ty, at_end(ts, 0, Tm::I0), point(ts, two, 0, &[])));
    let suc = ConSig {
    let system = ts.add(Tm::Sys(ts.args(&parts)));
    let t = g.add_definition("T", names, ty, body).expect("T");
    let tables: [(Sized, usize); 3] = [
    let tcoe: fn(&Terms, &[TmId]) -> Tm = |ts, p| {
    let three: Declares = |g| {
    let touches: [Touch; 6] = [
    let ts = g.terms();
    let ts = g.terms();
    let ts = g.terms();
    let ts = g.terms();
    let ts = g.terms();
    let ts = g.terms();
    let ts = g.terms();
    let ts = g.terms();
    let ts = g.terms();
    let ts = g.terms();
    let ts = s.ts;
    let tubed = with_face(|s| hcom_with_tube(s, s.ts.add(Tm::Bind(s.ts.name("z"), s.pt))));
    let twice = with_branching_face(|s| s.node(s.lam(s.lam(s.leaf()))));
    let twice_wrong = as_a_loop(|ts, s1| path(ts, s1, 2, &[zero()], &[]));
    let twin = on_trust_of(
    let two = two(&mut g);
    let ty = sort(ts, s.own, &[alpha()], &[s.a]);
    let ty = ts.add(Tm::Pi(ts.name("_"), proofs, var(ts, 3)));
    let ty = ts.add(Tm::Pi(ts.name("A"), universe(ts, zero()), ty));
    let ty = ts.add(Tm::Pi(ts.name("i"), ts.add(Tm::IType), ty));
    let ty = ts.add(Tm::Pi(ts.name("x"), var(ts, 0), ty));
    let type0 = plain_text(ts, Class::Term);
    let under = |i| {
    let usual = Limits::on(StackBudget::UNLIMITED);
    let verdict = binding_an_operation_into(|g| {
    let verdict = bound_to_x(&BASED_ALONE, |g| {
    let verdict = g.add_data(&data(vec![], vec![]));
    let verdict = g.add_data(&plain("X", vec![c]));
    let verdict = loaded(&mut g, [PreparedItem::Data(prepared)]);
    let verdict = loaded(&mut g, [PreparedItem::Record(prepared)]);
    let verdicts =
    let verdicts = with_two_and_with_two_padded(|w| {
    let with = |fault: Option<usize>| {
    let with = |place: usize, planted: InAPlace| {
    let words = |sig: fn(&Terms) -> DataSig| {
    let written = |base: fn(&Terms, DataId) -> TmId| {
    Level::constant(u32::try_from(Level::INPUT_MAX).expect("it fits") + 1)
    Level::param(LevelParam(0), 2)
    lit: TmId,
    make: impl Fn(&mut Globals) -> Candidate,
    match (of, asked) {
    match class {
    match r {
    match t {
    name: &'static str,
    name: &'static str,
    name: &'static str,
    nat: TmId,
    new: impl Fn() -> Globals,
    of_an_unbound_index: Doors,
    on_trust.map_err(|e| e.kind)
    on_trust: Ok(()),
    on_trust: Result<(), ErrorKind>,
    opened(least).expect("the least size that a flag can ask for");
    other: DataId,
    outcome.verdict.expect("D");
    OverTwoLevels { t, data, r }
    own: DataId,
    own: DataId,
    parts: &'static [Part],
    peel: fn(&[u8]) -> Peeled,
    Peeled { con, fields }
    places: &[(&str, u32)],
    Pretype,
    Proof,
    pt: TmId,
    r: RecordId,
    Record(RecordSig),
    refused_in_the_words(
    refused_in_the_words(
    refused_in_the_words(
    shape: &'static [&'static [Field]],
    shape: &'static [&'static [Field]],
    sig: impl Fn(&Written) -> DataSig,
    Sort,
    sort: &'static str,
    sort: &'static str,
    SortRef {
    stands: Stands,
    static BASED: Faulty = of_shape("based", "X", &[&[], &[Field::Own]]);
    static BASED_ALONE: [ExtensionRef; 1] = [&BASED];
    static IDLE_ALONE: [ExtensionRef; 1] = [&Idle];
    struct Idle;
    t: DefId,
    Term,
    ts.add(Tm::Bind(ts.name("z"), t))
    ts.add(Tm::HCom(ts.args(&run)))
    ts.add(Tm::HCom(ts.args(&run)))
    ts.args(&p.iter().enumerate().map(part).collect::<Vec<_>>())
    ts: &'a Terms,
    ts: &'a Terms,
    type At = (&'static str, fn(&Terms) -> TmId, Result<(), ErrorKind>);
    type Form = fn(&Terms, TmId, TmId) -> Tm;
    type Late = (
    type Line = fn(&Terms, TmId, TmId) -> Tm;
    type Sized = fn(usize) -> ArenaCapacity;
    type Touch = fn(&mut Globals) -> Option<PreparedItem>;
    type Written = fn(&Terms, TmId, TmId) -> Tm;
    use antt_terms::ReserveError;
    use antt_terms::syntax::ArenaCapacity;
    use Class::{Cof, Dim, Pretype, Proof, Term};
    use Stands::{Body, Domain, Face};
    what: &str,
    with_coercion(r, |ts, ix_a| ts.add(Tm::Bind(ts.name("z"), ix_a)))
    with_indexed_face(|ts, [ix, a, mk]| {
    with_lines(ts, p, |k| k >= 4 && (k - 4) % group == 1)
    witness: &'static [u8],
    zero: TmId,
    |g, name, _| PreparedItem::Record(g.prepare_record(&empty_record(name))),
    |g, name, _| {
    |g, name, tag| {
    |g, name, tag| {
    |g, name, tag| {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
    };
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq, Debug)]
#[derive(Debug)]
#[derive(Debug)]
#[derive(Debug, PartialEq)]
#[should_panic(expected = "begun on another session")]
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
) -> (Result<(), ErrorKind>, Result<(), ErrorKind>) {
) -> Faulty {
) -> Result<(), Error> {
) -> Result<(), ErrorKind> {
) {
// (`ErrorKind::InvalidLiteral`)".
// (`trust::Admission::Trusted`). So both doors give the kind that `ErrorKind` has for the fault.
// ---- a door in two halves: prepare, then submit ----
// ---- a level by its summands ----
// ---- a load ----
// ---- a term at the door for definitions ----
// ---- data signatures ----
// ---- native extensions ----
// ---- the scope pass, where nothing is typed after it ----
// ---- two questions with a yes or a no ----
// `Globals::begin_checking` opens a load, `Worker::check` and `Worker::admit_trusted` are its
// A data signature has more places for a literal. Admission "refuses a literal whose extension is
// A door walks an item's terms before it types them, and on trust it types nothing: "known items at
// A face is a term of `ConSig::boundary`, in a closed grammar (`docs/kernel/signatures.md`, BdryTm;
// are quoted below). On trust, and in a tube that cannot hold, nothing is typed, so nothing else does.
// Copyright 2026 Anthropic PBC
// doors and `Globals::finish_checking` installs what they admitted.
// Indices in a clause of `a_long_system`, under the proof: `x`, `i`, and the first that is not bound.
// its rules, and the words quoted below, are `bdry_term_ok`'s in `data.rs`). Each test breaks one
// not enabled and bound in the session or whose payload the extension's `is_canonical` rejects
// rule and asks both doors: on trust nothing is typed, so there the grammar alone refuses the face.
// SPDX-License-Identifier: Apache-2.0
// The grammar of faces counts arguments and index terms (`docs/kernel/theory-data.md`, 17.3, whose words
// their level arity" (`docs/soundness-ledger.md` I13), "refused otherwise, as a check refuses them"
//! API". This file stands outside
//! is named for it. A "twin" is the same input with the fault mended, to show what is refused.
//! the crate, so the compiler holds it to public items. Each test hands the API something wrong and
//! The kernel's public Rust API is a trust boundary: there is to be "no way to misuse the kernel
///
/// "A verdict never depends on what else has been checked by then" (`published.rs`): an item of a load
/// "against what the load's *earlier* items in file order declare, whatever order they are checked
/// "as many as `Δ_τ` is long".
/// "Names"), and preparing looks at no name.
/// "the enabled native extensions are fixed before any item is admitted" (`Globals::with_natives`,
/// ("Names"). (A data declaration and a record are installed first, so that no kind's ids count
/// (`data.rs`, `bdry_sort_instance_ok`).
/// (`data.rs`, `check_shape`).
/// (`Worker::admit_trusted`) say of one item.
/// [`with_coercion`] along the line `z. Ix a`.
/// [`with_indexed_face`] of `fcoe r 1 line mk`, for the end `r` and for `line` made of `Ix a`.
/// [i] : Ix a [i = 0 ↦ m]`, for the face `m`, written in context `x, i` from `Ix`, `a` and `mk`.
/// [i] [i = 0 ↦ m]`, for the face `m` given.
/// `(Type 0) x`: an argument is the one place where `*` may stand.
/// `bad : (x : At n) → At n = λ x. x`, for `n` the literal of the payload `bytes`.
/// `bad : c {ℓ̄}`, for each kind of constant `c` and for `Type`, with each level in turn out of bounds.
/// `bad : S¹ = base`, with `base` in the form of a constructor that takes dimensions. The twin: in its own form.
/// `bad : S¹ = loop`, with `loop` written as a point constructor applied to no field. A constructor
/// `bad : Two = in_s a`. "`in_s a : A [φ ↦ u]`" (`docs/kernel/cubical.md`): it introduces an element
/// `bad : ℕ = 2`, the literal of an extension that the session has enabled and not bound to `ℕ`.
/// `bad : 𝕀`, `bad : 𝔽` and `bad : [0 = 0]` with no body, at every door. These sorts stand as a Π's
/// `bad = bad`, by the id that `bad` would get. To its own terms that id does not exist, so "recursion is
/// `bad = λ A x i. λ [i = 0]. [i = 0 ↦ x | … | r = 0 ↦ t]`: a system of 2¹⁵ + 1 clauses, a run of 2¹⁶ + 2
/// `c {ls} xs`: the form of a constructor that takes dimensions.
/// `checking` was begun on another session".
/// `coe 0 1 (z. T {α} A) pt`. The grammar has no `coe`: "the parameters never vary in a boundary".
/// `data D : (k : Two) → Type 0 = c : ((y : Two) → D a) → D a`, with the fault for the index's
/// `data name : indices → Type 0` with the constructors `cons`.
/// `data X : (k : F lit) → Type 0`.
/// `data X : (n : ℕ) → Type 0` with `c : X lit`, and with `c : (x : X lit) → X zero`.
/// `data X : Type 0` with `c : (f : (y : F lit) → X) → X`.
/// `data ℕ : Type 0 = zero | suc (n : ℕ)`.
/// `docs/kernel/raw-terms.md`, section 3, and the documentation of `enum Tm`, and from no walk of the
/// `early = late` is prepared before `late`, naming the id that `late` will get, and is shown to
/// `Ext (ī). A [φ₁ ↦ u₁ | …]` with `dims` binders, from `A, φ₁, u₁, …`.
/// `f i`, `f 0`, `f ⊤` and `f *`. An external term "is a TERM", though the walk takes all four as
/// `f` and `f a a` as the face, and `node (f a)`. "B1 at n is a field with `n + |ā|` infinitary domains",
/// `fcoe 0 1 (Ix a) mk`: the line is `Ix a` and not `z. Ix a`, "a malformed line".
/// `fcoe 0 1 (z. T {α} A) pt`. A formal coercion stands "at a sort with `Δ_τ` not empty".
/// `fcoe x 1 (z. Ix a) mk`, where `x` is a field of type `Two`. The ends of a coercion in a face
/// `Globals::bind_native_literals`, "Errors": "the sort bound to another extension".
/// `hcom 0 1 (Ix a) [] mk`. (`fcoe 0 1 (z. Ix a) mk` is among the twins above.)
/// `hcom 0 1 (T A) [] pt`: the sort without the declaration's level. (The text front end refuses this itself.)
/// `hcom 0 1 (T {0} A) [] pt`: the sort at a level that is not the declaration's own `α`.
/// `hcom 0 1 (T {α} A) [] pt`, the same with the tube `i = 0 ↦ z. pt`, and `fcoe 0 1 (z. Ix a) mk`.
/// `hcom 0 1 (T {α} A) [i = 0 ↦ pt] pt`: the tube is `pt` and not `z. pt`, "a malformed tube".
/// `hcom 0 1 (T {α} A) [i = 0 ↦ tube] pt`, in the scope of [`with_face`].
/// `hcom 0 1 ty [] cap`.
/// `hcom 0 1 ty [] mk` and `fcoe 0 1 (z. ty) mk`, for `ty` one of `Ix` and `Ix a a`. The index terms are
/// `hcom 0 1 ty [] pt` for `ty` one of `O {α} A`, `T {α}` and `A`. A face is composed at "this
/// `last {α} A i`: the constructor in its own face. A face applies "an earlier constructor WITH
/// `loop {0}`, where the circle was declared with no level parameter. The twin: `loop {}`.
/// `node leaf`. "B2, B3, B5 and B6 stand at 0 only", and `node`'s field takes an argument.
/// `ok : (i : 𝕀) → Two [i = 0 ↦ a] = λ i. in_s a`.
/// `op : ℕ → ℕ → Two {0}`, for `data Two {ℓ} : Type ℓ = a ∣ b`: an enumeration has no level parameter.
/// `pt A`: a point constructor is applied to exactly its fields, and `pt` has none.
/// `R {0}`, where the record `R` was declared with no level parameter. The twin: `R {}`.
/// `r, s, A, a`, then groups of `group` parts, of which the second is a tube.
/// `record R : Type 1 = { f : Type 0 → Type 0 }` at both of its checked doors, with no step to
/// `s` of a literal, where a function is due.
/// `seg {0} A i`: an earlier constructor at a level that is not the declaration's own `α`.
/// `seg {α} A #2`: the dimension argument is the first index past the face's context `A, i`.
/// `seg` in the form of a point constructor. In a face, "as elsewhere", a constructor that takes
/// `T {v u}`, a definition; `S {v u} = pt | ln [i]`; `R {v u}`, a record with no field.
/// `Type 0 = 0`, as a face of an extension type over one dimension. `Terms::ext_cof_closed` asks
/// `Type 1` and its element `Type 0`: the type and the body of a definition of no interest.
/// `z : X ∣ s : (Two → X) → X` has the arities that the extension peels into. But a literal would peel to
/// `z. t`
/// `zero` of no byte, `suc` of the number before of any other payload.
/// `α + (LIMIT + 1)`. `Level::from_summands`: "`None` past [`Level::LIMIT`]". The twin:
/// `α + LIMIT`.
/// `λ A f x. f x .g` at `(A : Type 0) → (A → A) → A → A`, and `A` has no field. The twin has no projection.
/// `λ x. leaf` as the face, and `node (λ x. λ x. leaf)`. "At 0 there is no B4."
/// A `Faulty` with one literal, the first constructor, which must have no fields: binding opens it.
/// A bare binder `z. t` and the body of an extension type are text of no class. Each stands only where
/// a binder whose variable it gave another class, would let in what is no raw term.
/// A class of raw text (`docs/kernel/raw-terms.md`, section 2). The first four are the classes of
/// A constructor of sort #1, in a declaration whose one sort is #0. "every constructor's target
/// A cubical form, for [`on_trust_beneath_each_cubical_form`], written out by hand from
/// A declaration with no sort. "at least one sort" is the first condition on a signature's shape
/// A definition, a sort, a record and a constructor named `N`, each in a load, after each of the
/// A face on two ends is refused, and the words say whether it always holds or never does (`docs/kernel/hits.md`, "Constructors").
/// A field `r : (ȳ : doms) → X`.
/// A form whose run has no fixed length stands at several sizes, so that a pass that read only its
/// a form writes it, and there nothing else may stand (`docs/kernel/raw-terms.md`, sections 3 and 6).
/// A level that is out of bounds, with what is said of it: one that is too large to write, and a
/// A load begun on one session and finished by another. `Globals::finish_checking` panics "If
/// A part of a form: the class of text that it asks for, and the classes of the variables that the
/// A record prepared under the name of an installed definition, then submitted. "The front doors
/// A refusal on trust leaves the name free and the session fit for use: `bad : T {ℓ, 0}` with `ℓ` too
/// A second extension bound to the sort that the first is bound to.
/// A session with both extensions enabled.
/// A session's arena can be sized by hand (`ArenaCapacity`'s fields are public). One with no room for the
/// A universe that holds `Type 0` and `Type α`, whichever stands at a place.
/// An extension that has no scalar literals, bound to a sort.
/// An extension with the caller's `peel` and `construct`, for a pair that do not undo each other.
/// An item that bears `name`: as a definition, a sort, a record, the second constructor and the
/// An operation's result type is the extension's sort or "an enumeration (one plain sort without parameters or
/// and `f` has one.
/// are "dimensions in scope or `0`/`1`".
/// are bound there. `of_an_unbound_index` is what is due for the first fault.
/// argument. The other parts hold plain text of their classes. The twins have in the part under test
/// arguments.
/// as it is made, as the prelude's text is read, and inside the check of a built-in definition.
/// asked on trust alone: at this size the checked door stops it at a limit.
/// Asserts that `declare`'s declaration is admitted at both doors, what they say of three faults in each place
/// Asserts that `verdict` is a refusal of the kind `said` whose message has `words` in it.
/// before it is installed: what later asks for the declaration's universe evaluates `Type ℓ` with
/// before it. In each place in turn: the first index that is not bound there, the first level, and
/// before typing" (`soundness-ledger.md` I12). The twin: the payload `5`.
/// Both doors refuse with the kind `said`.
/// class alone. None is well typed, so they are asked on trust alone.
/// Constructor #9 of the circle, which has two, and constructor #1 of data declaration #99, each in
/// constructor and as the field of a record.
/// declaration's sort at its own level parameters and exactly its parameter variables"
/// declaration's, then the motives' universe.
/// declared together is none, nor is the circle. The twin has three constructors.
/// Declares a type and gives it with an element of it.
/// Definition #99 in 13 places of the forms that are not cubical. On trust nothing else reads the
/// Definition #99 in three more places of a data signature:
/// definition #99, a hole, the first index that is not bound, plain text of each class that the part
/// Definition #99, in a session with fewer. The twin: a definition of the session.
/// definition #99. On trust nothing is typed, and they are refused all the same.
/// dimension.)
/// dimensions is the constant applied to the parameters, its fields and its dimensions.
/// dimensions" (`hits.md`, "This stage").
/// directly can.
/// does not take, each bound variable of another class than the part's, and a proof variable as an
/// domain alone (`docs/kernel/raw-terms.md`, section 2): `bad : 𝕀` would be a closed dimension that is
/// doors: side by side, and with another item of the holder's kind between them. A name is tested
/// each door after `late` was admitted. The twin: the two prepared in the other order.
/// Each kind of constant that takes level arguments, with how many: an eliminator takes the
/// Each type of a declaration has its own context: a parameter sees the parameters before it; a record's
/// exist, in the form of a constructor that takes dimensions; each also with a level too many.
/// field, those and the fields before it; a constructor's field, the parameters and the EXTERNAL fields
/// first clause, dimension, index, tube or side would be seen.
/// form added to `Tm` stops this file from compiling until it has an arm here. Whoever puts it in the
/// form binds over it, the outermost first.
/// four was installed. A name is tested "against the session's tables" (`signatures.md`, "Names").
/// from 0 in the load.)
/// impossible to express" (`Globals::add_definition`).
/// in turn, and that the twins are admitted on trust. `declare` makes it, over one level parameter `α`, from
/// in" (`signatures.md`, "Duplicates"): so they are judged last to first. The later one is refused,
/// It holds the last clause to its classes too. The last face is `x = 0`: `x` is bound, but it is a
/// Its mirror: `pt {α} A`, a point constructor in the form of one that takes dimensions. It has the
/// kernel's own names, or for its built-in definitions, is an `Err` of `Globals::try_with_limits`. Each
/// kernel's.
/// large, and then its twin under the same name, in one session.
/// last arm owes `CUBICAL` its entries, and raises the 23 in the test.
/// level parameters whose constructors have no fields)" (`Globals::bind_native_op`). One of two sorts
/// Naturals below 256 as literals of the sort `ℕ`: no byte for 0, else the number. The kernel knows it under the name `nat`.
/// neither 0 nor 1. The walk refuses them, so the door on trust does too. The twin: `bad : Type 0`.
/// nowhere in its body. "`scope_check` refuses any other literal, and a non-canonical payload,
/// number of arguments that the form wants, the parameter alone. No text can write it: a term built
/// of a cubical subtype, and `Two` is none. No document names the kind. The twin:
/// of variable: `x` itself, `x = x`, `λ [x = x]. Type 0` or `λ [x]. Type 0`. For a proof it is
/// On trust a signature of a wrong shape is refused in words that name what is wrong with it.
/// On trust only the walk judges a term (`docs/soundness-ledger.md` I13). A part that it left out, or
/// One more than the largest level that a term may hold (`interface.md`: `LevelTooLarge`).
/// one of the signature's terms, and on trust the scope pass is the only thing that can refuse it
/// parameter where there is none.
/// parts, whose last clause alone has `r` and `t` (as indices) in place of `i` and `x`.
/// plain text of each class that it takes, or a bound variable (but a proof's) at a place for its
/// prepared and admitted. The twin is [`with_extensions`].
/// read under a binder too many, would let an open term in. A part that it read at another class, or
/// refuse a declaration for the first of its names that breaks the rule" (`signatures.md`,
/// second sort of a declaration. Its other names are made of `tag`.
/// sees the items before it and no later one, though the later one has been admitted and published.
/// So each part of the 23 cubical forms that have parts holds in turn, under the binders over it:
/// sort and every recursive field's sort in range" (`data.rs`, `check_shape`).
/// Such a literal "exists in a session only if" the extension is both (`soundness-ledger.md` I12).
/// table is tried at every size from nothing up to the least at which the session opens, the other two at
/// take: each refuses it for the limit and leaves its name free. The twins have the usual limit.
/// term (`docs/soundness-ledger.md` I13). The twin, on trust alone, for the forms are not well
/// term and no dimension. (An ill-typed TERM in the last clause cannot be told from an honest one at
/// Text of the class `asked` that holds `x`, a variable of the class `of`, at a place for no other class
/// that `result` declares.
/// that takes dimensions is written `Tm::PathCon` (`syntax::Tm::Con`). No document names the kind.
/// The checked door refuses with the kind `said`, the door on trust with `InvalidSignature`.
/// The door on trust types nothing, so there the scope pass alone refuses (`interface.md`, "The
/// The first constructor that `Two` does not have, #2. The twin: #1.
/// The first constructor the circle does not have, #2, and the first data declaration that does not
/// The first index that is not bound: 0 in the empty context, and 1 under one binder.
/// The first sort of `data` and its first constructor.
/// The first sort that `Two` does not have, #1, with no level and with one too many.
/// the form of a constructor that takes dimensions.
/// the least size that `ArenaCapacity::with_nodes` gives. So the arena fills at every place where it can:
/// the level arguments it was given. The twin: `{u} … : Type u`.
/// The line of a `tcoe` holds the name of a data sort, and then terms. Nothing else stands for the name, whatever its value, and no term stands for the line.
/// The number of `nat`'s comparison, which answers in an enumeration.
/// The payload `5, 0`, which the extension does not call canonical, in the TYPE of a definition and
/// The pieces a test writes the face `m` of [`with_branching_face`] from.
/// The pieces a test writes the face `m` of [`with_face`] from.
/// The plainest text of a class: `0`, `⊤`, `*`, `Type 0`, `𝕀 → Type 0`, `𝕀`.
/// The run `p` with `z.` written round each of `lines`.
/// The same of a data declaration, for its sort's name.
/// The same three declarations over the level parameters `names`.
/// The scope pass reads a long run to its end. A pass that took the run's length in sixteen bits
/// The sort of data declaration #99, in a session with one. The twin: that one's.
/// The twin, then the fault: 2 as the extension writes it, and 2 with a zero byte after it.
/// The twin: the extension bound.
/// The twins are [`CUBICAL`]'s. Below, `r` is `0` and `t` is `Type 0`. (`Terms::add` takes no `@` without a
/// The twins of the faces below, each with its fault mended: `pt`, `seg {α} A i`,
/// The twins of the faces below: `f a`, `node f`, `node (λ x. f x)`, `node (λ x. leaf)` and
/// The twins: nothing installed, and "constructors of different declarations may share a name".
/// The universe that a data type or a record declares for itself, out of bounds. It is a level, not
/// this size: each clause is compared with all before it, and the step limit comes first.)
/// Two items named `N` in ONE load, each of the five kinds after each, at each of the load's four
/// Type α = pt | seg [i] [i = 0 ↦ pt | i = 1 ↦ pt] | last [i] [i = 0 ↦ m]`, for the face `m` given.
/// type, for the infinitary domain and for the recursive field's index.
/// typed: `Type 0` in that place.
/// unless both are constructors: "constructors of different declarations may share a name"
/// variables too.
/// walk"), and an eliminator can stand as the "type". The twin, on trust: every level 0.
/// What `Globals::add_data` says of `sig`, written around the literal with the payload `bytes`.
/// What `Globals::bind_native_literals` says of the one extension of `extensions` at the sort `X`, declared
/// What `Globals::bind_native_op` says of `op : ℕ → ℕ → R = λ m n. r` as `nat`'s comparison, for the type `R` and its element `r`
/// What a checked door (`Globals::add_data` and its like) and the door on trust
/// What a test writes its declaration from.
/// What is handed to a door.
/// What is planted in a place of a declaration: built from the number of variables bound there.
/// what stands at its places (`Type 0` wherever no fault is). `places` names each and says how many variables
/// What stands in the part under test: its name, and the text.
/// What the door on trust says of what `make` builds, in a session that `new` opens.
/// What the doors say of `bad : (i : 𝕀) → S¹ = c`, for the constant `c` made of the circle.
/// What the doors say of `bad : Two = body`.
/// What the doors say of the type that `ty` builds, as `bad : Type 0 = ty`, as the field of a
/// What the doors say of what `make` builds, each in a session of its own, which `new` opens.
/// What the doors say, after `data At : (n : ℕ) → Type 0` with no constructor, of
/// What the doors say, after `data O {α} (A : Type α) : Type α = o`, of `data T {α} (A : Type α) :
/// What the doors say, after `Two`, of `data Ix : (x : Two) → Type 0 = mk : Ix a | last (x : Two)
/// What the doors say, after `Two`, of `data W : Type 0 = leaf | node (g : Two → W) | last (f : Two → W)
/// What the load's doors say of the item that `prepare` makes, alone in its load, in a session
/// where `install` has run.
/// Where a form stands.
/// Whether [`CUBICAL`] owes the form an entry. There is an arm for each form and no catch-all, so a
/// whether a face "is built from those binders and `0`, `1` alone". The twin: `i = 0`.
/// which panics "If a client's item has already been admitted (or prepared)"): each kind of item,
/// with the constructors that `cons` makes.
/// would see the first clause only, and the door on trust would admit an open term. The twin is
];
];
const ADMITTED: Doors = Doors {
const BEARERS: [fn(&mut Globals, &str, &str) -> PreparedItem; 5] = [
const CLASSES: [Class; 6] = [
const COMPARE: usize = 5;
const CONSTANTS: [(&str, usize); 5] = [("T", 2), ("S", 2), ("elim S", 3), ("R", 2), ("ln", 2)];
const CUBICAL: [Cubical; 41] = {
const fn of_shape(
const I: u32 = 1;
const ONLY_THE_PADDED_IS_REFUSED: (Result<(), ErrorKind>, Result<(), ErrorKind>) =
const UNBOUND: u32 = 4;
const X: u32 = 2;
enum Candidate {
enum Class {
enum Stands {
fn a_binder_too_few_or_too_many() {
fn a_constructor_of_a_sort_the_declaration_does_not_have() {
fn a_data_declaration_with_no_sort() {
fn a_declared_universe_out_of_bounds() {
fn a_definition_that_names_itself() {
fn a_face_at_the_sort_at_another_number_of_index_terms() {
fn a_face_coerced_along_a_line_that_is_no_binder() {
fn a_face_coerced_at_a_sort_that_has_no_index() {
fn a_face_coerced_from_an_end_that_is_no_dimension() {
fn a_face_coerced_with_coe() {
fn a_face_composed_at_a_type_that_is_not_the_sort_at_its_parameters() {
fn a_face_composed_at_the_sort_at_other_levels() {
fn a_face_composed_at_the_sort_without_its_level() {
fn a_face_composed_with_a_tube_that_is_no_binder() {
fn a_face_of_an_extension_type_that_equates_something_that_is_no_dimension() {
fn a_face_on_two_ends_is_told_whether_it_always_or_never_holds() {
fn a_face_that_is_no_cofibration_in_the_last_of_32_769_clauses() {
fn a_face_with_a_binder_where_no_argument_is_wanted() {
fn a_face_with_a_constructor_where_an_argument_is_wanted() {
fn a_face_with_a_field_at_another_number_of_arguments_than_are_wanted() {
fn a_face_with_a_field_given_an_argument_that_is_no_term() {
fn a_face_with_an_earlier_constructor_given_a_field_too_many() {
fn a_face_with_an_earlier_path_constructor_at_other_levels() {
fn a_face_with_an_earlier_path_constructor_at_the_first_index_that_is_not_bound() {
fn a_face_with_an_earlier_path_constructor_in_the_form_of_a_point_constructor() {
fn a_face_with_an_earlier_point_constructor_in_the_form_of_a_path_constructor() {
fn a_face_with_the_constructor_itself() {
fn a_level_argument_out_of_bounds_in_a_declared_type() {
fn a_level_that_adds_more_than_the_limit_to_a_parameter() {
fn a_literal_that_is_not_canonical_as_an_index() {
fn a_literal_that_is_not_canonical_in_the_domain_of_an_infinitary_field() {
fn a_literal_that_is_not_canonical_in_the_type_of_a_definition() {
fn a_literal_that_is_not_canonical_in_the_type_of_an_index() {
fn a_load_finished_by_another_session() {
fn a_long_system(g: &mut Globals, r: u32, t: u32) -> Candidate {
fn a_name_that_was_refused_on_trust_is_free() {
fn a_native_operation_into_a_type_that_is_no_enumeration() {
fn a_native_operation_into_an_enumeration_over_a_level() {
fn a_path_constructor_in_the_form_of_a_point_constructor() {
fn a_prepared_data_declaration_whose_name_is_taken() {
fn a_prepared_record_whose_name_is_taken() {
fn a_projection_that_the_type_does_not_have_is_not_admitted() {
fn a_record_whose_check_runs_past_a_limit() {
fn a_sort_bound_to_two_extensions() {
fn alpha_plus_two() -> Level {
fn an_arena_too_small_for_the_prelude() {
fn an_assumption_at_the_interval_the_cofibrations_or_a_proof() {
fn an_element_of_a_subtype_at_a_type_that_is_none() {
fn an_item_of_a_load_named_like_an_earlier_one_of_the_load() {
fn an_item_of_a_load_named_like_an_installed_one() {
fn an_item_that_names_a_later_item_of_its_load() {
fn an_unbound_index_in_the_last_of_32_769_clauses() {
fn as_a_loop(c: impl Fn(&Terms, DataId) -> TmId) -> Doors {
fn as_a_two(body: impl Fn(&Terms, DataId) -> TmId) -> Doors {
fn as_a_type(ty: impl Fn(&mut Globals) -> TmId) -> [Doors; 3] {
fn at_both_doors(make: impl Fn(&mut Globals) -> Candidate) -> Doors {
fn at_both_doors_of(new: impl Fn() -> Globals, make: impl Fn(&mut Globals) -> Candidate) -> Doors {
fn at_each_place(
fn binding_an_operation_into(result: Declares) -> Result<(), Error> {
fn bound_to_x(
fn declared(bytes: &[u8], sig: impl Fn(&Written) -> DataSig) -> Result<(), ErrorKind> {
fn declared_over(g: &mut Globals, names: &[&str]) -> OverTwoLevels {
fn ext(ts: &Terms, dims: u32, p: &[TmId]) -> Tm {
fn extensions_enabled_after_an_item_was_prepared_or_admitted() {
fn family(name: &str, indices: Vec<(String, TmId)>, cons: Vec<ConSig>) -> DataSig {
fn first_of(data: DataId, g: &Globals) -> (TmId, TmId) {
fn hcom(ts: &Terms, ty: TmId, cap: TmId) -> TmId {
fn hcom_with_tube(s: &Scope<'_>, tube: TmId) -> TmId {
fn in_a_load(install: fn(&mut Globals), prepare: fn(&mut Globals) -> PreparedItem) -> Doors {
fn is_cubical_with_parts(t: Tm) -> bool {
fn kind<T>(r: Result<T, Error>) -> ErrorKind {
fn line(ts: &Terms, t: TmId) -> TmId {
fn literals_for_a_sort_with_an_infinitary_field() {
fn literals_of_an_extension_that_has_none() {
fn mentioning(ts: &Terms, x: TmId, of: Class, asked: Class) -> TmId {
fn naturals(g: &mut Globals) -> SortRef {
fn on_trust_a_definition_that_does_not_exist() {
fn on_trust_a_definition_that_does_not_exist_beneath_each_form() {
fn on_trust_a_definition_that_does_not_exist_in_three_places_of_a_signature() {
fn on_trust_a_literal_of_an_extension_with_no_sort() {
fn on_trust_a_path_constructor_at_the_wrong_number_of_levels() {
fn on_trust_a_path_constructor_that_does_not_exist() {
fn on_trust_a_point_constructor_in_the_form_of_a_path_constructor() {
fn on_trust_a_record_former_at_the_wrong_number_of_levels() {
fn on_trust_a_signature_of_a_wrong_shape_is_told_which() {
fn on_trust_a_sort_of_a_declaration_that_does_not_exist() {
fn on_trust_beneath_each_cubical_form() {
fn on_trust_of(
fn on_trust_the_first_index_and_level_that_are_not_bound_in_each_place_of_a_declaration() {
fn on_trust_the_first_index_that_is_not_bound() {
fn on_trust_the_first_path_constructor_that_does_not_exist() {
fn on_trust_the_first_point_constructor_that_does_not_exist() {
fn on_trust_the_first_sort_that_does_not_exist() {
fn on_trust_the_line_of_a_tcoe_names_its_sort() {
fn out_of_bounds() -> [(Level, ErrorKind); 2] {
fn over_two_levels(g: &mut Globals) -> OverTwoLevels {
fn path(ts: &Terms, data: DataId, con: u32, ls: &[Level], xs: &[TmId]) -> TmId {
fn payload(n: u8) -> Vec<u8> {
fn peeled(bytes: &[u8]) -> Peeled {
fn plain_text(ts: &Terms, class: Class) -> TmId {
fn planted(name: impl Into<String>, text: impl Fn(&Terms) -> TmId + 'static) -> Planted {
fn recursive(doms: Vec<(String, TmId)>) -> FieldSig {
fn refused(said: ErrorKind) -> Doors {
fn refused_alike(said: ErrorKind) -> Doors {
fn refused_in_the_words(verdict: Result<(), Error>, said: ErrorKind, words: &str) {
fn the_faces_below_are_admitted_when_they_count() {
fn the_faces_below_are_admitted_when_well_formed() {
fn too_large() -> Level {
fn type0_in_type1(g: &Globals) -> (TmId, TmId) {
fn with_a_literal_in_the_type(bytes: &[u8]) -> Doors {
fn with_branching_face(m: impl Fn(&Branching<'_>) -> TmId) -> Doors {
fn with_coercion(r: impl Fn(&Terms) -> TmId, line: impl Fn(&Terms, TmId) -> TmId) -> Doors {
fn with_coercion_from(r: impl Fn(&Terms) -> TmId) -> Doors {
fn with_extensions() -> Globals {
fn with_face(m: impl Fn(&Scope<'_>) -> TmId) -> Doors {
fn with_indexed_face(m: impl Fn(&Terms, [TmId; 3]) -> TmId) -> Doors {
fn with_lines(ts: &Terms, p: &[TmId], lines: impl Fn(usize) -> bool) -> Args {
fn with_tubes(ts: &Terms, p: &[TmId], group: usize) -> Args {
fn with_two_and_with_two_padded(
impl Branching<'_> {
impl Cubical {
impl NativeExtension for Bytes {
impl NativeExtension for Faulty {
impl OverTwoLevels {
impl ScalarLiterals for Bytes {
impl ScalarLiterals for Faulty {
static EXTENSIONS: [ExtensionRef; 2] = [&Bytes("nat"), &Bytes("other")];
struct Branching<'a> {
struct Bytes(&'static str);
struct Cubical {
struct Doors {
struct Faulty {
struct OverTwoLevels {
struct Scope<'a> {
struct Written {
type Declares = fn(&mut Globals) -> (TmId, TmId);
type InAPlace = fn(&Terms, u32) -> Tm;
type Part = (Class, &'static [Class]);
type Planted = (String, Box<dyn Fn(&Terms) -> TmId>);
use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
use antt_terms::globals::{ItemRef, PreparedItem};
use antt_terms::level::{Level, LevelParam};
use antt_terms::native::{
use antt_terms::record::RecordSig;
use antt_terms::store::Limits;
use antt_terms::syntax::{
use antt_terms::trust::TrustedAdmission;
use antt_terms::{Error, ErrorKind, Globals, StackBudget};
use common::*;
use common::Words;
use crate::common;
use crate::judged::judged;
use std::panic::{AssertUnwindSafe, catch_unwind};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
};
