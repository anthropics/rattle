





















































































                                    .or(p.downcast_ref::<&str>().copied())
                                    .unwrap_or("with no words");
                                let words = (p.downcast_ref::<String>().map(String::as_str))
                                tally.failures.push(format!("{shown}: a panic: {words}"));
                            "an inserted text holds a blank, at byte {at} of the edited text"
                            ..outermost(levels.clone())
                            _ => None,
                            around,
                            around: binders[k].len() - 1,
                            Err(p) => {
                            levels: binders[k][around].levels.clone(),
                            Ok(one) => tally.add(one),
                            Tm::Let(_, _, it, _) => Some((it, around)),
                            twin: first + j,
                            value,
                            value: Some((x, pair[k].1)),
                            }
                        && let at = toks.span(*t).start as usize
                        && ranges.iter().any(|r| r.contains(&at))
                        ));
                        // (a panic is that file's failure, and the others are still run)
                        binders[k].len() - 1
                        binders[k].push(Binder {
                        binders[k].push(Binder {
                        broken.push(format!(
                        continue;
                        let one = || one_file(path, &shown, places, seed, &scratch, stack);
                        let shown = format!("{tree}/src/{shown}");
                        let shown = path.strip_prefix(&root).unwrap_or(path).display();
                        let value = match forms[k] {
                        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(one)) {
                        None => twins[k] = Some(binders[k][at].twin),
                        Some(value) => pair[k] = value,
                        }
                        });
                        });
                        };
                     {others:?} with {}",
                    "{form:?} carrying {carries:?} with {} children, against {other:?} carrying \
                    (kid, under)
                    .1
                    .unwrap_or_else(|| panic!("ANTT_ORACLE_TREES: no tree `{w}`"))
                    apart.run(ts, &format!("{name}'s field {k}'s index"), *indices);
                    arity,
                    binders[k].push(outermost(levels.clone()));
                    delete: 0,
                    for x in arguments.into_iter().rev() {
                    format!("recursive at sort {sort}, arity {arity}")
                    if let Item::Underscore(t) = item
                    indices,
                    insert: insert.to_string(),
                    kids.len(),
                    let (kid, more) = [one, other][k];
                    let at = (0..i.0).fold(pair[k].1, |at, _| binders[k][at].around);
                    let levels: Option<Rc<[Level]>> = Some(levels.into());
                    let mut tally = Tally::default();
                    let Some((Carried::Item(_, _, levels), body, arguments)) = call else {
                    let under = (0..more as usize).fold(pair[k].1, |around, j| {
                    match binders[k][at].value {
                    offset: at(word),
                    other_kids.len()
                    pair[k] = (body, binders[k].len() - 1);
                    return false;
                    sort,
                    tally
                    Tm::DataTy(sort(i, j), ls),
                    Tm::Elim(sort(i, j), ls),
                    Tm::PathCon(con(i, j), ls),
                    while let Some(path) = files.get(next.fetch_add(1, Ordering::Relaxed)) {
                    {
                    }
                    }
                    }
                    }
                    });
                    };
                 at one place with different names: {first:?}",
                "  left : Side\n  right : ℕ → Side\n",
                "  right : ℕ → Side\n  left : Side\n",
                "change {k} does not lie on characters of the text: {c:?}"
                "change {k} does not stand after the one before it: {c:?}"
                "const : {A B : Type 0} → A → B → A",
                "const : {B A : Type 0} → B → A → B",
                "id : {A : Type 0} → (x : A) → A",
                "id : {A : Type 0} → A → A",
                "one = id (suc zero)\n  where\n  unused : ℕ\n  unused = zero\n",
                "one = id (suc zero)\n",
                "the answer says that the file stopped, and it checks: {}",
                "the text given for the blank at byte {at} is in no change: {given}"
                "{:?} definitions, data and record declarations became {:?}; the first two definitions \
                "{:?}, {:?}",
                "{kind} {} ({terms} terms)\n  became {} ({now} terms)",
                && !self.same_as_promised(t, u)
                ("const (suc", "const {A = ℕ} {B = ℕ} (suc"),
                ("id (suc", "id {A = ℕ} (suc"),
                ));
                *mine.entry(kind).or_default() += n;
                ..by_hand("", &[])
                ..by_hand(TEXT, &[("id (suc", "id {A = ℕ} (suc")])
                .extend(terms.map(|(what, t)| (format!("{name}'s {what}"), *t)));
                .find(|(d, e)| less_its_number(&d.name) != less_its_number(&e.name))
                .map(|(d, e)| format!("{} against {}", d.name, e.name));
                .terms
                // (what was met on the way here was not walked to its end)
                ]);
                after.terms().get(u)
                antt_terms::with_large_stack(move |stack| {
                apart.terms.push((format!("{name}'s face {face:?}"), *t));
                ask: 0,
                assert!(add(&mut g, [taken.as_str(); 3]).is_err());
                assert_eq!(rows(&g), before.map(|n| n + 1));
                at: antt_elab::span::Span::new(0, 0),
                base.plain, after.plain
                base.terms().get(t),
                binder: antt_elab::ast::ImplicitBinder::in_braces("A"),
                blank: Blank::Implicit,
                boundary,
                changes: vec![Change {
                continue;
                continue;
                continue;
                continue;
                could_not_tell: false,
                dims,
                dir: cache.to_path_buf(),
                false => {}
                false if p.extension().is_some_and(|x| x == "antt") => files.push(p),
                FieldKind::Ext => "external".to_string(),
                FieldKind::Rec {
                fillings: vec![filling],
                fn_ty,
                for (k, call) in calls.into_iter().enumerate() {
                for item in items {
                forms.extend([
                g.datas().iter().flatten().count(),
                g.defs().iter().flatten().count(),
                g.records().iter().flatten().count(),
                held(g),
                held(h)
                i == j,
                if twins[0] != twins[1] {
                indices: Vec::new(),
                known
                let (head, body, arguments) = self.call_of_a_line(k, pair[k].0)?;
                let before = rows(&g);
                let Expr::Seq(items) = e else { continue };
                let first = binders[0].len();
                let known = PORTS.iter().find(|p| p.0 == w);
                let rows = |g: &Globals| [g.defs().len(), g.datas().len(), g.records().len()];
                matches!(&calls, [Some(a), Some(b)] if a.0 == b.0 && a.2.len() == b.2.len());
                moved.push(format!("{kind} {}: its {what} moved: {parted}", base.plain));
                name: data.to_string(),
                None => it,
                of: "id".to_string(),
                outcome: Ok(given.to_string()),
                return Err(format!(
                return false;
                same,
                self.met.clear();
                Some((carries(k, head, &binders[k][pair[k].1]), body, arguments))
                Some(given) => at_levels(it, given),
                sort_tm,
                stopped.why
                threads: 0,
                Tm::App(k, l),
                Tm::Bind(x, k),
                Tm::Cap(run),
                Tm::CLam(x, k),
                Tm::CofAnd(k, l),
                Tm::CofEq(k, l),
                Tm::CofOr(k, l),
                Tm::Con(con(0, 0), run),
                Tm::Con(con(0, 1), run),
                Tm::Con(con(1, 0), run),
                Tm::Def(ids[0].0, ls),
                Tm::Def(ids[1].0, ls),
                Tm::Ext(x, k),
                Tm::ExtApp(run),
                Tm::ExtBody(k, l),
                Tm::ExtLam(x, k),
                Tm::HCom(run),
                Tm::ILam(x, k),
                Tm::InS(k),
                Tm::Lam(x, k),
                Tm::LamP(k, l),
                Tm::OutS(k),
                Tm::Pi(x, k, l),
                Tm::PrfType(k),
                Tm::RecordTy(ids[0].2, ls),
                Tm::RecordTy(ids[1].2, ls),
                Tm::Spec(run),
                Tm::Sys(run),
                Tm::TCoe(run),
                Tm::The(k, l),
                todo.push([0, 1].map(|k| {
                todo.push(pair);
                true => dirs.push(p),
                while let (Tm::Var(i), None) = (both[k].get(pair[k].0), twins[k]) {
                why: "it stopped".to_string(),
                || carried[0] != carried[1]
                || carries != others
                || kids.len() != other_kids.len()
                || kids[0].len() != kids[1].len()
                }
                }
                }
                }
                }
                } => {
                })
                }));
                }],
             {composes:?}, indexed hypotheses {indexed_hyps}, method {method_index}, faces {faces:?}"
            "" => assert_eq!(said, "", "answer {k}"),
            "" => assert_eq!(said, "", "answer {k}"),
            "; constructor {name} of sort {sort}, {dims} dimensions, fields {fields:?}, {kinds_plain:?}, \
            "antt-fillings-oracle-{}-{}",
            "for this test"
            "the edited text does not parse: {}",
            "{tree}: {} blanks got a text, and at least {floor} should: the tree's line says what the others were declined for",
            "{} declarations became {}; the first that moved: {first:?}",
            &[
            &[(
            &[(
            &[(
            &[(
            &[("  snd : Side", "  other : Side")],
            &[("  snd : Side", "  snd : ℕ")],
            &[("(suc zero)", "(suc (suc zero))")],
            &[("_ (once", "(ℕ → Nat) (once")],
            &[("_ (once", "(ℕ → ℕ) (once")],
            &[("_ (same", "(X → Y) (same")],
            &[("const x y = x", "const x = λ _. x")],
            &[("id (suc zero)", "id (id (suc zero))")],
            &[("id (suc", "id {A = (suc")],
            &[("id (suc", "id {A = _} (suc")],
            &[("id (suc", "id {A = ℕ → ℕ} (suc")],
            &[("keep (far", "keep {a = R.same (ℕ → ℕ) k} (far")],
            &[("keep (u", "keep {a = R.same (Nat → ℕ) h} (u")],
            &[("keep (u", "keep {a = R.same (ℕ → Nat) h} (u")],
            &[("right : ℕ → Side", "right : (ℕ → ℕ) → Side")],
            &[("two : ℕ", "three : ℕ\nthree = zero\n\nabbrev two : ℕ")],
            &[("two : ℕ\n", "two : Nat\n")],
            &[("{A = _}", "{A = (has Nat).It}")],
            &[("{A = _}", "{A = (has ℕ).It}")],
            &[("{A = _}", "{A = ℕ}")],
            &[(f, a), (g, b)],
            &[(f, a)],
            &[(f, b)],
            &[(g, a), (f, b)],
            &[(g, a)],
            &[][..],
            (
            ("computation rule's left side", lhs),
            ("computation rule's right side", rhs),
            ("eliminator's type", elim_ty),
            ("formation type", formation_ty),
            ("one", &[0, 0]),
            ("one", &[0][..]),
            ("one", &[1]),
            ("term", ctor_tm),
            ("two", &[0]),
            ("type", ctor_ty),
            (&mut self.blanks, other.blanks),
            (&mut self.declined, other.declined),
            (g.add_definition(&format!("passing{k}"), &[], large, small)).expect("well typed");
            )
            ));
            ));
            ));
            ));
            );
            )],
            )],
            )],
            )],
            )],
            )];
            ..by_hand("", &[])
            ..Sessions::new(&base.globals, &after.globals)
            ..Sessions::new(&g, &g)
            .collect()
            .collect()
            .collect(),
            .collect(),
            .collect::<Vec<_>>()
            .extend(fail(&asked, broken(path, &text, &base, &alone, stack)));
            .extend(terms.map(|(what, t)| (format!("{name}'s {what}"), *t)));
            .extend(terms.map(|(what, t)| (format!("{name}'s {what}"), *t)));
            .failures
            .flat_map(|tree| over(tree, (u64::MAX, 1), 1, 1))
            .flatten()
            .into_iter()
            .into_iter()
            .iter()
            .join("../../fixtures/surface/accept/core/ChainedImplicitsBecomeDefinitions.antt");
            .map(move |b| format!("{shown}, asked {asked}: {b}"))
            .map(|answer| broken(&path, REFUSED, &base, &answer, stack).join("\n"))
            .map(|d| (d.name.clone(), d.status.name()))
            .map(|swaps| broken(&path, text, &base, &by_hand(text, swaps), stack).join("\n"))
            .map(|text| broken(&path, text, &plainly(&path, text, stack), &stopped, stack).len())
            .map(|w| {
            .parse()
            .records()
            .terms
            .terms
            .unwrap_or_else(|_| panic!("{name}={s}: not a number")),
            .zip(h.records().iter().flatten())
            // (the mark before `two` becomes `three`'s)
            // a blank in what is inserted; a text that does not parse; a declaration more
            // a data declaration: the constructors' order; a field's type
            // a definition's type, with the same body
            // a record: a field's type; its name
            // accepted, the same normal form, another tree
            // another term of the same type; another type for an implicit, refused
            // one item more, with the declarations as they were
            // right: the omitted arguments as antt solves them; a binder named _
            ]);
            ]);
            ]);
            ]);
            ]);
            ],
            _ => assert!(said.contains(expected), "answer {k}: {said}"),
            _ => assert!(said.starts_with(&named), "answer {k}: {said}"),
            _ => None,
            add(&mut g, names).expect("admitted")
            after,
            all.with_a_text
            apart
            arguments.push(x);
            around: 0,
            assert_eq!(
            at,
            base,
            before.len(),
            Blank::Field => "implicit fields",
            Blank::Implicit => "implicit arguments",
            Blank::Implicit | Blank::Field => format!(" = {given}}}"),
            Blank::Underscore => "_",
            Blank::Underscore => given.clone(),
            broken(&path, &text, &base, &answer, stack).len()
            broken(&path, TEXT, &base, &answer, stack).join("\n")
            broken.push(format!(
            cache: Some(Cache {
            Carried::Item(place(&at.datas, s.data.0), s.sort, levels(ls))
            Carried::Nothing
            Carried::Nothing
            composes,
            con,
            cons,
            cons: Vec::new(),
            ctor_tm,
            ctor_ty,
            data: ids[data].1,
            data: ids[data].1,
            datas: places(g.datas()),
            defs: places(g.defs()),
            delete: from.len() as u32,
            dims,
            e.message.finding()
            elim_ty,
            Err(why) => *tally.declined.entry(why.kind()).or_default() += 1,
            faces = Some((dims.len(), boundary.iter().map(|b| b.0).collect::<Vec<_>>()));
            fields,
            fields: Vec::new(),
            for (&one, &other) in kids[0].iter().zip(&kids[1]) {
            for (face, t) in boundary {
            for (i, j) in [(0, 0), (0, 1), (1, 0)] {
            for (kind, n) in theirs {
            for e in cst.exprs() {
            for k in 0..2 {
            formation_ty,
            forms.extend([
            forms.extend([
            forms.extend([
            forms.extend([
            forms.extend([
            forms.extend([Tm::Coe(d, k, l, m), Tm::FCoe(d, k, l, m), Tm::V(d, k, l, m)]);
            forms.extend([Tm::Coe(k, l, m, d), Tm::FCoe(k, l, m, d), Tm::V(k, l, m, d)]);
            forms.extend([Tm::Let(x, k, l, m), Tm::SubTy(k, l, m)]);
            forms.extend([Tm::RecTy(fs), Tm::Rec(fs)]);
            forms.push(Tm::Lit(ts.lit(Lit { ext, bytes }).0));
            g.begin_group();
            g.end_group(false);
            h = (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3);
            if !met.insert(pair) {
            if !of_one && calls.iter().any(Option::is_some) {
            if !self.met.insert((t, u)) {
            if let Err(parted) = self.same_tree(t, u)
            if refusals {
            if std::mem::discriminant(&form) != std::mem::discriminant(&other)
            if std::mem::discriminant(&forms[0]) != std::mem::discriminant(&forms[1])
            if twins != [None; 2] {
            indexed_hyps,
            insert: to.to_string(),
            iota: Iota { lhs, rhs },
            kinds,
            kinds_plain.push(match kind {
            let (carries, others) = (carried(ts, at, form), carried(us, other_at, other));
            let (d, e) = (data(g.terms(), at, d), data(h.terms(), other_at, e));
            let (files, next, root) = (files.clone(), next.clone(), root.clone());
            let (form, other) = (ts.get(t), us.get(u));
            let (kids, other_kids) = (ts.children(t), us.children(u));
            let (name, ty) = ts.field(fs, k);
            let (r, s) = (record(g.terms(), at, r), record(h.terms(), other_at, s));
            let (terms, now) = (base.terms.len(), after.terms.len());
            let [at, other_at] = &self.places;
            let [at, other_at] = &self.places;
            let answer = Answer {
            let answer = Answer {
            let at = f.at.start;
            let bytes = bytes.into();
            let calls = [0, 1].map(|k| {
            let carried = [0, 1].map(|k| carries(k, forms[k], &binders[k][pair[k].1]));
            let ext = NativeRegistry::new(&TOYS).get(ext).expect("registered").0;
            let filling = fillings::Filling {
            let first = (g.defs().iter().flatten().zip(h.defs().iter().flatten()))
            let forms = [0, 1].map(|k| both[k].get(pair[k].0));
            let fs = ts.fields(fs);
            let it = carried(both[k], &self.places[k], form);
            let kids = [0, 1].map(|k| both[k].children_under(pair[k].0));
            let ls = ts.level_args(ls);
            let mut next = 0..;
            let mut twins = [None; 2];
            let n = u32::try_from(n).expect("a small level");
            let name = ts.name_str(name);
            let of_one =
            let p = e.expect("an entry").path();
            let PathCon {
            let place = |row: Option<&T>| row.and_then(|_| next.next());
            let run = ts.args(kids);
            let run = ts.args(kids);
            let same = sessions.same_tree(t, u).is_ok();
            let scratch = scratch.clone();
            let terms = [("sort instance", sort_tm), ("type as a constant", fn_ty)];
            level(Level::param(LevelParam(0), 0)),
            level(Level::param(LevelParam(1), 0)),
            level: Level::constant(0),
            level: Level::constant(0),
            level_names: Vec::new(),
            level_names: Vec::new(),
            levels,
            limits: Limits::on(stack),
            match &under.levels {
            match p.is_dir() {
            met: Set::default(),
            method_index,
            most.max(&given[p.0 as usize].plus(n).expect("a small level"))
            moved.push(format!(
            name
            name,
            name,
            name: record.to_string(),
            natives: Default::default(),
            nindices,
            None => vec![format!(
            now.len()
            offset: text.find(from).expect("counted") as u32,
            Ok(_) => written.push(f.ask),
            own_from: [base.own_from[0], after.own_from[0]],
            own_from: [own_from; 2],
            own_from: [u32::MAX; 2],
            params: Vec::new(),
            params: Vec::new(),
            path,
            path,
            places: [Places::of(base), Places::of(after)],
            records: places(g.records()),
            return Err(format!(
            return Err(format!(
            return None;
            return None;
            return vec![format!(
            return;
            rounds: fillings::ROUNDS,
            rows.iter().map(place).collect()
            self.0
            self.same_item("data declaration", d, e, &mut moved);
            self.same_item("definition", definition(d), definition(e), &mut moved);
            self.same_item("record declaration", r, s, &mut moved);
            self.slowest = other.slowest;
            self.terms.push((format!("{what} {k}"), ts.arg(run, k)));
            self.terms.push((format!("{what} {name}"), ty));
            Some(_) => Vec::new(),
            sort,
            sort,
            sorts: vec![SortSig {
            std::process::id()
            std::thread::spawn(move || {
            stopped: Some(antt_elab::fillings::Stopped {
            t = f;
            target_indices,
            text: &text,
            Tm::CofBot,
            Tm::CofTop,
            Tm::CofType,
            Tm::I0,
            Tm::I1,
            Tm::IType,
            Tm::Lam(_, rest) => Some(rest),
            Tm::Prf,
            todo.extend(kids.into_iter().zip(other_kids));
            tree.replace('/', "-"),
            twin: 0,
            value: None,
            {
            {
            {
            |g: &Globals, n| (g.terms()).add(Tm::Type(g.terms().level(Level::constant(n))));
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } = p;
            })
            })
            }),
            }),
            });
            });
            };
            };
            };
            }],
         for {} (seed {seed}, {jobs} at a time)",
         {admission:?}"
         {params:?}, fields {fields:?}, {admission:?}"
         {} of them with a text; {} elaborations by the driver; {} failure(s); {:.1} s, of which {:.1} s \
        "",
        "",
        "",
        "",
        "8 declarations became 9",
        ": its scratch.NoSuchFile.right's field",
        "about the whole file",
        "an inserted text holds a blank",
        "at place {place}, {level_params} level parameters, in {level:?}, parameters {params:?}, \
        "constructor scratch.NoSuchFile.left of sort 0",
        "definition scratch.NoSuchFile.one, 0 level parameters, Checked: its body moved",
        "definition scratch.NoSuchFile.one, 0 level parameters, Checked: its body moved",
        "definition scratch.NoSuchFile.two, 0 level parameters, Checked: its type moved",
        "definitions, data and record declarations became",
        "fields [\"fst\", \"other\"], Checked",
        "fields [\"fst\", \"snd\"], Checked: its field snd moved",
        "FILLINGS-ORACLE {tree}: {} files; blanks {:?}; {} with a text; declined {:?}; {} asked at alone, \
        "FILLINGS-ORACLE: {} failure(s):\n\n{}",
        "m.f.@generated.@where.1",
        "m.g.@generated",
        "m.h",
        "m.module.@generated",
        "the edited text does not parse",
        "the first that moved: Some(((\"one\", \"admitted\"), (\"one\", \"rejected\")))",
        "{name}, at place {place}, {level_params} level parameters, in {level:?}, parameters \
        &[
        &[
        &[change(0, 1, "xyz"), change(1, 3, ""), change(4, 0, "w")],
        ("big : Type 0", "big : nowhere"),
        ("collections", "port/collections"),
        ("cubical", "port/cubical"),
        ("lib", "lib"),
        ("seplogic", "port/seplogic"),
        ("wrap : Type 0 → Wrap", "wrap : (Wrap → ℕ) → Wrap"),
        ((0, 0), (3, 0), true),
        ((0, 1), (0, 0), false),
        ((0, 1), (0, 1), true),
        ((0, 1), (1, 0), false),
        ((0, 1), (1, 1), true),
        ((2, 0), (0, 1), false),
        ((2, 1), (1, 1), true),
        (answers.iter())
        (c.decls.iter())
        (g, ids)
        (own_from + 1, call(f, 1, v0, v1), term(v0, 1), false),
        (own_from, call(f, 1, v0, v1), call(f, 1, v0, v0), false),
        (own_from, call(f, 1, v0, v1), call(other, 1, v0, v0), true),
        (own_from, call(f, 1, v0, v1), call(other, 1, v1, v1), false),
        (own_from, call(f, 1, v0, v1), term(v0, 0), false),
        (own_from, call(f, 1, v0, v1), term(v0, 1), true),
        (own_from, call(f, 1, v0, v1), term(v1, 1), false),
        (own_from, call(parameters, 1, v0, v1), term(v0, 1), false),
        (own_from, call(plain, 1, v0, v1), term(v0, 1), false),
        (own_from, term(v1, 2), call(other, 2, v1, v0), true),
        (self.0.wrapping_mul(0x2545_F491_4F6C_DD1D) % n as u64) as usize
        )),
        ));
        ));
        ));
        );
        );
        *tally.blanks.entry(kind).or_default() += 1;
        ..
        ..Tally::default()
        .collect();
        .join("../..")
        .join("src");
        .join(format!(
        .join(tree)
        .map(|_| {
        .map_or_else(std::env::temp_dir, PathBuf::from)
        // (a list of what is left and no recursion: a term is as deep as its source nests)
        // (by hand: no file stands behind the line)
        ["ℕ", "ℕ → ℕ"].map(|given| {
        [("dup x0 in", " {A = Unit}"), ("dup x1 in", " {A = Unit}")].map(|(word, insert)| {
        [answer, by_hand(REFUSED, &and_a_field)]
        [TEXT, "one : (\n"]
        ] {
        ] {
        ] {
        ]);
        ],
        ],
        ];
        ];
        _ => default,
        _ => name.to_string(),
        _ => PORTS.iter().map(|p| p.1).collect(),
        admission,
        admission,
        admission,
        all.add(w.join().unwrap_or_else(|p| std::panic::resume_unwind(p)));
        all.alone_with_a_text,
        all.asked_alone,
        all.blanks,
        all.declined,
        all.elaborations,
        all.failures.len(),
        all.failures.push(format!(
        all.files,
        all.slowest.0,
        all.slowest.1
        all.with_a_text,
        apart
        apart
        apart.run(ts, &format!("{name}'s target index"), *target_indices);
        assert!(a.0 != b.0 && a.1 != b.1 && a.2 != b.2, "{a:?}, {b:?}");
        assert!(base.stopped.is_none() && base.decls.iter().all(|d| d.errors.is_empty()));
        assert!(made(text, &wrong).is_err(), "{wrong:?}");
        assert_eq!(moved.is_empty(), same, "{base:?}, {after:?}: {moved:?}");
        assert_eq!(sessions.same_as_promised(t, u), same, "pair {k}");
        assert_eq!(text.matches(from).count(), 1, "{from}");
        assert_ne!(ids(&base), ids(&after));
        block: _,
        block: _,
        block: _,
        body,
        broken
        broken(path, &text, &base, &whole, stack),
        broken.push("fillings::edited makes the changes otherwise than they say".to_string());
        broken.push(format!(
        broken.push(format!("the edited text stops: {}", e.render(&edited)));
        Carried::Item(at, k, ls) => Carried::Item(at, k, ls.into_iter().map(there).collect()),
        Carried::Level(l) => Carried::Level(there(l)),
        caught: Vec::new(),
        Change {
        changes: changes.collect(),
        common::scratch_project(&dir);
        cons,
        delete,
        dir
        each.collect()
        edited += &c.insert;
        edited += &text[free_from..from];
        elaborations: 0,
        env_number("ANTT_ORACLE_JOBS", 8),
        env_number("ANTT_ORACLE_SEED", 1),
        Err(e) => broken.push(format!(
        Err(why) => return vec![why],
        failures.is_empty(),
        failures.join("\n\n")
        failures.len(),
        fields,
        files: 1,
        fillings: Vec::new(),
        fillings::answer(&Request {
        fn name(&self) -> &'static str {
        fn places<T>(rows: antt_terms::published::Table<'_, T>) -> Vec<Option<u32>> {
        fn summary(&self) -> &'static str {
        for ((what, t), (_, u)) in base.terms.into_iter().zip(after.terms) {
        for (d, e) in g.datas().iter().flatten().zip(h.datas().iter().flatten()) {
        for (d, e) in g.defs().iter().flatten().zip(h.defs().iter().flatten()) {
        for (ext, bytes) in [
        for (j, &u) in us.iter().enumerate() {
        for (k, kind) in kinds.iter().enumerate() {
        for (k, l) in [(a, b), (b, a), (a, a)] {
        for (k, l, m) in [(a, b, c), (a, c, b), (b, a, c)] {
        for (mine, theirs) in [
        for (r, s) in g
        for b in word.bytes() {
        for e in std::fs::read_dir(&d).unwrap_or_else(|e| panic!("{}: {e}", d.display())) {
        for fs in [
        for k in 0..run.len() {
        for k in 0..withdrawn {
        for k in [a, b] {
        for kids in [&[][..], &[a], &[b], &[a, b], &[b, a]] {
        for kids in [&[a, b, c, d][..], &[a, b, d, c], &[a, b, c, d, a, b]] {
        for ls in [&[][..], &[l0], &[l1], &[l0, l0], &[l0, l1], &[l1, l0]] {
        formation_ty,
        forms.extend([
        forms.extend([l0, l1, la, lb].map(Tm::Type));
        forms.extend([Tm::Proj(a, f), Tm::Proj(a, g), Tm::Proj(b, f)]);
        forms.into_iter().map(|form| ts.add(form)).collect()
        forms.push(Tm::Box(ts.args(&[a, b, c, d, a, b, c])));
        forms.push(Tm::Box(ts.args(&[a, b, c, d])));
        forms.push(Tm::VIn(ts.args(&[a, b, c, d, a, b])));
        forms.push(Tm::VIn(ts.args(&[a, b, c, d, b, a])));
        forms.push(Tm::VProj(ts.args(&[a, b, c, d, a])));
        forms.push(Tm::VProj(ts.args(&[a, b, c, d, b])));
        free_from = to;
        g
        g.add_definition("c", &[], large, body).expect("c");
        home: _,
        home: _,
        id,
        id,
        if !answer.changes.iter().any(|c| c.insert.contains(&written)) {
        if base.plain != after.plain || words(&base) != words(&after) {
        if from < free_from || (k > 0 && c.offset <= changes[k - 1].offset) {
        if held(g) != held(h) {
        if let Some(p) = path {
        if other.slowest.0 > self.slowest.0 {
        if to > text.len() || !text.is_char_boundary(from) || !text.is_char_boundary(to) {
        insert: insert.to_string(),
        it => it,
        let (constant, summands) = l.summands();
        let (f, g) = (ts.name("f"), ts.name("g"));
        let (g, h) = (self.base, self.after);
        let (g, h) = (session(base.0, base.1), session(after.0, after.1));
        let (l0, l1) = (level(Level::constant(0)), level(Level::constant(1)));
        let (la, lb) = (
        let (mut todo, mut met) = (vec![[(base, 0), (after, 0)]], Set::new());
        let (small, large) = (universe(&g, 0), universe(&g, 1));
        let (ts, mut arguments) = (g.terms(), Vec::new());
        let (ts, us) = (self.base.terms(), self.after.terms());
        let (ty, body) = (universe(1), universe(0));
        let [a, b, c, d] = [0, 1, 2, 3].map(|i| ts.add(Tm::Var(Ix(i))));
        let [at, other_at] = &self.places;
        let a = g.add_definition("a", &[], large, small).expect("a");
        let after = plainly(&path, &edited, stack);
        let alone = ask(Some(at));
        let and_a_field = [&by_the_elaborator[..], &[("  snd : Side", "  snd : ℕ")]].concat();
        let answer = by_hand(REFUSED, &by_the_elaborator);
        let asked = format!("at byte {at}");
        let at = written.swap_remove(rng.below(written.len()));
        let at = |word: &str| text.find(word).expect("in the fixture") as u32 + 3;
        let b = g.add_definition("b", &[], large, body).expect("b");
        let base = plainly(&path, &text, stack);
        let base = plainly(&path, REFUSED, stack);
        let base = plainly(&path, TEXT, stack);
        let base = plainly(&path, text, stack);
        let body = named(&g, [a, b][c_is]);
        let body = named(&g, a);
        let both = [self.base.terms(), self.after.terms()];
        let carries = |k: usize, form, under: &Binder| {
        let con = |data: usize, con| ConRef {
        let ConDecl {
        let data = g.add_data(&DataSig {
        let def = (g.def(d)).filter(|it| d.0 >= self.own_from[k] && made_of_a_line(&it.name))?;
        let def = g.add_definition(def, &[], ty, body);
        let DefBody::Checked(body) = def.body else {
        let dir = std::env::temp_dir().join(format!("fillings-oracle-{}", std::process::id()));
        let each = (0..fs.len()).map(|k| {
        let edited = made(REFUSED, &answer.changes).expect("two changes").0;
        let fields = apart.fields(ts, &format!("{name}'s field"), *fields);
        let first = (before.iter().zip(&now)).find(|(a, b)| a != b);
        let from = c.offset as usize;
        let g = [self.base, self.after][k];
        let head = ts.add(Tm::Def(d, levels));
        let head @ Tm::Def(d, _) = ts.get(t) else {
        let held = |g: &Globals| {
        let ids = [["a", "A", "Ra"], ["b", "B", "Rb"]].map(|names| {
        let ids = |c: &Checked| [c.globals.datas().len(), c.globals.records().len()];
        let kind = match f.blank {
        let level = |l: Level| ts.level(l);
        let levels = ts.level_args(&[ts.level(Level::constant(level))]);
        let moved = Sessions::new(&g, &h).moved();
        let mut binders = [vec![outermost(None)], vec![outermost(None)]];
        let mut faces = None;
        let mut forms = vec![Tm::Var(Ix(4)), Tm::Meta(MetaId(4)), Tm::Meta(MetaId(5))];
        let mut g = judged(Globals::on(StackBudget::UNLIMITED));
        let mut g = judged(Globals::on(StackBudget::UNLIMITED));
        let mut h = 0xcbf2_9ce4_8422_2325 ^ seed.wrapping_mul(0x9E37_79B9_7F4A_7C15);
        let mut kinds_plain = Vec::new();
        let mut moved = Vec::new();
        let mut todo = vec![(base, after)];
        let named = format!("definition scratch.NoSuchFile.{moved}");
        let named = |g: &Globals, d| g.terms().add(Tm::Def(d, g.terms().level_args(&[])));
        let Ok(given) = &f.outcome else { continue };
        let outermost = |levels| Binder {
        let path = no_such_file();
        let path = no_such_file();
        let path = no_such_file();
        let path = no_such_file();
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        let record = g.add_record(&RecordSig {
        let sessions = Sessions {
        let sort = |data: usize, sort| SortRef {
        let SortDecl {
        let start = Level::from_summands(constant, &[]).expect("a level");
        let stopped = Answer {
        let taken = g.defs().iter().flatten().next().expect("a prelude");
        let taken = taken.name.to_string();
        let terms = [
        let terms = [
        let text = std::fs::read_to_string(&path).expect("readable");
        let to = from + c.delete as usize;
        let under = |body, _| match ts.get(body) {
        let universe =
        let universe = |n| g.terms().add(Tm::Type(g.terms().level(Level::constant(n))));
        let words = |a: &Apart| a.terms.iter().map(|t| t.0.clone()).collect::<Vec<_>>();
        let written = match f.blank {
        let x = ts.name(x);
        level,
        level,
        level_names: _,
        level_names: _,
        level_names: _,
        level_params,
        level_params,
        level_params,
        LINES,
        match &f.outcome {
        match expected {
        match moved {
        mentions: _,
        mentions: _,
        mentions: _,
        moved
        name,
        name,
        names.map(|it| g.add_definition(it, &["ℓ"], ty, body).expect("well typed"));
        offset,
        Ok(())
        Ok((def?, data?, record?))
        Ok((toks, cst)) => {
        Ok(list) if !list.is_empty() => (list.split(',').map(str::trim))
        Ok(made) => made,
        Ok(s) if !s.is_empty() => s
        over_two(&g, pi(&g, v1, small)),
        over_two(&g, ts.add(Tm::App(ts.add(Tm::App(head, a)), b)))
        params,
        params,
        pi(&g, small, pi(&g, small, large)),
        Places {
        plain += &format!(
        plain += &format!("; sort {name}, {nindices} indices, constructors {cons:?}");
        plain: format!("{name}, {level_params} level parameters, {admission:?}"),
        plain: String::new(),
        plain: String::new(),
        ranges.push(edited.len()..edited.len() + c.insert.len());
        return broken;
        return match &base.stopped {
        Rng(h | 1)
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 >> 27;
        self.alone_with_a_text += other.alone_with_a_text;
        self.asked_alone += other.asked_alone;
        self.elaborations += other.elaborations;
        self.failures.extend(other.failures);
        self.files += other.files;
        self.with_a_text += other.with_a_text;
        Sessions {
        Sessions {
        Some((head, arguments.iter().try_fold(body, under)?, arguments))
        Some((of, _)) if antt_text::names::numbered_by_antt(name) => format!("{of}.#"),
        sorts,
        started.elapsed().as_secs_f64(),
        std::fs::create_dir_all(&dir).expect("a folder");
        std::fs::write(dir.join("Lent.antt"), LENT).expect("a module beside it");
        std::fs::write(dir.join("Lib.antt"), "mod NoSuchFile\n").expect("the root module");
        stopped: None,
        summands.iter().fold(start, |most, &(p, n)| {
        tally
        tally.alone_with_a_text += usize::from(alone.fillings.iter().any(|f| f.outcome.is_ok()));
        tally.asked_alone += 1;
        tally.elaborations += u64::from(alone.elaborations);
        terms,
        terms.push(("body".to_string(), *body));
        terms: vec![("formation type".to_string(), *formation_ty)],
        terms: Vec::new(),
        TEXT,
        text,
        Tm::CofEq(_, _) | Tm::CofAnd(_, _) | Tm::CofOr(_, _) => Carried::Nothing,
        Tm::CofSym(d) => Carried::Item(place(&at.defs, d.0), 0, Vec::new()),
        Tm::Con(c, _) => Carried::Item(place(&at.datas, c.data.0), c.con, Vec::new()),
        Tm::DataTy(s, ls) | Tm::Elim(s, ls) => {
        Tm::Def(d, ls) => Carried::Item(place(&at.defs, d.0), 0, levels(ls)),
        Tm::Ext(_, _) | Tm::ExtLam(_, _) => Carried::Nothing,
        Tm::ExtApp(_) | Tm::Sys(_) | Tm::TCoe(_) | Tm::HCom(_) => Carried::Nothing,
        Tm::IType | Tm::I0 | Tm::I1 | Tm::CofType | Tm::CofTop | Tm::CofBot | Tm::Prf => {
        Tm::Lam(_, _) | Tm::Bind(_, _) | Tm::ILam(_, _) | Tm::CLam(_, _) => Carried::Nothing,
        Tm::Let(_, _, _, _) | Tm::Coe(_, _, _, _) | Tm::FCoe(_, _, _, _) | Tm::V(_, _, _, _) => {
        Tm::Lit(l) => ts.with_lit(l, |l| Carried::Literal(l.ext.index(), l.bytes.clone())),
        Tm::Meta(m) => Carried::Number(m.0),
        Tm::PathCon(c, ls) => Carried::Item(place(&at.datas, c.data.0), c.con, levels(ls)),
        Tm::Pi(_, _, _) | Tm::SubTy(_, _, _) => Carried::Nothing,
        Tm::PrfType(_) | Tm::InS(_) | Tm::OutS(_) => Carried::Nothing,
        Tm::Proj(_, f) => Carried::Names(vec![ts.name_str(f)]),
        Tm::RecordTy(r, ls) => Carried::Item(place(&at.records, r.0), 0, levels(ls)),
        Tm::RecTy(fs) | Tm::Rec(fs) => Carried::Names(names(fs).collect()),
        Tm::Spec(_) => Carried::Nothing,
        Tm::The(_, _) | Tm::App(_, _) | Tm::LamP(_, _) | Tm::ExtBody(_, _) => Carried::Nothing,
        Tm::Type(l) => Carried::Level(ts.get_level(l)),
        Tm::Var(i) => Carried::Number(i.0),
        Tm::VIn(_) | Tm::VProj(_) | Tm::Box(_) | Tm::Cap(_) => Carried::Nothing,
        trace: _,
        trace: _,
        trace: _,
        trees
        true
        ty,
        unfold_rank: _,
        vec![change(0, 4, "x"), change(1, 0, "y")],
        vec![change(1, 0, "x"), change(0, 0, "y")],
        vec![change(1, 0, "x"), change(1, 0, "y")],
        vec![change(1, 1, "x")],
        vec![change(2, 0, "x")],
        vec![change(4, 2, "x")],
        while let Some((t, u)) = todo.pop() {
        while let Some(mut pair) = todo.pop() {
        while let Tm::App(f, x) = ts.get(t) {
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
        } = c;
        } = s;
        })
        })
        })
        })
        })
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
    #[derive(Debug)]
    (bytes, every): (u64, usize),
    (segments.windows(2)).any(|it| it[0] != "module" && it[1] == "@generated")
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
    .enumerate()
    .into_iter()
    // (another arena, filled otherwise before, and other names for the binders)
    // (by name, so that an edit of a file does not move the sample)
    // (so that the test cannot come to hold nothing, or much less than it did)
    // (the longest first: the last to end is then not one that began late)
    // `free_from`: where the text that no change has touched yet begins
    // λ A B. A → Type ℓ
    /// `a`, `b = a`, then `c` = the definition at place `c_is`; with `withdrawn` definitions admitted and taken back after `a`.
    /// `base`'s and `after`'s
    /// A definition, a data declaration and a record of these names, handed to the kernel.
    /// a number that its twin in the other session has too
    /// A session that holds two items of each kind beyond the prelude, and their ids. With `refusals`,
    /// a variable's index, a metavariable's number
    /// An extension that only has a name, for literals to belong to.
    /// an item by its place among its kind ([`Places`]), a sort or constructor by its place in that, and
    /// binds: the definition as it is named, its body under these binders, and the arguments, the last one first.
    /// blanks asked at alone, and how many of those answers held a text
    /// Every item that is not the same in both, in words.
    /// field names
    /// If `t`, in session `k`, is the definition made of a line of the file, at no more arguments than its body
    /// in the body of a definition, what its level parameters stand for
    /// of a line as the line's term. (Not where both name that definition: then their arguments are compared.)
    /// of every binder.
    /// Puts into `moved`, in words, whatever differs between the two items at one place.
    /// the extension's place in the binary's list, and the payload
    /// the file that took longest, and its seconds
    /// the first id among the definitions that is the file's own, in each
    /// the kernel has refused a candidate of each kind before each of them, because its name is taken.
    /// the levels
    /// the pairs of nodes that have been walked, or are waiting to be
    /// The same list in whichever arena; `ids` are the items that the terms name, and `x` is the name
    /// The types go to the terms; gives the names.
    /// Uniform in 0..n (n > 0).
    /// what its variable stands for: the value of a `let`, or an argument
    /// Whether the two terms are the same tree; if not, the two nodes at which they part.
    /// Whether they are the same tree where the variable of a `let` is read as its value, and the definition made
    ]
    ] {
    ] {
    ];
    ];
    ];
    ];
    after.terms().add(Tm::I0);
    after: &'a Globals,
    all.failures
    all.failures.sort();
    alone_with_a_text: usize,
    Answer {
    answer: &Answer,
    answers: &'static [&'static [(&'static str, &'static str)]],
    antt_terms::with_large_stack(move |stack| {
    apart
    apart
    Apart {
    apart.plain = format!(
    apart.plain = plain;
    around: usize,
    asked_alone: usize,
    assert!(
    assert!(!files.is_empty(), "no text under {}", root.display());
    assert!(said[1] > 0);
    assert!(said[1].contains(": its field snd moved"), "{}", said[1]);
    assert!(said[1].contains("is in no change: ℕ → ℕ"), "{}", said[1]);
    assert!(ts.len() >= 200, "{}", ts.len());
    assert_eq!(right, Ok(("xyzwb".to_string(), vec![0..3, 3..3, 3..4])));
    assert_eq!(said, [1, 0]);
    assert_eq!(said.len(), expected.len());
    assert_eq!(said[0], "");
    assert_eq!(said[0], "");
    assert_eq!(said[0], 0);
    base: &'a Globals,
    base: &Checked,
    blanks: BTreeMap<&'static str, usize>,
    broken
    broken.extend(Sessions::of(base, &after).moved());
    cache: &Path,
    check_path(path, text, CheckOptions::under(limits))
    const LINES: &str = "\
    const PORTS: [(&str, &str); 4] = [
    const REFUSED: &str = "\
    datas: Vec<Option<u32>>,
    declined: BTreeMap<&'static str, usize>,
    defs: Vec<Option<u32>>,
    DIR.get_or_init(laid).join("NoSuchFile.antt")
    edited += &text[free_from..];
    elaborations: u64,
    eprintln!(
    fail_with(
    fail_with(over("lib", (24_000, 3), 2, LIB_WITH_A_TEXT));
    failures: Vec<String>,
    files
    files.retain(|f| std::fs::metadata(f).is_ok_and(|m| m.len() <= bytes));
    files.sort();
    files.sort();
    files.sort_by_key(|f| std::cmp::Reverse(std::fs::metadata(f).map_or(0, |m| m.len())));
    files: usize,
    floor: usize,
    fn add(&mut self, other: Tally) {
    fn add(g: &mut Globals, [def, data, record]: [&str; 3]) -> Result<Ids, antt_terms::Error> {
    fn below(&mut self, n: usize) -> usize {
    fn call_of_a_line(&self, k: usize, mut t: TmId) -> Option<(Tm, TmId, Vec<TmId>)> {
    fn fields(&mut self, ts: &Terms, what: &str, fs: Fields) -> Vec<Arc<str>> {
    fn moved(&mut self) -> Vec<String> {
    fn new(base: &'a Globals, after: &'a Globals) -> Sessions<'a> {
    fn new(seed: u64, word: &str) -> Rng {
    fn of(base: &'a Checked, after: &'a Checked) -> Sessions<'a> {
    fn of(g: &Globals) -> Places {
    fn run(&mut self, ts: &Terms, what: &str, run: Args) {
    fn same_as_promised(&self, base: TmId, after: TmId) -> bool {
    fn same_item(&mut self, kind: &str, base: Apart, after: Apart, moved: &mut Vec<String>) {
    fn same_tree(&mut self, base: TmId, after: TmId) -> Result<(), String> {
    fn session(refusals: bool) -> (Globals, [Ids; 2]) {
    fn session(withdrawn: usize, c_is: usize) -> Globals {
    fn terms(ts: &Terms, ids: &[Ids; 2], x: &str) -> Vec<TmId> {
    for (a, b) in ids.iter().zip(&other_ids) {
    for (base, after, same) in [
    for (i, &t) in ts.iter().enumerate() {
    for (k, (own_from, t, u, same)) in [
    for (k, (said, expected)) in said.iter().zip(expected).enumerate() {
    for (k, (said, moved)) in said.iter().zip(moved).enumerate() {
    for (k, c) in changes.iter().enumerate() {
    for _ in 0..places.min(written.len()) {
    for c in cons {
    for f in &answer.fillings {
    for f in &whole.fillings {
    for s in sorts {
    for w in workers {
    for wrong in [
    if all.with_a_text < floor {
    if before != now {
    if fillings::edited(text, &answer.changes) != edited {
    if let (None, Some(e)) = (&base.stopped, &after.stopped) {
    if let DefBody::Checked(body) = body {
    if let Some(stopped) = &answer.stopped {
    if ranges.is_empty() {
    impl NativeExtension for Toy {
    Item(u32, u32, Vec<Level>),
    let ((base, ids), (after, other_ids)) = (session(false), session(true));
    let (before, now) = (statuses(base), statuses(&after));
    let (edited, ranges) = match made(text, &answer.changes) {
    let (mut dirs, mut files) = (vec![dir.to_path_buf()], Vec::new());
    let (mut edited, mut ranges, mut free_from) = (String::new(), Vec::new(), 0);
    let (seed, jobs) = (
    let (ty, body) = (
    let [f, other, parameters, plain] =
    let [small, large] = [0, 1].map(|n| universe(&g, Level::param(LevelParam(0), n)));
    let [v0, v1] = [0, 1].map(|i| g.terms().add(Tm::Var(Ix(i))));
    let _ = std::fs::remove_dir_all(&scratch);
    let _ = std::fs::remove_dir_all(&scratch);
    let after = plainly(path, &edited, stack);
    let ask = |at: Option<u32>| {
    let base = plainly(path, &text, stack);
    let by_the_elaborator = [
    let call = |d, level, a, b| {
    let change = |offset, delete, insert: &str| Change {
    let changes = swaps.iter().map(|(from, to)| {
    let DataDecl {
    let Def {
    let expected = [
    let fail = |asked: &str, broken: Vec<String>| {
    let fields = apart.fields(ts, "field", *fields);
    let files = Arc::new(files);
    let laid = || {
    let levels = |ls: LevelArgs| (0..ls.len()).map(|k| ts.level_arg(ls, k)).collect();
    let limits = Limits::on(stack);
    let moved = ["", "", "", "", "t", "v", "x", "x", "w"];
    let mut all = Tally::default();
    let mut apart = Apart {
    let mut apart = Apart {
    let mut broken = Vec::new();
    let mut files = texts_under(&root);
    let mut files: Vec<_> = files.into_iter().step_by(every).collect();
    let mut g = judged(Globals::on(StackBudget::UNLIMITED));
    let mut plain = format!(
    let mut rng = Rng::new(seed, shown);
    let mut sessions = Sessions::new(&base, &after);
    let mut tally = Tally {
    let mut terms = vec![("type".to_string(), *ty)];
    let mut written: Vec<u32> = Vec::new();
    let name = less_its_number(name);
    let names = [
    let names = |fs: Fields| (0..fs.len()).map(move |k| ts.name_str(ts.field(fs, k).0));
    let next = Arc::new(AtomicUsize::new(0));
    let over_two = |g: &Globals, t| g.terms().add(Tm::Lam(x, g.terms().add(Tm::Lam(x, t))));
    let own_from = g.defs().len() as u32;
    let params = apart.fields(ts, "parameter", *params);
    let params = apart.fields(ts, "parameter", *params);
    let pi = |g: &Globals, a, b| g.terms().add(Tm::Pi(x, a, b));
    let place = place(&at.datas, id.0);
    let place = place(&at.records, id.0);
    let RecordDecl {
    let right = made(
    let root = Path::new(env!("CARGO_MANIFEST_DIR"))
    let said = antt_terms::with_large_stack(move |stack| {
    let said = antt_terms::with_large_stack(|stack| {
    let said = antt_terms::with_large_stack(|stack| {
    let said = antt_terms::with_large_stack(|stack| {
    let said = said_of(
    let said = said_of(
    let scratch = option_env!("CARGO_TARGET_TMPDIR")
    let segments = Vec::from_iter(name.split('.'));
    let started = std::time::Instant::now();
    let started = std::time::Instant::now();
    let statuses = |c: &Checked| -> Vec<(String, &'static str)> {
    let term = |a, level| over_two(&g, pi(&g, a, universe(&g, Level::constant(level))));
    let text = "aℕb";
    let text = std::fs::read_to_string(path).unwrap_or_else(|e| panic!("{shown}: {e}"));
    let there = |l: Level| {
    let trees: Vec<&'static str> = match std::env::var("ANTT_ORACLE_TREES") {
    let ts = g.terms();
    let ts = terms(base.terms(), &ids, "x");
    let universe = |g: &Globals, l| g.terms().add(Tm::Type(g.terms().level(l)));
    let us = terms(after.terms(), &other_ids, "y");
    let whole = ask(None);
    let workers: Vec<_> = (0..(jobs as usize).clamp(1, files.len()))
    let x = g.terms().name("x");
    Level(Level),
    levels: Option<Rc<[Level]>>,
    Literal(usize, Arc<[u8]>),
    match antt_elab::parse_file(&edited, stack) {
    match carried {
    match form {
    match name.rsplit_once('.') {
    match std::env::var(name) {
    met: Set<(TmId, TmId)>,
    Names(Vec<Arc<str>>),
    Nothing,
    Number(u32),
    Ok((edited, ranges))
    own_from: [u32; 2],
    path: &Path,
    path: &Path,
    places: [Places; 2],
    places: usize,
    places: usize,
    places[id as usize].expect("a reference to an id that holds nothing")
    plain: String,
    records: Vec<Option<u32>>,
    seed: u64,
    shown: &str,
    slowest: (f64, String),
    stack: StackBudget,
    stack: StackBudget,
    static DIR: std::sync::OnceLock<PathBuf> = std::sync::OnceLock::new();
    static TOYS: [ExtensionRef; 2] = [&Toy("one"), &Toy("two")];
    struct Toy(&'static str);
    tally
    tally.elaborations += u64::from(whole.elaborations);
    tally.failures.extend(fail(
    tally.failures.extend(internal::in_checked(shown, &base));
    tally.slowest = (started.elapsed().as_secs_f64(), shown.to_string());
    tally.with_a_text = written.len();
    terms: Vec<(String, TmId)>,
    text: &'static str,
    text: &str,
    tree: &'static str,
    twin: usize,
    type Ids = (DefId, DataId, RecordId);
    use antt_terms::data::{DataSig, SortSig};
    use antt_terms::level::LevelParam;
    use antt_terms::level::LevelParam;
    use antt_terms::native::{ExtensionRef, NativeExtension, NativeRegistry};
    use antt_terms::record::RecordSig;
    use antt_terms::syntax::Ix;
    use antt_terms::syntax::{ConRef, DataId, DefId, Ix, Lit, MetaId, RecordId, SortRef};
    value: Option<Under>,
    while let Some(d) = dirs.pop() {
    with_a_text: usize,
    written.dedup();
    written.sort_unstable();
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
    } = d;
    } = d;
    } = r;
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
    };
  big : Type 0
  from R (X → Y) use same
  fst : ℕ
  fst : ℕ
  left : Side
  left : Side
  pub It : Type 0
  pub same : A → A
  right : ℕ → Side
  right : ℕ → Side
  same x = x
  snd : Side
  snd : Side
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  u : (g : X → Y) → Id _ (same g) (same g)
  u g = refl
  wrap : Type 0 → Wrap
  zero : ℕ
  zero : ℕ
  zero : ℕ
";
";
";
";
#[derive(Default)]
#[derive(PartialEq, Debug)]
#[ignore = "it elaborates four trees many times over"]
#[path = "../../antt-elab/tests/common/internal.rs"]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
) -> Tally {
) -> Vec<String> {
) -> Vec<String> {
) -> Vec<String> {
// Copyright 2026 Anthropic PBC
// In the three below every field is named, so that one added to the kernel's struct does not compile
// paired in order, so the places differ only if an id is not the index of its own row.
// SPDX-License-Identifier: Apache-2.0
// until it is decided here (but for a record's, which has private ones). A data or record declaration's id is shown as its place. The items are
//!
//!
//!
//!
//! (`fillings/tree.rs`). Here it is checked again in another way, with none of the driver's code.
//! - an answer does not say "stopped" of a file that checks;
//! - each text that the answer gives for a blank stands in one of the changes;
//! - no inserted text holds a `_` that is a blank (a binder `λ _. t` is none);
//! - the changes stand by rising offset, none reaching into the next, on character boundaries;
//! - the two sessions report the same declarations in the same order with the same statuses;
//! - they hold the same items in the same order of admission, each the same tree ([`Sessions`]).
//! `antt info`'s fillings, held from outside (`antt_elab::fillings`). The promise of an answer: all its
//! and the same kernel items. The driver checks that itself before it answers, by digests
//! ANTT_ORACLE_SEED (default 1) seeds the choice of blanks; ANTT_ORACLE_JOBS (default 8) is how many
//! as of the other. Every item of both sessions is compared, the imports' too, and of an item every
//! changes, made together in the text asked about, give a text that elaborates to the same statuses
//! definition that antt makes of it ([`Sessions::same_as_promised`]).
//! each elaborated with plain options (`session::check_path`: no fillings gathered, and no cache, where
//! elaborator numbers by metavariable (`f.@12`) get other numbers in an edited text, and two of them at
//! field that the kernel holds but the level parameters' names and its bookkeeping. Where two trees
//! files are at work at a time; ANTT_ORACLE_TREES picks trees (lib, cubical, collections, seplogic) for the
//! For each file of a library: the answer for the whole file, and for a few of its blanks that got a
//! for its variable, and the term that a `use` or `open` line of the file gives counts for the
//! how many of `lib`'s blanks get a text ([`LIB_WITH_A_TEXT`]).
//! How two items are compared. No hash and no encoding: the two are walked side by side, node by
//! ignored test.
//! It prints one line a tree: files, blanks by kind, how many got a text, how many were declined for
//! node. A binder's name does not count. A reference counts by the PLACE of what it refers to in its
//! one place need only agree in the name before the number. The place is not the id. A candidate that
//! part, they are walked again with two clauses of the promise (docs/tooling.md): a `let`'s value counts
//! session's order of admission ([`Places`]), so that nothing needs renaming: the definitions that the
//! text the answer asked at that blank alone. The text and the text with the answer's changes are
//! the driver has one for the imports), and:
//! the kernel refuses uses an id up, and the kernel need not refuse as many candidates of the one text
//! which reason, elaborations, seconds. What is declined is not a failure, and no count is pinned but one: a floor under
/// (in another session's arena, where every item that it names has another id) and no of every two.
/// `carried`, of a node in the body of a definition, with these levels for the definition's parameters.
/// `dup` as if it were the first's, the file is refused.
/// `text` with the changes made, and where their inserted texts lie in it; or what is wrong with the
/// A definition that was withdrawn spends an id and takes no place: what is admitted after it is the same items as without it. The check of
/// A definition's name, with `#` for the number if the elaborator numbered it (`f.@12`).
/// A path at which no file stands, in a folder with the one-line project file and a root module whose `mod` line names
/// A term, and the innermost [`Binder`] around it.
/// All of `lib`, and the ports (`cargo test --test fillings_oracle -- --ignored --nocapture`), one tree after another.
/// An answer made by hand: `to` in place of the one `from` in `text`, for each pair.
/// An answer that says "stopped" is a failure exactly if the file checks.
/// An item taken apart: what is compared as it stands, written out, and its terms, each with a word
/// between a text and the text with a blank written out. A reference to ANOTHER held definition is still seen, with and without a
/// binders' names.
/// changes.
/// Every `.antt` file under `dir`, sorted.
/// Everything in which `answer`, given for `text`, whose plain elaboration is `base`, breaks its promise.
/// for a message.
/// For each id of a session, the place of its item among the items of that kind which the session holds,
/// Hand-made terms that differ in one thing each: [`Sessions::same_tree`] says yes of each with itself
/// in the order of admission. `None` for an id that holds nothing: its candidate was not admitted, or its
/// in the two sessions and is the same all the same. A field whose type the edit changes is reported.
/// it: where a text made by hand is "at". Beside it stands the module `Lent` ([`LENT`]).
/// item was withdrawn (the kernel never issues an id twice).
/// neither does the term of another module's line.
/// No wildcard and no `..`: a form, or a field of a form, that is added to the kernel does not compile
/// One file: the answer for the whole of it, then the answers at `places` of its blanks that got a text.
/// Prints the tree's line and gives its failures. `floor`: the fewest blanks that must get a text.
/// Terms made by hand: the line's term stands at the levels and the arguments of the call, and only for a definition so named.
/// test stays green while `antt info` comes to answer for far fewer blanks. To reset it when `lib` changes: run the test
/// that refers to one.
/// The driver loads the file's imports from `cache`, on trust: it elaborates the file tens of times, and
/// The fewest blanks of a third of `lib`'s shorter files that must get a text. A blank that is declined is no failure, so without a floor the
/// The file elaborated with plain options.
/// The fixture of chained implicit arguments: with one omitted argument written every item is the same. With that argument written at the SECOND
/// the imports are not what is tested.
/// The oracle itself: right edits pass, and each kind of wrong one is seen for what it is.
/// The oracle over the files under `<tree>/src` of at most `bytes` bytes, one in `every` of them, some at a time, each on a thread with a large stack.
/// The place of the item with this id. It panics at an id that holds nothing: the kernel admits no item
/// The term that a line of the file gives passes for the definition made of it. Another item does not, though it converts, and
/// the written clauses admits definitions only while the kernel is asked and withdraws them, and how many can differ
/// Two declarations are rejected in both texts: in the one by the kernel, which leaves their ids used
/// Two sessions side by side.
/// two sessions that admitted the same items in the same order.
/// until it is decided here whether it counts. The `_` are children ([`Terms::children`] lists them) and
/// up, and in the other by the elaborator, before the kernel is asked. What follows them has other ids
/// What [`broken`] says of answers made by hand for `text`: for each list of swaps, the failures joined.
/// What a node carries besides its children and its binders' names, in terms that mean the same in
/// what stands below it. (`module.@generated` is made of a `module` line's parameters.)
/// What the line of a tree counts.
/// Whether antt made the definition of this name of what a `use` or `open` line gives: `x.@generated` and
/// with `--nocapture`, read "with a text" off the tree's line, and leave about eighty below that.
/// withdrawn one between.
/// xorshift64*, seeded by a number and a word.
abbrev const : {A B : Type 0} → A → B → A
abbrev first : Both → ℕ
abbrev id : {A : Type 0} → A → A
abbrev Nat : Type 0
abbrev one : ℕ
abbrev pub has : Type 0 → Has
abbrev pub Nat : Type 0
abbrev two : ℕ
const LENT: &str = "\
const LIB_WITH_A_TEXT: usize = 2_450;
const TEXT: &str = "\
const x y = x
data Side : Type 0 where
data Side : Type 0 where
data Wrap : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
enum Carried {
far f = refl
first b = b.fst
fn a_chain_of_implicits_with_one_written_is_the_same_item() {
fn a_text_that_stands_in_no_change_is_seen() {
fn a_withdrawn_definition_moves_ids_and_no_place() {
fn at_levels(carried: Carried, given: &[Level]) -> Carried {
fn broken(
fn by_hand(text: &str, swaps: &[(&str, &str)]) -> Answer {
fn carried(ts: &Terms, at: &Places, form: Tm) -> Carried {
fn changes_out_of_order_or_off_the_text_are_seen() {
fn data(ts: &Terms, at: &Places, d: &DataDecl) -> Apart {
fn definition(d: &Def) -> Apart {
fn env_number(name: &str, default: u64) -> u64 {
fn fail_with(failures: Vec<String>) {
fn fillings_oracle_lib() {
fn fillings_oracle_ports() {
fn less_its_number(name: &str) -> String {
fn made(text: &str, changes: &[Change]) -> Result<(String, Vec<std::ops::Range<usize>>), String> {
fn made_of_a_line(name: &str) -> bool {
fn no_such_file() -> PathBuf {
fn one_file(
fn over(
fn place(places: &[Option<u32>], id: u32) -> u32 {
fn plainly(path: &Path, text: &str, stack: StackBudget) -> Checked {
fn record(ts: &Terms, at: &Places, r: &RecordDecl) -> Apart {
fn said_of(
fn stopped_is_believed_only_of_a_file_that_stops() {
fn texts_under(dir: &Path) -> Vec<PathBuf> {
fn the_oracle_passes_right_edits_and_sees_wrong_ones() {
fn the_term_of_a_line_passes_for_the_definition_made_of_it() {
fn the_term_of_a_line_stands_at_the_levels_and_arguments_of_the_call() {
fn two_terms_are_the_same_tree_only_if_nothing_that_counts_differs() {
fn what_follows_a_candidate_that_the_kernel_refused_is_the_same_item() {
from R (ℕ → ℕ) use same
from R (ℕ → ℕ) use same as once
from scratch.Lent use ℕ, Nat, has, keep, far
has A = record { It = A }
id x = x
impl Apart {
impl Places {
impl Rng {
impl Tally {
impl<'a> Sessions<'a> {
keep e = zero
mod _ {ℓ κ} (X : Type ℓ) (Y : Type κ) where
mod common;
mod internal;
Nat = ℕ
Nat = ℕ
one = id (suc zero)
open (has ℕ) use It
pub data ℕ : Type 0 where
pub far : (f : ℕ → ℕ) → Id (ℕ → ℕ) (same f) (same f)
pub keep : {A : Type 0} {a : A} → Id A a a → ℕ
pub mod R {ℓ} (A : Type ℓ) where
pub record Has : Type 1 where
record Big : Type 0 where
record Both : Type 0 where
record Both : Type 0 where
struct Apart {
struct Binder {
struct Places {
struct Rng(u64);
struct Sessions<'a> {
struct Tally {
t : (f : ℕ → ℕ) → Id _ (once f) (once f)
t f = refl
two = const (suc one) zero
type Under = (TmId, usize);
use antt_elab::cst::{Expr, Item};
use antt_elab::elab::Blank;
use antt_elab::fillings::{self, Answer, Change, Request};
use antt_elab::hash::Set;
use antt_elab::session::kernel::judged;
use antt_elab::session::{Cache, CheckOptions, Checked, check_path};
use antt_terms::data::{ConDecl, DataDecl, FieldKind, Iota, PathCon, SortDecl};
use antt_terms::globals::{Def, DefBody};
use antt_terms::level::Level;
use antt_terms::record::RecordDecl;
use antt_terms::store::Limits;
use antt_terms::syntax::{Args, Fields, LevelArgs, Terms, Tm, TmId};
use antt_terms::{Globals, StackBudget};
use scratch.Lent.R
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
v : (h : ℕ → Nat) → ℕ
v h = keep (u ℕ Nat h)
w : (k : ℕ → ℕ) → ℕ
w k = keep (far k)
x : It → ℕ
x n = keep {A = _} {a = n} refl
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
