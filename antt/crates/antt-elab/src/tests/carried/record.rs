













































































                        "Bb",
                        "Cc.One",
                        [top("Bb.Top"), vec![("Bb.New", String::new())]].concat(),
                        format!("{uses}use Bb.New\nfrom Bb.Top use d\n\npub x : N\nx = d\n"),
                    "Bb",
                    "Cc.Early",
                    "Cc.Top",
                    "Cc.Top",
                    "pub from Aa.Top use N, z, Path\nfrom Aa.Top use s\nfrom Bb.Low use l\n\nabbrev pub w : N\nw = l\n\npub is : Path N l ({t})\nis = λ _. l\n"
                    && kept.first_attempt.is_none(),
                    &["Aa"],
                    &[of],
                    &room,
                    (
                    (
                    ("Aa", Vec::new()),
                    ("Cc.Two", format!("{uses}{text}")),
                    ("Dd", top("Dd.Top")),
                    (m.name.clone(), m.verdict(), rested_on(c, &m.name))
                    ),
                    ),
                    .collect();
                    .decls
                    .expect("parsed")
                    .filter(|(path, _)| path.starts_with(&parts))
                    .filter(|d| d.status != crate::session::Status::Admitted);
                    .head()
                    .iter()
                    .map(|(p, it)| (p.clone(), it.clone())),
                    .map(|d| format!("{} {:?}", d.name, d.status))
                    .over_parts()
                    // (no step has made `Bb.New`)
                    all.insert(path.clone(), (std::fs::read(&path).expect("read"), when));
                    amiss,
                    format!("filled: picks : {via}.Top.N = {via}.Top.early"),
                    format!("{uses}\npub p : Path N picks z\np = λ _. z\n"),
                    format!("{uses}from Cc.Mid use m, g\n\npub x : N\nx = {top}\n"),
                    format!("{} {} {:?} {on:?}", m.name, d.name, m.verdict())
                    let on = (&d.depends_on_holes, &d.depends_on_axioms, &m.rests_on);
                    let when = meta.modified().expect("a date");
                    m.name.clone(),
                    m.stopped.is_some(),
                    m.verdict(),
                    own,
                    rested_on(c, &m.name),
                    vec![("Aa", aa(a)), (own, top(of))],
                    vec![("Bb.Low", format!("{HEAD}pub v : N\nv = z\n{more}"))],
                "Aa",
                "Aa.Low",
                "Bb.Low",
                "Bb.Top",
                "Cc",
                "Cc.Side",
                "filled: x : Ab.Top.N = Bb.Low.v".into(),
                "filled: x : Ab.Top.N = Bb.Up.m2".into(),
                "long" => std::fs::remove_file(&at),
                "long" => std::fs::write(&at, ""),
                "{below:?} {late}"
                "{head}from Bb.Up use m2\nfrom Bb.Fill use x\n\npub o : N\no = m2\n\npub q : N\nq = x\n"
                "{head}from Cc.Over use o\nfrom Cc.Sees use m\n\npub top : N\ntop = o\n\npub too : N\ntoo = m\n"
                "{n}: {}",
                &["Aa"],
                &["Aa.Top"],
                &["Bb", "Dd"],
                &["Bb"],
                &["Cc.Low", "Cc.Mid", "Cc.Top"],
                &["Cc.One", "Cc.Two"],
                &[],
                &[of],
                &room,
                &room,
                &room,
                &room,
                (
                (
                (
                (
                (
                ("Aa", Vec::new()),
                ("Aa", Vec::new()),
                ("Aa", Vec::new()),
                ("Aa", Vec::new()),
                ("Aa", Vec::new()),
                ("Aa.Nat", HEAD.to_string()),
                ("Aa.Unstated", up.to_string()),
                ("Aa.Unstated.M", text("x", "Aa.Nat.z")),
                ("Ab", face.clone()),
                ("Bb", b.clone()),
                ("Bb", bb.clone()),
                ("Bb", of("Bb")),
                ("Bb", top("Bb.Top")),
                ("Cc", c),
                ("Cc", cc),
                ("Cc", of("Cc")),
                ("Cc", vec![("Cc.Top", "from Up.Top use u\n".to_string())]),
                ("Cc.L1", "filled: x : Bb.Face.N = Bb.L2.shut"),
                ("Cc.L2", "filled: x : Bb.Face.N = Cc.L1.x"),
                ("Cc.Low", format!("{uses}\npub h : N\nh = {h}\n{more}")),
                ("Cc.Low", low),
                ("Cc.Main", &main),
                ("Cc.Mid", mid.clone()),
                ("Cc.One", one),
                ("Cc.Two", format!("{uses}{two}")),
                ("Dd", d.clone()),
                ("Dd", dd.clone()),
                ("Dd", top("Dd.Top")),
                ("Up", vec![("Up.Top", up)]),
                ("z", "Bb", "Bb.Top"),
                (if mixed { "s z" } else { "z" }, "Dd", "Dd.Top"),
                (ok("Cc.Top"), ok("Cc.Early")),
                (rests || !m.rests_on.is_empty(), !c.stood.is_empty())
                (true, !admitted),
                )
                ),
                ),
                ),
                ),
                ),
                );
                .collect()
                .collect()
                .collect()
                .collect()
                .decls
                .filter(|(it, _)| it.0.starts_with(library));
                .filter(|d| d.status != crate::session::Status::Admitted);
                .iter()
                .iter()
                .iter()
                .map(|(m, d)| {
                .map(|(path, it)| (path.clone(), it.0.clone()))
                .map(|m| m.name.clone())
                .map(|of| format!("pub use Bb.{of} as R\n"))
                .to_vec(),
                .zip(&now)
                ];
                ];
                _ => std::fs::remove_dir(&at).and_then(|()| std::fs::rename(&aside, &at)),
                _ => std::fs::rename(&at, &aside).and_then(|()| std::fs::create_dir(&at)),
                all,
                assert!(mixed || c.first_attempt.is_none(), "{roots:?} {text}");
                assert_eq!(c.accepted(), !(mixed && reaches_both), "{roots:?} {text}");
                brief(&kept)
                c.accepted() && c.stood.iter().any(|it| it == "Cc.Top"),
                c.modules.iter().map(of).collect()
                check("Aa", "Aa.Mid", &[]);
                crate::artifact::Header::parse(&main)
                false => {
                false,
                false,
                false,
                format!(
                format!("abbrev pub early : N\nearly = z\n\nabbrev pub late : N\nlate = {late}\n");
                format!("from Aa.Top use N, z, s\n\nabbrev pub l : N\nl = {t}\n"),
                format!("{HEAD}abbrev pub b : N\nb = z\n\n{other}\n"),
                format!("{low}{edit}"),
                format!("{uses}from Cc.Far use f\n\npub s : N\ns = f\n-- {edit}\n"),
                format!("{}-- a comment\n", names("Bb.Mid")),
                handed,
                kept.module("Cc.Main").is_some_and(|m| m.all_admitted())
                let amiss = m
                let amiss: Vec<String> = amiss
                let both = vec![("Aa", std::mem::take(&mut aa)), ("Bb", bb.clone())];
                let c = step_as(&room, "Cc", roots, handed, &["Bb", "Dd"], false);
                let c = step_as(&room, own, &[root], handed, below, false);
                let cc = [("Cc.Top", &top), ("Cc.Edit", &edit), ("Cc.Side", &side)];
                let cc = cc.map(|(name, text)| (name, text.clone())).into();
                let cc = vec![
                let cc = vec![("Cc.Top", format!("use Aa.Face.{child}\n"))];
                let handed = lower.into_iter().chain([("Cc", cc)]).collect();
                let handed = vec![("Aa", aa.clone()), ("Cc", cc)];
                let handed = vec![("Aa", Vec::new()), ("Bb", bb.clone()), ("Cc", cc)];
                let handed = vec![("Aa", Vec::new()), ("Bb", bb.clone()), ("Cc", cc.clone())];
                let how = &kept.module(m).expect("reported").checked_file;
                let lower = [
                let m = c.module(root).expect("reported");
                let made = step_as(&room, own, &roots, handed, &["Bb"], false);
                let of = |m: &crate::session::ModuleReport| {
                let reaches_both = *roots == both && !text.is_empty();
                let rests = m.decls.iter().any(|d| !d.depends_on_holes.is_empty());
                let roots = ["Cc.L1", "Cc.L2", "Cc.Main"];
                made
                made,
                matches!(how, Held(StandsAsJudged | Loaded { reads: 0 }))
                mid.clone(),
                names("Bb.Mid"),
                now.iter()
                own,
                own,
                side.clone(),
                STANDS_BELOW.set(false);
                STANDS_BELOW.set(stand);
                step(
                step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa(a))], &[]);
                step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
                step(&room, "Bb", &["Bb.Top"], both, &["Aa"]);
                step_as(&room, "Cc", &["Cc.Top"], handed, &["Bb"], carries)
                stood = (c.stood.iter().filter(|it| it.ends_with(".Top"))).count();
                true => todo.push(path),
                turns.clone(),
                vec![("Aa", aa), (own, lib.clone())],
                vec![("Aa", aa.clone())],
                |of: &str, name| format!("from {of} use N, v\n\npub {name} : N\n{name} = v\n");
                }
                })
                };
               abbrev pub G : (R : T → T → Type 0) (a b : T) → Type 0\nG R a b = R (P a) (P b)\n\nabbrev pub H : (R : T → T → Type 0) (a b : T) → Type 0\nH R a b = R a (P b)\n";
               pub P : T → T\nP x = x\n\npub law : (x : T) → P x ≡ x\nunfolding P\nlaw x = λ _. x\n\n\
            "Aa",
            "Aa",
            "Aa.Ax",
            "Aa.Mid",
            "Aa.Top",
            "Ab",
            "Bb",
            "Bb.Fill",
            "Bb.Low",
            "Bb.Low",
            "Bb.Mid",
            "Bb.Row",
            "Bb.Top",
            "Bb.Top",
            "Bb.Up",
            "Cc",
            "Cc.In",
            "Cc.Over",
            "Cc.Path",
            "Cc.Top",
            "Cc.Top",
            "Cc.Top",
            "Cc.Top",
            "Dd.Top",
            "from Aa.Nat use N\n\nabbrev pub m : N\nm = Aa.Ax.given\n".to_string(),
            "from Aa.Nat use N\n\naxiom pub given : N\n".to_string(),
            "from Aa.Top use N, z\n\npub l : N\nl = z\n".into(),
            "from Aa.Top use N, z\n\npub l : N\nl = z\n".into(),
            "from Aa.Top use N, z\n\npub x : N\nx = z\n".into(),
            "from Bb.Q use Q, M\n\npub {one} : Type 0\n{one} = Q\n\npub {two} : Type 0\n{two} = M\n"
            "from Bb.Top use N, z\n\npub x : N\nx = z\n".into(),
            "from Bb.X use N, z, s, Path\nfrom Cc.Low use p\n\npub bad : Path N (s z) z\nbad = p\n";
            "from Lib use N, z, s, Path\nfrom Cc.M use x\n\npub p : Path N {ty} z\np = x\n"
            "from {start}, step {n}: {now:?} {:?} {:?}",
            "PREMISE"
            "pub from Aa.Mid use m\npub from Aa.Nat use N\n".to_string(),
            "pub from Aa.Top use N\n\npub t : N\nt = Bb.Low.l\n".into(),
            "pub from Aa.Top use z, s\npub from Aa.App use zapp\npub from Aa.Dear use slow, P, proved, given{more}\n"
            "use Bb.Low\npub from Aa.Top use N, z\n\npub t : N\nt = z\n".into(),
            "Zz",
            "{:?} {axioms:?} {:?}",
            "{:?}",
            "{killed_at} writes, the parts {parts_are}: made again, the step leaves other parts"
            &["Aa"],
            &["Aa"],
            &["Aa"],
            &["Aa"],
            &["Aa.Top"],
            &["Aa.Top"],
            &["Ab.Top"],
            &["Bb", "Dd"],
            &["Bb.Top"],
            &["Cc.One", "Cc.Two"],
            &["Zz.Q"],
            &[],
            &[],
            &[its[0].0],
            &room,
            &room,
            &room,
            &room,
            &room,
            &room,
            (
            (
            (
            (
            (
            ("?", false),
            ("?", true),
            ("Aa", aa(if read { up } else { WANTING })),
            ("Aa", vec![]),
            ("Aa", Vec::new()),
            ("Aa", Vec::new()),
            ("Aa", Vec::new()),
            ("Aa", Vec::new()),
            ("Aa", Vec::new()),
            ("Aa.Bad", "use Aa.Nope\n".to_string()),
            ("Aa.Face", text("top", carried)),
            ("Aa.Face.Hid", text("k", "z")),
            ("Aa.Face.Kid", text("k", "z")),
            ("Aa.Mid", format!("use Aa.Bad\n{edit}")),
            ("Aa.Mid", text("m", "Aa.Turns.shut")),
            ("Aa.Turns", "filled: shut : Aa.Low.N = Aa.Low.b".into()),
            ("Bb", b.clone()),
            ("Bb", bb.clone()),
            ("Bb", bb.clone()),
            ("Bb", bb.clone()),
            ("Bb", of("Bb.Top")),
            ("Bb", top("Bb.Top")),
            ("Bb", vec![("Bb.X", text("h", "Zz.Q.q"))]),
            ("Bb.A", one("a", &format!("from Bb.O use v\n{idle}"), "v")),
            ("Bb.D", one("d", "from Bb.O use v\n", "v")),
            ("Bb.G", one("g", "from Bb.D use d\n", "d")),
            ("Bb.O", o.to_string()),
            ("Bb.O.Hid", hid.to_string()),
            ("Bb.P", one("p", tries, "a")),
            ("Cc", cc),
            ("Cc", cc),
            ("Cc", vec![("Cc.One", cc("One")), ("Cc.Two", cc("Two"))]),
            ("Cc", vec![("Cc.Top", cc)]),
            ("Cc", vec![("Cc.Top", top)]),
            ("Cc", vec![("Cc.Top", top)]),
            ("Cc.Far", format!("{uses}\npub f : N\nf = z\n")),
            ("Cc.Low", format!("{uses}\npub l : N\nl = z\n-- {edit}\n")),
            ("Cc.Low", low),
            ("Cc.M", "filled: x : Bb.Top.T = Bb.Top.r".into()),
            ("Cc.Main", main),
            ("Cc.Mid", format!("{uses}{stops}")),
            ("Cc.Opens", format!("{opens}{edit}")),
            ("Cc.Side", side.into()),
            ("Cc.Top", "use Cc.Mid\n".to_string()),
            ("Cc.Top", later.to_string()),
            ("Cc.Top", top.into()),
            ("Dd", dd.clone()),
            ("Dd", top("Dd.Top")),
            ("Gg", of("Gg.Top")),
            ("N", false),
            ("s z", false),
            ("s z", false),
            ("Zz", Vec::new()),
            (both, by_a_line),
            (both, by_a_line),
            (one, by_a_line),
            (rows.filter(|(_, d)| d.stands_in() || !d.depends_on_holes.is_empty()))
            (two, by_a_line),
            )
            )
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
            )],
            )],
            .any(|it| it == "Aa.Ax")
            .collect()
            .collect()
            .collect();
            .collect::<Vec<_>>()
            .enumerate()
            .expect("changed back");
            .expect("changed");
            .expect("reported")
            .get("Bb.Top")
            .into_iter()
            .iter()
            .map(|(name, text)| (*name, text.to_string()))
            .map(|m| (m.name.clone(), m.verdict(), rows(m)));
            .map(|n| low(["z", "s z"][n % 2], ws[n / 2], ends[n * 3 % 4]))
            .map(|own| step_as(&room, own, &roots("Cc"), handed(true), &["Ab", "Bb"], false));
            .map(|start| scope.spawn(move || walk_over_a_plain_step(start, 120)))
            .modules
            // (a file where a folder is wanted, or a folder where a file is)
            // (beneath an edit it is not read, if it may stand, until it is needed)
            // (cut behind its head)
            ["Low", "Two"]
            ]
            ]
            ] {
            ]);
            ],
            ],
            ];
            ];
            ];
            ];
            ];
            ];
            ];
            ];
            all.sort_by(|a, b| a.0.cmp(&b.0));
            all[..3 + usize::from(own)].to_vec()
            assert!(
            assert!(
            assert!(!mid.accepted(), "{before:?} {holes} {n}");
            assert!(!stands(&room, &edited, &[("Bb", &b), ("Dd", &d)]));
            assert!(!stands(&room, text, &[("Bb", &b), ("Dd", &d)]));
            assert!(all[1..roots].iter().all(rests), "{how}");
            assert!(back.first_attempt.is_none());
            assert!(by_times("Hid").iter().all(|it| !it.0), "{fails}");
            assert!(check(holes, false, &all).accepted(), "PREMISE");
            assert!(edit == 0 || edit > 2 || c.unread_parts > 0, "{edit}");
            assert!(made.accepted() && made.first_attempt.is_none());
            assert!(made.accepted() && made.first_attempt.is_none());
            assert!(mixed || c.first_attempt.is_none());
            assert!(mixed || c.first_attempt.is_none(), "{edit} {two}");
            assert!(mixed || stood >= 2, "what was held together stands");
            assert!(n < 2 || c.stood.len() == roots, "{how}");
            assert!(told[3].1, "{how}");
            assert_eq!(
            assert_eq!(accepted, member.is_empty(), "{head}");
            assert_eq!(all, (false, false, [true, false]), "{unread} {carries}");
            assert_eq!(all.map(rests), [false, true, reads_it, reads_it]);
            assert_eq!(back.unread, 2 * usize::from(below));
            assert_eq!(by_times("Kid"), kid, "{fails}");
            assert_eq!(c.accepted(), !mixed || two.is_empty(), "{edit} {two}");
            assert_eq!(c.accepted(), !mixed || two.is_empty(), "{edit} {two}");
            assert_eq!(c.accepted(), !mixed || two.is_empty(), "{two}");
            assert_eq!(c.accepted(), child == "Kid", "{carried} {}", brief(&c));
            assert_eq!(stood, [false, true]);
            assert_eq!(stood, [false, true], "{t}: {more}");
            assert_eq!(told(&kept), told(&fresh), "{n}");
            assert_eq!(told.map(|it| it.0), [turns; 4], "{how}");
            assert_eq!(unjudged("Bb.L2"), stand && n > 0, "{n}");
            assert_eq!(unjudged("Cc.L1"), n > 0, "{n}");
            c
            c
            c
            c.opened_for_nothing
            c.stood.iter().any(|it| it == "Bb.Main")
            check(("Cc", !holes, true), 2, &[], edit)
            check((first_in, holes, false), &all, &[]).accepted(),
            crate::passes::table([row.clone()]).into(),
            false => (first(""), turned(edit)),
            false => step_with_no_hash("Up", "Up.Top", "", &["Bb"]),
            false,
            false,
            for (a, own, of) in [
            for (roots, text) in story {
            format!("from Bb.Top use N, t\n\npub x : N\nx = t\n{more}"),
            format!("{all:?} {}", c.accepted())
            format!("{uses}from Dd.Low use d\n\npub e : N\ne = d\n"),
            handed,
            HOLES.set(false);
            HOLES.set(false);
            HOLES.set(false);
            HOLES.set(false);
            HOLES.set(false);
            HOLES.set(false);
            HOLES.set(flag);
            HOLES.set(flag);
            HOLES.set(holes);
            HOLES.set(holes);
            HOLES.set(holes);
            HOLES.set(holes);
            idle(&kept),
            idle(&kept).is_subset(&idle(&twin)),
            idle(&twin)
            if below == Some("Bb") {
            if below.is_some() {
            if lies_in == "Aa" {
            its.map(|(it, &at)| (it.0, it.1[at].clone())).collect()
            left.extend(
            left.insert((*path).clone(), now[*path].clone());
            let (at, aside) = (room.0.join("Bb/carried").join(unread), room.0.join("x"));
            let (path, meta) = (entry.path(), entry.metadata().expect("it lies there"));
            let [kept, fresh] = ["Cc", "Fresh"].map(|own| {
            let _ = std::fs::remove_dir_all(room.0.join("Aa"));
            let _ = std::fs::remove_dir_all(room.0.join("Cc/records"));
            let _ = std::fs::remove_dir_all(room.0.join("Fresh"));
            let _ = std::fs::remove_dir_all(room.0.join(lies_in).join("records"));
            let _ = std::fs::remove_file(room.0.join("Cc/Aa.Turns.oantt"));
            let _ = std::fs::remove_file(room.0.join(lies_in).join("Aa.Turns.oantt"));
            let a =
            let a: Library = vec![("Aa.Top", text.clone())];
            let aa = [("Aa.Low", &low), ("Aa.Turns", &turns), ("Aa.Mid", &mid)];
            let aa = aa.map(|(name, text)| (name, text.clone())).into();
            let aa = vec![("Aa.M", m), ("Aa.T", of_t.into()), ("Aa.R", reader.into())];
            let aa = vec![("Aa.Top", format!("{uses}\nabbrev pub a : N\na = {a}\n"))];
            let aa = vec![("Aa.Top", format!("{uses}\nabbrev pub a : N\na = {a}\n"))];
            let aa = vec![("Aa.Top", format!("{uses}\nabbrev pub a : N\na = {a}\n"))];
            let accepted = c.module("Aa.R").expect("reported").accepted();
            let admitted = late == "s z" || flag && via == "Aa";
            let all = (first.accepted(), carried, later);
            let all = [
            let all = [("Aa", Vec::new()), ("Cc", cc)].into_iter().chain(lower);
            let all = vec![
            let at = edited[next(edited.len())];
            let b = lower(&room, "Bb", t);
            let back = step_as(&room, "Cc", &["Cc.Top"], handed, &["Bb", "Dd"], false);
            let by_times = |child| [0, 2, 99].map(|times| run(child, below, (fails, times)));
            let c = check("Cc", &all, &["Dd=Aa"]);
            let c = check(("Cc", holes || apart, true), roots, below, edit);
            let c = check(holes, true, &all[2..]);
            let c = step_as(
            let c = step_as(&room, "Cc", &["Aa.R"], vec![("Aa", aa)], &[], false);
            let c = step_as(&room, "Cc", &["Cc.Early"], handed, below.as_slice(), false);
            let c = step_as(&room, "Cc", &["Cc.Top"], handed, &["Bb"], false);
            let c = step_as(&room, "Cc", &["Cc.Top"], handed, below, false);
            let c = step_as(&room, "Cc", &["Cc.Top"], handed.to_vec(), &below, false);
            let c = step_as(&room, "Cc", &roots, all.collect(), &["Bb", "Dd"], false);
            let c = step_as(&room, "Cc", &roots, handed, &["Bb", "Dd"], false);
            let c = step_as(&room, "Cc", roots, handed, &[], false);
            let c = step_as(&room, own, &all[..roots], handed, below, false);
            let c = step_as(&room, own, roots, handed, below, false);
            let c = vec![
            let c = vec![("Cc.Top", text.to_string())];
            let carried = matches!(first.carried, Some(Ok(_)));
            let cc = ("Cc", of(&[("Cc.Top", "from Bb.Main use first\n")]));
            let cc = library(&[
            let cc = vec![
            let cc = vec![
            let cc = vec![("Cc.One", one), ("Cc.Two", format!("{uses}{two}"))];
            let cc = vec![("Cc.One", one), ("Cc.Two", format!("{uses}{two}"))];
            let cc = vec![("Cc.Top", format!("from Aa.Top use N\n-- {holes}\n"))];
            let cc = vec![("Cc.Top", format!("from {name} use N\n-- {edit}\n"))];
            let cc = vec![("Cc.Top", format!("use Aa.Face.{child}\n"))];
            let check = |own, root: &str, below: &[&str]| {
            let cut = &file[..file.len() - 8];
            let edit = format!("{}-- {}\n", text("e", "Aa.Low.b"), n * usize::from(edits));
            let edited = format!("{text}-- edited\n");
            let first = run("Kid");
            let handed = lower.into_iter().chain([("Cc", cc)]).collect();
            let handed = vec![
            let handed = vec![("Aa", aa), ("Bb", bb.clone()), ("Cc", cc)];
            let handed = vec![("Aa", aa), ("Cc", vec![("Cc.Top", top.clone())])];
            let handed = vec![("Aa", aa.clone()), ("Bb", bb.clone())];
            let handed = vec![("Aa", aa.clone()), ("Cc", cc)];
            let handed = vec![("Aa", aa.clone()), ("Cc", cc)];
            let handed = vec![("Aa", all.into_iter().zip(texts).collect())];
            let handed = vec![("Aa", all.into_iter().zip(texts.clone()).collect())];
            let handed = vec![("Aa", all.into_iter().zip(texts.clone()).collect())];
            let handed = vec![("Aa", Vec::new()), ("Bb", b.clone()), ("Cc", c)];
            let handed = vec![("Aa", Vec::new()), ("Bb", bb.clone()), ("Cc", cc)];
            let handed = vec![("Ee", e.clone()), ("Aa", a.clone())];
            let handed = vec![("Ee", Vec::new()), ("Aa", a), ("Bb", b.clone())];
            let handed = vec![a.clone(), b.clone(), ("Bb", bb.clone()), cc];
            let how = format!("{first_in} {holes} {roots} {} {n}", edit.len());
            let how = format!("{lies_in} {stands_below} {first} {edits} {holes} {n}");
            let its = tree
            let kid = [(true, true), (true, true), (false, false)];
            let later = ["Kid", "Hid"].map(|child| run(child).accepted());
            let low = format!("-- {}\n", two.len());
            let lower = [
            let lower = lower.map(|(own, of, _)| (own, top(of)));
            let m = format!("{HEAD}{head}{member}");
            let made = c.module("Bb.Top").expect("reported").file_written;
            let made = step_as(&room, "Cc", &["Cc.Top"], handed, &["Aa"], false);
            let made = step_as(&room, "Cc", &["Cc.Top"], handed, &["Aa"], false);
            let main = format!("from Bb.Face use N\nfrom Cc.L2 use x\n\npub k : N\nk = x\n{more}");
            let main = std::fs::read(room.0.join("Cc").join("Cc.Main.oantt")).expect("written");
            let mid = c.module("Aa.Mid").expect("reported");
            let mut aa: Library = vec![("Aa.Top", format!("{HEAD}{a}"))];
            let mut all: Vec<_> = c.modules.iter().map(of).collect();
            let mut stood = 0;
            let of = |m: &crate::session::ModuleReport| {
            let ok = |m: &str| c.module(m).is_some_and(|m| m.all_admitted());
            let one = format!("use Dd.Top\n\n-- {edit}\n");
            let one = format!("{uses}from Aa.Top use a\n\npub x : N\nx = a\n-- {edit}\n");
            let one = format!("{uses}use Cc.Low\nfrom Bb.Top use d\n\npub x : N\nx = d\n");
            let parts = all.iter().filter(|(path, _)| path.starts_with(&parts));
            let rests = |m: &&str| !c.module(m).expect("reported").rests_on.is_empty();
            let rests = |m| !c.module(m).expect("reported").rests_on.is_empty();
            let room = Room::new("together");
            let room = Room::new("unread");
            let roots = ["Cc.Low", "Cc.One", "Cc.Two"];
            let roots = ["Cc.One", "Cc.Two"];
            let rows = (c.modules.iter()).flat_map(|m| m.decls.iter().map(move |d| (m, d)));
            let run = |child| {
            let said = m
            let side = format!("{}-- {n}\n", text("s", "Aa.Mid.m"));
            let stood = [(); 2].map(|()| stands(&room, &text, &[("Bb", &b)]));
            let stood = [(); 2].map(|()| stands(&room, text, &[("Bb", &b), ("Dd", &d)]));
            let sum = crate::session::FileBelow::Sum.place_in(&room.0.join("Bb"));
            let sum = crate::session::FileBelow::Sum.place_in(&room.0.join(own));
            let sum = crate::session::FileBelow::Sum.place_in(&room.0.join(own));
            let text =
            let texts = [
            let told = [first, "Cc.Top", "Cc.Top", "Cc.Top"].map(|root| check("Cc", root, below));
            let told = |c: &LibraryChecked| -> Vec<_> {
            let unjudged = |m: &str| {
            let up = text("Bb.Low", "u");
            let uses = format!("from {via}.Top use N, z, Path\nfrom Cc.Top use picks\n");
            lower(&room, "Bb", t);
            made.carried
            made.unread
            made.unread
            match meta.is_dir() {
            match unread {
            match unread {
            matches!(made.carried, Some(Ok(_))),
            now[at] = next(tree[at].1.len());
            of.collect::<Vec<_>>(),
            own,
            parts
            parts_in(&lying_in(&own)) == parts_in(&now),
            r,
            read,
            rested_on(c, "Cc.Top")
            return Err(std::io::ErrorKind::TimedOut.into());
            room.0.join("Bb/Bb.Main.oantt"),
            room.0.join("Px/Bb.Main.oantt"),
            said.map(|d| format!("{} {:?} {}", d.name, d.status, d.errors.len()))
            SHOWS.set(None);
            SHOWS.set(shows);
            std::fs::create_dir_all(sum.parent().expect("a folder")).expect("made");
            std::fs::create_dir_all(sum.parent().expect("a folder")).expect("made");
            std::fs::create_dir_all(sum.parent().expect("a folder")).expect("made");
            std::fs::read(&file).expect("written")
            std::fs::remove_dir_all(room.0.join("Bb/carried")).expect("it was there");
            std::fs::write(&file, other).expect("exchanged");
            std::fs::write(room.0.join("Bb").join(file), bytes).expect("written");
            std::fs::write(room.0.join("Dd/Dd.Top.oantt"), cut).expect("written");
            std::fs::write(room.0.join("Dd/Dd.Top.oantt"), file).expect("written");
            std::fs::write(sum, "nothing").expect("written");
            std::fs::write(sum, "nothing").expect("written");
            std::fs::write(sum, "nothing").expect("written");
            step(
            step(&room, "Aa", &["Aa.Face"], vec![("Aa", aa.clone())], &[]);
            step(&room, "Aa", &["Aa.Top"], handed, &["Ee"]);
            step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
            step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
            step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
            step(&room, "Bb", &["Bb.Top"], handed, &["Aa"]);
            step(&room, own, &[of], vec![("Aa", aa), (own, top(of))], &["Aa"]);
            step(&room, own, &[of], vec![("Aa", aa), (own, top(of))], &["Aa"]);
            step_as(
            step_as(
            step_as(&room, "Bb", &["Bb.Top"], handed, &["Aa"], carries).accepted()
            step_as(&room, "Bb", &roots("Bb"), handed(false), &["Ab"], false);
            step_as(&room, own, &[root], handed(more), below, false);
            step_as(&room, own, &[root], handed.to_vec(), &[], false);
            step_as(&room, own, roots, handed, below, false)
            STEPS_NOW.set(Some(steps));
            true => (turned(""), first(edit)),
            true => _ = step(&room, "Up", &["Up.Top"], handed(""), &["Bb"]),
            TURNS.set(false);
            TURNS.set(false);
            TURNS.set(false);
            TURNS.set(turned);
            TURNS.set(turned);
            TURNS.set(turned);
            TURNS.set(turns);
            use crate::{artifact::Validity::*, session::CheckedFile::Held};
            vec![
            vec![
            vec![
            vec![
            vec!["from Cc.In use *\n\npub a : Type 1\na = let k = Bb.Low.v in Type 0\n".into()],
            vec!["pub u : Type 1\nu = Type 0\n".into(), covers.into()],
            vec![("Aa", aa(t)), (own, its.clone())],
            vec![("Aa", aa(up)), ("Zz", zz)],
            vec![("Aa", aa), ("Bb", bb.clone())],
            vec![("Aa", aa.clone())],
            vec![("Aa", vec![("Aa.Top", HEAD.into())])],
            vec![a.clone(), b.clone()],
            vec![format!(
            vec![format!(
            vec![reads("Bb.Low"), reads("Bb.Two"), reads("Bb.Row.R")],
            }
            }
            }
            }
            }
            }
            }
            }
            });
            };
            };
            };
            };
            };
        "\npub y : N\ny = Dd.Top.d\n",
        "\npub y : Type 1\ny = let k = Dd.Top.d in Type 0\n",
        "Aa.Top",
        "Bb",
        "Bb",
        "Bb.Top",
        "Dd",
        "Dd.Top",
        "Dd.Top",
        "filled: picks : Aa.Top.N = Aa.Top.early".to_string(),
        "filled: stops : Aa.Low.N = Aa.Low.b".to_string(),
        "filled: stops : Aa.Low.N = Aa.Low.b".to_string(),
        "from Aa.Low use N\n\npub m : N\nm = Aa.Turns.stops\n".to_string(),
        "from Aa.Low use N\n\npub m : N\nm = Aa.Turns.stops\n".to_string(),
        "from Aa.Top use N, z, s\nfrom Aa.Two use two\n\nabbrev pub idle : N\nidle = two\n\n";
        "from Aa.Top use N, z\n\npub d : N\nd = z\n".into(),
        "from Aa.Top use N\nfrom Aa.One use Fn\n\nabbrev pub zapp : Fn → N → N\nzapp h x = h x\n";
        "from Bb.O use E, W\nfrom Bb.A use a\n\nabbrev q : ((x : U) → E _ x) → W\nq f = search\n";
        "from Bb.Top use N, z, Path, t\nfrom Cc.Low use l\n\npub p : Path N t z\np = λ _. z\n";
        "from Bb.Top use N, z, Path\nfrom Dd.Top use picks\n\npub p : Path N picks z\np = λ _. z\n";
        "from Bb.Top use N, z, s, Path\nfrom Cc.Low use p\n\npub bad : Path N (s z) z\nbad = p\n"
        "from Bb.Top use N, z, s, Path\nfrom Cc.Low use p\n\npub bad : Path N (s z) z\nbad = p\n";
        "from Bb.Top use z, s, zapp, slow, P, proved, given\n\npub t : P (zapp slow {far})\nt = first_of (search proved steps 20000, search given)\n"
        "from Bb.X use N, z, s, Path\nfrom Cc.Low use p\n\npub bad : Path N (s z) z\nbad = p\n";
        "from Dd.Top use d\n\npub y : N\ny = d\n",
        "from Ee.Top use T, e\n\n{HEAD}k : T → N\nk _ = s z\n\nabbrev pub t : N\nt = k e\n"
        "from Lib use U, ax\n\nabbrev pub by : U\nby = ax\n".to_string(),
        "pub from Aa.Top use N, z, Path, early, late\n".into(),
        "{head}abbrev dbl : N → N\ndbl z = z\ndbl (s n) = s (s (dbl n))\n\nabbrev exp : N → N\nexp z = s z\nexp (s n) = dbl (exp n)\n\nabbrev run : N → N\nrun z = z\nrun (s n) = run n\n\nabbrev pub slow : N → N\nslow x = run (exp x)\n\npub data P : N → Type 0 where\n  mk : (n : N) → P n\n\npub proved : P (slow {far})\nproved = mk _\n\naxiom pub given : (n : N) → P n\n"
        "{HEAD}abbrev pub t : N\nt = {t}\n\npub is : Path N t ({t})\nis = λ _. t\n\naxiom pub given : N\n\npub ill : N\nill = N\n"
        "{uses}from Aa.Low use a\n\npub d : Id N a a\nd = refl\n\nabbrev pub e : N\ne = z\n"
        &["Aa"],
        &["Aa"],
        &["Aa"],
        &["Aa"],
        &["Bb.Top"],
        &["Bb.Top"],
        &["Dd.Top"],
        &[top],
        &room,
        &room,
        &room,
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
        ("?", "", "g", true),
        ("?", "", "m", false),
        ("?", "", "m", false),
        ("?", "\npub more : N\nmore = t\n", "m", true),
        ("?", "\npub other : N\nother = ?\n", "m", true),
        ("Aa", false, "Cc.Top"),
        ("Aa", true, "Aa.Mid"),
        ("Aa", true, "Cc.Top"),
        ("Aa.App", app),
        ("Aa.Ax", "from Aa.Nat use N\n\naxiom pub given : N\n"),
        ("Aa.Face", text("top", "Aa.Face.Hid.k")),
        ("Aa.Face", text("top", "Aa.Face.Hid.k")),
        ("Aa.Face.Hid", text("k", "Aa.Face.Kid.k")),
        ("Aa.Face.Hid", text("k", "Aa.Face.Kid.k")),
        ("Aa.Face.Kid", text("k", "z")),
        ("Aa.Face.Kid", text("k", "z")),
        ("Aa.Hop", text("t", "Aa.Mid.y", "Aa.Lem.l")),
        ("Aa.Lem", text("l", "Aa.Mid.y", "λ _. z")),
        ("Aa.Low", format!("{uses}\nabbrev pub a : N\na = z\n")),
        ("Aa.Low", low),
        ("Aa.Mid", "abbrev pub y : Aa.Low.N\ny = Aa.Turns.v\n".into()),
        ("Aa.Nat", AA_NAT),
        ("Aa.Nat", AA_NAT.to_string()),
        ("Aa.One", one),
        ("Aa.One", over.clone()),
        ("Aa.Top", HEAD),
        ("Aa.Turns", "filled: v : Aa.Low.N = Aa.Low.b".into()),
        ("Aa.Two", over),
        ("Aa.Two", two),
        ("Bb.Face", "pub from Aa.Nat use N\n"),
        ("Bb.L1", "filled: x : Aa.Nat.N = Aa.Ax.given"),
        ("Bb.L2", "filled: shut : Aa.Nat.N = Bb.L1.x"),
        ("Bb.Low", lows()),
        ("Bb.Two", lows()),
        ("Cc", true, "Aa.Turns"),
        ("Cc", true, "Cc.Side"),
        ("Cc", true, "Cc.Top"),
        ("Cc.Lem", text("l", "Cc.Syn.v", "λ _. z")),
        ("Cc.Low", low),
        ("Cc.Sees", vec![reads("Bb.Low"), reads("Bb.Row.R")]),
        ("Cc.Syn", "filled: v : Cc.Low.N = Cc.Low.b".into()),
        ("Dd.Low", "filled: x : Bb.Top.N = Bb.Top.t".to_string()),
        ("Dd.Low", format!("{uses}\npub d : N\nd = Aa.Top.a\n")),
        ("Dd.Up", "filled: walks : Bb.Top.N = Dd.Low.x".to_string()),
        ("given", "", "m", false),
        ("pub data T : nope where\n  a : T\n", "  x : T\n"),
        ("pub data T : z where\n  a : T\n", "  x : T\n"),
        ("pub record T : z where\n  pub a : N\n", "  pub x : N\n"),
        ("s z", "Cc.Side", false, true),
        ("s z", "Cc.Top", false, true),
        ("s z", "Cc.Top", false, true),
        ("s z", "Cc.Top", true, true),
        ("z", "Cc.Top", false, false),
        ("z", "Cc.Top", false, false),
        ("z", "Cc.Top", false, true),
        ("z", "Cc.Top", false, true),
        ("z", "Cc.Top", true, true),
        (&[false, true], false),
        (&[false, true], true),
        (&[false][..], false),
        (0, "from Cc.Low use l\n\n= =\n"),
        (0, "from Cc.Low use l\n\n= =\n"),
        (0..8)
        (0..=written.len()).flat_map(|k| [(k, "old"), (k, "gone"), (k, "new")])
        (1, "from Cc.Low use l\nfrom Cc.Far use f\n"),
        (b, file)
        (c.accepted(), c.first_attempt.is_none(), c.unread)
        (c.accepted(), c.first_attempt.is_some())
        (c.accepted(), c.first_attempt.is_some(), c.stood.len())
        (c.accepted(), matches!(c.carried, Some(Ok(_))))
        (false, "\npub y : N\ny = Bb.Top.d\n"),
        (false, "from Bb.Top use d\n\npub y : N\ny = d\n"),
        (false, "pub p : N\np = ill\n"),
        (false, "pub p : Path N t (s z)\np = λ _. s z\n"),
        (false, "pub p : Path N t z\np = is\n"),
        (false, &["Bb"][..]),
        (false, &["Px=Bb", "Bb"]),
        (own, it)
        (state >> 33) as usize % below
        (top, c.first_attempt.map(|it| it.module))
        (true, "\npub y : N\ny = Bb.Top.d\n"),
        (true, "from Bb.Top use d\n\npub y : N\ny = d\n"),
        (true, "pub p : Path N t z\np = ?\n"),
        (true, &["Bb"]),
        (|r| _ = lower(r, "Bb", "s z"), |r| _ = lower(r, "Bb", "z"));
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
        )]);
        )];
        )];
        )];
        ..below
        .collect();
        .expect("copied");
        .filter(is_new)
        .filter(|it| !it.starts_with(&parts))
        .flat_map(|it| [(3, ""), (4, ""), (3, "\npub more : N\nmore = z\n")].map(|how| (it, how)))
        .flat_map(|it| [(false, false), (true, false), (false, true)].map(|how| (it, how)))
        .into_iter()
        .keys()
        // (`Cc.First` leads to the parts by lines alone, so they are read ahead of the first look at them)
        // (last under `--allow-holes`, where the hole stands by its signature, but for a part's)
        // (under the flag the record of the directory below lends its line at once)
        3
        ["axiom pub ax : U\n", "pub ax : U\nax = ?\n"].map(|it| format!("{LIB}\n{it}"));
        ["Cc.Low", "Cc.Top"].map(|m| c.module(m).expect("reported").accepted())
        [(); 2].map(|()| stands(&room, text, &[("Bb", &b)])),
        [(true, true, 0), (true, true, 2)]
        [check("", 0), check("", 1)],
        [false, true]
        ] {
        ],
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
        _ = std::fs::remove_dir_all(room.0.join("Cc"));
        all.filter_map(|it| Some(it.0.to_str()?.strip_suffix(".oantt")?.to_string()))
        all.iter()
        archive: Some(Arc::new(archive)),
        AS_TEXTS.set(if as_texts { &["Bb", "Dd"] } else { &[] });
        assert!(
        assert!(
        assert!(
        assert!(!c.accepted() && c.first_attempt.is_none());
        assert!(!c.module("Cc.Top").expect("reported").accepted());
        assert!(!file.windows(13).any(|it| it == b"--@ saw Bb.D "));
        assert!(!mid.accepted(), "{first_in} {holes}");
        assert!(!stands(&["Bb"]) && stands(&["Bb"]));
        assert!(!stands(&room, text, &[("Bb", &b)]));
        assert!(c.accepted() && held == (leave && !hashed), "{}", brief(&c));
        assert!(c.accepted(), "{}", brief(&c));
        assert!(c.first_attempt.is_none());
        assert!(c.globals.lookup("Aa.Top.is").is_none(), "run {edit}");
        assert!(check("").accepted());
        assert!(ended.iter().all(Option::is_some), "{ended:?}");
        assert!(kept.first_attempt.is_none());
        assert!(lower.accepted(), "{}", brief(&lower));
        assert!(made.accepted(), "{}", brief(&made));
        assert!(made.accepted(), "{}", brief(&made));
        assert!(made.accepted(), "{}", brief(&made));
        assert!(matches!(made.carried, Some(Ok(_))), "{}", brief(&made));
        assert!(raced.module("Cc.Top").expect("reported").accepted());
        assert!(run.cached_with_natives.iter().any(|m| m == "Bb.Top"));
        assert!(top.accepted() && c.unread == unread, "{}", brief(&c));
        assert!(upper.accepted(), "{}", brief(&upper));
        assert_eq!(
        assert_eq!((unread(0), unread(1)), (0, 1));
        assert_eq!(admitted, t == "z" || root == "Cc.Side", "run {edit}");
        assert_eq!(again.stood, ["Aa.Turns"], "PREMISE");
        assert_eq!(came, entered, "run {edit}");
        assert_eq!(left_out, left, "{h} {more} {top}");
        assert_eq!(made, [false, true], "carries: {carries}");
        assert_eq!(of_kept, of_new, "{}", brief(&kept));
        assert_eq!(p.depends_on_holes.len(), 1);
        assert_eq!(p.expect("a root").file_written, made);
        assert_eq!(rested_on(&c, "Cc.Top").is_empty(), flag, "{}", brief(&c));
        assert_eq!(runs[1..], [(true, false), (true, false), (true, true)]);
        assert_eq!(stands(below), !goes && below.len() == 1);
        assert_eq!(told(&kept), told(&fresh), "from {start}, step {n}: {now:?}");
        assert_eq!(told(&kept), told(&fresh), "{h} {more} {top}");
        assert_eq!(told(&kept), told(&twin), "from {start}, step {n}: {now:?}");
        assert_eq!(top.stopped.is_none(), edit == 1, "{}", brief(&c));
        assert_eq!(unread(!first), usize::from(!exchanged));
        assert_eq!(unread(2), 0);
        assert_eq!(unread(first), usize::from(first));
        b
        b.extend(with_a_child.then(|| ("Bb.P.K", kid.clone())));
        back(&room);
        bb
        below.extend(more[..steps].iter().map(String::as_str));
        both_steps("s z");
        c.first_attempt.is_some()
        c.first_attempt.is_some()
        c.module("Cc.Top").expect("reported").accepted()
        c.module("Cc.Top").expect("reported").accepted()
        c.module("Cc.Top").is_some_and(|m| m.all_admitted())
        c.unread_parts
        check("Cc", &["Aa.Low", "Aa.Turns"], &[]);
        check("Dd", &["Aa.Low", "Aa.Turns", "Aa.Mid"], &[]);
        check(("Cc", !holes, true), &all[1..2], below);
        dir: below.dir.join("archive"),
        DRAWS.set(None);
        DRAWS.set(Some(1));
        edit += 1;
        eprintln!("{ended:?}");
        FLAKY.set(None);
        FLAKY.set(Some(fails));
        for &holes in before {
        for (a, (own, of, shows)) in ["z", other].into_iter().zip(lower) {
        for (a, own, of) in [("z", "Bb", "Bb.Top"), (other, "Dd", "Dd.Top")] {
        for (a, own, of, lib) in [("z", "Bb", "Bb.Top", &bb), (other, "Dd", "Dd.Top", &dd)] {
        for (edit, two) in ["", "", "", two, two].into_iter().enumerate() {
        for (edit, two) in ["", "", comes, comes].into_iter().enumerate() {
        for (file, bytes) in files(&room.0.join(state)) {
        for (late, flag) in [
        for (n, more) in ["", "", "-- one\n", "-- two\n", "-- two\n"]
        for (n, turns) in [false, true, false].into_iter().enumerate() {
        for (own, root) in [("Bb", "Bb.Top"), ("Gg", "Gg.Top")] {
        for _ in 0..3 {
        for _ in 0..usize::from(n > 0) * (1 + next(3)) {
        for carries in [false, true] {
        for child in ["Kid", "Hid", "Kid", "Hid"] {
        for entry in std::fs::read_dir(dir).into_iter().flatten().flatten() {
        for fails in ["Aa.Face", "Aa.Face.Hid"] {
        for file in [&over_the_first, &over_the_second] {
        for member in ["", "", member] {
        for n in 0..2 {
        for n in 0..3 {
        for path in &written[..killed_at] {
        for story in &stories {
        for t in ["z", "s z", "z"] {
        for two in ["", "", "from Dd.Top use d\n\npub y : N\ny = d\n"] {
        format!(
        format!("from Aa.Low use N, z, s, Path\n\npub {name} : Path N {of} z\n{name} = {is}\n")
        format!("from Bb.O use U\n{above}\npub {name} : U\n{name} = {body}\n")
        format!("from Cc.Low use N, z, s, Path\n\npub {name} : Path N {of} z\n{name} = {is}\n")
        format!("{head}\npub v : N\nv = {v}\n\nabbrev pub w : N\nw = {w}\n{end}")
        format!("{HEAD}abbrev pub b : N\nb = z\n"),
        format!("{HEAD}abbrev pub b : N\nb = z\n"),
        format!("{head}from {of} use v, w\n\npub m : N\nm = v\n\npub p : Path N w z\np = λ _. z\n")
        gives_its_levels: false,
        holder: "face.F".into(),
        HOLES.set(false);
        HOLES.set(false);
        HOLES.set(false);
        HOLES.set(flag);
        HOLES.set(flag);
        HOLES.set(holes);
        HOLES.set(true);
        if exchanged {
        if goes {
        if matches!(file, FileBelow::Part(name) if name == self.1) && fails() {
        if n % 7 != 6 {
        if parts_are == "new" {
        if std::mem::replace(&mut state, t) != t {
        item: Some("P".into()),
        kept.1.iter().for_each(|it| lay("Cc", it));
        lay(&cc, &above);
        lay(&own, &left);
        left.retain(|path, _| !path.starts_with(&parts) || parts_are == "old");
        let (a, b) = (("Aa", aa.clone()), ("Ab", ab.clone()));
        let (kept, fresh) = (run("Cc"), run("Fresh"));
        let (kept, new) = (check("Cc"), check("New"));
        let (of_kept, of_new) = (kept.axioms_rested_on(), new.axioms_rested_on());
        let (room, text) = (Room::new("record-stands"), format!("{uses}{more}"));
        let [kept, twin, fresh] = ["Cc", "Twin", "Fresh"]
        let [other, _] = [40_000_000, 50_000_000].map(|steps| {
        let _ = std::fs::remove_dir_all(room.0.join("Aa"));
        let _ = std::fs::remove_dir_all(room.0.join("Dd"));
        let _ = std::fs::remove_dir_all(room.0.join("Fresh"));
        let _ = std::fs::remove_dir_all(room.0.join("Fresh"));
        let _ = std::fs::remove_dir_all(room.0.join("New"));
        let _ = std::fs::remove_file(room.0.join("Twin").join(crate::judged::FILE));
        let a = format!("{HEAD}abbrev pub early : N\nearly = z\n{late}");
        let aa = made.module("Aa.Top").expect("reported");
        let aa = vec![
        let aa = vec![("Aa.Base", HEAD.to_string()), ("Aa.C", c)];
        let aa = vec![("Aa.Low", low.clone()), ("Aa.Turns", turns.clone())];
        let aa = vec![("Aa.Top", a)];
        let aa = vec![("Aa.Top", format!("{HEAD}abbrev pub t : N\nt = {t}\n"))];
        let aa = vec![("Aa.X", k("z")), ("Aa.Y", k("s z")), ("Aa.Top", top)];
        let aa = |up: &str| {
        let aa: Library = vec![
        let aa: Library = vec![("Aa.Top", HEAD.into())];
        let aa: Library = vec![(name, HEAD.into())];
        let admitted = c.module(root).expect("reported").all_admitted();
        let again = check(("Cc", !holes, true), &all[1..2], below);
        let all = ["Aa.Low", "Aa.Turns", "Aa.Mid", "Cc.Top"];
        let all = files(&self.0.join("carried")).into_iter();
        let apart = first_in == "Dd";
        let at = |dir: &str| crate::session::FileBelow::Checked(name).place_in(&room.0.join(dir));
        let ax = format!("{uses}axiom pub ax : Path N z {t}\n");
        let axioms: Vec<String> = c.axioms().iter().map(|it| it.whole_name()).collect();
        let b = "pub from Aa.Top use N, z, s, Path, t, is, given, ill\n".to_string();
        let b = lower(&room, "Bb", "z");
        let b = vec![
        let b = vec![("Bb.Q", q.to_string())];
        let b: Library = vec![("Bb.Top", "pub from Aa.Top use N, z, Path\n".to_string())];
        let bb = vec![("Bb.Top", passed_on)];
        let bb: Library = vec![
        let below: &[&str] = if apart { &["Dd=Aa"] } else { &[] };
        let below: &[&str] = if first_in == "Dd" { &["Dd=Aa"] } else { &[] };
        let below: &[&str] = if lies_in == "Aa" { &["Aa"] } else { &[] };
        let below: Vec<&str> = lower.iter().map(|(library, _)| *library).collect();
        let beside = "from Bb.X use N, t\n\npub x : N\nx = t\n";
        let body = ["z", "Aa.Turns.shut"][usize::from(reads_it)];
        let both = vec![("Aa", aa), ("Bb", b.clone())];
        let bytes = std::fs::read(file.place_in(&self.0))?;
        let c = "from Bb.Top use N, z, s, Path, f\n\npub bad : Path N z (s z)\nbad = f\n";
        let c = [("Cc.Beside", beside), ("Cc.Low", low), ("Cc.Top", top)];
        let c = check("-- a comment\n");
        let c = check(&text("p", "(s z)", "Cc.Up.u"));
        let c = check(("Cc", !holes, true), &all[1..], below);
        let c = format!("from Aa.Base use N, z, s\n\nabbrev pub t : N\nt = {t}\n");
        let c = step(&room, "Cc", &["Cc.First", "Cc.Top"], handed, below);
        let c = step_as(
        let c = step_as(&room, "Cc", &["Cc.Low", "Cc.Top"], handed, &["Bb"], false);
        let c = step_as(&room, "Cc", &["Cc.Low", "Cc.Top"], handed, &["Bb"], false);
        let c = step_as(&room, "Cc", &["Cc.Low", "Cc.Top"], handed, &["Bb"], false);
        let c = step_as(&room, "Cc", &["Cc.Low", "Cc.Top"], handed, &["Bb"], false);
        let c = step_as(&room, "Cc", &["Cc.Top"], handed, &["Bb"], false);
        let c = step_as(&room, "Cc", &["Cc.Top"], handed, &["Bb"], false);
        let c = step_as(&room, "Cc", &["Cc.Top"], handed, &["Bb"], false);
        let c = step_as(&room, "Cc", &["Cc.Top"], handed, &["Bb"], false);
        let c = step_as(&room, "Cc", &["Cc.Top"], handed, &below, false);
        let c = step_as(&room, "Cc", &[root], handed, &["Bb", "Dd"], false);
        let c = step_as(&room, "Cc", &[root], handed, &["Bb"], false);
        let c = step_as(&room, "Cc", &roots, handed, &["Bb"], false);
        let c = step_as(&room, "Cc", &roots, vec![("Aa", texts)], &[], false);
        let c = step_as(&room, "Cc", roots, handed, &["Bb", "Dd"], false);
        let c = step_as(&room, own, &["Cc.Top"], handed, below, false);
        let c = vec![
        let c = vec![
        let c = vec![
        let c = vec![(
        let c = vec![(
        let c = vec![(
        let c = vec![("Cc.Low", low.to_string()), ("Cc.Top", top)];
        let c = vec![("Cc.Low", low.to_string()), ("Cc.Top", top.to_string())];
        let c = vec![("Cc.Low", low.to_string()), ("Cc.Top", top.to_string())];
        let c = vec![("Cc.Low", low.to_string()), ("Cc.Top", top.to_string())];
        let c = vec![("Cc.Top", text.to_string())];
        let c = vec![("Cc.Top", text.to_string())];
        let c = vec![("Cc.Top", top), ("Cc.Up", up)];
        let c = Vec::from_iter(c.map(|(name, text)| (name, text.to_string())));
        let came = c.globals.lookup("Aa.Top.t").is_some();
        let cc = format!("from Bb.Top use N, f\n\npub k : N\nk = f\n{edit}");
        let cc = vec![
        let cc = vec![("Cc.One", one), ("Cc.Two", two.to_string())];
        let cc = vec![("Cc.Top", "from Aa.Top use N\n".to_string())];
        let cc = vec![("Cc.Top", "from Aa.Top use N\n".to_string())];
        let cc = vec![("Cc.Top", "from Bb.Top use N\n".to_string())];
        let cc = vec![("Cc.Top", c.to_string())];
        let cc = vec![("Cc.Top", text)];
        let cc = vec![("Cc.Up", up), ("Cc.Top", top.to_string())];
        let cc = vec![first, ("Cc.Top", format!("use Aa.Face.{child}\n"))];
        let check = |(own, holes, turned), roots: &[&str], below: &[&str]| {
        let check = |(own, holes, turned), roots: usize, below: &[&str], edit: &str| {
        let check = |holes, turned, roots: &[&str]| {
        let check = |more| step_as(&room, "Cc", &["Cc.Top"], handed(more), &["Bb", "Up"], false);
        let check = |own, roots: &[&str], below: &[&str]| {
        let ended: Vec<_> = walks.into_iter().map(|walk| walk.join().ok()).collect();
        let ends = ["", "", "\naxiom pub ax : N\n", "\npub bad : N\nbad = N\n"];
        let fails = || (self.2.try_update(SeqCst, SeqCst, |n| n.checked_sub(1))).is_ok();
        let file = room.0.join("Aa/Aa.Top.oantt");
        let file = room.0.join(first_in).join("Aa.Turns.oantt");
        let file = std::fs::read(room.0.join("Bb/Bb.P.oantt")).expect("written");
        let file = std::fs::read(room.0.join("Dd/Dd.Top.oantt")).expect("written");
        let first = ("Cc.First", "from Bb.Top use b\n".to_string());
        let first = |edit| check((first_in, holes, false), 3, &[], edit);
        let folder = room.0.join(step).join("carried");
        let handed = [
        let handed = handed.iter().cloned().chain([("Cc", c)]).collect();
        let handed = lower.chain([("Aa", Vec::new()), ("Cc", c)]).collect();
        let handed = vec![
        let handed = vec![
        let handed = vec![
        let handed = vec![
        let handed = vec![
        let handed = vec![
        let handed = vec![("Aa", aa(AA_NAT)), ("Bb", b.clone())];
        let handed = vec![("Aa", aa(AA_NAT)), ("Bb", b.clone())];
        let handed = vec![("Aa", aa), ("Bb", b.clone())];
        let handed = vec![("Aa", aa), ("Bb", bb.clone()), ("Cc", cc.clone())];
        let handed = vec![("Aa", aa), ("Bb", bb.clone())];
        let handed = vec![("Aa", aa), ("Bb", bb.clone())];
        let handed = vec![("Aa", aa), ("Cc", vec![("Cc.Top", top.clone())])];
        let handed = vec![("Aa", aa.clone()), ("Bb", bb.clone())];
        let handed = vec![("Aa", aa.clone()), ("Bb", bb.clone())];
        let handed = vec![("Aa", aa.clone()), ("Cc", cc)];
        let handed = vec![("Aa", aa.clone()), ("Cc", cc)];
        let handed = vec![("Aa", aa.clone()), ("Cc", cc)];
        let handed = vec![("Aa", aa.clone()), (own, it.clone())];
        let handed = vec![("Aa", aa.clone()), (own, top(of))];
        let handed = vec![("Aa", vec![]), ("Bb", bb.clone()), ("Cc", cc)];
        let handed = vec![("Aa", vec![]), ("Bb", bb.clone()), ("Cc", cc)];
        let handed = vec![("Aa", Vec::new()), ("Bb", b), ("Cc", vec![top])];
        let handed = vec![("Aa", Vec::new()), ("Bb", b.clone()), ("Cc", c)];
        let handed = vec![("Aa", Vec::new()), ("Bb", b.clone()), ("Cc", c)];
        let handed = vec![("Aa", Vec::new()), ("Bb", b.clone()), ("Dd", d.clone())];
        let handed = vec![("Aa", Vec::new()), ("Bb", bb), ("Cc", cc.clone())];
        let handed = vec![("Aa", Vec::new()), ("Bb", bb.clone()), ("Cc", cc)];
        let handed = vec![("Aa", Vec::new()), ("Bb", vec![("Bb.Top", b)]), ("Cc", c)];
        let handed = vec![("Aa", Vec::new()), ("Cc", c)];
        let handed = vec![("Aa", Vec::new()), bb.clone(), dd.clone(), ("Cc", cc)];
        let handed = vec![("Bb", b.clone()), ("Aa", Vec::new()), ("Cc", c)];
        let handed = vec![("Bb", b.clone()), ("Aa", Vec::new()), ("Cc", c)];
        let handed = vec![("Bb", b.clone()), ("Aa", Vec::new()), ("Cc", c)];
        let handed = vec![("Bb", b.clone()), ("Aa", Vec::new()), ("Cc", c)];
        let handed = vec![("Bb", b.clone()), ("Aa", Vec::new()), ("Cc", c)];
        let handed = vec![("Bb", b.clone()), ("Aa", Vec::new()), ("Cc", c)];
        let handed = vec![("Bb", b.clone()), ("Aa", Vec::new()), ("Cc", c)];
        let handed = vec![("Bb", b.clone()), ("Aa", Vec::new()), ("Cc", c)];
        let handed = |more: &str| {
        let handed = |own: bool| {
        let held = c.stood.iter().any(|it| it == "Up.Top");
        let idle = |c: &LibraryChecked| -> std::collections::BTreeSet<String> {
        let it: Library = vec![(top, text("b", "Aa.Face.top"))];
        let left_out = kept.globals.lookup("Cc.Mid.m").is_none();
        let low = "from Bb.Top use N, z, Path, t\n\npub p : Path N t z\np = λ _. z\n";
        let low = "from Bb.Top use N, z, Path, t\n\npub p : Path N t z\np = λ _. z\n";
        let low = "from Bb.X use N, z, Path, t\n\npub p : Path N t z\np = λ _. z\n";
        let low = "from Bb.X use N, z, Path, t\n\npub p : Path N t z\np = λ _. z\n";
        let low = "from Bb.X use z\nfrom Bb.Q use Q\n\npub p : Q\nunfolding Q\np = λ _. z\n";
        let low = format!("pub data L : Type 0 where\n  l : L\n-- {edit}\n");
        let low = format!("{HEAD}abbrev pub b : N\nb = z\n\naxiom pub other : N\n");
        let lower = lower.iter().map(|(library, it)| (*library, (*it).clone()));
        let lower = step(&room, "Bb", &["Bb.G", "Bb.P"], handed, &["Aa"]);
        let made = [&over_e, &alone].map(|text| {
        let made = step(&room, "Bb", &["Bb.Low", "Bb.Top"], handed, &["Aa"]);
        let made = step(&room, "Bb", &["Bb.X"], handed, &["Aa", "Zz"]);
        let made = step(&room, "Bb", &roots, handed, &["Aa"]);
        let made = step_as(&room, "Cc", &["Cc.M", "Cc.Main"], handed, below, false);
        let made = step_as(&room, "Cc", &["Cc.Top"], handed, &["Aa"], false);
        let made = step_as(&room, "Cc", &["Cc.Top"], handed, below, false);
        let made = step_as(&room, "Cc", roots, handed, &["Aa"], false);
        let made = step_as(&room, "Dd", &["Dd.Top"], handed, &["Bb"], false);
        let main = format!(
        let mid = c.module("Aa.Mid").expect("reported");
        let mid = format!("from Aa.Low use N, z\nuse Aa.Turns\n\npub m : N\nm = {body}\n");
        let mut b: Library = vec![("Bb.P", top.clone())];
        let mut below = vec!["Bb"];
        let mut left = was.clone();
        let of = c
        let of = |library: &str| -> Library {
        let of = |name: &'static str| vec![(name, HEAD.to_string())];
        let one = format!("from Bb.Top use N, t\n\npub x : N\nx = t\n-- {edit}\n");
        let other = ["axiom pub other : N", "pub other : N\nother = ?"][usize::from(holes)];
        let other = if mixed { "s z" } else { "z" };
        let other = if mixed { "s z" } else { "z" };
        let other = if mixed { "s z" } else { "z" };
        let over_parts = vec![("Aa", vec![]), b.clone(), ("Bb", bb.clone())];
        let p = &c.module("Cc.Top").expect("reported").decls[0];
        let p = lower.modules.iter().find(|m| m.name == "Bb.P");
        let parts_in = |all: &Lying| -> Vec<(PathBuf, Vec<u8>)> {
        let passed_on = format!(
        let q = "from Aa.Base use N, z, Path\nfrom Aa.C use t\n\nabbrev pub Q : Type 0\nQ = Path N t z\n\nabbrev pub M : Type 0\nM = N\n";
        let raced = step_as(&room, "Cc", &["Cc.Top"], handed, &["Bb"], false);
        let report = runs[1].module(m).expect("reported");
        let room = Room::new("line-unread");
        let room = Room::new("lower-holds");
        let room = Room::new("no-hashes");
        let room = Room::new("record-admitted");
        let room = Room::new("record-lent-below");
        let room = Room::new("record-meanwhile");
        let room = Room::new("record-no-file");
        let room = Room::new("record-own-first");
        let room = Room::new("record-reaches");
        let room = Room::new("record-refused-type");
        let room = Room::new("record-stands-stopped");
        let room = Room::new("record-turned");
        let room = Room::new("record-two-files");
        let room = Room::new("record-two-records");
        let room = Room::new("record-unread");
        let room = Room::new("spared-late");
        let room = Room::new("table-over-a-step");
        let room = Room::new("together-late");
        let room = Room::new("unread-part");
        let roots = ["Aa.Bad", "Aa.Mid"];
        let roots = ["Aa.Face", "Aa.Face.Kid", "Aa.Face.Hid"];
        let roots = Vec::from_iter(cc.iter().map(|it| it.0));
        let roots = |library: &str| -> Vec<&str> { of(library).iter().map(|it| it.0).collect() };
        let roots: Vec<&str> = b.iter().map(|(name, _)| *name).collect();
        let roots: Vec<&str> = c.iter().map(|it| it.0).collect();
        let rows = |m: &crate::session::ModuleReport| -> Vec<String> {
        let run = |own: &'static str| {
        let runs = [["Bb", "Gg"], ["Bb", "Gg"], ["Bb", "Gg=Zz"], ["Bb=Zz", "Gg"]].map(|below| {
        let stands = |below: &[&str]| {
        let step_with_no_hash = |own, root, more: &str, below: &[&str]| {
        let stood = |name: &str| kept.stood.iter().any(|it| it == name);
        let text = format!("from Bb.Top use N, t\n{more}\npub x : N\nx = t\n-- {edit}\n");
        let texts = vec![
        let told = |c: &LibraryChecked| -> Vec<String> {
        let told = |c: &LibraryChecked| {
        let top =
        let top = "from Aa.Low use N\n\npub c : N\nc = Aa.Mid.m\n".to_string();
        let top = "from Lib use U\nfrom Bb.Top use by\n\npub t : U\nt = by\n".to_string();
        let top = ("Cc.Top", one("x", "from Bb.P use p\n", "p"));
        let top = c.module("Cc.Top").expect("reported").accepted();
        let top = c.module("Cc.Top").expect("reported");
        let top = c.module(root).expect("reported");
        let top = format!(
        let top = format!("from Bb.X use N, t\n\npub x : N\nx = t\n{more}");
        let top = format!("pub from Aa.{to} use k\n");
        let top = format!("{uses}pub bad : Path N (s z) z\nbad = u p\n{more}");
        let top = format!("{uses}pub g : Path N z (s z)\ng = Aa.Ax.ax\n");
        let top = made.module("Aa.Top").expect("reported");
        let turned = |edit| {
        let turns = "filled: shut : Aa.Low.N = Aa.Low.b".to_string();
        let unread = |edit: u8| {
        let unread = |holes: bool| {
        let up = "from Bb.Q use Q\n\npub R : Type 0\nR = Q\n".to_string();
        let up = "mod M\npub from Aa.Unstated.M use x\n";
        let up = text("u", "Aa.Mid.y", "Aa.Hop.t");
        let upper = step_as(&room, "Cc", &["Cc.Top"], handed, &["Bb"], false);
        let uses = "from Bb.X use N, z, s, Path\nfrom Bb.U use u\nfrom Cc.Low use p\n\n";
        let walks: Vec<_> = (2..14)
        let ws = ["z", "t", "let n = z in n", "s z"];
        let zz = vec![("Zz.Q", text("q", "Aa.Unstated.x"))];
        LIB_NOW.set(lib);
        made.imports
        made.module("Bb.P").expect("reported").unused.len()
        made.module("Cc.Main").expect("reported").all_admitted()
        made.module("Cc.Top").expect("reported").all_admitted()
        match apart {
        match hashed {
        matches!(aa.checked_file, Held(StandsAsJudged))
        matches!(report.checked_file, Held(StandsAsJudged))
        matches!(top.checked_file, Held(StandsAsJudged))
        MEANWHILE.set(Some([there, at_the_end]));
        met += usize::from(stood("Bb.Up") && !stood("Bb.Low") && kept.module("Bb.Low").is_some());
        module: "Bb.Up.Hid".into(),
        mv("Bb", to);
        of(&[("Aa.Top", HEAD)]),
        of(&[("Ab.Top", "pub from Aa.Top use N\n")]),
        of_new.len()
        Ok((bytes.len() as u64, Box::new(std::io::Cursor::new(bytes))))
        own,
        PASSES.set(vec![crate::passes::Table::Bytes(
        PASSES.set(Vec::new());
        private_to: None,
        return below;
        room,
        run(top)
        SHOWS.set(None);
        SHOWS.set(None);
        SHOWS.set(None);
        SHOWS.set(Some("Aa.Top"));
        SHOWS.set(Some("Aa.Top"));
        SHOWS.set(Some("Zz.Q"));
        SHOWS.set(Some(shown));
        spelling: "P".into(),
        stands(&room, text, &[("Bb", &bb)]);
        STANDS_BELOW.set(!as_texts);
        STANDS_BELOW.set(below);
        STANDS_BELOW.set(false);
        STANDS_BELOW.set(leave);
        STANDS_BELOW.set(stands_below);
        state = (state.wrapping_mul(6364136223846793005)).wrapping_add(1442695040888963407);
        STATEMENTS_ALONE.set(false);
        STATEMENTS_ALONE.set(true);
        STATEMENTS_ALONE.set(true);
        std::fs::copy(
        std::fs::copy(at("Aa"), at("Cc")).expect("copied");
        std::fs::create_dir_all(&folder).expect("a folder");
        std::fs::create_dir_all(at("Cc").parent().expect("in a folder")).expect("made");
        std::fs::create_dir_all(path.parent().expect("a folder")).expect("made");
        std::fs::create_dir_all(room.0.join("Px")).expect("made");
        std::fs::read(&file).expect("written")
        std::fs::remove_file(file).expect("it was written");
        std::fs::remove_file(room.0.join("Cc/Aa.Turns.oantt")).expect("it was written");
        std::fs::write(folder.join("sum"), "").expect("written");
        std::fs::write(path, bytes).expect("written");
        std::fs::write(room.0.join("Bb").join(file), bytes).expect("written");
        std::fs::write(room.0.join("Bb").join(file), bytes).expect("written");
        std::fs::write(room.0.join(dir).join(at), bytes).expect("written")
        step(
        step(
        step(
        step(
        step(
        step(&room, "Aa", &["Aa.Ax"], vec![("Aa", aa.clone())], &[]);
        step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
        step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
        step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
        step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
        step(&room, "Aa", &["Aa.Unstated"], vec![("Aa", aa(up))], &[]);
        step(&room, "Aa", &[root], vec![("Aa", aa(t))], &[]);
        step(&room, "Aa", &roots, vec![("Aa", aa.clone())], &[]);
        step(&room, "Bb", &["Bb.Face", "Bb.L2"], handed, &["Aa"]);
        step(&room, "Bb", &["Bb.Main"], over_parts, &["Ab"]);
        step(&room, "Bb", &["Bb.Top"], both, &["Aa"]);
        step(&room, "Bb", &["Bb.Top"], handed, &["Aa"]);
        step(&room, "Bb", &["Bb.Top"], handed, &["Aa"]);
        step(&room, "Ee", &["Ee.Top"], vec![("Ee", e.clone())], &[]);
        step(&room, own, &[of], handed, &["Aa"]);
        step(&room, own, &[top], handed, &["Aa"]);
        step(room, "Aa", &["Aa.C"], vec![("Aa", aa.clone())], &[]);
        step(room, "Bb", &["Bb.Q"], handed, &["Aa"]);
        step_as(
        step_as(&room, "Aa", &[name], vec![("Aa", aa.clone())], &[], false);
        step_as(&room, "Cc", &["Cc.Top"], handed, &["Aa"], false).accepted()
        step_as(&room, "Cc", &["Cc.Top"], handed, &["Bb"], false)
        step_as(&room, "Cc", &["Cc.Up", "Cc.Top"], handed, &[], false)
        step_as(&room, "Cc", &roots, vec![("Cc", cc.clone())], &[], false)
        step_as(&room, "Cc", roots, handed, &["Bb"], false).accepted()
        step_as(&room, "Cc", roots, handed, &["Bb"], false).accepted()
        step_as(&room, own, &["Cc.Top"], handed, &["Bb"], false)
        step_as(&room, own, &["Cc.Top"], handed, below, false)
        step_as(room, own, &["Cc.Top"], handed, &below, false)
        step_with_no_hash("Bb", "Bb.Low", "", &[]);
        step_with_no_hash("Bb", "Bb.Low", "-- a comment\n", &[]);
        STEPS_NOW.set(None);
        STEPS_NOW.set(Some(steps));
        super::super::without_the_record(&room.0.join("Aa"));
        TURNS.set(false);
        TURNS.set(true);
        unfoldable: false,
        use std::sync::atomic::Ordering::SeqCst;
        vec![
        vec![("Aa", aa), ("Bb", b.clone())],
        vec![("Aa", aa), ("Dd", dd.clone())],
        vec![("Aa", aa), (own, b.clone())],
        vec![("Aa", aa.clone()), ("Bb", bb.clone())],
        vec![("Aa.Nat", HEAD.into()), ("Aa.Ax", ax), ("Aa.Top", top)]
        vec![("Bb.Top", b)],
        vec![("Dd.Top", "pub from Aa.Ax use ax\n".into())],
        vec![(both, ""), (both, ""), (both, by_a_path), (both, by_a_path)],
        vec![(both, by_a_line); 4],
        Vec::from_iter(texts.iter().map(|it| (it.0, it.1.to_string())))
        {
        |name: &str, body: &str| format!("from Aa.Low use N\n\npub {name} : N\n{name} = {body}\n");
        |name: &str| format!("from Aa.Low use N\n\npub {name} : N\n{name} = Aa.Turns.shut\n");
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
    (dear, vec![("Cc.Top", reader)])
    (then.iter().filter(|it| !stays(&it.0))).for_each(|it| lay("Bb", it));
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
    )];
    )];
    )];
    )];
    // (and it is among that file's imports when the check is over)
    // (for its items; and, with `Bb.Q`, which no line names, for its list alone)
    // (opened for its table alone)
    // (where and how the first check runs)
    // (where the file lies, whether it may stand there, and what is asked first after the turn)
    // (where the first check runs, and whether under the flag)
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ]);
    ]);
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
    aa.push(("Aa.Dear", dear));
    all
    archive::over_archives(&[|| {
    AS_TEXTS.set(&["Aa"]);
    AS_TEXTS.set(&["Aa"]);
    AS_TEXTS.set(&["Aa"]);
    AS_TEXTS.set(&["Bb"]);
    AS_TEXTS.set(&[]);
    AS_TEXTS.set(&[]);
    AS_TEXTS.set(&[]);
    AS_TEXTS.set(&[]);
    AS_TEXTS.set(&[]);
    assert!(
    assert!(!accepted("-- two\n"));
    assert!(!admits(&["Bb", "Dd"]));
    assert!(!run(
    assert!(!run(&["Cc.Beside", "Cc.Low", "Cc.Top"]));
    assert!(!run());
    assert!(!stands(&["Cc.Top", "Aa.Top"]));
    assert!(!stands(&["Cc.Top"]) && stands(&["Cc.Top"]));
    assert!(!stands(&room, text, &both));
    assert!(!stands());
    assert!(!starts_over("", 0) && !starts_over("", 1));
    assert!(!starts_over("", 2));
    assert!(a.accepted(), "{}", brief(&a));
    assert!(accepted("") && accepted("-- one\n"));
    assert!(admits("z", &["Bb"]));
    assert!(admits(&["Bb"]));
    assert!(check("").accepted());
    assert!(check(&cc).accepted() && check(&cc).accepted());
    assert!(edited.accepted(), "{}", brief(&edited));
    assert!(made.module("Dd.Up").expect("reported").accepted());
    assert!(matches!(made.carried, Some(Err(_))), "{:?}", made.carried);
    assert!(matches!(made.carried, Some(Ok(_))), "{}", brief(&made));
    assert!(matches!(top.checked_file, Held(StandsAsJudged)));
    assert!(other != judged && other.len() == judged.len());
    assert!(run("from Bb.Top use N, z\n\npub x : N\nx = z\n"));
    assert!(run("from Bb.Top use N, z\n\npub x : N\nx = z\n"));
    assert!(run(&["Cc.Beside"]));
    assert!(run(&["Cc.Low"]));
    assert!(run(&["Cc.Top", "Cc.Up"], "-- edited\n"));
    assert!(run(&["Cc.Top"], ""));
    assert!(run());
    assert!(starts_over(
    assert!(stood("Cc.Top") && stood("Bb.Top"), "{}", brief(&runs[1]));
    assert!(walk_over_a_plain_step(1, 30) > 0);
    assert!(written.len() >= 2, "{written:?}");
    assert_eq!(
    assert_eq!(
    assert_eq!([(); 2].map(|()| stands(&room, text, &both)), [false, true]);
    assert_eq!([(); 2].map(|()| stands(&room, text, &both)), [false, true]);
    assert_eq!([(); 2].map(|()| stands(&room, text, &both)), [false; 2]);
    assert_eq!([0, 130, 130].map(starts_over), [false; 3]);
    assert_eq!([first, then], [false; 2]);
    assert_eq!([run(&both) > 0, run(&both) > 0], [true, false]);
    assert_eq!([run(), run()], [false; 2]);
    assert_eq!([run(bad), run(bad)], [false, false]);
    assert_eq!([stands(), stands()], [false, true]);
    assert_eq!(after, [(false, over()), (true, over())]);
    assert_eq!(check("", 2), (true, true, 2));
    assert_eq!(check("Cc", &["Dd=Cc", "Dd=Aa"]), (true, false, 1));
    assert_eq!(check("use Bb.Low\n", 3), (false, false, 0));
    assert_eq!(kept.0, (true, None));
    assert_eq!(run(""), [true, false]);
    assert_eq!(run("-- edited\n"), [false, false]);
    assert_eq!(run(["a", "b"]), (true, false));
    assert_eq!(run(["c", "d"]), (true, true));
    assert_eq!(runs[2].unread, 1);
    assert_eq!(told(&kept), told(&fresh));
    assert_eq!(told, [(false, true, 0), (false, false, 1)]);
    assert_eq!(told, [0, 1]);
    assert_ne!(axioms[0], axioms[1], "PREMISE");
    b
    b
    Below {
    cc.push(("Cc.Top", text("p", "(s z)", "Cc.Lem.l")));
    check("Dd", &[]);
    comes(&room);
    edited[2].1[0].1.push_str("-- a comment\n");
    fn lay(room: &Room, state: &str) {
    fn lower(room: &Room, t: &str) -> Library {
    fn open(&self, file: FileBelow<'_>) -> std::io::Result<(u64, Box<dyn std::io::Read + '_>)> {
    fn parts(&self) -> Vec<String> {
    for ((first_in, holes), (roots, edit)) in [("Dd", false), ("Cc", true), ("Cc", false)]
    for ((lies_in, stands_below, first), (edits, holes)) in (layouts.into_iter())
    for (as_texts, mixed) in [(true, true), (false, true), (true, false)] {
    for (before, holes) in [
    for (below, via) in [(None, "Aa"), (Some("Aa"), "Aa"), (Some("Bb"), "Bb")] {
    for (edit, root, unread) in [("", "Cc.Opens", 0), ("-- edited\n", "Cc.Top", 2)] {
    for (edit, stops) in [
    for (file, bytes) in then.iter().filter(|it| !it.0.ends_with("sum")) {
    for (file, bytes) in then.iter().filter(|it| comes(&it.0)) {
    for (first, exchanged) in [(false, false), (true, false), (false, true), (true, true)] {
    for (first_in, holes) in [("Dd", false), ("Cc", false), ("Cc", true)] {
    for (flag, more) in [
    for (goes, below) in [
    for (h, more, top, left) in steps {
    for (hashed, leave) in [(false, true), (true, true), (false, false)] {
    for (head, member) in [
    for (idle, made) in [("from Bb.D use d\n", true), ("", false)] {
    for (killed_at, parts_are) in
    for (lib, flag) in [(hole, true), (axiom, false)] {
    for (mixed, comes) in [(false, by_a_path), (true, by_a_path), (true, by_a_line)] {
    for (mixed, two) in [
    for (own, of, shown) in [("Bb", "Bb.Top", "Aa.One"), ("Dd", "Dd.Top", "Aa.Two")] {
    for (path, (bytes, _)) in these {
    for (t, root, flag, entered) in [
    for _ in 0..2 {
    for at_the_end in [|_: &Room| {}, back] {
    for below in [&["Bb"][..], &["Bb", "Dd"]] {
    for below in [false, true] {
    for c in [raced, check(&cc)] {
    for carried in ["Aa.Face.Kid.k", "Aa.Face.Hid.k"] {
    for carries in [false, true] {
    for edit in ["", "", "\n"] {
    for mixed in [true, false] {
    for n in 0..steps {
    for name in ["Aa.Top", format!("Aa.T{}", "o".repeat(130)).leak()] {
    for read in [true, false] {
    for reads_it in [false, true] {
    for run in &runs {
    for stand in [false, true] {
    for step in &more {
    for to in ["Y", "X"] {
    for unread in ["Aa.Face.Hid.oantt", "Aa.Face.Kid.oantt", "long"] {
    goes(&room);
    GOES.set(None);
    GOES.set(Some("Cc.Syn.oantt"));
    HOLES.set(false);
    HOLES.set(false);
    HOLES.set(false);
    HOLES.set(false);
    HOLES.set(false);
    HOLES.set(false);
    HOLES.set(true);
    HOLES.set(true);
    HOLES.set(true);
    HOLES.set(true);
    HOLES.set(true);
    if !below.dir.ends_with("Bb") {
    KEEPS.set(false);
    KEEPS.set(true);
    kept_as_from_nothing(&room, [&over_a_part, &whole]);
    kept_as_from_nothing(&room, [&|own| check(own, ""), &|own| check(own, ", idle")]);
    let (_, over_the_first) = made_over("");
    let (aa, ab) = (
    let (b, d) = (lower(&room, "Bb", "z"), lower(&room, "Dd", "z"));
    let (b, over_the_second) = made_over("\nabbrev pub late : N\nlate = s z\n");
    let (bb, dd) = (
    let (by_a_line, by_a_path) = (
    let (dear, cc) = dear_and_its_reader(&head);
    let (dear, cc) = dear_and_its_reader(head);
    let (kept, fresh) = (run("Cc"), run("Fresh"));
    let (made, mut edited) = (flagged(handed.clone()), handed);
    let (mid, side) = (over("m"), over("s"));
    let (mut edit, mut state) = (0, "");
    let (one, two, both) = (&["Cc.One"][..], &["Cc.Two"][..], &["Cc.One", "Cc.Two"][..]);
    let (own, cc) = (room.0.join("Bb"), room.0.join("Cc"));
    let (there, back): (Meanwhile, Meanwhile) =
    let (was, above) = (lying_in(&own), lying_in(&cc));
    let [axiom, hole] =
    let [b, c] = [("Bb.Top", BB), ("Cc.Top", CC)].map(|(name, text)| vec![(name, text.into())]);
    let [bb, dd] = [("Bb", "Bb.Top"), ("Dd", "Dd.Top")].map(|(own, top)| {
    let [other, judged] = [60_000_000, 50_000_000].map(|steps| {
    let _ = std::fs::remove_dir_all(dir);
    let _ = std::fs::remove_dir_all(room.0.join("Fresh"));
    let a = format!(
    let a = step(&room, "Aa", &["Aa.Nat"], vec![("Aa", aa(AA_NAT))], &[]);
    let aa = library(&[
    let aa = vec![
    let aa = vec![
    let aa = vec![(
    let aa = vec![("Aa.Base", HEAD.to_string()), ("Aa.C", c)];
    let aa = vec![("Aa.Top", a)];
    let aa = vec![("Aa.Top", dear)];
    let aa = vec![("Aa.Top", format!("{HEAD}abbrev pub t : N\nt = z\n"))];
    let aa = vec![("Aa.Top", format!("{HEAD}abbrev pub t : N\nt = z\n"))];
    let aa = |a: &str| vec![("Aa.Top", format!("{uses}\nabbrev pub a : N\na = {a}\n"))];
    let aa = |t: &str| -> Library {
    let aa: Library = vec![
    let aa: Library = vec![
    let aa: Library = vec![
    let aa: Library = vec![("Aa.Nat", HEAD.into()), ("Aa.Low", low.into())];
    let aa: Library = vec![("Aa.Top", HEAD.into())];
    let aa: Library = vec![("Aa.Top", HEAD.into())];
    let aa: Library = vec![("Aa.Top", HEAD.into())];
    let aa: Library = vec![("Aa.Top", HEAD.into())];
    let accepted = |more: &str| {
    let admits = |below: &[&str]| {
    let admits = |ty: &str, below: &[&str]| {
    let after = [bad, listed].map(|top| {
    let all = ["Aa.Low", "Aa.Turns", "Aa.Mid", "Aa.Side"];
    let all = ["Aa.Low", "Aa.Turns", "Aa.Mid"];
    let all = ["Aa.Low", "Aa.Turns", "Aa.Mid"];
    let alone = format!("{HEAD}abbrev pub t : N\nt = z\n");
    let app =
    let archive = Flaky(below.dir.clone(), of, times.into());
    let axioms = states.map(|check| {
    let b = "from Lib use N, z, Path\nfrom Aa.Top use k\n\nabbrev pub T : Type 0\nT = Path N k z\n\nabbrev pub r : Path N z z\nr = λ _. z\n";
    let b = "pub from Aa.Nat use N\n\npub f : N\nf = Aa.Low.q\n";
    let b = "pub from Aa.Top use N, z, s, Path, t, is, given, ill\n";
    let b = "pub from Aa.Top use N, z, t, Path\n\npub y : Path N t z\ny = λ _. z\n";
    let b = "pub from Aa.Top use N\n\nabbrev pub y : N\ny = Aa.Top.m\n";
    let b = [("Bb.Q", q), ("Bb.U", u), ("Bb.X", x)];
    let b = format!("pub {uses}pub f : Path N z (s z)\nf = Aa.Top.g\n");
    let b = lower(&room, "Bb", "z");
    let b = lower(&room, "Bb", "z");
    let b = lower(&room, "Bb", "z");
    let b = lower(&room, "Bb", "z");
    let b = lower(&room, "Bb", "z");
    let b = lower(&room, "Bb", "z");
    let b = lower(&room, "z");
    let b = lower_with_a_statement(&room, "z");
    let b = lower_with_a_statement(&room, "z");
    let b = lower_with_a_statement(&room, "z");
    let b = lower_with_a_statement(&room, "z");
    let b = vec![("Bb.Top", b.to_string())];
    let b = vec![(top, b.to_string())];
    let b = Vec::from_iter(b.map(|(name, text)| (name, text.to_string())));
    let b: Library = vec![("Bb.Top", "pub from Aa.Top use N, t\n".to_string())];
    let b: Library = vec![("Bb.Top", b.to_string())];
    let bad =
    let bad =
    let bb = both_steps("s z");
    let bb = both_steps("z");
    let bb = library(&[
    let bb = of(&[("Bb.Up", up), ("Bb.Up.Hid", hid), ("Bb.Main", main)]);
    let bb = vec![("Bb.Top", "pub from Aa.Top use by\n".to_string())];
    let bb = vec![("Bb.Top", passed_on.to_string())];
    let bb: Library = vec![
    let bb: Library = vec![
    let bb: Library = vec![(
    let bb: Library = vec![("Bb.Top", "pub use Aa.Face as f\n".to_string())];
    let bb: Library = vec![("Bb.Top", b.into())];
    let bb: Library = vec![("Bb.Top", b.into())];
    let bb: Library = vec![("Bb.Top", format!("{uses}\npub d : N\nd = Aa.Top.a\n"))];
    let bb: Library = vec![("Bb.Top", text("b", "Aa.Face.top"))];
    let below = [
    let both = ["Cc.One", "Cc.Two"];
    let both = [("Bb", &b), ("Dd", &d)];
    let both = vec![("Aa", aa), ("Ab", face.clone())];
    let both = vec![("Aa", aa), ("Bb", b.clone())];
    let both_steps = |t: &str| {
    let by_a_line = "from Bb.Top use d\n\npub y : N\ny = d\n";
    let by_a_path = "\npub y : N\ny = Bb.Top.d\n";
    let c = format!("from Aa.Base use N, z, s\n\nabbrev pub t : N\nt = {t}\n");
    let cc = |n: &str| format!("{uses}from Aa.{n} use e\n\npub x : N\nx = e\n");
    let check = |cc: &Library| {
    let check = |more: &str, edit: usize| {
    let check = |own, aa: Library, below: &[&str]| {
    let check = |own, below: &[&str]| {
    let check = |own, more: &str| {
    let check = |top: &str| {
    let comes = |file: &Path| !file.ends_with("sum") && !file.ends_with("Aa.C.oantt");
    let comes: Meanwhile = |r| {
    let covers = "pub Bb : record { Low : record { v : Type 1 } }\nBb = record { Low = record { v = Type 0 } }\n";
    let d: Library = vec![
    let d: Library = vec![(
    let dd: Library = vec![
    let dd: Library = vec![(
    let dear = format!(
    let e: Library = vec![("Ee.Top", "pub data T : Type 0 where\n  e : T\n".to_string())];
    let edited = [0, 0, 0, 1, 1, 2, 3, 4, 5, 7, 8];
    let edited = flagged(edited);
    let face: Library = vec![("Ab.Top", "pub from Aa.Top use N, z, s, Path, t\n".into())];
    let far = (0..30).fold("z".to_string(), |n, _| format!("(s {n})"));
    let file = room.0.join("Aa/Aa.Top.oantt");
    let first = admits("z", &["Bb", "Y"]);
    let flagged = |handed| step_as(&room, "Holes", &["Cc.Top"], handed, &["Cc", "Bb"], false);
    let goes: Meanwhile = |r| _ = std::fs::remove_dir_all(r.0.join("Aa/carried"));
    let handed = vec![("Aa", aa), ("Bb", b.clone())];
    let handed = vec![("Aa", aa), ("Bb", bb.clone())];
    let handed = vec![("Aa", aa), ("Bb", bb.clone())];
    let handed = vec![("Aa", aa), ("Bb", bb.clone())];
    let handed = vec![("Aa", aa.clone()), ("Bb", bb.clone())];
    let handed = vec![("Aa", vec![("Aa.Nat", HEAD.to_string())])];
    let handed = vec![("Aa", Vec::new()), ("Bb", b), ("Cc", c)];
    let handed = vec![("Aa", Vec::new()), ("Bb", b), ("Dd", d)];
    let handed = vec![("Bb", b), ("Aa", Vec::new()), ("Dd", own)];
    let head =
    let head = "from Ab.Top use N, z, s, Path, t\n";
    let head = format!("{HEAD}abbrev pub zapp : (N → N) → N → N\nzapp h x = h x\n\n");
    let hid = "from Aa.Nat use N\n\npub data T : Type 0 where\n  t : N → T\n";
    let hid = "from Ab.Top use N\n\npub data T : Type 0 where\n  t0 : N → T\n\ninfix 4 ◌≡◌\nabbrev pub ◌≡◌ : T → T → Type 0\n◌≡◌ a b = (i : 𝕀) → T [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
    let is_new = |path: &&PathBuf| was.get(*path).is_none_or(|it| it.0 != now[*path].0);
    let k = |k: &str| format!("from Lib use N, z, s\n\nabbrev pub k : N\nk = {k}\n");
    let kept = (run(""), files(&room.0.join("Cc")));
    let kid = "from Aa.Nat use N, z\n\npub k : N\nk = z\n".to_string();
    let later = "from Bb.Top use N\nfrom Cc.Opens use y\nfrom Dd.Up use walks\n\nabbrev pub w : N\nw = walks\n";
    let lay = |dir: &str, (at, bytes): &(std::path::PathBuf, Vec<u8>)| {
    let layouts = [
    let library = |all: &[(&'static str, &str)]| -> Library {
    let list = crate::session::FileBelow::Rests("Bb.Low").place_in(&room.0.join("Bb"));
    let list = crate::session::FileBelow::Rests("Bb.Low").place_in(&room.0.join("Bb"));
    let list = crate::session::FileBelow::Rests("Bb.Top").place_in(&room.0.join("Bb"));
    let listed = "use Cc.Low\nfrom Bb.Q use Q\n\npub R : Type 0\nR = Q\n";
    let low = "from Prim.Native.Lends use Lent, lent\nfrom Aa.Nat use N, z\n\nf : Lent → N\nf lent = z\n\npub q : N\nq = f lent\n";
    let low = format!("{HEAD}abbrev pub b : N\nb = z\n\nabbrev pub other : N\nother = s z\n");
    let low = format!("{HEAD}abbrev pub b : N\nb = z\n\nabbrev pub other : N\nother = s z\n");
    let low = format!("{HEAD}abbrev pub b : N\nb = z\n\naxiom pub other : N\n");
    let low = format!("{HEAD}abbrev pub b : N\nb = z\n\naxiom pub other : N\n");
    let low = |v: &str, w: &str, end: &str| {
    let lower = [("Bb", "Bb.Top", None), ("Dd", "Dd.Top", Some("Aa.Top"))];
    let lows = || {
    let made = step(
    let made = step(&room, "Aa", &["Aa.Nat"], handed, &[]);
    let made = step_as(&room, "Dd", &["Dd.Top"], handed, &["Bb"], false);
    let made = step_as(&room, "Dd", &roots, handed.clone(), &["Bb"], false);
    let made_over = |late: &str| {
    let main = "from Bb.Up use T, law, G, H\nuse Ab.Top\n\nabbrev pub first : (R : T → T → Type 0) (a b : T) → H R a b → G R a b\nfirst R a b h = rw law h\n";
    let mid = format!("{uses}from Cc.Low use h\n\npub m : N\nm = h\n\npub g : N\ng = given\n");
    let more = Vec::from_iter((0..130).map(|n| format!("Dd{n}")));
    let mut aa: Library = below.map(|(name, text)| (name, text.to_string())).into();
    let mut all = Lying::new();
    let mut cc: Library = vec![
    let mut met = 0;
    let mut next = |below: usize| {
    let mut now: Vec<usize> = vec![0; tree.len()];
    let mut state = start;
    let mut todo = vec![dir.to_path_buf()];
    let mut written: Vec<&PathBuf> = now
    let mv = |a: &str, b: &str| std::fs::rename(room.0.join(a), room.0.join(b)).expect("moved");
    let names = |of: &str| format!("{head}from {of} use m\n\npub m2 : N\nm2 = m\n");
    let now = lying_in(&own);
    let o = "from Aa.Nat use one\nfrom Bb.O.Hid use T, t\n\nabbrev pub U : Type 0\nU = T\n\npub v : T\nv = t one\n\npub data E (A : Type 0) : A → Type 0 where\n\nabbrev pub W : Type 0\nW = E T (t one)\n";
    let of = |texts: &[(&'static str, &str)]| {
    let of_t = "from Aa.M use N, z\n\nabbrev pub x : N\nx = z\n";
    let one = "from Aa.Top use N, z\n\nabbrev pub one : N\none = z\n\nabbrev pub Fn : Type 0\nFn = N → N\n";
    let one = |name: &str, above: &str, body: &str| {
    let opens = "from Bb.Top use N\nfrom Dd.Low use x\n\nabbrev pub y : N\ny = x\n";
    let over =
    let over = format!(
    let over = |own, its: &Library, root, t| {
    let over = || Some("Aa.C".to_string());
    let over_a_part = |own| check(own, Vec::new(), &["Bb"]);
    let over_e = format!(
    let own = vec![("Dd.Top", text.to_string())];
    let parts = own.join("carried");
    let passed_on = "pub from Aa.Top use z, s, zapp, slow, P, proved, given\n";
    let q = "from Aa.Base use N, z, Path\nfrom Aa.C use t\n\nunfoldable pub Q : Type 0\nQ = Path N t z\n";
    let raced = check(&cc);
    let reader = "from Aa.M use N, T\nuse Aa.T\n\nabbrev pub v : N\nv = T.x\n";
    let reader = format!(
    let reads = |of: &str| {
    let room = Room::new("flaky");
    let room = Room::new("killed");
    let room = Room::new("lines-by-parts");
    let room = Room::new("list-gone");
    let room = Room::new("list-gone-alone");
    let room = Room::new("list-unread");
    let room = Room::new("lost-from-reach");
    let room = Room::new("own-unlisted");
    let room = Room::new("part-read-late");
    let room = Room::new("parts-outside");
    let room = Room::new("record-a-part-is-lifted");
    let room = Room::new("record-axiom-back");
    let room = Room::new("record-becomes-a-root");
    let room = Room::new("record-exchanged");
    let room = Room::new("record-half-laid");
    let room = Room::new("record-held-gone");
    let room = Room::new("record-held-over");
    let room = Room::new("record-holes");
    let room = Room::new("record-in-place");
    let room = Room::new("record-last-child");
    let room = Room::new("record-late");
    let room = Room::new("record-lent");
    let room = Room::new("record-lent-part");
    let room = Room::new("record-many");
    let room = Room::new("record-mix");
    let room = Room::new("record-natives");
    let room = Room::new("record-order-of-a-part");
    let room = Room::new("record-raced");
    let room = Room::new("record-refused-part");
    let room = Room::new("record-saw");
    let room = Room::new("record-stood");
    let room = Room::new("record-stopped");
    let room = Room::new("record-stopped-again");
    let room = Room::new("record-table");
    let room = Room::new("record-turned-below");
    let room = Room::new("record-turned-lent");
    let room = Room::new("record-unhashed");
    let room = Room::new("two-axioms");
    let room = Room::new("which-file");
    let room = Room::new(&format!("plain-walk-{start}"));
    let roots = ["Aa.App", "Aa.Dear"];
    let roots = ["Aa.Low", "Aa.One", "Aa.Two"];
    let roots = ["Dd.Low", "Dd.Up"];
    let roots = Vec::from_iter(aa.iter().map(|it| it.0));
    let row = crate::passes::Row {
    let run = |[one, two]: [&str; 2]| {
    let run = |child: &str, below: &[&str], fails: (&'static str, usize)| {
    let run = |edit: &str| {
    let run = |more: &str| {
    let run = |own: &'static str| {
    let run = |roots: &[&str], more: &str| {
    let run = |roots: &[&str]| {
    let run = |roots: &[&str]| {
    let run = |top: &str| {
    let run = |top: &str| {
    let run = |top: &str| {
    let run = || {
    let runs = [run(""), run(""), run("-- edited\n")];
    let side = "from Bb.Top use N, t\n\npub y : N\ny = t\n";
    let stands = |roots: &[&str]| {
    let stands = || {
    let starts_over = |steps: usize| {
    let starts_over = |two: &str, edit: usize| {
    let stays = |at: &std::path::Path| at.ends_with("sum") || at.to_string_lossy().contains("Bb.X");
    let steps = [
    let stood = |m: &str| {
    let stories = [
    let sum = crate::session::FileBelow::Sum.place_in(&room.0.join("Dd"));
    let sum = crate::session::FileBelow::Sum.place_in(&room.0.join("Dd"));
    let sum = crate::session::FileBelow::Sum.place_in(&room.0.join("Dd"));
    let text =
    let text =
    let text = "from Bb.Top use N, y\n\npub x : N\nx = y\n";
    let text = "from Bb.Top use N, z, Path, t, is\nuse Dd.Top\n\npub p : Path N t z\np = is\n";
    let text = "from Bb.Top use N, z, Path, w\n\npub c : Path N w z\nc = λ _. z\n";
    let text = "from Bb.Top use N, z, s, Path, t\n\npub p : Path N t (s z)\np = λ _. s z\n";
    let text = |name, is| format!("from Lib use N, z\n\nabbrev pub {name} : N\n{name} = {is}\n");
    let text = |name, is| format!("from Lib use N, z\n\nabbrev pub {name} : N\n{name} = {is}\n");
    let text = |name, is| format!("from Lib use N, z\n\nabbrev pub {name} : N\n{name} = {is}\n");
    let text = |name, of, is| {
    let text = |name, of, is| {
    let text = |name, of| format!("from Aa.Nat use N\n\nabbrev pub {name} : N\n{name} = {of}\n");
    let texts = [
    let texts = [
    let then = admits("(s z)", &["X", "Bb"]);
    let then = files(&room.0.join("Bb"));
    let then = files(&room.0.join("Bb"));
    let then = files(&room.0.join("Bb"));
    let told = [(); 2].map(|()| check("Cc", &["Dd=Cc", "Dd=Aa"]));
    let told = [true, false].map(|with_a_child| {
    let told = |c: &LibraryChecked| {
    let top =
    let top = "from Aa.Low use N\n\npub c : N\nc = Aa.Turns.shut\n".to_string();
    let top = "from Aa.Nat use N, one, z\n\npub p : N\np = one\n".to_string();
    let top = format!("{}\npub d : N\nd = Cc.Edit.e\n", text("c", "Aa.Mid.m"));
    let top = kept.module("Cc.Top").expect("reported");
    let top = made.module("Cc.Top").expect("reported");
    let top = |of| -> Library { vec![(of, format!("{uses}\npub d : N\nd = Aa.Top.a\n"))] };
    let top = |of| -> Library { vec![(of, format!("{uses}\npub d : N\nd = Aa.Top.a\n"))] };
    let top = |of| -> Library { vec![(of, format!("{uses}\npub d : N\nd = Aa.Top.a\n"))] };
    let top = |of| -> Library { vec![(of, format!("{uses}\npub e : N\ne = z\n"))] };
    let top: &'static str = format!("{own}.Top").leak();
    let tree: Vec<(&'static str, Vec<String>)> = vec![
    let tries =
    let turns = "filled: shut : Aa.Low.N = Aa.Low.b".to_string();
    let turns = "filled: shut : Aa.Low.N = Aa.Low.b".to_string();
    let two = "from Aa.Top use N\nfrom Aa.One use one\n\nabbrev pub two : N\ntwo = one\n";
    let u = "from Aa.Base use N, z, s, Path\nfrom Bb.Q use Q\n\npub u : Q → Path N (s z) z\nunfolding Q\nu q = q\n";
    let up = "pub from Bb.Up.Hid use T, ◌≡◌, law, G, H\n";
    let uses = "from Aa.Nat use N, z, s, Path\n\n";
    let uses = "from Bb.Top use N, z, s, Path, t, is, given, ill\n\npub x : N\nx = given\n\n";
    let uses = "from Bb.Top use N, z, t, given\n";
    let uses = "from Bb.Top use N, z\n";
    let uses = "from Lib use N, z, s\n";
    let uses = "from Lib use N, z, s\n";
    let uses = "from Lib use N, z, s\n";
    let uses = "from Lib use N, z, s\n";
    let uses = "from Lib use N, z, s\n";
    let whole = |own| check(own, aa.clone(), &["Aa", "Bb"]);
    let x = "pub from Aa.Base use N, z, s, Path\npub from Aa.C use t\n";
    LIB_NOW.set(axiom.clone());
    LIB_NOW.set(format!("{LIB}\n{HEAD}"));
    LIB_NOW.set(format!("{LIB}\n{HEAD}"));
    LIB_NOW.set(format!("{LIB}\n{HEAD}"));
    LIB_NOW.set(format!("{LIB}\n{HEAD}"));
    LIB_NOW.set(format!("{LIB}\n{HEAD}"));
    LIB_NOW.set(format!("{LIB}\n{HEAD}"));
    LIB_NOW.set(format!("{LIB}\n{HEAD}"));
    LIB_NOW.set(format!("{LIB}\n{HEAD}"));
    LIB_NOW.set(format!("{LIB}\n{HEAD}"));
    LIB_NOW.set(LIB.to_string());
    LIB_NOW.set(LIB.to_string());
    LIB_NOW.set(LIB.to_string());
    LIB_NOW.set(LIB.to_string());
    LIB_NOW.set(LIB.to_string());
    LIB_NOW.set(LIB.to_string());
    LIB_NOW.set(LIB.to_string());
    LIB_NOW.set(LIB.to_string());
    LIB_NOW.set(LIB.to_string());
    LIB_NOW.set(LIB.to_string());
    lower(&room, "Bb", "s z");
    lower(&room, "Bb", "z");
    lower(&room, "Dd", "s z");
    lower(&room, "Dd", "z");
    lower_steps(&room, AA_NAT);
    lower_with_a_statement(&room, "s z");
    lower_with_a_statement(&room, "s z");
    lower_with_a_statement(&room, "s z");
    matches!(top.checked_file, Held(StandsAsJudged))
    MEANWHILE.set(Some([comes, goes]));
    MEANWHILE.set(Some([|_| {}, |r| _ = lower_with_a_statement(r, "s z")]));
    MEANWHILE.set(Some([|r| _ = lower(r, "Bb", "s z"), |_| {}]));
    MEANWHILE.set(Some([|r| _ = lower(r, "s z"), |_| {}]));
    MEANWHILE.set(Some([|r| lay(r, "then"), |r| lay(r, "first")]));
    met
    mv("Bb", "X");
    mv("X", "Bb");
    mv("Y", "Bb");
    NATIVES.set(None);
    NATIVES.set(None);
    NATIVES.set(Some(super::by_need::lends()));
    NATIVES.set(Some(super::by_need::lends()));
    over("Bb", &bb, "Aa.Top", "(s z)");
    over("Dd", &dd, "Aa.Ax", "z");
    run(&["Cc.One"]);
    run(&["Cc.Two"]);
    stands(&room, text, &[("Bb", &bb)]);
    stands(&room, text, &[("Bb", &bb)]);
    STANDS_BELOW.set(false);
    STANDS_BELOW.set(false);
    STANDS_BELOW.set(false);
    STANDS_BELOW.set(false);
    STANDS_BELOW.set(false);
    STANDS_BELOW.set(false);
    STANDS_BELOW.set(false);
    STANDS_BELOW.set(false);
    STANDS_BELOW.set(false);
    STANDS_BELOW.set(false);
    STANDS_BELOW.set(false);
    STANDS_BELOW.set(false);
    STANDS_BELOW.set(false);
    STANDS_BELOW.set(false);
    STANDS_BELOW.set(false);
    STANDS_BELOW.set(true);
    STANDS_BELOW.set(true);
    STANDS_BELOW.set(true);
    STANDS_BELOW.set(true);
    STANDS_BELOW.set(true);
    STANDS_BELOW.set(true);
    STANDS_BELOW.set(true);
    STANDS_BELOW.set(true);
    STANDS_BELOW.set(true);
    STANDS_BELOW.set(true);
    STANDS_BELOW.set(true);
    STANDS_BELOW.set(true);
    std::fs::create_dir_all(room.0.join("Aa")).expect("made");
    std::fs::create_dir_all(sum.parent().expect("a folder")).expect("made");
    std::fs::create_dir_all(sum.parent().expect("a folder")).expect("made");
    std::fs::remove_dir_all(room.0.join("Cc/records")).expect("they go");
    std::fs::remove_dir_all(room.0.join("Cc/records")).expect("they go");
    std::fs::remove_dir_all(room.0.join("Dd/records")).expect("they go");
    std::fs::remove_file(list).expect("written");
    std::fs::remove_file(room.0.join("Cc/Aa.Turns.oantt")).expect("it goes");
    std::fs::remove_file(room.0.join("Dd/Aa.Turns.oantt")).expect("it goes");
    std::fs::remove_file(sum).expect("written");
    std::fs::rename(room.0.join("Bb"), room.0.join("first")).expect("moved");
    std::fs::rename(room.0.join("Bb"), room.0.join("then")).expect("moved");
    std::fs::write(&file, other).expect("exchanged");
    std::fs::write(list, "").expect("written");
    std::fs::write(list, "").expect("written");
    std::fs::write(room.0.join("Aa/long"), "").expect("written");
    std::fs::write(sum, "the same").expect("written");
    std::fs::write(sum, "the same").expect("written");
    std::thread::scope(|scope| {
    step(
    step(
    step(
    step(&room, "Aa", &["Aa.Face"], vec![("Aa", aa.clone())], &[]);
    step(&room, "Aa", &["Aa.Low"], vec![("Aa", aa.clone())], &[]);
    step(&room, "Aa", &["Aa.Nat"], vec![("Aa", aa(AA_NAT))], &[]);
    step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
    step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
    step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
    step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
    step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
    step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
    step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
    step(&room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
    step(&room, "Aa", &roots, vec![("Aa", aa.clone())], &[]);
    step(&room, "Aa", &roots, vec![("Aa", aa.clone())], &[]);
    step(&room, "Ab", &["Ab.Top"], both, &["Aa"]);
    step(&room, "Bb", &["Bb.Top"], both, &["Aa"]);
    step(&room, "Bb", &["Bb.Top"], handed, &["Aa"]);
    step(&room, "Bb", &["Bb.Top"], handed, &["Aa"]);
    step(&room, "Bb", &["Bb.Top"], handed, &["Aa"]);
    step(&room, "Bb", &["Bb.Top"], handed, &["Aa"]);
    step(room, "Aa", &["Aa.C"], vec![("Aa", aa.clone())], &[]);
    step(room, "Aa", &["Aa.Top"], vec![("Aa", aa.clone())], &[]);
    step(room, "Bb", &["Bb.Q", "Bb.U", "Bb.X"], handed, &["Aa"]);
    step_as(&room, "Cc", &["Cc.Top"], handed.clone(), &["Bb"], false);
    step_as(&room, "Cc", &roots, vec![("Aa", aa.clone())], &[], false);
    STEPS_NOW.set(None);
    TURNS.set(false);
    TURNS.set(false);
    TURNS.set(false);
    TURNS.set(true);
    TURNS.set(true);
    TURNS.set(true);
    use crate::{artifact::Validity::StandsAsJudged, session::CheckedFile::Held};
    use crate::{artifact::Validity::StandsAsJudged, session::CheckedFile::Held};
    use crate::{artifact::Validity::StandsAsJudged, session::CheckedFile::Held};
    use crate::{artifact::Validity::StandsAsJudged, session::CheckedFile::Held};
    use crate::{artifact::Validity::StandsAsJudged, session::CheckedFile::Held};
    while let Some(dir) = todo.pop() {
    written.sort_by_key(|path| now[*path].1);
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
    }]);
#[derive(Debug)]
#[ignore = "it takes minutes of processor time: run it after a change to crates/antt-elab/src/session/standing/above.rs"]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A check over parts goes by the record of what was judged.
/// (The folder of parts comes whole, or is gone: it is written aside, and what lay there goes first.)
/// `Aa.Unstated.M` comes in by a part's line. While the text above it cannot be read, nobody knows that it is private.
/// `Aa` with `t` in a module of its own; and the step `Bb`, with a statement `Q` about `t` and a lemma `u` that holds only where `t` is `s z`.
/// `Aa` with `t`, a lemma on it, an axiom and a refusal; and the step `own` over it, which passes them on.
/// `Bb` is mostly made again after an edit. It gives the number of runs in which a module of `Bb` was visited and one above it was not.
/// `below`, through [`Flaky`] if it is `Bb`'s folder.
/// `Cc.Lem` holds over `Cc.Syn` before the loop. Then the file of that one goes, and it is made anew with another body.
/// `dir` holds `these` and nothing else.
/// `T.x` is the module's `x` while the type `T` has no such member. The type is refused, and gains the member: the reader is checked again.
/// A check holds 128 folders open. One that it could not hold has not moved for that.
/// A check of `Aa` alone writes its lines under another key. Then `Aa.Turns`, which no line of `Cc` names, comes out otherwise, and the lemma on it stands in as a hole.
/// A check of `Cc` that carries nothing: whether `Cc.Top` stood. It says what a check from an empty directory says.
/// A check's own kept file is held to the order of the parts that it compared. `Bb` comes to pass on `idle`, so more is carried, and `Aa.Dear` then stands above `Aa.App`.
/// A comment comes into `Bb.Low`, and its step is run again. `Up.Top` lies over it, and holds only if no hash is stated for it and its plug-in lets it stand below.
/// A copy of another output over the folder brings the part with `t`, and not the sum. `Cc.Low` stands over the old `t`, and the part is first read when the edit wants it.
/// A copy of another output over the folder is cut off before the part with `t` and the sum. `Cc.Low` stands over the old `t`, and `Bb.U` is read as it was made over the new.
/// A copy of another output over the folder is cut off before the sum alone. A run under the flag has judged `Cc.Low` over the old part, and a run without it has recorded the new one: the line that is lent from the first run's record spares no read.
/// A hashed file that is not read is held to its list all the same. Here the list is gone, and the step's sum has stayed.
/// A lemma that has stood over the old parts would come on trust beside the new ones, and prove `s z` equal to `z`.
/// A list that is gone and that no other list names is seen where the lists are compared, though nothing opens its file.
/// A lower module is read again once a file for it lies in the cache's own directory, where a visit looks first. A long name has its file in a folder of its own there.
/// A lower module stands only over the file that was judged. Its file is exchanged for one of the same text and length that was made under a higher limit: the module is visited.
/// A lower module that is not read has the table that it has where it is visited, though its file brings in what its check looked at. So a file that went through that table is taken
/// A lower module that stands over its file tells of the extensions that its step states under it, as where it is visited; beneath an edit too.
/// A lower step's file for which no hash is stated is forgiven that a part lacked a name. So two files of one text can both be taken, and what stands above the first does not stand
/// A module has a line in the directory below, and its import stands by a line of the check's own, over another file of the same text. So the module is held to what it read.
/// A module is checked again from the same text, and its body now rests on an axiom, or under the flag on a hole. A root two modules above says so: wherever the file lies, whichever run
/// A module that its own text stops has no file in any run. That is no other result, so an edit above it does not start the check over.
/// A module's file is lost, and its plug-in now refuses to fill it from the same text, so it ends with no file. A root above it does not stand, by its own record or by the other.
/// A part rests on an axiom of `Lib`, which becomes a hole of the same type. A run under `--allow-holes` writes the file of `Cc.Top`, which so names no axiom. The axiom comes back, and the part's bytes have not moved.
/// A part that only a lower file's `saw` line brings in is reported where a fresh check reports it.
/// A part that stands outside the graph, and that no earlier run held to the others, enters for its list. Once all have been held together it stays out.
/// A plug-in asks whether a name was admitted, and builds by the answer: of a module of the same step, of a lower step's file, and of a part. Its module is made again when the answer turns.
/// A read ahead that fails is told to nobody and made again. A copy that can never be read is not passed over, and a private child stays private.
/// A root does not stand by one record over an import that stands by another, which speaks of another file of the same text: in one directory or two, whether or not something
/// A root that was stopped has a line with no file, as a part has. It is none of the lower steps' modules: when it is mended, and comes in late over an import more, that import may have been
/// A step is killed between two of its writes, at each place, and is made again. The check above goes by what was left, and says what a check from nothing says.
/// A step orders a part's definitions otherwise than one check does. The file that was kept over the part goes when the library comes whole.
/// A step that cannot list its own directory does not know which files of earlier runs lie there.
/// A step's file that was written over parts is not asked how names are written, so it stands when a table comes. But not once it lies in a folder that is no step's.
/// A text that keeps its imports calls no leaf unused while it has a given child. So its file goes with the last of them.
/// A walk of edits over three steps: `Aa` comes as parts, `Bb` as files of which no hash is stated, and `Cc` is checked over them with the record, without it, and from nothing.
/// above the second, though the step's sum is the same.
/// After `head`, a function `slow` that is dear to unfold and two ways to `P`; and a reader over `Bb.Top` that takes the axiom only if `slow` is unfolded before `zapp`.
/// All that lies under `dir`, with its date.
/// An own file above an edit has held over these very parts, so nothing of them enters to judge it. Over parts of another state what its reads name enters, and they are asked again: also where a run for another root
/// Beneath an edit a hashed file's list is read when the file is first wanted.
/// Beneath an edit a lower module is left unread by a line of the other kind of run too, unless its file has been exchanged.
/// Beneath an edit a part that stands is not read. Its list is held to the others' all the same, where a file comes, early or late, with which no run has compared it.
/// Checks `Cc.Top` in each of two states, over its kept directory and over an empty one. The two agree, and the states differ in the axioms.
/// Filled modules over parts, the check's own and a lower step's, beneath an edit and with nothing edited: the lists are those of a fresh check.
/// has renewed the parts' lines, or a run under `--allow-holes` has replaced the file.
/// imports the module, and where it holds above an edit.
/// In `Bb.P` a note shows what `search` has found, with a name to which no path leads. No way goes through `Bb.D`, which `Bb.A` imports and does not use, so the file of `Bb.P`
/// meets it first, and with an edit beside it. Then the root stands again.
/// One of two lower steps is run again over another state. And a folder has parts but no sum.
/// opened without its bodies.
/// Over parts too, an own module that rests on the same holes as before is not loaded for its rows. It says what a check from an empty directory says.
/// states nothing of it. The import goes: the file stands, and the step above, which never comes to `Bb.D`, can use it.
/// The file of a step's own module reached another library, and no longer does. It cannot be judged apart, and over parts not in the session either, so it is made again, and a refusal that it states goes.
/// The files of a step's folder. The part of one module cannot be opened the first so many times.
/// The folder comes after the check has begun, and goes before it ends.
/// The lower steps run again after a check has made its key, so it reads parts of which the key does not speak. Then they go back: after the check, or before it ends.
/// The lower steps run again after the key is made. The first declaration opens one part and is refused at the next, which has changed. Nothing is loaded after that, and the check starts over.
/// The lower steps run again after the old part was read, and before the turn of `Bb.Q`, which no line names. `Cc.Up` is right in both states.
/// The same under the flag, where the root stands by a line of the directory below, which the check cannot write. It starts over once.
/// The same where the root over the one step has waited for an edit beneath it, and holds, while another root comes to import the other step's module.
/// The same, where the module is a root that stands as stopped by the check's own record, and the root above it has a line in the other record alone, beside it or below.
/// The same, where the other output is copied over the folder file by file, and the first is copied back before the check ends.
/// Two lower steps of two states, whose lists differ on an item that is not here. No root reaches both, and the check is refused all the same, whatever has stood before.
/// Two outputs of one step, of two states that differ only in what a row leads to. Which of them serves `Bb` changes beneath a module that is not read.
/// Two steps carry different copies of an axiom that is on no line.
/// Two steps of two states. A list that is spared is held to a file that comes, early or late, though nothing opens the file that the list is of.
/// Under the flag, with the check's own plain directory below: its record is lent, and a module that was edited since is checked again.
/// What an archive with no hashes may hold is in no key. A root stands when that changes; a module whose file is held no longer is made again.
/// What parts say of the `mod` lines is kept for the next check. A child that is not `pub` stays so, also one that comes with another state of the lower steps.
/// when a later check first meets it.
/// While a part or the folder of parts cannot be read, a check takes no child from them, and keeps and carries nothing. The next check goes by what the parts say.
/// Without the flag a root stands only over a file in the cache's own directory, though an earlier run judged its file below while it was no root.
fn a_check_over_many_steps_does_not_start_over() {
fn a_child_that_parts_tell_as_private_stays_private() {
fn a_file_in_the_caches_own_directory_comes_before_the_one_below() {
fn a_file_kept_over_a_part_is_held_to_the_order_of_the_whole() {
fn a_file_states_nothing_of_a_module_through_which_no_way_goes() {
fn a_file_that_reaches_other_libraries_than_its_module_is_made_again_over_parts() {
fn a_kept_file_goes_when_what_is_carried_lifts_a_part() {
fn a_lent_line_is_held_to_its_reads_over_another_file_of_its_import() {
fn a_lent_line_over_such_a_file_costs_one_more_attempt() {
fn a_lent_line_spares_no_read_of_another_part() {
fn a_line_does_not_stand_over_a_file_further_down_that_came_out_otherwise() {
fn a_list_that_nothing_names_is_seen_where_lists_are_compared() {
fn a_lower_module_holds_only_by_its_reads_and_its_plugins_leave() {
fn a_lower_module_is_left_unread_by_a_line_that_is_lent() {
fn a_lower_module_that_stands_tells_of_the_extensions_beneath_it() {
fn a_lower_steps_module_that_becomes_a_root_is_visited() {
fn a_member_that_a_refused_type_gains_unseats_who_read_past_it() {
fn a_module_does_not_hold_over_a_file_that_goes_and_comes_out_otherwise() {
fn a_part_that_is_not_read_is_held_to_a_file_that_comes() {
fn a_part_that_is_read_late_is_held_to_its_line() {
fn a_part_that_stands_outside_the_graph_enters_for_its_list() {
fn a_plugin_asks_whether_a_name_was_admitted() {
fn a_read_ahead_that_fails_is_made_again() {
fn a_right_text_is_accepted_though_the_lower_steps_run_meanwhile() {
fn a_root_does_not_stand_by_a_lent_line_over_one_that_stands_as_stopped() {
fn a_root_does_not_stand_over_a_file_of_which_another_record_speaks() {
fn a_root_does_not_stand_over_a_file_that_came_out_otherwise() {
fn a_root_does_not_stand_over_a_module_that_ends_with_no_file() {
fn a_root_stands_over_parts_while_nothing_that_is_carried_moves() {
fn a_root_that_was_stopped_is_no_lower_module() {
fn a_spared_list_that_nothing_opens_is_held_to_a_file_that_comes() {
fn a_step_that_cannot_list_its_directory_carries_nothing() {
fn a_step_that_cannot_read_a_mod_line_carries_nothing() {
fn a_step_that_was_killed_between_two_writes_and_made_again_is_as_if_it_was_not() {
fn a_table_unseats_a_steps_file_only_where_it_is_no_steps_any_more() {
fn a_walk_over_a_plain_step_says_what_a_fresh_run_says() {
fn an_archive_with_no_hashes_goes_by_the_heads_of_its_files() {
fn an_axiom_beneath_a_part_is_told_though_it_was_a_hole_when_the_file_was_written() {
fn an_edit_above_a_module_that_is_stopped_again_starts_nothing_over() {
fn an_unread_file_wants_its_list() {
fn dear_and_its_reader(head: &str) -> (String, Library) {
fn filled_modules_are_left_unread_over_parts() {
fn kept_as_from_nothing(room: &Room, states: [&dyn Fn(&'static str) -> LibraryChecked; 2]) {
fn lay(dir: &Path, these: &Lying) {
fn lists_are_held_together_also_beneath_a_root_that_holds_late() {
fn lists_are_held_together_also_of_what_stands() {
fn lists_were_held_together_only_for_the_files_of_that_run() {
fn longer_walks_over_a_plain_step_say_what_a_fresh_run_says() {
fn lower(room: &Room, own: &'static str, t: &str) -> Library {
fn lower_with_a_statement(room: &Room, t: &str) -> Library {
fn lying_in(dir: &Path) -> Lying {
fn no_line_is_made_over_parts_that_came_after_the_key() {
fn no_part_is_read_from_a_folder_that_came_late() {
fn nothing_is_loaded_after_a_part_was_refused() {
fn parts_that_cannot_be_read_leave_no_mark() {
fn stands(room: &Room, text: &str, lower: &[(&'static str, &Library)]) -> bool {
fn the_file_of_a_text_goes_with_its_last_given_child() {
fn the_list_of_a_file_that_nothing_wants_is_not_read() {
fn the_plain_record_is_lent_over_parts() {
fn two_copies_of_an_axiom_on_no_line_unseat_a_kept_file() {
fn two_outputs_of_one_step_are_refused() {
fn walk_over_a_plain_step(start: u64, steps: usize) -> usize {
fn what_a_lower_file_looked_at_keeps_its_place() {
fn what_has_held_over_the_same_parts_is_not_asked_of_them_again() {
fn what_rests_on_the_same_holes_is_not_loaded_over_parts() {
fn what_stood_is_judged_again_over_parts_that_came_after_the_key() {
fn what_stood_is_judged_again_over_parts_that_were_laid_in_place() {
impl crate::session::Archive for Flaky {
pub(super) fn a_lower_module_does_not_stand_over_another_file_of_its_length() {
pub(super) fn a_lower_module_that_is_not_read_keeps_its_table() {
pub(super) fn flaky(below: Below, (of, times): (&'static str, usize)) -> Below {
pub(super) fn nothing_stands_over_a_mix_or_without_a_sum() {
pub(super) fn nothing_stands_over_another_file_that_no_sum_covers() {
struct Flaky(PathBuf, &'static str, std::sync::atomic::AtomicUsize);
type Library = Vec<(&'static str, String)>;
type Lying = std::collections::BTreeMap<PathBuf, (Vec<u8>, std::time::SystemTime)>;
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
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
