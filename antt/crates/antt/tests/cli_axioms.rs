


























                        "only dependencies outside this folder declare or rest on low.Base.given; this project's own libraries do not"
                        .any(|l| l.contains("is an axiom, which has no body: on this")),
                        .iter()
                    "{:?}",
                    [
                    ]
                    matches!(&refusals(&out)[..], [one] if one.contains("which the module `app.Main` declares or rests on")),
                    note(&out),
                    refusals(&out)
                    said(&fresh)
                "edit {k}"
                "edit {k}"
                ("accepted".into(), serde_json::Value::Null),
                (&doc["verdict"], &doc["axioms"]),
                (&verdict.into(), &list),
                (module["verdict"].clone(), module["rests_on"].clone())
                );
                );
                );
                .clone()
                .collect();
                .filter_map(|l| l.strip_prefix("axiom: "))
                .unwrap_or_else(|| panic!("no {name}"))
                [] => ("accepted", serde_json::Value::Null),
                _ => ("accepted:with-axioms", serde_json::json!(rests_on)),
                assert!(
                assert!(doc.get("axioms_only_in_dependencies").is_none());
                assert_eq!(
                assert_eq!(doc["axioms_not_accepted"], given);
                assert_eq!(doc["axioms_only_in_dependencies"], given);
                assert_eq!(doc["verdict"], "accepted");
                assert_eq!(note(&out), [""; 0]);
                assert_eq!(out.status.code(), Some(1), "{more:?}");
                assert_eq!(told(&out), (Some(0), Vec::new()), "{more:?}");
                continue;
                let all = doc["modules"].as_array().expect("a list");
                let module = all.iter().find(|m| m["name"] == name).expect("a module");
                let place = l.split_once(".antt:").map_or("", |(_, rest)| rest);
                notes.push(
                of("top.Free"),
                place.starts_with(|c: char| c.is_ascii_digit()) || l.starts_with(' ')
                serde_json::from_slice(&run("report").stdout).expect("JSON");
                statuses.push(fresh.status.code());
                work.antt(&[&["check", "-j", threads], flags, more, &["."]].concat())
                |command| work.antt(&[&[command, "-j", threads], cache, &["top/src"]].concat());
             axiom pub e : Path Two c d\n\n{f}\n\npub k : Two\nunfolding f\nk = f a\n"
             declare or rest on. To accept it, add \"low.Base.given\" to the list \"axioms\" at the top of antt-project.json, or pass `--allow-axioms low.Base.given` to `antt check`"
             pub beside : Two\nbeside = low.Base.Two.a\n\npub unused : Two\nunused = low.Base.other\n\n\
             pub index : Two\nindex = {index}\n\npub record Box : Type 0 where\n  at : Path Two index index\n"
            "./antt-project.json: AxiomNotAccepted: this check does not accept the axiom `low.Base.given`, which the modules `low.Base`, `low.Over` and `top.Use` \
            "a.core.antt: axiom: A",
            "a.core.antt: axiom: pick",
            "a.core.antt: it declares 2 axioms, which nothing proves:",
            "antt-project.json",
            "antt-project.json",
            "app/src/base/Over.antt",
            "app/src/Lib.antt",
            "app/src/low/Base.antt",
            "axiom: low.Base.given".to_string(),
            "axiom: top.Use.own".to_string(),
            "from low.Base use Two\n\nbehind : Two\nbehind = {behind}\n\npub lemma : Two\nlemma = {lemma}\n\n\
            "from low.Base use Two\nfrom mid.Lemma use beside\n\npub free : Two\nfree = beside\n",
            "from low.Base use Two\nfrom mid.Lemma use lemma\n\npub passed : Two\npassed = lemma\n",
            "from low.Base use Two\nfrom mid.Passes use passed\nfrom mid.Lemma use Box\n\npub uses : Two\nuses = passed\n\npub boxed : Box → Box\nboxed x = x\n",
            "from Prim.Axiom use lem\n\nabbrev pub decided : (P : Type 0) → IsProp P → Dec P\ndecided P h = lem P h\n",
            "from t.Low use decided\n\npub same : (P : Type 0) (h : IsProp P) → {ty}\nsame P h = {body}\n"
            "from t.Low use Two, c, d, e, f\n\npub g : Path Two (f c) d\ng = simp (e, f) (λ _. d)\n\npub h : Path Two c d\nh = rw (e, f) (λ _. d)\n",
            "low/antt-project.json",
            "low/src/Base.antt",
            "mid/src/Passes.antt",
            "mod low\nuse low.Base\nfrom package.base.Base use given as g\n",
            "no cache, on threads",
            "pub data D : Type 0 where\n  over : D\n",
            "pub data Two : Type 0 where\n  a : Two\n  b : Two\n\naxiom pub c : Two\n\naxiom pub d : Two\n\n\
            "pub data Two : Type 0 where\n  a : Two\n  b : Two\n\naxiom pub one : Two\n\naxiom pub other : Two\n",
            "pub given : Type 1\ngiven = Type 0\n",
            "t/Low.antt",
            "t/Top.antt",
            "t/Top.antt",
            "top/src/Free.antt",
            "top/src/Use.antt",
            "top/src/Use.antt:4:5: AxiomNotAccepted: this check does not accept the axiom `low.Base.given`, on which `uses` rests",
            "top/src/Use.antt:7:7: AxiomNotAccepted: this check does not accept the axiom `top.Use.own`",
            "what was checked declares or rests on 2 axioms, which nothing proves:".to_string(),
            "{run}: {}",
            "{said}"
            "{}",
            "{}",
            && !said.contains(" rejected, ")
            && !said.contains("not admitted in full"),
            && said.contains("loaded from the cache"),
            && said.contains("was not opened"),
            &["check", "--no-cache", "-j", "4", "."],
            &top("Path (Dec P) (decided P h) (decided P h)", "?"),
            (all.iter().find(|d| d["name"] == name))
            (refused.status.code(), refusals(&refused).len()),
            (Some(1), 1)
            );
            );
            .args(args)
            .collect()
            .collect()
            .current_dir(self.0.join("project"))
            .env("ANTT_CACHE_DIR", self.0.join("cache"))
            .env_remove("ANTT_CACHE_DEBUG")
            .expect("antt runs")
            .expect("low.Base");
            .filter(|l| {
            .filter_map(|l| Some(l.split_once(": note: ")?.1.to_string()))
            .find(|m| m["name"] == "low.Base")
            .join(format!("antt-cli-axioms-{tag}-{}", std::process::id()));
            .map(str::to_string)
            .map_or_else(std::env::temp_dir, PathBuf::from)
            .output()
            assert!(note.contains("rests on 1 axiom(s)"), "{cmd} {name}: {note}");
            assert_eq!(
            assert_eq!(
            assert_eq!((status, &listed[..]), (Some(0), *rests_on), "edit {k}");
            assert_eq!(doc["axioms_reached"], serde_json::json!([one, other]));
            assert_eq!(doc["trust"]["assumed"], serde_json::json!(rests_on));
            assert_eq!(found, wanted, "{named}: {low}");
            assert_eq!(of("top.Use"), (verdict.into(), list), "edit {k}");
            assert_eq!(said(&warm), said(&fresh), "{f} {flags:?}");
            assert_eq!(told(&warm), told(&fresh), "{f} {flags:?}");
            assert_eq!(warm.status.code(), fresh.status.code(), "{f} {flags:?}");
            decl("uses")["depends_on_axioms"],
            doc["axioms"],
            if !flags.is_empty() {
            if f == hole && flags.is_empty() {
            if rests {
            l.contains(": axiom: ") || l.contains(" axiom, which") || l.contains(" axioms, which")
            let (status, lines) = told(&run("check"));
            let (verdict, list) = match rests_on {
            let (warm, fresh) = (run(&[]), run(&["--no-cache"]));
            let [_, note] = asked(cmd, name);
            let all = doc["declarations"].as_array().expect("a list");
            let doc = work.antt(&[&["report"], more, &["app"]].concat()).stdout;
            let doc: serde_json::Value =
            let doc: serde_json::Value = serde_json::from_slice(&doc).expect("JSON");
            let found = (out.status.code(), refusals(&out).len());
            let given = serde_json::json!(["low.Base.given"]);
            let listed: Vec<&str> = (lines.iter())
            let of = |name: &str| {
            let out = work.antt(&["check", named]);
            let out = work.antt(&[&["check"], more, &["app"]].concat());
            let path = self.0.join("project").join(path);
            let run =
            let run = |more: &[&str]| {
            let wanted = (Some(status), status as usize);
            r#"{"name":"low","axioms":["low.Base.given"]}"#,
            r#"{"name":"t","src":"t","axioms":["t.Low.c","t.Low.d","t.Low.e","t.Low.f"]}"#,
            r#"{"name":"t","src":"t"}"#,
            said.starts_with(&format!("1{ELABORATED}, 2 axioms")),
            serde_json::json!(["low.Base.given", "top.Use.own"])
            serde_json::json!(["low.Base.given"])
            std::fs::create_dir_all(path.parent().expect("it is in a folder")).expect("a folder");
            std::fs::write(path, text).expect("a file");
            String::from_utf8_lossy(&out.stderr)
            summary_of(&cold, base)
            summary_of(&cold, base).starts_with(&format!("2{ELABORATED}, 1 axiom")),
            summary_of(&cold, uses)
            summary_of(&cold, uses).starts_with(&format!("1{ELABORATED}, 2 axioms")),
            told(&out),
            wanted,
            }
            }
            }
            } else {
            })
            };
            };
            };
        "abbrev pub f : Two → Two\nf x = x",
        "axiom pub f : Two → Two",
        "from low.Base use Two, given\n\npub over : Two\nover = given\n",
        "from low.Base use Two, given\n\npub over : Two\nover = given\n\npub again : Two\nagain = over\n",
        "from low.Base use Two, proved\n\npub free : Two\nfree = ?\n",
        "from low.Base use Two, proved\n\npub free : Two\nfree = proved\n",
        "from low.Base use Two\n\naxiom one : Two\n\naxiom other : Two\n\npub uses : Two\nuses = one\n",
        "from low.Base use Two\nfrom low.Over use over\n\npub uses : Two\nuses = over\n\naxiom own {ℓ} : (A : Type ℓ) → A → A\n",
        "low/antt-project.json",
        "low/src/Base.antt",
        "low/src/Over.antt",
        "pub data Two : Type 0 where\n  a : Two\n  b : Two\n\naxiom pub given : Two\n\npub proved : Two\nproved = a\n",
        "pub f : Two → Two\nf = ?",
        "top/src/Free.antt",
        "top/src/Free.antt",
        "top/src/Use.antt",
        "unfoldable pub f : Two → Two\nf x = x",
        "{:?}",
        "{printed}"
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{statuses:?}"
        "{}",
        "{}",
        &["check", "--no-cache", "-j", "4", "."],
        &["check", "-j", "1", "."][..],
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
        ("../app/in", 1),
        ("../back", 1),
        ("../low", 0),
        ("antt-project.json", &listing("[]")),
        ("antt-project.json", r#"{"name": "top", "src": "top/src", "mounts": {"low": "low", "mid": "mid"}, "axioms": ["low.Base.one", "low.Base.other"]}"#),
        ("app/antt-project.json", project),
        ("app/antt-project.json", project),
        ("app/src/base.antt", "pub mod Over\n"),
        ("app/src/Free.antt", free),
        ("app/src/Lib.antt", "pub mod Free\n"),
        ("app/src/Lib.antt", "pub mod Free\nmod base\n"),
        ("app/src/Lib.antt", "pub mod Main\n"),
        ("app/src/low.antt", "pub mod Base\n"),
        ("cold", &["check", "-j", "1", "."][..]),
        ("in", 1),
        ("low.Base.proved", false),
        ("low.Base.proved", false),
        ("low.Over.over", true),
        ("low/antt-project.json", r#"{"name": "low", "axioms": ["low.Base.one", "low.Base.other"]}"#),
        ("low/src/Lib.antt", "pub mod Base\n"),
        ("mid/antt-project.json", r#"{"name": "mid", "mounts": {"low": "../low"}, "axioms": ["low.Base.one", "low.Base.other"]}"#),
        ("mid/src/Lib.antt", "pub mod Lemma\npub mod Passes\n"),
        ("no cache", &["check", "--no-cache", "-j", "1", "."]),
        ("out", 1),
        ("t/Lib.antt", "mod Low\nmod Top\n"),
        ("t/Lib.antt", "mod Low\nmod Top\n"),
        ("top/src/Lib.antt", "pub mod Use\npub mod Free\n"),
        ("warm", &["check", "-j", "1", "."]),
        ("warm, on threads", &["check", "-j", "4", "."]),
        (flagged.status.code(), refusals(&flagged)),
        (lemma("behind", a, a), &[]),
        (lemma("behind", one, a), &[one]),
        (lemma("behind", one, other), &[one, other]),
        (lemma(a, a, a), &[]),
        (lemma(a, one, a), &[]),
        (lemma(one, a, a), &[one]),
        (lemma(other, a, a), &[other]),
        (Some(0), Vec::new())
        (String::from_utf8_lossy(&out.stderr).lines())
        (String::from_utf8_lossy(&printed).lines())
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
        ),
        ),
        );
        );
        );
        );
        );
        );
        );
        .collect()
        .collect()
        .collect();
        .filter(|l| l.contains(" declaration(s) admitted"))
        .filter(|l| l.contains(": AxiomNotAccepted: ") || l.contains("warning: \"axioms\""))
        .filter(|l| {
        .filter(|path| path.is_file())
        .find_map(|l| l.split_once(&own).map(|(_, rest)| rest.to_string()))
        .map(str::to_string)
        .map(|entry| entry.expect("an entry").path())
        .map(|l| l.split(". To accept").next().unwrap_or(l).to_string())
        .map(|l| l.split_once(": ").map_or(l, |(_, rest)| rest).to_string());
        .map(|path| (path.clone(), std::fs::read(path).expect("a file")))
        .unwrap_or_else(|| panic!("no summary line of {file}: {printed}"))
        // (with the flag, and where no hole stands also without it: the two share the cache's folder)
        [
        [
        [
        [false, true, false, false, true, false, true, false, false]
        [false, true, false, true, true, true, true, true, false],
        [out.stdout, out.stderr].map(|it| String::from_utf8_lossy(&it).into_owned())
        ]
        ]
        ]
        ],
        abbrev, axiom, abbrev, shut, axiom, hole, axiom, hole, abbrev,
        assert!(
        assert!(
        assert!(
        assert!(!summary_of(&cold, over).contains("axiom"));
        assert!(doc.get("axioms").is_none());
        assert!(doc["declarations"][0].get("depends_on_axioms").is_none());
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(asked(cmd, "base")[1], "", "{cmd}");
        assert_eq!(base["verdict"], "accepted:with-axioms");
        assert_eq!(check(&[]).status.code(), Some(0));
        assert_eq!(decl("own")["assumed"], true);
        assert_eq!(decl("own")["status"], "axiom");
        assert_eq!(decl("uses")["depends_on_holes"], serde_json::json!([]));
        assert_eq!(decl("uses")["status"], "admitted");
        assert_eq!(doc["axioms_reached"], serde_json::json!(["low.Base.given"]));
        assert_eq!(doc["holes"]["declarations"], 0);
        assert_eq!(doc["trust"]["assumed"], serde_json::json!([]));
        assert_eq!(doc["trust"]["clean"], !cache.is_empty());
        assert_eq!(doc["trust"]["clean"], false);
        assert_eq!(doc["verdict"], "accepted");
        assert_eq!(doc["verdict"], "accepted:with-axioms");
        assert_eq!(lines[1..], ["axiom: Prim.Axiom.lem"]);
        assert_eq!(out.status.code(), Some(0), "warm: {warm}");
        assert_eq!(status, Some(0), "{cache:?}");
        assert_eq!(told(&free("check")), (Some(0), Vec::new()));
        begins,
        Command::new(common::antt_program())
        doc["axioms_not_accepted"],
        for (path, text) in texts {
        for cache in [&[][..], &[], &[], &["--no-cache"]] {
        for flags in [&["--allow-holes"][..], &[][..]] {
        for more in [&[][..], &[], &["-j", "4"], &["--no-cache"]] {
        for name in ["uses", "low.Base.given", "given"] {
        for named in ["app", "alias", "app/antt-project.json"] {
        format!(
        format!(
        format!(
        let (status, lines) = told(&check(&["--allow-axioms", "Prim.Axiom.lem"]));
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&self.0);
        let base = (doc["modules"].as_array().expect("a list").iter())
        let check = |more: &[&str]| work.antt(&[&["check"], cache, more, &["t/Top.antt"]].concat());
        let cold = work.antt(args);
        let decl = |name: &str| {
        let dir = option_env!("CARGO_TARGET_TMPDIR")
        let doc: serde_json::Value = serde_json::from_slice(&free("report").stdout).expect("JSON");
        let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("JSON");
        let free = |command| work.antt(&[&[command], cache, &["top/src/Free.antt"]].concat());
        let link = work.0.join("project/other").join(name);
        let out = work.antt(&["report", "top/src/Use.antt"]);
        let out = work.antt(args);
        let out = work.antt(args);
        let printed = [&out.stdout[..], &out.stderr[..]].concat();
        let refused = check(&[]);
        let said = summary_of(&work.antt(&["check", uses]), uses);
        let text = project(low).replace(r#""mounts""#, r#""src":"app/src","mounts""#);
        let threads = if k % 2 == 0 { "1" } else { "4" };
        let threads = if k % 2 == 0 { "1" } else { "4" };
        let work = Work(dir);
        matches!(&refusals(&out)[..], [one] if one.contains("lists \"low.Base.gone\"")),
        notes,
        out.status.code(),
        over,
        printed
        printed.contains("axiom A : Type 1\n") && printed.contains("axiom pick {α} : "),
        r#"{"name":"low","axioms":["low.Base.given"]}"#,
        refusals(&out)
        refusals(&warm),
        refused,
        said.contains("6 module(s), 3 over an axiom that is not accepted,")
        said.lines().collect::<Vec<_>>(),
        said.starts_with("1 declaration(s) admitted, 2 axioms (unchanged since"),
        said.starts_with("2 declaration(s) admitted, 1 axiom (unchanged since")
        said.starts_with("2 declaration(s) admitted, 1 axiom (unchanged since")
        serde_json::json!(["low.Base.given"])
        Some(0),
        Some(0),
        std::os::unix::fs::symlink(format!("../app/{name}"), link).expect("a link");
        std::os::unix::fs::symlink(to, work.0.join("project").join(link)).expect("a link");
        String::from_utf8_lossy(&out.stderr)
        String::from_utf8_lossy(&out.stderr)
        String::from_utf8_lossy(&work.antt(&["print", "b.core.antt"]).stdout),
        told(&out),
        uses,
        vec![
        wanted,
        work
        work.antt(&["check", "antt-project.json"]).status.code()
        work.write(&[("antt-project.json", &text)]);
        work.write(&[("antt-project.json", PROJECT)]);
        work.write(&[("app/antt-project.json", &project(low))]);
        work.write(&[("app/src/Main.antt", &main(body))]);
        work.write(&[("mid/src/Lemma.antt", text)]);
        work.write(&[("t/Low.antt", &low(f))]);
        work.write(&[(&path.replace("low/", "app/in/"), text)]);
        work.write(TEXTS);
        }
        }
        }
        }
        }
        }
        })
        };
    (
    (
    (
    (
    (
    ("low/src/Lib.antt", "pub mod Base\npub mod Over\n"),
    ("top/src/Lib.antt", "pub mod Use\npub mod Free\n"),
    (out.status.code(), lines.collect())
    (printed.lines())
    (std::fs::read_dir(work.0.join("cache")).expect("a cache"))
    (String::from_utf8_lossy(&out.stderr).lines())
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
    )]);
    )]);
    )]);
    .enumerate()
    .into_iter()
    // (a definition of a mount that is spelled like a constructor of a child)
    // (a link to the project file, from a folder beside the project's)
    // (a project file that is named with no folder before it)
    // (an axiom of the file counts for itself and its users alone)
    // (an imported name whose kernel name also reads as a path to a definition of a child)
    // (so that the test cannot come to hold nothing: the list refuses the axiom, the hole, and the definition that does not unfold where the user stands;
    // a file by itself, cold and warm
    // an edit above `Base`, for which its file is opened
    // cold, on threads
    // the note comes at the axiom alone)
    // what a run says at a place of a text, its errors and notes, with the indented lines that go on from them
    // what is refused in the dependency still fails the run
    ]
    ] {
    ] {
    ] {
    ] {
    ]);
    ]);
    ]);
    ]);
    ]);
    ]);
    ]);
    ]);
    ];
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(!idle());
    assert!(!said.contains("--allow-holes"), "{said}");
    assert!(!summary_of(&unopened, over).contains("axiom"));
    assert!(before == cached(&work), "a file of the cache was written");
    assert!(idle());
    assert!(its_type.ends_with("Two\n"), "{its_type}");
    assert!(no.contains("it is a type or a constructor"), "{no}");
    assert!(note.contains("rests on 1 axiom(s)"), "{note}");
    assert!(note.contains("this answer rests on 1 axiom(s)"), "{note}");
    assert!(said.contains("from Prim.Axiom use lem"), "{said}");
    assert!(said.contains("this answer rests on 1 axiom(s)"), "{said}");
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
    assert_eq!((bare("../low"), bare("app/in")), (Some(0), Some(1)));
    assert_eq!((out.status.code(), refusals(&out).len()), (Some(1), 1));
    assert_eq!((warm.status.code(), cold.status.code()), (Some(1), Some(1)));
    assert_eq!(again.status.code(), Some(0));
    assert_eq!(asked("type", "base"), ["Two\n", ""]);
    assert_eq!(check(&[]).status.code(), Some(0));
    assert_eq!(doc["verdict"], "rejected:user");
    assert_eq!(lines[1..], ["axiom: low.Base.given", "axiom: top.Use.own"]);
    assert_eq!(lines[1..], ["axiom: low.Base.given", "axiom: top.Use.own"]);
    assert_eq!(out.status.code(), Some(0));
    assert_eq!(out.status.code(), Some(0), "{said}");
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(refusals(&warm), refusals(&cold));
    assert_eq!(refusals(&work.antt(&["check", "other"])).len(), 1);
    assert_eq!(status(&["check", "."]), Some(2));
    assert_eq!(status(&["check", "low"]), Some(0));
    assert_eq!(status(&["check", "top/src/Free.antt"]), Some(0));
    assert_eq!(status(&["nf", "top/src/Use.antt", "uses"]), Some(0));
    assert_eq!(status, Some(0));
    assert_eq!(status, Some(1));
    assert_eq!(String::from_utf8_lossy(&out.stdout), TEXTS[2].1);
    assert_eq!(work.antt(&["check", "app"]).status.code(), Some(1));
    const ELABORATED: &str = " declaration(s) admitted, 0 rejected, 0 with holes";
    fn antt(&self, args: &[&str]) -> Output {
    fn drop(&mut self) {
    fn new(tag: &str) -> Work {
    fn write(&self, texts: &[(&str, &str)]) {
    for (body, rests) in [
    for (k, (text, rests_on)) in edits.iter().enumerate() {
    for (k, f) in [
    for (low, status) in [
    for (path, text) in &TEXTS[..4] {
    for (run, args) in [
    for (to, link) in [("../low", "app/out"), ("app/in", "back"), ("app", "alias")] {
    for _ in 0..2 {
    for _ in 0..2 {
    for args in [
    for cache in [&["--no-cache"][..], &[], &[]] {
    for cache in [&[][..], &[], &["--no-cache"]] {
    for cmd in ["type", "nf", "print"] {
    for name in ["antt-project.json", "src"] {
    for warm in [false, true] {
    let (a, one, other) = ("low.Base.Two.a", "low.Base.one", "low.Base.other");
    let (abbrev, axiom) = (
    let (base, uses, over) = ("low/src/Base.antt", "top/src/Use.antt", "low/src/Over.antt");
    let (mut statuses, mut notes) = (Vec::new(), Vec::new());
    let (shut, hole) = (
    let (status, lines) = told(&out);
    let (status, lines) = told(&work.antt(&["check", "-j", "1", "."]));
    let (warm, cold) = (check(&[]), check(&["--no-cache"]));
    let [_, no] = asked("type", "low.Base.Two");
    let [_, note] = asked("nf", "low.Over.over");
    let [_, note] = said(&["nf", "--no-cache", "app/src/Lib.antt", "base.Over.over"]);
    let [its_type, _] = said(&["type", "--no-cache", "app/src/Lib.antt", "g"]);
    let again = work.antt(&["check", "--allow-axioms", "A,pick", "b.core.antt"]);
    let asked = |cmd, name| said(&[cmd, "--no-cache", "app/src/Free.antt", name]);
    let bare = |low: &str| {
    let before = cached(&work);
    let begins: Vec<String> = (refusals(&out).iter())
    let check = |more: &[&str]| work.antt(&[&["check", "-j", "1"], more, &["."]].concat());
    let doc = work.antt(&["report", "."]).stdout;
    let doc: serde_json::Value = serde_json::from_slice(&doc).expect("JSON");
    let edits: [(String, &[&str]); 7] = [
    let flagged = check(&["--allow-axioms", "low.Base.given"]);
    let free = "from package.base.Base use Two, a, given\nuse package.base.Over\n\nabbrev base : Two\nbase = a\n\nlow : Type 1\nlow = Type 0\n";
    let holed = format!("{free}\nboth : Two × Two\nboth = (given, ?)\n");
    let idle = || said(&["check", "--allow-holes", "app"])[1].contains("take it off the list");
    let lemma = |lemma: &str, behind: &str, index: &str| {
    let lib = "pub mod Free\nmod base\nuse base.Over\nuse package.base.Over as O\n";
    let lines = (printed.lines())
    let listing = |list: &str| PROJECT.replace(r#"["low.Base.given","top.Use.own"]"#, list);
    let low = |f: &str| {
    let main = |body: &str| format!("from low.Base use Two\n\npub it : Two\nit = {body}\n");
    let more = listing(r#"["low.Base.given","top.Use.own","low.Base.gone"]"#);
    let note = |out: &Output| -> Vec<String> {
    let out = work.antt(&["check", "--allow-axioms", "A", "a.core.antt"]);
    let out = work.antt(&["check", "--allow-axioms", "A,pick", "a.core.antt"]);
    let out = work.antt(&["check", "-j", "4", "."]);
    let out = work.antt(&["check", "."]);
    let out = work.antt(&["check", "t/Top.antt"]);
    let out = work.antt(&["check", "top/src/Use.antt"]);
    let out = work.antt(&["check", "top/src/Use.antt"]);
    let out = work.antt(&["fmt", "--check", "low/src/Base.antt", "top/src/Use.antt"]);
    let out = work.antt(&["fmt", "--stdout", "low/src/Base.antt"]);
    let out = work.antt(&["nf", "top/src/Use.antt", "uses"]);
    let over = TEXTS[3];
    let own = format!("{file}: ");
    let printed = String::from_utf8(printed).expect("a text");
    let printed = String::from_utf8_lossy(&out.stderr).into_owned();
    let printed = String::from_utf8_lossy(&out.stderr);
    let printed = work.antt(&["print", "a.core.antt"]).stdout;
    let project = r#"{"name":"app","mounts":{"base":"../low"},"axioms":["low.Base.given"]}"#;
    let project = r#"{"name":"app","mounts":{"low":"../low"}}"#;
    let project = |low: &str| format!(r#"{{"name":"app","mounts":{{"low":"{low}"}}}}"#);
    let refused: Vec<bool> = statuses.iter().map(|s| *s == Some(1)).collect();
    let said = String::from_utf8_lossy(&out.stderr).into_owned();
    let said = String::from_utf8_lossy(&out.stderr).into_owned();
    let said = String::from_utf8_lossy(&out.stdout).into_owned();
    let said = String::from_utf8_lossy(&warm.stderr).into_owned();
    let said = summary_of(&unopened, base);
    let said = summary_of(&unopened, uses);
    let said = summary_of(&work.antt(&["check", "-j", "1", "."]), base);
    let said = |args: &[&str]| {
    let said = |out: &Output| -> Vec<String> {
    let shown = "Path (Dec P) (Prim.Axiom.lem {0} P h) (Prim.Axiom.lem {0} P h)";
    let status = |args: &[&str]| work.antt(args).status.code();
    let text = "axiom A : Type 1\n\naxiom pick {α} : (X : Type α) → X → X\n\nuses : A → A\nuses = λ a. (pick {1}) A a\n";
    let top = |ty: &str, body: &str| {
    let unopened = work.antt(&["check", "-j", "1", "."]);
    let uses = format!("{free}\nuses : Two\nuses = given\n");
    let wanted = (
    let without = PROJECT.replace(r#""low.Base.given","#, "");
    let work = Work::new("becomes");
    let work = Work::new("core");
    let work = Work::new("dir");
    let work = Work::new("file");
    let work = Work::new("fmt");
    let work = Work::new("follows");
    let work = Work::new("hole");
    let work = Work::new("inside");
    let work = Work::new("line");
    let work = Work::new("list");
    let work = Work::new("named");
    let work = Work::new("outside");
    let work = Work::new("path");
    let work = Work::new("taken-off");
    std::fs::create_dir(work.0.join("project/other")).expect("a folder");
    std::fs::remove_dir_all(work.0.join("cache")).expect("the cache goes");
    std::fs::remove_file(work.0.join("project/app/antt-project.json")).expect("removed");
    std::fs::rename(work.0.join("project/low"), work.0.join("low")).expect("moved");
    work.write(&[
    work.write(&[
    work.write(&[
    work.write(&[
    work.write(&[
    work.write(&[
    work.write(&[
    work.write(&[
    work.write(&[(
    work.write(&[(
    work.write(&[(
    work.write(&[("a.core.antt", text)]);
    work.write(&[("antt-project.json", &listing(r#""low.Base.given""#))]);
    work.write(&[("antt-project.json", &more)]);
    work.write(&[("antt-project.json", &without)]);
    work.write(&[("antt-project.json", PROJECT)]);
    work.write(&[("app/antt-project.json", &project("../app/in"))]);
    work.write(&[("app/src/Free.antt", &holed)]);
    work.write(&[("app/src/Free.antt", &uses)]);
    work.write(&[("app/src/Lib.antt", "")]);
    work.write(&[("app/src/Lib.antt", lib)]);
    work.write(&[("b.core.antt", &printed)]);
    work.write(&[("low/src/Base.antt", "pub data Two : Type 0 where\n  a : Two\n  b : Two\naxiom   pub given :   Two\npub proved : Two\nproved = a\n")]);
    work.write(&[("t/Top.antt", &top(shown, "λ _. decided P h"))]);
    work.write(&[(over.0, &over.1.replace("= given", "= Two"))]);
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `-j`, across two libraries; that the list follows what a check rests on; which axioms a check accepts; that `antt fmt` keeps an axiom; and a core file's
//! `axiom f : T` at the command line: the exit status, the lines after the summary, the report's fields; cold, warm and under
//! lines and print.
/// `antt fmt` leaves a formatted axiom as it is, and puts an unformatted one in that form.
/// `top` alone says over the cache what it says with none: in the run after the edit, and in the next two, in which modules are left unopened and
/// A check of the project says the same cold, warm, with no cache and under `-j`: exit 0, a count, and a line for each axiom by its whole name.
/// A core file: `antt check` lists its axioms, and passes if the flag names them all. `antt print` writes a text that checks and prints the same.
/// A definition becomes an axiom, and an axiom a definition or a hole, under users that hang on which it is: `simp (e, f)` in another module opens
/// A file is refused at the axiom that it declares, and at the first declaration that rests on another module's. A file that imports the axiom's module and
/// A file's check lists what the file declares and what it rests on. `Free` imports `low.Base` and does not use its axiom: it is accepted, and
/// A goal shows a built-in axiom by its path in a file that has no `use` line for it. That text reads back. What it states then rests on the axiom, cold and
/// A hole beside an axiom is refused as ever, exit 1, and the axioms are listed all the same. `antt nf` says that its answer rests on axioms.
/// A library counts in full if it lies in the project's folder as its path is written or on disk, however the project is named.
/// A module's summary line counts the axioms that the module declares itself, beside what is admitted: where it is elaborated, where its cached file is
/// An answer about a name counts that name's axioms and no other; a name of the file comes before a mount's key; and no listed axiom is called idle while a body has a hole.
/// An axiom is taken off the project file's list, and nothing else is edited. The next check elaborates nothing and writes nothing, and is refused in the words
/// edit a check from the cache says what a check with no cache says. (To the kernel's hashes some of these edits are nothing: an `abbrev`
/// Every file of the cache, with its bytes.
/// left unopened, and where that file is loaded. So does the line of a file that is checked by itself. A module that declares none has the line that it had.
/// no axiom, and a note names `low`'s. It is refused once that code rests on one. Each step says the same cold, warm and with no cache.
/// of a check with no cache. The flag accepts the axiom for one run. With the name back on the list the check passes again.
/// rests draws a warning, and a list of another form stops the run.
/// rests on nothing passes with no list. A library's own project file accepts nothing for a project that lists the library. A listed name on which nothing
/// stand as judged.
/// takes up an axiom, moves to another, and drops it; so does the proof of a private lemma behind it, and the type of a field. After each edit a check of
/// that becomes an axiom keeps its interface, and a hole that becomes one keeps its body's hash too. The row says which it is.)
/// the calls of an `abbrev f` and refuses an axiom `f`, `rw (e, f)` notes it, and an `unfolding f` line in its own module draws a note at an axiom alone. After each
/// The exit status, and the lines that tell of axioms.
/// The lines of `out` that refuse an axiom, or warn of one that the project file lists.
/// The project `app` mounts `low`, which lies outside its folder. A check of the whole project passes with no list while `app`'s own code rests on
/// the report has the axiom among those that the imports reach.
/// The summary line of `file`, after the file's name.
/// warm, and is refused where the axiom is not accepted.
/// What a library rests on follows the bodies below it. `top` cites an abstract lemma of `mid`, and reads nothing of it but its type. The lemma's proof
];
const PROJECT: &str = r#"{"name":"top","src":"top/src","mounts":{"low":"low"},"axioms":["low.Base.given","top.Use.own"]}"#;
const TEXTS: &[(&str, &str)] = &[
fn a_built_in_axiom_is_read_by_the_path_that_a_goal_shows() {
fn a_check_lists_every_axiom_whatever_it_opens() {
fn a_core_file_lists_its_axioms_and_its_print_reads_back() {
fn a_file_and_the_list() {
fn a_files_check_and_its_report() {
fn a_hole_is_still_refused_and_nf_says_what_it_rests_on() {
fn a_summary_line_counts_the_axioms_that_the_module_declares() {
fn an_axiom_that_is_taken_off_the_list_refuses_the_next_check_from_the_cache() {
fn an_outside_dependencys_axioms_count_by_use() {
fn answers_are_of_the_declaration_that_was_named() {
fn cached(work: &Work) -> std::collections::BTreeMap<PathBuf, Vec<u8>> {
fn fmt_keeps_an_axiom() {
fn refusals(out: &Output) -> Vec<String> {
fn summary_of(out: &Output, file: &str) -> String {
fn told(out: &Output) -> (Option<i32>, Vec<String>) {
fn what_a_library_rests_on_follows_the_bodies_below_it() {
fn what_hangs_on_an_axiom_follows_when_it_becomes_one_or_ceases_to_be() {
fn what_is_no_outside_dependency() {
impl Drop for Work {
impl Work {
mod common;
struct Work(PathBuf);
use std::path::PathBuf;
use std::process::{Command, Output};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
