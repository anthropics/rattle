






















                    "clean",
                    "elab_micros",
                    "elaborated_this_run",
                    "elaboration_from_cache",
                    "kernel_checked",
                    "kernel_micros",
                    "on_trust_elsewhere",
                    "origin",
                    "reused_declarations",
                    "{} module(s) whose elaboration came from the cache (--no-cache elaborates and checks them afresh)",
                    .to_string(),
                    common::remove_file(e.path()).expect("remove");
                    len("elaboration_from_cache")
                    o.remove(k);
                "1 native extension(s) enabled (--allow-native-ext, or the project file)"
                "from incr.Base use ℕ, ◌+◌, one, Point, origin\n\nopen origin use px, py\n\nabbrev pub taxi : ℕ\ntaxi = {body}\n"
                "{TRUSTED}0 of 1 imported module(s) whole, 1 of 2{OWN}"
                ),
                .collect();
                .filter_map(|(thing, named)| named.then_some(thing.as_str()))
                .map(|p| (std::fs::read(&p).expect("read"), p)),
                ] {
                assert!(says("type", name).contains(" → "), "{file} {name}");
                assert_eq!(says("nf", name), "λ n. package.q.M.z\n", "{file} {name}");
                false => note(&named),
                for k in [
                format!(
                format!("{items} kernel item(s) admitted on trust, from the cache"),
                if e.file_name().to_string_lossy().contains("Base.") {
                note(name)
                o.values_mut().for_each(strip);
                out.push(e.path());
                String::new()
                true => String::new(),
                }
                }
             abbrev origin : Point\norigin = record {{ px = {l}zero{r}; py = zero }}\n\n\
             open origin use px as ox\n\nabbrev z : ℕ\nz = {l}ox{r}\n"
             record Point : Type 0 where\n  px : {l}ℕ{r}\n  py : ℕ\n\n\
            "3 module(s) whose elaboration came from the cache (--no-cache elaborates and checks them afresh)"
            "data ℕ : Type 0 where\n  zero : ℕ\n  suc : {l}ℕ{r} → ℕ\n\n\
            "pub mod q\nmod Fake\nmod Low\nmod T\nmod U\n",
            "src/Blocks.antt: note: this print is for another file, or a place outside every `mod` block. Under the `mod … where` line or blocks around `{name}`, leave out their parameters, at the front and as arguments of the items declared there, and write a constructor at other parameters by its whole path, or it may be refused or mean another term.\n"
            "src/Top.antt: note: this answer rests on {} (`antt report` has more, under `trust`)\n",
            "top/antt-project.json",
            "top/src/Lib.antt",
            "top/src/U.antt",
            "use top.Fake as q\n\nt : Type 1\nt = Type 0\n",
            "{body}: {e}"
            "{body}: {e}"
            && !e.contains(OWN),
            && e.contains(", 1 module(s) in part (")
            && e.contains(": 0 of 1 imported module(s) whole, ")
            &["--no-cache", "--allow-native-ext", "nat"],
            &format!("{items} kernel item(s) admitted on trust, from the cache"),
            ("above", false),
            ("alsoInBlock", true),
            ("below", false),
            ("inBlock", true),
            (out, err)
            )),
            ),
            .1
            .all(checked)
            .all(checked)
            .any(|n| n.as_str().is_some_and(|s| s == "p" || s.ends_with(".p")))
            .args(args)
            .as_array()
            .as_array()
            .as_array()
            .collect::<Vec<_>>(),
            .current_dir(&self.dir)
            .env("ANTT_CACHE_DIR", &self.cache)
            .env_remove("ANTT_CACHE_DEBUG")
            .env_remove("XDG_RUNTIME_DIR")
            .envs(env.iter().copied())
            .expect("a list of names")
            .expect("antt runs");
            .expect("declarations")
            .expect("modules")
            .iter()
            .iter()
            .iter()
            .iter()
            .map(|l| l.iter().collect()),
            .output()
            // (in the first round there is no such folder yet)
            [false, true, false],
            ];
            _ => {}
            all.into_iter()
            assert!(!out.contains("note:"), "{cmd} {name}: {out}");
            assert!(says("nf", "q.M.D.below").contains(".e "), "{file}");
            assert!(says("print", "q.M.D").starts_with("data \"top."), "{file}");
            assert!(trusted(&warm.2) < trusted(&whole.2), "{name}: {}", warm.2);
            assert_eq!(c, 0, "{cmd} {flags:?}: {err}");
            assert_eq!(c, 0, "{cmd} {name}: {err}");
            assert_eq!(err, expected, "{cmd} {name}");
            assert_eq!(run(cmd, of), (answer.clone(), said), "{cmd} {flags:?}");
            assert_eq!(trust["clean"], named.is_empty(), "{flags:?}: {trust}");
            assert_eq!(Vec::from_iter(by_need), [true], "{name}: {}", warm.2);
            assert_eq!(warm.2, fresh.2, "{name}");
            auxiliary += d["auxiliary"].as_array().expect("a list").len();
            blocks += usize::from(d.get("block_parameters").is_some());
            body != "px + py",
            body == "px + py",
            continue;
            copy_dir(&p, &q);
            e.contains("; nothing from the cache (1 imported module(s) elaborated)"),
            e.contains(&format!(
            for e in std::fs::read_dir(folder).into_iter().flatten().flatten() {
            for name in ["q.M.v", "q.M.w", "q.M.x"] {
            format!(
            if e.file_name().to_string_lossy().ends_with(".decls.oantt") {
            let (c, out, err) = t.antt(&[&[cmd], flags, &["src/Top.antt"], name].concat());
            let (c, out, err) = t.antt(&[cmd, "--no-cache", "src/Blocks.antt", name]);
            let _ = std::fs::remove_dir_all(base);
            let expected = if in_a_block {
            let named: Vec<&str> = (things.iter().zip(names))
            let said = match named.is_empty() {
            let says = |cmd, name| t.antt(&[&[cmd, file, name], flags].concat()).1;
            let things = [
            let whole = t.antt(&["print", "--standalone", "src/Top.antt", name]);
            out.status.code().unwrap_or(-1),
            r#"{"name":"top","mounts":{"q":"../q"}}"#,
            serde_json::Value::Array(a) => a.iter_mut().for_each(strip),
            serde_json::Value::Object(o) => {
            std::fs::copy(&p, &q).expect("copy");
            String::from_utf8_lossy(&out.stderr).into_owned(),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            t.dir.join("src/Use.antt"),
            things.join("; ")
            }
            }
            }
            }
            } else {
            };
            };
        !e2.contains(OWN),
        "[needs a calm machine] {computes:?}, {checks:?}"
        "a damaged pack is an empty pack: nothing installed, nothing trusted\n{e2}"
        "Base's source was read again and its groups installed on trust: {base_m}"
        "from incr.Base use ℕ, one\n\nabbrev pub n : ℕ\nn = one\n",
        "from incr.Low use N, s, two\n\nthree : N\nthree = s two\n\npub four : N\nfour = s three\n";
        "the imports' trusted installs are counted in the summary\n{e}"
        "the pack is refused BY ITS DIGEST, not for some other reason\n{e2}"
        "use incr.Blocks\n".to_string(),
        "{base_m}"
        "{err}"
        "{e}"
        "{from_cache:?}"
        "{mid7}"
        "{said}"
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        (
        (
        (
        (
        (
        ("q/antt-project.json", r#"{"name":"q"}"#),
        ("q/src/Lib.antt", "pub mod M\n"),
        ("q/src/M.antt", n),
        ("src/Shapes.antt", "Outer"),
        ("src/Shapes.antt", "Vec"),
        ("src/Top.antt", "incr.Base.Point"),
        ("src/Top.antt", "incr.Base.ℕ"),
        ("top/src/Fake.antt", "pub mod M\n"),
        ("top/src/Fake/M.antt", its),
        ("top/src/Low.antt", low),
        ("top/src/q.antt", "pub mod M\n"),
        ("top/src/q/M.antt", its),
        ("top/src/T.antt", "use top.q\n\nt : Type 1\nt = Type 0\n"),
        (&["--allow-native-ext", "nat"], [true, true, true]),
        (&["--no-cache"], [false, false, false]),
        (&[], [true, false, true]),
        (&back, &nothing, &uses, false),
        (&far, &nothing, &uses, true),
        (&nothing, &back, &hides("incr.Blocks.above"), false),
        (&nothing, &back, &uses, false),
        (began.elapsed(), out)
        (code, doc, err)
        (doc["modules"].as_array_mut().expect("a list")).sort_by_key(|m| m["name"].to_string());
        (over_the_cache, by_need)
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
        );
        );
        .and_then(|rest| rest.split_once(' '))
        .args(["nf", "src/Top.antt", "p"])
        .as_array()
        .as_array()
        .current_dir(&t.dir)
        .env("ANTT_CACHE_DIR", &t.cache)
        .expect("a list");
        .expect("antt runs");
        .expect("Base among the modules");
        .expect("Mid");
        .expect("Top declares p");
        .expect("write");
        .filter(|m| m["origin"] == "loaded from the cache")
        .find(|d| d["name"] == "p")
        .find(|m| m["name"] == "incr.Base")
        .find(|m| m["name"] == "incr.Mid")
        .find(|p| p.file_name().is_some_and(|n| n == "incr.Top.decls.oantt"))
        .flat_map(|it| [(it, "--whole"), (it, "--proofs")])
        .iter()
        .iter()
        .iter()
        .map(|m| &m["name"]);
        .output()
        .split(' ')
        .stdout(full.expect("/dev/full"))
        .unwrap_or_else(|| panic!("a list of modules: {}", report["trust"]));
        .unwrap_or_else(|| panic!("Top's pack among {packs:?}"));
        .unwrap_or_else(|| panic!("{said}"));
        // (fills the cache, for the runs that read it)
        // (modules that do not import one another can come in another order)
        // (the file's records go, so that it is elaborated)
        // Base is elaborated afresh each time: its files are taken out of the cache
        // the numbers are `antt report`'s for the same flags and cache
        ] {
        ])
        all.retain(|p| p.extension().is_some_and(|it| it == "oantt"));
        all.sort();
        assert!(!err.contains("top level"), "{run}: {err}");
        assert!(by_need, "{module}");
        assert!(err.ends_with(&note("alsoInBlock")), "{run}: {err}");
        assert!(left_by_the_report == checked_files(), "{file}");
        assert!(t.cache.join("records/incr.Blocks.decls.oantt").exists());
        assert_eq!(
        assert_eq!(
        assert_eq!((c, out.as_str()), (0, fresh.1.as_str()), "{run}: {err}");
        assert_eq!((code, &over_the_cache), (its_code, &from_source), "{file}");
        assert_eq!((warm.0, &warm.1), (0, &fresh.1), "{name}: {}", warm.2);
        assert_eq!((warm.0, &warm.1), (fresh.0, &fresh.1), "{name}: {}", warm.2);
        assert_eq!((warm.0, &warm.1), (fresh.0, &fresh.1), "{name}: {}", warm.2);
        assert_eq!(c, 0, "{e}");
        assert_eq!(c, 0, "{e}");
        assert_eq!(code, 0, "{err}");
        assert_eq!(held.1, by_need, "{in_the_file}{in_the_import}{in_back}");
        assert_eq!(Vec::from_iter(by_need), [true], "{name}: {}", warm.2);
        base_m["kernel_checked"], false,
        base_m["origin"], "every declaration installed from the cache, not re-elaborated",
        cold["trust"]
        cold["trust"].get("elaboration_from_cache").is_none(),
        common::remove_file(pack).expect("a pack removed");
        common::write(
        common::write(file, text).expect("written");
        common::write(t.dir.join(format!("src/{file}.antt")), text).expect("written");
        common::write(t.dir.join(format!("src/{file}.antt")), text).expect("written");
        common::write(t.dir.join(format!("src/{module}.antt")), text).expect("written")
        computes < 2 * checks,
        copy_dir(&here.join("../../fixtures/surface/libraries/incr"), &dir);
        e.contains(TRUSTED)
        e.contains(TRUSTED) && e.contains(", 1 module(s) in part ("),
        e2.contains("no usable records") && e2.contains("no longer matches its digest"),
        for ((cmd, of), answer) in asked.iter().zip(&answers) {
        for (name, in_a_block) in [
        for d in doc["declarations"].as_array().expect("a list") {
        for e in (std::fs::read_dir(self.cache.join("records")).expect("packs")).flatten() {
        for flags in [&[][..], &["--no-cache"]] {
        for folder in [t.cache.clone(), t.cache.join("records")] {
        forget();
        forget();
        format!(
        format!(
        format!(
        from_cache.last(),
        from_cache[..from_cache.len() - 1]
        hides("incr.Back.b"),
        hides("incr.Defs.double"),
        if ["five", "six", "four", "incr.Low.two", "K.below", "none"].contains(&name) {
        if ["p", "g", "Path"].contains(&name) {
        if let Some(base) = self.dir.parent() {
        if p.is_dir() {
        let (_, _, err) = t.antt(&["type", "src/Blocks.antt", "below"]);
        let (c, _, e) = t.antt(&["check", "src/Top.antt"]);
        let (c, _, e) = t.antt(&["check", "src/Use.antt"]);
        let (c, out, err) = t.antt(&["type", "src/Blocks.antt", "alsoInBlock"]);
        let (code, out, err) = t.antt(&[cmd, "src/Up.antt", "g6000"]);
        let (code, out, err) = t.antt_env(args, &[("ANTT_CACHE_DEBUG", "1")]);
        let (code, over_the_cache, said) = report(&under("report", &[]));
        let (doc, by_need) = held(module, &[]);
        let (its_code, from_source, _) = report(&under("report", &["--no-cache"]));
        let all = std::fs::read_dir(&t.cache).expect("the cache").flatten();
        let base = std::env::temp_dir().join(format!("antt-on-trust-{tag}-{}", common::unique()));
        let before = err.split(" kernel item(s) admitted on trust").next();
        let began = std::time::Instant::now();
        let by_need = loads.map(|it| it.contains(" loaded whole: 0 modules, "));
        let by_need = loads.map(|it| it.contains(" loaded whole: 0 modules, "));
        let by_need = matches!(told[..], [once] if once.contains(" loaded whole: 0 modules, "));
        let cache = base.join("cache");
        let dir = base.join("incr");
        let file = format!("src/{module}.antt");
        let file = t.dir.join(file);
        let forget = || drop(std::fs::remove_file(&pack));
        let fresh = t.antt(&["nf", flag, "--no-cache", "src/Up.antt", name]);
        let fresh = t.antt(&["print", "--no-cache", file, name]);
        let fresh = t.antt(&["type", "--no-cache", "src/Top.antt", name]);
        let held = held("Blocks", &["--allow-holes"]);
        let here = Path::new(env!("CARGO_MANIFEST_DIR"));
        let items = len("on_trust") as u64 + trust["on_trust_elsewhere"].as_u64().expect("a count");
        let left_by_the_report = checked_files();
        let len = |list: &str| trust[list].as_array().map_or(0, Vec::len);
        let loads = warm.2.lines().filter(|it| it.contains(" all told: "));
        let loads = warm.2.lines().filter(|it| it.contains(" all told: "));
        let mut all = Vec::from_iter(all.map(|e| e.path()).chain(t.packs()));
        let mut doc: serde_json::Value = serde_json::from_str(&out).expect("JSON");
        let mut out = Vec::new();
        let name = e.file_name().to_string_lossy().into_owned();
        let number = before.and_then(|it| it.rsplit(' ').next()?.parse::<usize>().ok());
        let out = Command::new(common::antt_program())
        let p = e.path();
        let pack = t.cache.join(format!("records/incr.{module}.decls.oantt"));
        let q = to.join(e.file_name());
        let report: serde_json::Value = serde_json::from_str(&run("report", &[]).0).expect("JSON");
        let run = |cmd: &str, name: &[&str]| {
        let Some(module) = name.strip_suffix(".antt") else {
        let told = [("ANTT_CACHE_DEBUG", "1")];
        let told = Vec::from_iter(said.lines().filter(|line| line.contains(" all told: ")));
        let trust = &report["trust"];
        let under = |cmd, more: &[&'static str]| [&[cmd], flags, more, &[&*file]].concat();
        let warm = t.antt(&["type", "src/Top.antt", name]);
        let warm = t.antt_env(&["nf", flag, "src/Up.antt", name], &told);
        let warm = t.antt_env(&["print", file, name], &[("ANTT_CACHE_DEBUG", "1")]);
        list.as_array()
        loaded
        loads.all(|it| it.contains(" loaded whole: 0 modules, ")),
        match v {
        mid7["origin"], "every declaration installed from the cache, not re-elaborated",
        note(&[
        number.expect("a count")
        out
        report5["trust"]
        report5["trust"]["elaboration_from_cache"]
        report6["declarations"]
        report6["modules"]
        report6["trust"]
        report6["trust"].get("elaboration_from_cache").is_none(),
        report["trust"]
        report["trust"]
        report["trust"]["elaboration_from_cache"],
        report["trust"]["on_trust_elsewhere"].is_u64(),
        run("check", &[]);
        said,
        said.contains("src/Top.antt: note: this answer rests on "),
        self.antt_env(args, &[])
        serde_json::json!(["Prim.Derive", "incr.Opens"]),
        Some(&"incr.Top".into()),
        Some(loaded),
        std::fs::create_dir_all(&cache).expect("mkdir cache");
        std::fs::create_dir_all(file.parent().expect("a folder")).expect("made");
        std::fs::read_to_string(t.dir.join(format!("src/{module}.antt"))).expect("read")
        strip(&mut doc);
        t.antt(&["check", "--allow-holes", "."]);
        t.antt(&[&[cmd, "--no-cache", "src/Top.antt"], of].concat())
        t.antt(&under("check", &[]));
        t.dir.join("src/New.antt"),
        Tree { dir, cache }
        Vec::from_iter(
        write("Back", format!("{in_back}\npub b : Type 1\nb = ?\n"));
        write("Base", format!("{base}{in_the_import}"));
        write("Blocks", format!("{blocks}{in_the_file}"));
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else if warm.0 != 0 {
        } else {
        };
        };
    )
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    .expect("write");
    // (in the place of a module that nothing here uses)
    // (over an empty cache directory everything is elaborated, and the report is clean)
    // (the second round edits `taxi`, so that of Use's two groups only the `open` is unchanged)
    // a file elaborated afresh over imports that were loaded is not clean either
    // a reader that takes none of the answer still gets the note
    // A refused signature hides the path in its body: in the file, and in an import. `Back` leads back to the file.
    // a run's flags, and which of the three things its note names
    // an import elaborated this run with its groups installed from its records is named too
    // and says so: its declarations were installed from its pack (a comment was all that changed)
    // and the report marks the re-elaborated modules
    // and the session's `trust` names it among what was installed without a check
    // Base is read again (a comment more), its groups installed from its records; New is new
    // edit Base (Top's bottom import): its artifact is now stale, so it is re-elaborated — with
    // every group's text changes but the `open`'s
    // first run writes the records (nothing to install yet)
    // imports that are elaborated on threads
    // its own, brought, not brought, private, a type, derived, and none
    // its own, brought, reached and not named, not reached, a type, a field, derived, and none
    // its unchanged groups installed from its records, on trust
    // Mid edited: it and Top above it are elaborated, Base and Defs below it come from the cache
    // one byte of the body flipped: the pack's digest no longer holds
    // over an empty cache the run does all the work itself
    // second run: installed AND trusted
    // the report marks the declaration: reused, not kernel-checked
    // the report of `module`, and whether it was checked once, with its imports opened by need
    // warm twice: artifacts for the imports, records for every module and the file
    // was loaded for the imports: the report names those modules, this file's last
    // what was installed is also the cache's word for what the text elaborates to, and so is what
    // with the cache off nothing is taken from it, and the report says nothing of it
    ] {
    ] {
    ] {
    ];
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
    assert!(!e1.contains(OWN), "{e1}");
    assert!(!err.contains(says), "{err}");
    assert!(base_m["reused_declarations"].as_u64() > Some(0), "{base_m}");
    assert!(blocks > 0 && auxiliary > 0, "PREMISE: {blocks} {auxiliary}");
    assert!(decls.iter().all(|d| d["reused"] == false), "{decls:?}");
    assert!(e2.contains("1 declaration(s) admitted"), "{e2}");
    assert!(e2.contains(TRUSTED) && e2.contains(OWN), "{e2}");
    assert!(err.contains(says), "{err}");
    assert!(from_cache7.contains(&"incr.Mid".into()), "{from_cache7:?}");
    assert!(items.parse::<u64>().is_ok_and(|n| n > 0), "{said}");
    assert!(loaded.len() > 1, "Top's imports come from the cache");
    assert!(named(&report["trust"]["on_trust"]), "{}", report["trust"]);
    assert!(text.contains("g = double one"));
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!((c, out.as_str()), (0, "P f.@unfold-1 → N\n"), "{err}");
    assert_eq!(base_m["elaborated_this_run"], false, "{base_m}");
    assert_eq!(c, 0, "{e}");
    assert_eq!(c, 0, "{e}");
    assert_eq!(c, 0, "{e}");
    assert_eq!(c1, 0, "{e1}");
    assert_eq!(c1, 0, "{e1}");
    assert_eq!(c1, 0, "{e1}");
    assert_eq!(c2, 0, "{e2}");
    assert_eq!(c2, 0, "{e2}");
    assert_eq!(c2, 0, "{e2}");
    assert_eq!(cold["trust"]["clean"], true, "{}", cold["trust"]);
    assert_eq!(cr, 0, "{er}");
    assert_eq!(cr, 0, "{er}");
    assert_eq!(fresh.1, "ℕ → ℕ → ℕ\n");
    assert_eq!(out, six);
    assert_eq!(p["kernel_checked"], false, "{p}");
    assert_eq!(p["reused"], true, "{p}");
    assert_eq!(report5["elaborated_this_run"], true, "{out5}");
    assert_eq!(report5["trust"]["clean"], false, "{}", report5["trust"]);
    assert_eq!(report6["trust"]["clean"], true, "{}", report6["trust"]);
    assert_eq!(report6["trust"]["on_trust"], serde_json::json!([]));
    assert_eq!(report6["trust"]["on_trust_elsewhere"], 0);
    assert_eq!(report["trust"]["clean"], false, "{}", report["trust"]);
    assert_eq!(report["trust"]["clean"], false, "{}", report["trust"]);
    assert_eq!(six.matches('s').count(), 6, "{six}");
    assert_eq!(t.antt(&["check", "."]).0, 0);
    assert_eq!(t.antt(&["check", "."]).0, 0);
    assert_eq!(t.antt(&["check", "."]).0, 0);
    assert_eq!(t.antt(&["check", "."]).0, 0);
    assert_eq!(t.antt(&["check", "top"]).0, 0);
    assert_eq!(t.antt(&["nf", "src/Top.antt", "p", "--proofs"]).2, "");
    assert_eq!(timed("nf").1, "incr.Low.z\n");
    b = std::fs::read_to_string(&base).expect("Base.antt");
    b.push_str("-- again\n");
    b.push_str("\n-- an edit that changes no declaration\n");
    b.push_str("\n-- an edit that changes no declaration\n");
    b.push_str("\nabbrev pub origin : Point\norigin = record { px = one; py = two }\n");
    bytes[last] ^= 0xff;
    cache: PathBuf,
    common::write(
    common::write(&base, b).expect("write");
    common::write(&base, b).expect("write");
    common::write(&base, b).expect("write");
    common::write(&base, b).expect("write");
    common::write(&file, text("", "")).expect("written");
    common::write(&file, text("(", ")")).expect("written");
    common::write(&mid, format!("{text}\n-- a comment\n")).expect("Mid written");
    common::write(&mid, text.replace("g = double one", "g = suc one")).expect("written");
    common::write(&top, format!("{text}\n-- a comment\n")).expect("Top written");
    common::write(top, &bytes).expect("write pack");
    dir: PathBuf,
    fn antt(&self, args: &[&str]) -> (i32, String, String) {
    fn antt_env(&self, args: &[&str], env: &[(&str, &str)]) -> (i32, String, String) {
    fn drop(&mut self) {
    fn new(tag: &str) -> Tree {
    fn packs(&self) -> Vec<PathBuf> {
    fn strip(v: &mut serde_json::Value) {
    for (file, name) in [
    for (file, text) in [
    for (file, text) in [("Low", &*low), ("High", mid), ("Up", up), ("Lib", &root)] {
    for (file, text) in [("Low", &*low), ("Up", &up), ("Lib", "mod Low\nmod Up\n")] {
    for (flags, names) in runs {
    for (in_the_file, in_the_import, in_back, by_need) in [
    for (name, flag) in names
    for _ in 0..2 {
    for body in ["px + py", "px + py + one"] {
    for cmd in ["type", "nf"] {
    for e in (std::fs::read_dir(t.dir.join("src")).expect("src")).flatten() {
    for e in std::fs::read_dir(from).expect("read_dir").flatten() {
    for file in ["top/src/T.antt", "top/src/U.antt"] {
    for name in names.split(' ') {
    for pack in t.packs() {
    for run in ["cold", "warm"] {
    let (_, _, err) = t.antt(&["type", "--no-cache", "src/Blocks.antt", "one"]);
    let (_, out, err) = t.antt_env(&cold, &[("ANTT_CACHE_DEBUG", "1")]);
    let (_, out5, _) = t.antt(&["report", "src/Top.antt"]);
    let (_, out6, _) = t.antt(&["report", "--no-cache", "src/Top.antt"]);
    let (_, out7, _) = t.antt(&["report", "src/Top.antt"]);
    let (base, blocks, nothing) = (read("Base"), read("Blocks"), String::new());
    let (c, _, e) = t.antt(&["check", "src/Defs.antt"]);
    let (c, _, e) = t.antt(&["check", "src/New.antt"]);
    let (c, _, e) = t.antt(&["check", "src/Top.antt"]);
    let (c, out, err) = t.antt(&["type", "--no-cache", "src/Blocks.antt", "f"]);
    let (c1, _, e1) = t.antt(&["check", "src/Top.antt"]);
    let (c1, _, e1) = t.antt(&["check", "src/Top.antt"]);
    let (c1, cold, e1) = t.antt(&["report", "src/Opens.antt"]);
    let (c2, _, e2) = t.antt(&["check", "src/Top.antt"]);
    let (c2, _, e2) = t.antt_env(&["check", "src/Top.antt"], &[("ANTT_CACHE_DEBUG", "1")]);
    let (c2, out, e2) = t.antt(&["report", "src/Opens.antt"]);
    let (cr, out, er) = t.antt(&["report", "src/Top.antt"]);
    let (cr, out, er) = t.antt(&["report", "src/Top.antt"]);
    let (far, back, uses) = (
    let (items, _) = (said.strip_prefix("src/Top.antt: note: this answer rests on "))
    let (mut blocks, mut auxiliary) = (0, 0);
    let [checks, computes] = ["type", "nf"].map(|cmd| timed(cmd).0.min(timed(cmd).0));
    let answers = asked.map(|(cmd, of)| {
    let asked = [("nf", &["p", "--proofs"][..]), ("type", &["p"])];
    let base = t.dir.join("src/Base.antt");
    let base = t.dir.join("src/Base.antt");
    let base = t.dir.join("src/Base.antt");
    let base_m = modules
    let built_in = "Prim.Derive".into();
    let checked = |m: &serde_json::Value| m["kernel_checked"] == true;
    let checked_files = || {
    let cold = ["nf", "-j", "4", "src/Up.antt", "six"];
    let cold: serde_json::Value = serde_json::from_str(&cold).expect("report is JSON");
    let decls = report["declarations"].as_array().expect("declarations");
    let decls = report["declarations"].as_array().expect("declarations");
    let file = t.dir.join("src/Opens.antt");
    let fresh = t.antt(&["type", "--no-cache", "src/Blocks.antt", "alsoInBlock"]);
    let from_cache = report["trust"]["elaboration_from_cache"]
    let from_cache7 = report7["trust"]["elaboration_from_cache"]
    let full = std::fs::File::options().write(true).open("/dev/full");
    let held = |module: &str, flags: &[&str]| {
    let hides = |path: &str| format!("\nhides : no-such-name\nhides = {path}\n");
    let imports = (report["modules"].as_array().expect("modules").iter())
    let its = "use package.q.M as L\npub from top.Low use y as x\n\npub data D : Type 0 where\n  e : D → D\n\npub v : L.N → L.N\nv n = L.w\n\npub w : L.N → L.N\nw n = L.w\n";
    let last = bytes.len() - 1;
    let link = |i| format!("pub f{} : N\nf{0} = f{i}\n\n", i + 1);
    let loaded: Vec<&serde_json::Value> = [&built_in].into_iter().chain(imports).collect();
    let low = "use package.q.M as L\n\npub y : L.N → L.N\ny n = L.x\n";
    let low = format!("pub data N : Type 0 where\n  z y : N\n\npub f0 : N\nf0 = z\n\n{low}");
    let low = format!("{n}one : N\none = s z\n\npub two : N\nunfolding one\ntwo = s one\n");
    let low = String::from_iter((0..6000).map(link));
    let mid =
    let mid = t.dir.join("src/Mid.antt");
    let mid = t.dir.join("src/Mid.antt");
    let mid7 = (report7["modules"].as_array().expect("modules").iter())
    let modules = report["modules"].as_array().expect("modules");
    let mut b = std::fs::read_to_string(&base).expect("Base.antt");
    let mut b = std::fs::read_to_string(&base).expect("Base.antt");
    let mut b = std::fs::read_to_string(&base).expect("Base.antt");
    let mut bytes = std::fs::read(top).expect("read pack");
    let mut loads = err.lines().filter(|it| it.contains(" all told: "));
    let n = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\npub data D : Type 0 where\n  d : D\n\npub v : N\nv = z\n\npub w : N\nw = z\n\npub x : N\nx = z\n";
    let n = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\npub idle : N\nidle = z\n\npub B : Type 0\nB = N\n\npub data K : Type 0 where\n  k : B → K\n\n";
    let named = |i| format!("abbrev g{i} : N\ng{i} = f{i}\n\n");
    let named = |list: &serde_json::Value| {
    let names = "five six four incr.Low.two incr.Low.idle incr.High.three N K.below none";
    let names = "p g Path incr.Defs.idAt incr.Recs.taxi ℕ incr.Base.Point.px ℕ.below none Mid.g";
    let names = String::from_iter((0..=6000).map(|i| format!(", f{i}")));
    let note = |name: &str| {
    let note = |things: &[&str]| {
    let out = Command::new(common::antt_program())
    let p = decls
    let packs = t.packs();
    let read = |module: &str| {
    let report = |args: &[&str]| {
    let report5: serde_json::Value = serde_json::from_str(&out5).expect("report is JSON");
    let report6: serde_json::Value = serde_json::from_str(&out6).expect("report is JSON");
    let report7: serde_json::Value = serde_json::from_str(&out7).expect("report is JSON");
    let report: serde_json::Value = serde_json::from_str(&out).expect("report is JSON");
    let report: serde_json::Value = serde_json::from_str(&out).expect("report is JSON");
    let report: serde_json::Value = serde_json::from_str(&out).expect("report is JSON");
    let root = format!("mod Low\nmod High\nmod Up\n{root}");
    let root = std::fs::read_to_string(t.dir.join("src/Lib.antt")).expect("the root");
    let runs: [(&[&str], [bool; 3]); 4] = [
    let said = String::from_utf8_lossy(&out.stderr);
    let said = t.antt(&["nf", "src/Top.antt", "p", "--proofs"]).2;
    let says = "src/Blocks.antt: note: A name such as `x.@unfold-1` is the constant that an `unfold … in` stands for. No text can write that name";
    let six = t.antt(&["nf", "src/Up.antt", "six"]).1;
    let t = Tree::new("alone");
    let t = Tree::new("import");
    let t = Tree::new("made-name");
    let t = Tree::new("nf-by-need");
    let t = Tree::new("nf-chain");
    let t = Tree::new("open");
    let t = Tree::new("open");
    let t = Tree::new("print-by-need");
    let t = Tree::new("report-by-need");
    let t = Tree::new("rests-on");
    let t = Tree::new("tamper");
    let t = Tree::new("top-level");
    let t = Tree::new("trust");
    let t = Tree::new("two-readings");
    let t = Tree::new("type-by-need");
    let text = "data N : Type 0 where\n  z : N\n\ndata P : N → Type 0 where\n  p : P z\n\none : N\none = z\n\nf : P (unfold one in one) → N\nf x = z\n";
    let text = std::fs::read_to_string(&mid).expect("Mid");
    let text = std::fs::read_to_string(&mid).expect("Mid");
    let text = std::fs::read_to_string(&top).expect("Top");
    let text = |l: &str, r: &str| {
    let timed = |cmd| {
    let top = packs
    let top = t.dir.join("src/Top.antt");
    let trusted = |err: &str| {
    let up = "use incr.Base\nfrom incr.Low use N, K, s\nfrom incr.High use four\n\nfive : N\nfive = s four\n\nabbrev six : N\nsix = s five\n";
    let up = format!("from incr.Low use N{names}\n\n{up}");
    let up = String::from_iter((0..=6000).map(named));
    let write = |module: &str, text: String| {
    std::fs::create_dir_all(to).expect("mkdir");
    std::fs::remove_dir_all(&t.cache).expect("removed");
    std::fs::write(t.dir.join("src/Blocks.antt"), text).expect("written");
    write("Lib", read("Lib") + "pub mod Back\n");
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
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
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
//! and it says so. An unchanged declaration group installed from the cache's
//! record pack has its kernel items admitted on trust, and the summary and `antt report` say so;
//! under `--no-cache` nothing is taken; and a damaged pack installs nothing.
//! What a check takes from the cache it takes ON TRUST,
/// `antt report FILE` opens the imports by need, as `antt check FILE` does. It says what a run from source says, but for how things came in, and it leaves the files that the check leaves.
/// `antt type` and `antt nf` print for a place outside all blocks. Of a definition that stands in a `mod _` block with a parameter they say so, on stderr, since
/// A child or a qualifier is named like a mounted library, and only the path that is asked leads below either: the name is what the file's end reads, over the cache and without it.
/// An `open` has no declaration report, so no `"reused"` mark shows that it was installed: the
/// an `open` has no report, and is counted all the same; it is ON TRUST although it has
/// An IMPORT re-elaborated this run (its source changed): its unchanged groups
/// declarations, and `antt report` marks the module not kernel-checked.
/// file's own to take, an import's groups installed on trust alone make it "ON TRUST".
/// inside the block the print can be refused or mean another term. The answer stays alone on stdout. Over the cache the note is the
/// install from its records on trust too, and that is said: the importer's summary counts those
/// last line on stderr, on a cold run and on a warm one.
/// no kernel item.
/// No text can write the constant that an `unfold … in` stands for. `antt type` says so on stderr where its print shows one, as a goal does.
/// Over the cache `antt nf` loads what the file needs and the bodies to which the name leads, and prints what it prints with no cache.
/// Over the cache `antt print` of a data type or a record loads by need, by its own name or its whole path.
/// Over the cache `antt type` loads what the file and the type need, and prints what it prints with no cache.
/// session's own word does.
/// The bodies of a long chain of abstract definitions come one after another, and what was walked for one is not walked again.
/// The line's head goes by EVERYTHING that was taken: with no import loaded whole and nothing of the
/// What was taken is counted by the groups the session installed, not by the declarations' reports:
const OWN: &str = " declaration group(s) of this file";
const TRUSTED: &str = "; from the cache ON TRUST, neither elaborated nor checked again (--no-cache checks everything): ";
fn a_damaged_record_pack_installs_nothing() {
fn a_files_own_records_install_on_trust() {
fn a_name_with_two_readings_has_one_answer() {
fn a_report_opens_the_imports_by_need() {
fn an_import_re_elaborated_has_its_installed_groups_counted_and_marked() {
fn an_imports_groups_installed_on_trust_alone_are_said_to_be_on_trust() {
fn an_installed_open_is_elaboration_from_the_cache() {
fn an_open_installed_alone_is_not_nothing() {
fn copy_dir(from: &Path, to: &Path) {
fn nf_and_type_say_that_a_blocks_definition_is_printed_for_the_top_level() {
fn nf_and_type_say_what_their_answer_rests_on() {
fn nf_loads_by_need_and_prints_the_same() {
fn nf_walks_a_chain_of_bodies_once() {
fn the_print_of_a_type_loads_by_need() {
fn type_loads_by_need_and_prints_the_same() {
fn type_says_that_the_constant_of_an_unfold_cannot_be_written() {
impl Drop for Tree {
impl Tree {
mod common;
struct Tree {
use std::path::{Path, PathBuf};
use std::process::Command;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
