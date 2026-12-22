


















                    ": 1 declaration(s) admitted, 0 rejected, 0 with holes; not accepted: 1 imported module has errors (named above)"
                    .join(format!("antt-test-cache-{}", common::unique())),
                    .join(format!("antt-test-cache-{}", common::unique())),
                    .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
                    .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
                !said.contains("Internal") && !said.contains("part-way"),
                !said.contains("Internal") && !said.contains("part-way"),
                !said.contains("wrong") && !said.contains("refl.antt"),
                "ANTT_CACHE_DIR",
                "ANTT_CACHE_DIR",
                "{file} {args:?}: {stderr}"
                "{file} {args:?}:\n{}{}",
                "{file}, warm: {said}"
                "{file}, warm: {said}"
                "{file}: {said}"
                "{file}: {said}"
                "{said}"
                "{said}"
                "{when}, {what}: {said}"
                ),
                .arg(dir.join(file))
                .args(args)
                .env("ANTT_CACHE_DIR", dir.join("cache").join(file).join(cache))
                .expect("antt runs");
                .join(format!("antt-test-cache-{}", common::unique())),
                .join(format!("antt-test-cache-{}", common::unique())),
                .join(format!("antt-test-cache-{}", common::unique())),
                .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
                .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
                .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
                .output()
                // (a fresh, private artifact cache per command, under cargo's target tmp dir: the
                // (a fresh, private artifact cache per command, under cargo's target tmp dir: the
                // test neither reads another build's artifacts nor depends on which test ran first)
                // test neither reads another build's artifacts nor depends on which test ran first)
                last.contains(
                let _ = child.kill();
                option_env!("CARGO_TARGET_TMPDIR")
                option_env!("CARGO_TARGET_TMPDIR")
                panic!("antt {args:?} {what} had not ended after two minutes");
                said.contains("`T` is already a name of this module (a `mod` line declares a child module of that name)"),
                said.contains("module `p.Thm`: ") && said.contains(&format!("Thm.antt {is}")),
                says.split('⋯').all(|part| said.contains(part)),
                says.split('⋯').all(|part| said.contains(part)),
                String::from_utf8_lossy(&out.stderr)
                String::from_utf8_lossy(&out.stdout),
            "..",
            "../Z",
            "abbrev encode : Type 1\nencode = Type 0\n".to_string(),
            "abbrev f : Type 1\nf = Type 0\n".to_string(),
            "abbrev pub good : Type 1\ngood = Type 0\n\nabbrev later : Type 1\nlater = ?\n",
            "abbrev pub it : (A : Type 0) → (a : A) → Id A a a\nit A a = Id.refl\n",
            "abbrev pub wrong : Type 0\nwrong = Type 0\n",
            "antt-project.json",
            "antt-project.json",
            "ANTT_CACHE_DIR",
            "ANTT_CACHE_DIR",
            "ANTT_CACHE_DIR",
            "app/antt-project.json",
            "app/antt-project.json",
            "app/ByPath.antt",
            "app/Main.antt",
            "app/src/Main.antt",
            "base/A.antt",
            "base/antt-project.json",
            "base/src/Data/Flip.antt",
            "base/src/Data/Two.antt",
            "ext/Good.antt",
            "from base.A use good\n\nabbrev pub x : Type 1\nx = good\n",
            "from base.Data.Flip use flip\nfrom base.Data.Two use Two, tt\n\nabbrev pub x : Two\nx = flip tt\n",
            "from base.Data.Two use Two, ff, tt\n\nabbrev pub flip : Two → Two\nflip ff = tt\nflip tt = ff\n",
            "from Id.App use it\nfrom Id.Side use side\n\nabbrev pub over : (A : Type 0) → (a : A) → Id A a a\nover = it\n",
            "from R.b.M use x\n\nabbrev y : Type 1\ny = x\n",
            "in L: `T` is a symbolic link to a folder",
            "in L: `up` is a symbolic link to a folder",
            "is no regular file (a FIFO, a socket or a device)",
            "L.T.X",
            "L.up.L.up.Z.X",
            "L/T",
            "L/up",
            "module `Prim` has no `U` that can be named from here (`Prim` is the built-in prelude"
            "pub data Two : Type 0 where\n  ff tt : Two\n",
            "pub mod P\nrecord P : Type 1 where\n  encode : Type 0\n".to_string(),
            "src/App.antt",
            "src/Free/T/x.core.antt",
            "src/K/T/∂/c.antt",
            "src/M.antt",
            "src/M/P.antt",
            "src/Over.antt",
            "src/refl.antt",
            "Thm.antt",
            "use p.Z.X\nabbrev pub x : Type 1\nx = X.x\n",
            "x : Type 1\nx = Type 0\n".to_string(),
            "{args:?}: {}",
            "{counts}not accepted: 1 imported module has errors (named above)"
            "{file}"
            "{file}"
            "{said}"
            && said.contains(through),
            &["check", "--no-cache"][..],
            &["check", "-j", "2"][..],
            &["check"][..],
            &["check"][..],
            &fifo as Make,
            ("copies", &["check", "-j", "2"][..]),
            ("copies", &["check", "-j", "2"][..]),
            ("kept", &["check"][..]),
            ("kept", &["check"][..]),
            ("L/T.antt", "pub mod X\n"),
            ("L/up.antt", "pub mod L\n"),
            ("none", &["check", "--no-cache", "-j", "2"][..]),
            ("none", &["check", "--no-cache"][..]),
            (Some(0), Some("accepted".to_string())),
            (Some(1), Some("rejected:user".to_string())),
            )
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
            ..own(2, 0, 1)
            .and_then(|child| child.wait_with_output())
            .arg(dir.join("app/Main.antt"))
            .arg(dir.join(file))
            .arg(dir.join(file))
            .arg(dir.join(file))
            .arg(dir.join(what))
            .arg(path)
            .arg(what)
            .args(["check", "--no-cache", what])
            .args(["check", "."])
            .args(["check"])
            .args(["check"])
            .args(["check"])
            .args(args)
            .args(args)
            .args(args)
            .args(args)
            .args(args)
            .args(args)
            .collect();
            .current_dir(&dir)
            .current_dir(&dir)
            .current_dir(&dir)
            .current_dir(&dir)
            .current_dir(dir.join("p"))
            .env(
            .env(
            .env("ANTT_CACHE_DIR", dir.join("cache"))
            .env("ANTT_CACHE_DIR", dir.join("cache"))
            .env("ANTT_CACHE_DIR", dir.join("cache").join(file))
            .env("ANTT_CACHE_DIR", dir.join(cache))
            .env("ANTT_CACHE_DIR", dir.join(cache))
            .expect("antt runs")
            .expect("antt runs");
            .expect("antt runs");
            .expect("antt runs");
            .expect("antt runs");
            .expect("antt runs");
            .expect("antt runs");
            .expect("antt runs");
            .expect("antt runs");
            .expect("antt runs");
            .expect("antt runs");
            .expect(&said);
            .find(|d| d["name"].as_str().is_some_and(|name| name.ends_with('t')))
            .map(str::to_string)
            .or_else(|_| std::fs::remove_dir(&entry))
            .output()
            .output()
            .output()
            .output()
            .output()
            .output()
            .output()
            .output()
            .output()
            .spawn()
            .spawn()
            .stderr(std::process::Stdio::piped())
            .stderr(stderr)
            .stdin(std::process::Stdio::null())
            .stdout(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .unwrap();
            // (a fresh, private artifact cache per command, under cargo's target tmp dir: the
            // (a fresh, private artifact cache per command, under cargo's target tmp dir: the
            // (a fresh, private artifact cache per command, under cargo's target tmp dir: the
            // test neither reads another build's artifacts nor depends on which test ran first)
            // test neither reads another build's artifacts nor depends on which test ran first)
            // test neither reads another build's artifacts nor depends on which test ran first)
            assert!(
            assert!(
            assert!(
            assert!(
            assert!(
            assert!(
            assert!(
            assert!(
            assert_eq!(code, Some(0), "{when}, {what}: {said}");
            assert_eq!(code, Some(1), "{file} {args:?}: {stderr}");
            assert_eq!(code, Some(1), "{file}, warm: {said}");
            assert_eq!(code, Some(1), "{file}: {said}");
            assert_eq!(code, Some(1), "{when}, {what}: {said}");
            assert_eq!(out.status.code(), Some(0), "{said}");
            deps: 2,
            deps_loaded: 0,
            dir.join("src/Lib.antt"),
            format!("{root}pub mod Z\npub mod L\n"),
            if started.elapsed() > std::time::Duration::from_secs(120) {
            let (code, _, stderr) = antt(args, file);
            let (code, said) = run("shared", file);
            let (code, said) = run(&format!("cold-{n}-{}", files[0].len()), file);
            let (code, said) = run(what);
            let (code, said) = run(what);
            let last = stderr.lines().last().unwrap_or_default();
            let out = Command::new(common::antt_program())
            let said = format!(
            matches!(files[..], ["antt-project.json" | "./antt-project.json"]),
            noted.2
            option_env!("CARGO_TARGET_TMPDIR")
            option_env!("CARGO_TARGET_TMPDIR")
            option_env!("CARGO_TARGET_TMPDIR")
            out.status.code(),
            out.status.code(),
            out.status.code(),
            out.status.code(),
            out.status.code(),
            out.status.code(),
            out.status.code(),
            out.status.code(),
            panic!("one import: {said}")
            r#"{"name": "all", "mounts": {"app": "app", "base": "base"}}"#,
            r#"{"name": "app", "src": ".", "mounts": {"R.b": "../base"}}"#,
            r#"{"name": "app", "src": "app", "mounts": {"base": "base"}}"#,
            r#"{"name":"app","mounts":{"base":"../base"}}"#,
            r#"{"name":"base","mounts":{"loose":"../loose"}}"#,
            said + &String::from_utf8_lossy(&out.stderr),
            said + &String::from_utf8_lossy(&out.stderr),
            said + &String::from_utf8_lossy(&out.stderr),
            said.contains(not_read) && said.contains(&format!("`{name}` {is}")),
            std::thread::sleep(std::time::Duration::from_millis(20));
            stdout,
            String::from_utf8_lossy(&out.stderr).to_string(),
            String::from_utf8_lossy(&out.stderr).to_string(),
            String::from_utf8_lossy(&out.stderr).to_string(),
            String::from_utf8_lossy(&out.stdout).to_string(),
            String::from_utf8_lossy(&out.stdout).to_string(),
            String::from_utf8_lossy(&out.stdout).to_string(),
            String::from_utf8_lossy(&said).into_owned(),
            verdict(file),
            verdict(file),
            }
        !stderr.contains("module `c.A` (imported)"),
        "--allow-holes",
        "--no-cache",
        "A must not be its own import: {stderr}"
        "antt-project.json",
        "app/Through.antt",
        "B.antt",
        "check",
        "data W : Type 0 where\n  w : W\n",
        "from mid.M use x\n\nabbrev pub y : Type 1\ny = Type 0\n",
        "from Prim use U\nabbrev pub x : U\nx = u\n",
        "mid/antt-project.json",
        "pub data U : Type 0 where\n  u : U\n",
        "pub mod K\npub mod K1\npub mod K2\npub mod M\npub mod M1\npub mod M2\npub mod Free\n";
        "use c.A\nabbrev pub b : Type 1\nb = Type 0\n",
        "use c.B\nabbrev pub a : Type 1\na = Type 0\n",
        "{err}"
        "{err}\n{}",
        "{last}"
        "{last}"
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{stderr}"
        "{stdout}"
        "{stdout}"
        "{stdout}"
        "{stdout}"
        "{stdout}"
        "{stdout}"
        &["check", "--no-cache", "."][..],
        &["check", "--no-cache", "src/Main.antt"],
        &["info", "--no-cache", "src/Main.antt:1:8"],
        &["nf", "--no-cache", "src/Main.antt", "x"],
        &["report", "--no-cache", "src/Main.antt"],
        &["type", "--no-cache", "src/Main.antt", "x"],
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
        (".", "3 libraries checked together"),
        ("antt-project.json", r#"{"name":"Id"}"#),
        ("antt-project.json", r#"{"name":"p"}"#),
        ("antt-project.json", r#"{"name":"p"}"#.to_string()),
        ("app", "2 libraries checked together"),
        ("app/ByPath.antt", "1 declaration(s) admitted"),
        ("app/src/Bad.antt.off", "use loose.K\n"),
        ("base/antt-project.json", r#"{"name": "base", "src": "."}"#),
        ("base/antt-project.json", r#"{"name": "base"}"#),
        ("base/src", "1 library checked together"),
        ("base/src/M.antt", "abbrev pub x : Type 1\nx = Type 0\n"),
        ("empty", "src/Top.antt"),
        ("empty-2", "src/L.antt"),
        ("ext/Bad.antt", "abbrev bad : Type 0\nbad = Type 0\n"),
        ("ext/LL/T.antt", one),
        ("ext/Parent.antt", "pub mod T\n"),
        ("kept", "src/Top.antt"),
        ("loose/antt-project.json", r#"{"name":"loose"}"#),
        ("loose/src/K.antt", "abbrev k : Type 1\nk = Type 0\n"),
        ("loose/src/Lib.antt", "pub mod K\n"),
        ("notes", dangling, no_file),
        ("p/antt-project.json", r#"{"name":"p"}"#),
        ("p/src/L.antt", plain_l),
        ("p/src/Top.antt", ""),
        ("p/src/Z.antt", "pub mod X\npub mod D\n"),
        ("p/src/Z/D.antt", data_t),
        ("p/src/Z/X.antt", one),
        ("src/A.antt", "pub mod B\nfrom B use b1\n"),
        ("src/App.antt", "from lib.A.B use b1\n"),
        ("src/C.antt", c),
        ("src/Free.antt", types.to_string()),
        ("src/Free/T/empty/notes.txt", "no module here\n".to_string()),
        ("src/K.antt", format!("pub mod T\n{types}")),
        ("src/K/T.antt", "pub mod ∂\n".to_string()),
        ("src/K/T/∂.antt", "pub mod c\n".to_string()),
        ("src/K1.antt", "use p.K\nuse p.K.T.∂.c\n".to_string()),
        ("src/K2.antt", "use p.K.T.∂.c\nuse p.K\n".to_string()),
        ("src/Lib.antt", ""),
        ("src/Lib.antt", "pub mod C\npub mod Top\n"),
        ("src/Lib.antt", root.to_string()),
        ("src/M1.antt", "use p.M\nuse p.M.P\n".to_string()),
        ("src/M2.antt", "use p.M.P\nuse p.M\n".to_string()),
        ("src/Side.antt", "abbrev pub side : Type 1\nside = Type 0\n"),
        ("src/Top.antt", "use p.C\n"),
        ("Thm.antt", dangling, no_file),
        ("Thm.antt", folder, "is a folder"),
        ("Thm.antt", to_itself, no_file),
        (code, report["verdict"].as_str().map(str::to_string))
        (k, ["src/K.antt", "src/K1.antt", "src/K2.antt"]),
        (m, ["src/M.antt", "src/M1.antt", "src/M2.antt"]),
        (out.status.code(), last)
        (out.status.code(), said)
        (s.modules, s.loaded)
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
        )),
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
        .arg("check")
        .arg(&dir)
        .arg(dir.join("src/A.antt"))
        .args(["check", "A.antt"])
        .args(["check", "Main.antt"])
        .args(["check", "src/App/Hidden.antt"])
        .args(["check"])
        .current_dir(&src)
        .current_dir(basic())
        .current_dir(basic().join("src/App"))
        .env(
        .env(
        .env(
        .env("ANTT_CACHE_DIR", dir.join("bare"))
        .env("ANTT_CACHE_DIR", dir.join("cache/all"))
        .expect("antt runs");
        .expect("antt runs");
        .expect("antt runs");
        .expect("antt runs");
        .expect("antt runs");
        .output()
        .output()
        .output()
        .output()
        .output()
        .unwrap();
        // (at `x`, after its mark)
        // (by its real name it is imported as ever, link or no link beside it)
        // (one line of its own, with the file named from the working directory)
        // (standard output without a report's wall-clock figures)
        // (the first run fills the file's cache, the second reads it)
        // each over a cache of its own; then all over one cache, forward and backward
        ] {
        ] {
        accepted(line);
        antt(&format!("cache-{}", fresh.get()), &["check"], what)
        assert!(
        assert!(
        assert!(!plain.2.contains("antt ignores"), "{args:?}: {}", plain.2);
        assert!(!stderr.contains("not accepted"), "{file}: {stderr}");
        assert!(code == Some(0) && said.contains(words), "{what}: {said}");
        assert!(made.success());
        assert!(said.contains(shown), "{link}: {said}");
        assert!(said.contains(through), "{link}: {said}");
        assert_eq!(
        assert_eq!(
        assert_eq!((noted.0, &noted.1), (plain.0, &plain.1), "{args:?}");
        assert_eq!((noted.0, noted.1), (plain.0, plain.1));
        assert_eq!(code, Some(0), "{cache}, {what}: {said}");
        assert_eq!(code, Some(0), "{file}: {stderr}");
        assert_eq!(code, Some(0), "{said}");
        assert_eq!(code, Some(0), "{what}: {said}");
        assert_eq!(code, Some(1), "{link}: {said}");
        assert_eq!(code, Some(1), "{name}: {said}");
        assert_eq!(code, Some(2), "{link}: {said}");
        assert_eq!(code, Some(2), "{name}: {said}");
        assert_eq!(import["module"], "lib.A.B", "{said}");
        assert_eq!(import["names"], serde_json::json!(["b2"]), "{said}");
        assert_eq!(out.status.code(), Some(0), "{file}: {line}: {told}");
        assert_eq!(plain.0, Some(0), "{args:?}: {}", plain.2);
        assert_eq!(run("src/Top.antt").0, Some(0), "{link}");
        code == Some(1) && said.contains("mounted here, at `R.b`"),
        Command::new(common::antt_program())
        common::write(dir.join("antt-project.json"), project).unwrap();
        common::write(dir.join(file), format!("{header}{BELOW}")).unwrap();
        common::write(dir.join(file), format!("{header}{line}\n{BELOW}")).unwrap();
        common::write(dir.join(rel), text).unwrap();
        common::write(p, text).unwrap();
        common::write(p, text).unwrap();
        common::write(p, text).unwrap();
        common::write(p, text).unwrap();
        dir.join("app/src/Bad.antt"),
        dir.join("app/src/Bad.antt.off"),
        dir.join("src/A.antt"),
        dir.join("src/B.antt"),
        dir.join("src/Prim.antt"),
        dir.join("src/Prim/Sub.antt"),
        dir.join("src/UseIt.antt"),
        err.contains("B.antt: note: 1 note(s) or warning(s) in 1"),
        for (cache, args) in [
        for (n, file) in files.iter().enumerate() {
        for args in [
        for file in files.iter().chain(files.iter().rev()) {
        for what in ["", "src/Top.antt", ""] {
        for what in ["", "src/Top.antt"] {
        fresh.set(fresh.get() + 1);
        if name == "Thm.antt" {
        last.ends_with(&format!(
        last.ends_with(&format!("{counts}1 imported module has holes (see above)")),
        let (code, _, stderr) = antt(&["check"], file);
        let (code, said) = antt(cache, &["check"], what);
        let (code, said) = check(what);
        let (code, said) = run(".");
        let (code, said) = run(".");
        let (code, said) = run("linked", "src/L.antt");
        let (code, said) = run("src/Top.antt");
        let (code, said) = run("src/Top.antt");
        let (code, said) = run(what);
        let (code, stdout, stderr) = antt(&["report"], file);
        let (noted, plain) = (run(with, args, a.into()), run(without, args, b.into()));
        let (noted, plain) = (run(with, args, piped()), run(without, args, piped()));
        let [import] = &t["errors"][0]["imports"].as_array().expect(&said)[..] else {
        let args = &["report", "--no-cache", "src/Main.antt"][..];
        let child = link.strip_prefix("L/").unwrap();
        let entry = src.join(name);
        let files: Vec<_> = (noted.2.lines().filter_map(|l| l.strip_suffix(note))).collect();
        let last = stderr.lines().last().unwrap_or_default().to_string();
        let line = import["line"].as_str().expect(&said);
        let lines = ["Z", "L", "Top"].iter().chain(more);
        let lines: Vec<String> = lines.map(|m| format!("pub mod {m}\n")).collect();
        let made = Command::new("mkfifo").arg(p).status().expect("mkfifo runs");
        let mut child = Command::new(common::antt_program())
        let out = antt(&["check", "--no-cache", file]);
        let out = antt(&["report", "--no-cache", file]);
        let out = child.wait_with_output().expect("its output");
        let out = Command::new(common::antt_program())
        let out = Command::new(common::antt_program())
        let out = Command::new(common::antt_program())
        let out = Command::new(common::antt_program())
        let out = Command::new(common::antt_program())
        let out = Command::new(common::antt_program())
        let out = Command::new(common::antt_program())
        let out = Command::new(common::antt_program())
        let out = Command::new(common::antt_program())
        let p = dir.join(rel);
        let p = dir.join(rel);
        let p = dir.join(rel);
        let p = dir.join(rel);
        let piped = std::process::Stdio::piped;
        let report: serde_json::Value = serde_json::from_str(&said).expect(&said);
        let report: serde_json::Value = serde_json::from_str(&stdout).expect(&stderr);
        let s = lib_summary(&stderr, lib);
        let said = [out.stdout, out.stderr].concat();
        let said = String::from_utf8_lossy(&out.stderr).into_owned();
        let said = String::from_utf8_lossy(&out.stdout).to_string();
        let said = String::from_utf8_lossy(&out.stdout).to_string();
        let said = String::from_utf8_lossy(&out.stdout).to_string();
        let said = String::from_utf8_lossy(&out.stdout);
        let started = std::time::Instant::now();
        let stderr = String::from_utf8_lossy(&out.stderr);
        let stdout = String::from_utf8_lossy(&out.stdout);
        let stdout: Vec<_> = (stdout.lines().filter(|l| !l.contains("micros")))
        let t = (report["declarations"].as_array().unwrap().iter())
        let told = String::from_utf8_lossy(&out.stdout);
        lib_summary(&stderr, "app"),
        LibSummary {
        make(&src.join(name));
        module("L.antt", &format!("pub mod {child}\n{plain_l}"));
        module("L.antt", plain_l);
        module("Lib.antt", &lines.concat());
        module(beside.0, beside.1);
        out.status.code(),
        r#"{"name": "app", "src": "app", "mounts": {"base": "base", "mid": "mid"}}"#,
        r#"{"name": "mid", "src": ".", "mounts": {"base": "../base"}}"#,
        refused(line);
        said.contains("has no `step` that can be named from here: it is private to"),
        said.contains("library `b`: no module under ./b/src"),
        said.contains("library `b`: source root ./b/src does not exist"),
        said.contains("module `p.Out.Bad`: its file would be reached through")
        said.contains("src/A.antt: 1 declaration(s) admitted") && said.contains("7 module(s)"),
        said.contains(not_read) && said.contains("`Out` is a symbolic link to a folder"),
        Some(0),
        std::fs::create_dir_all(dir.join("src/L")).unwrap();
        std::fs::create_dir_all(dir.join("src/Z")).unwrap();
        std::fs::create_dir_all(dir.join(d)).unwrap();
        std::fs::create_dir_all(dir.join(d)).unwrap();
        std::fs::create_dir_all(dir.join(rel).parent().unwrap()).unwrap();
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::remove_file(&entry)
        std::fs::remove_file(dir.join("src/C/T.antt")).unwrap();
        std::fs::remove_file(src.join(beside.0)).unwrap();
        std::fs::remove_file(src.join(link)).unwrap();
        std::fs::write(
        std::fs::write(dir.join("src/C.antt"), c).unwrap();
        std::fs::write(dir.join("src/C.antt"), format!("{line}{c}")).unwrap();
        std::fs::write(dir.join("src/C/T.antt"), "abbrev f : Type 1\nf = Type 0\n").unwrap();
        std::fs::write(dir.join("src/L.antt"), types).unwrap();
        std::fs::write(dir.join("src/Z.antt"), "pub mod X\n").unwrap();
        std::fs::write(dir.join("src/Z/X.antt"), "abbrev x : Type 1\nx = Type 0\n").unwrap();
        std::fs::write(dir.join(file), text).unwrap();
        std::fs::write(dir.join(file), text).unwrap();
        std::fs::write(dir.join(file), text).unwrap();
        stdout.contains(
        stdout.contains("A.antt:1:5: Scope: module `c.B`: has errors"),
        stdout.contains("add \"loose\", with its folder, to \"mounts\""),
        stdout.contains("as module `Prim.Sub`, which is not a usable module name"),
        stdout.contains("B.antt:1:5: Scope: module `c.A`: import cycle: c.A → c.B → c.A"),
        stdout.contains("Prim.antt:1:1: NoModule: this file lies under library `p`'s `src/` as module `Prim`, which is not a usable module name"),
        String::from_utf8_lossy(&out.stderr),
        String::from_utf8_lossy(&out.stdout)
        String::from_utf8_lossy(&out.stdout),
        symlink(".", dir.join("src/Free/T/empty/here")).unwrap();
        symlink("..", dir.join("src/Free/T/again")).unwrap();
        symlink("..", dir.join("src/Free/T/up")).unwrap();
        symlink("../Z", dir.join("src/L/T")).unwrap();
        symlink(to, src.join(link)).unwrap();
        top("use p.Thm\n");
        top("use p.Z.X\nabbrev pub y : Type 1\ny = X.x\n");
        top(&format!("use p.{import}\n"));
        use std::os::unix::fs::symlink;
        while child.try_wait().expect("waited for").is_none() {
        }
        }
        }
        }
        }
        }
        }
        }
        },
        };
    #[cfg(unix)]
    )
    )
    )
    )
    )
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
    );
    );
    .current_dir(&dir)
    .expect("antt runs");
    .output()
    .unwrap();
    .unwrap();
    .unwrap();
    .unwrap();
    .unwrap();
    .unwrap();
    // (`⋯`: what stands between the kind and the words depends on how long the line is)
    // (and with the line no import reaches it)
    // (base: its root, `Data` and the two under it; loose: its root and `K`)
    // (given by its bare name from inside the root, too)
    // (seven: the root, `Z` and its two, `L`, `Top`, `A`)
    // (so the children that its `mod` lines declare stand under that place, not under its target's: for the library's
    // (the folder's check has every module for a root, and refuses that one)
    // (under a deadline: a run that waits for ever fails this test, and does not hang the gate)
    // `base` mounts `loose`, and `app` does not
    // `Prim` is the built-in prelude's name, open in every file: a library's `src/Prim.antt` (or
    // a link to a folder of modules, named like the data type, is no bar either: no `mod` line names it (a check of
    // a link to a folder of the library itself, below the top; one that leads back up
    // a link to a folder outside the root, with a module in it that is rejected
    // a link to a regular file is the module its place names, wherever it leads (its target imports
    // a module of this library, which only a module of this library can)
    // a two-file cycle through the file given: B's import of A is the cycle, A's import of B then
    // and from the library root with a relative path below it
    // anything below `src/Prim/`) could never be imported — `use Prim.…` reads the prelude —
    // check as for an import)
    // cwd = …/basic/src/App, argument relative: the project file is two directories UP from cwd
    // modules of base that it imports, which the run has elaborated once, for both libraries)
    // says B has errors; A is not read a second time as its own dependency
    // so it is refused at its top instead of checked silently, and an import that looked for a
    // the file
    // the folder beside a module is itself the link: `L` has no `mod` line for what is behind it, so that is no bar
    // the project, dependencies first: loose and base, then app (its root and 1 module, 1 declaration, over the 2
    // the root's header: `Z`, `L`, `Top`, and these
    // the whole library refuses the link itself: the test below)
    // to a data type `T` of `L`, over the cache of a run before the link came and over an empty one
    // user module of that name is told why it found the prelude
    // what leads to no file, whatever its name; what is named like a module and is no file
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ]))
    accepted("at first");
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
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(!said.contains("A.antt:5"), "{said}");
    assert!(at("B.antt:3") < at("A.antt:9"), "{said}");
    assert!(code == Some(1) && said.contains(through), "{said}");
    assert!(err.contains("1 declaration(s) admitted"), "{err}");
    assert!(said.contains("(in `open_level`)"), "{said}");
    assert!(said.contains("1 rejected"), "{said}");
    assert_eq!(
    assert_eq!(
    assert_eq!((cold("base"), cold("loose")), ((4, 0), (2, 0)), "{stderr}");
    assert_eq!(antt("kept", &["check"], "src/Top.antt").0, Some(0));
    assert_eq!(bare.status.code(), Some(0), "{bare:?}");
    assert_eq!(code, Some(0), "{last}");
    assert_eq!(code, Some(0), "{said}");
    assert_eq!(code, Some(0), "{said}");
    assert_eq!(code, Some(0), "{stdout}\n{stderr}");
    assert_eq!(code, Some(0), "{stdout}\n{stderr}");
    assert_eq!(code, Some(1));
    assert_eq!(code, Some(1), "{last}");
    assert_eq!(code, Some(1), "{said}");
    assert_eq!(code, Some(1), "{stdout}");
    assert_eq!(code, Some(2), "{said}");
    assert_eq!(code, Some(2), "{said}");
    assert_eq!(code, Some(2), "{said}");
    assert_eq!(code, Some(2), "{stdout}");
    assert_eq!(code, Some(2), "{stdout}");
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(run(".").0, Some(0));
    assert_eq!(run("src/A.antt").0, Some(0));
    assert_eq!(run("src/Top.antt").0, Some(0));
    common::lay_project(&dir, project);
    common::lay_tree(&dir.join("app/src"));
    common::scratch_project(&dir);
    common::write(
    common::write(
    common::write(
    common::write(
    common::write(
    common::write(dir.join("A.antt"), noted).expect("a module");
    common::write(dir.join("a/Lib.antt"), "x : Type 0\nx = nowhere\n").unwrap();
    common::write(dir.join("antt-project.json"), project).unwrap();
    common::write(dir.join("antt-project.json"), r#"{"name":"c"}"#).unwrap();
    common::write(dir.join("antt-project.json"), r#"{"name":"p"}"#).unwrap();
    common::write(dir.join("app/ByName.antt"), "from base.M use x\n").unwrap();
    common::write(dir.join("B.antt"), text).expect("a module");
    common::write(dir.join("b/antt-project.json"), b).unwrap();
    common::write(dir.join("src/A.antt"), "pub mod B\n").unwrap();
    common::write(dir.join("src/A/B.antt"), b).unwrap();
    common::write(dir.join("src/Lib.antt"), "pub mod A\npub mod App\n").unwrap();
    common::write(dir.join("src/Main.antt"), "abbrev x : Type 1\nx = Type 0\n").unwrap();
    const BELOW: &str = "abbrev pub t : Type 1\nt = b2\n";
    for (cache, what) in [
    for (file, header) in [
    for (file, text) in [
    for (file, text) in [
    for (file, text) in [
    for (link, to, beside, import, shown) in [
    for (name, make, is) in [
    for (rel, text) in [
    for (rel, text) in [
    for (rel, text) in [
    for (rel, text) in [
    for (says, files) in [
    for (what, words) in [
    for args in [
    for d in ["p/src/Z", "p/src/L", "ext/LL"] {
    for d in ["src/K/T/∂", "src/M", "src/Free/T/empty"] {
    for file in ["src/App.antt", "src/Over.antt"] {
    for file in files {
    for file in files {
    for line in ["mod T\n", "pub mod T\n"] {
    for what in ["src/Top.antt", "src/A.antt", "src/A/T.antt", "."] {
    if let (Ok(a), Ok(b)) = (full(), full()) {
    let (code, last) = closing(&["check", "--no-cache", "--allow-holes"]);
    let (code, last) = closing(&["check", "--no-cache"]);
    let (code, said) = check("app/ByName.antt");
    let (code, said) = check();
    let (code, said) = check();
    let (code, said) = run(".");
    let (code, said) = run(".");
    let (code, said) = run("free", "src/Free.antt");
    let (code, said) = run("src/Top.antt");
    let (code, said) = run("src/Top.antt");
    let (code, stdout) = run("src/Prim.antt");
    let (code, stdout) = run("src/Prim/Sub.antt");
    let (code, stdout) = run("src/UseIt.antt");
    let (code, stdout, _) = antt(&["check"], dir.join("app/src/Bad.antt"));
    let (code, stdout, stderr) = antt(&["check"], dir.join("app"));
    let (code, stdout, stderr) = antt(&["check"], dir.join("app/src/Main.antt"));
    let (stdout, stderr) = (
    let [said, err] = [&out.stdout, &out.stderr].map(|it| String::from_utf8_lossy(it));
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let accepted = |when: &str| {
    let antt = |args: &[&str], file: &str| {
    let antt = |args: &[&str], path: std::path::PathBuf| {
    let antt = |args: &[&str]| {
    let antt = |cache: &str, args: &[&str], what: &str| {
    let at = |place: &str| said.find(place).unwrap_or_else(|| panic!("{said}"));
    let b = "abbrev pub b1 : Type 1\nb1 = Type 0\nabbrev pub b2 : Type 1\nb2 = Type 0\n";
    let b = r#"{ "name": "b" }"#;
    let bare = Command::new(common::antt_program())
    let broken = format!("{sound}\nabbrev bad : Two\nbad = Two\n");
    let c = "data U : Type 0 where\n  u : U\ndata T : Type 0 where\n  c : (f : U) → T\n";
    let check = |what: &str| {
    let check = || {
    let closing = |args: &[&str]| {
    let cold = |lib| {
    let counts = ": 1 declaration(s) admitted, 0 rejected, 0 with holes; ";
    let dangling: Make = &|p| symlink("nowhere", p).unwrap();
    let data_t = "data T : Type 0 where\n  c : T\n";
    let dir = std::env::temp_dir().join(format!("antt-advised-import-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-cycle-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-deps-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-first-{}", common::unique()));
    let dir = std::env::temp_dir().join(format!("antt-idle-mention-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-import-errors-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-import-holes-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-links-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-mislaid-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-mounted-{}", common::unique()));
    let dir = std::env::temp_dir().join(format!("antt-one-name-warm-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-one-name-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-prim-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-unread-key-{}", std::process::id()));
    let err = String::from_utf8_lossy(&out.stderr);
    let fifo = |p: &std::path::Path| {
    let files = ["app/Direct.antt", "app/Through.antt", "app/Sibling.antt"];
    let folder: Make = &|p| std::fs::create_dir(p).unwrap();
    let fresh = std::cell::Cell::new(0);
    let full = || std::fs::OpenOptions::new().write(true).open("/dev/full");
    let k = "K.antt:4:6: Scope: ⋯`T` is already a name of this module (a `mod` line declares a child module of that name)";
    let m = "Scope: ⋯`P` is already a name of this module (a `mod` line declares a child module of that name)";
    let module = |file: &str, text: &str| std::fs::write(src.join(file), text).unwrap();
    let no_file = "is a symbolic link that leads to no file";
    let not_read = "a source root that holds a symbolic link to anything but a file, or something named like a module that is no file, is not read";
    let note = ": note: antt ignores the key \"comment\", the key \"mount\" (mistyped?). It reads only \"name\", \"src\", \"mounts\", \"native-extensions\", \"axioms\", \"edition\"";
    let noted = "abbrev pub u : Type 1\nu = Type 0\n\npub v : Type 1\nunfolding u\nv = u\n\nbad : u\nbad = u\n\nabbrev open_level : Type _\nopen_level = ?\n";
    let one = "abbrev pub x : Type 1\nx = Type 0\n";
    let out = (Command::new(common::antt_program()).args([
    let out = Command::new(common::antt_program())
    let out = Command::new(common::antt_program())
    let out = Command::new(common::antt_program())
    let out = Command::new(common::antt_program())
    let plain_l = "l : Type 1\nl = Type 0\n";
    let project = r#"{ "name": "a", "src": "a", "mounts": { "b": "b" } }"#;
    let project = r#"{ "name": "lib" }"#;
    let refused = |when: &str| {
    let root =
    let root_with = |more: &[&str]| {
    let run = |cache: &str, file: &str| {
    let run = |file: &str| {
    let run = |project: &str, args: &[&str], stderr: std::process::Stdio| {
    let run = |what: &str| {
    let run = |what: &str| {
    let said = String::from_utf8_lossy(&out.stdout);
    let sound = "pub data Two : Type 0 where\n  ff tt : Two\n\nabbrev pub good : Two\ngood = tt\n";
    let src = dir.join("p/src");
    let text = "from scratch.A use v\n\nwrong : v\nwrong = v\n";
    let through = "a symbolic link: no folder of modules is a link";
    let to_itself: Make = &|p| symlink(p.file_name().unwrap(), p).unwrap();
    let top = |text: &str| module("Top.antt", text);
    let types = "data U : Type 0 where\n  u : U\ndata T : Type 0 where\n  c : (f : U) → T\n";
    let user = |of: &str| format!("from {of} use Two, good\n\nabbrev pub x : Two\nx = good\n");
    let verdict = |file: &str| {
    let with = r#"{"comment":"x","name":"app","mount":{}}"#;
    let without = r#"{"name":"app"}"#;
    let write = |rel: &str, text: &str| {
    module("A/T.antt", one);
    module("L.antt", "pub mod T\n");
    module("L.antt", data_t);
    module("L.antt", plain_l);
    module("Out.antt", "pub mod Bad\n");
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/surface/libraries/basic")
    root_with(&["A"]);
    root_with(&["Out"]);
    root_with(&["Thm"]);
    root_with(&[]);
    root_with(&[]);
    std::fs::create_dir(src.join("A")).unwrap();
    std::fs::create_dir_all(&dir).expect("a folder");
    std::fs::create_dir_all(dir.join("a")).unwrap();
    std::fs::create_dir_all(dir.join("b/src")).unwrap();
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::create_dir_all(dir.join("src/A")).unwrap();
    std::fs::create_dir_all(dir.join("src/C")).unwrap();
    std::fs::create_dir_all(dir.join("src/Prim")).unwrap();
    std::fs::remove_dir(src.join("L")).unwrap();
    std::fs::remove_dir_all(dir).expect("removed");
    std::fs::remove_file(src.join("A.antt")).unwrap();
    std::fs::remove_file(src.join("L")).unwrap();
    std::fs::remove_file(src.join("Out")).unwrap();
    std::fs::remove_file(src.join("Out.antt")).unwrap();
    std::fs::rename(
    symlink("../../ext", src.join("Out")).unwrap();
    symlink("../../ext/Good.antt", src.join("A.antt")).unwrap();
    symlink("../../ext/LL", src.join("L")).unwrap();
    symlink("../../ext/Parent.antt", src.join("A.antt")).unwrap();
    top("use p.A.T\npub y : Type 1\ny = T.x\n");
    top("use p.A\nabbrev pub y : Type 1\ny = A.x\n");
    top("use p.L.T\n");
    top("use p.L\n");
    top("use p.Out.Bad\n");
    type Make<'a> = &'a dyn Fn(&std::path::Path);
    use std::os::unix::fs::symlink;
    write(
    write(
    write(
    write("app/Direct.antt", &user("base.A"));
    write("app/Own.antt", &broken);
    write("app/Own.antt", sound);
    write("app/Sibling.antt", &user("app.Own"));
    write("base/A.antt", &broken);
    write("base/A.antt", sound);
    write("base/antt-project.json", r#"{"name": "base", "src": "."}"#);
    write("mid/M.antt", &user("base.A"));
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
#[cfg(unix)]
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
//! imports through the project file ABOVE it — found from a relative path and a working directory
//! inside the library, not only from absolute paths — reports imported modules' own errors in
//! system and the built binary, which the in-process tests (`antt-elab`'s `tests/modules.rs`) do not.
//! The command line over a library (docs/packaging.md §2.2): `antt check` resolves a file's
//! their files, and exits 1 when an import cycle passes through the file it was given. These go through the real file
/// `antt check FILE` and `antt report FILE` exit 1 when a module that the file imports has a
/// `antt check` on the dependent's project directory checks both libraries the file lists, the
/// `App`'s `Id.refl` is that type's constructor, written behind its type's name; the module `Id.refl` has a declaration that is
/// A dotted name that looks like a module's path and is none. The library is spelled like a type of the prelude, `Id`, so
/// A hole in a dependency's module that the file does not use. Without `--allow-holes` the module
/// A key of the project file that antt does not read (`"mount"` for `"mounts"`) is ignored, and a check of
/// a library is not reported accepted while a module that an import could name goes unchecked, no
/// A library whose source root is missing or empty makes `antt check` exit 2, even beside another library's refusal.
/// A library with a declared dependency on another (docs/packaging.md §2.2), through the binary:
/// A module's file stands at its real place under its source root (docs/packaging.md §2.2). What only
/// An import that a refusal advises is listed in the report with the module's whole path, as the session names it, whatever the file's own line writes: the whole path, or a path
/// and standard output are those of the same project file without such keys. A standard error that
/// cannot be written does not stop `report`.
/// declaration gone, both exit 0.
/// declare a data type `T`, and one whose header says `mod P` cannot declare a record `P`. So no
/// dependent's summary counting its own modules and saying how many of the dependency's it
/// elaborated; `antt check FILE` on the dependent's file resolves the prefixed import; and an
/// file has any number of names, and nothing waits on a FIFO. A link to a regular file is the module
/// has errors and the file is not accepted. With it `antt check` exits 0, and the closing line
/// import of a project library the dependent does not declare is refused with the remedy.
/// its own place names, for the library's check, for a check by its path and for an import. (The headers are
/// looks like part of the library is refused aloud, by a check of the library and by an import alike: a
/// module stands under a data type's name, where the names that antt makes for the type stand (`K.T.ap_c`). The
/// names it: here it holds other files and a core text (`x.core.antt` is no module of a library). The headers are
/// One name, one thing, on the real file system. A module whose header says `mod T` cannot also
/// one, and with the imports checked side by side.
/// over the cache that the other order has filled. A folder named like the data type is no bar while no `mod` line
/// Project files that each declare one library. `app` mounts `base` at `R.b`, so its texts write that path and cannot write `base`. A library with an empty root mounts both, for one run over them.
/// refused. The file is accepted, and so is a file above it, and nothing is said of `Id.refl`: filling a cache, over it, without
/// rejected declaration, although the file does not use that declaration. The module may be of
/// run once its header declares a child module named like one of its data types, and accepted again once
/// speaks of the import's hole after the file's own "0 with holes".
/// symbolic link that leads to anything but a file, and whatever is named `Thm.antt` and is no file. So
/// that begins with the file's own child. antt's line is admitted where it is pasted.
/// That rule takes nothing from the cache: a module that was checked, accepted and cached is refused by the next, warm,
/// the cache cold, warm or off. The closing line says so after the file's own counts. With the
/// the directory, and check, report, nf, type and info of a file, say so once on standard error. Exit status
/// the file's own library or of a dependency, imported directly or through another module, and
/// the line is gone.
/// verdict and the sentence are the same whichever file imports the two in whichever order, over an empty cache and
/// what is tested, so they are written by hand.
/// written by hand. Each import has every `mod` line that it could ask for, so that the link alone is in its way.)
fn a_child_module_declared_beside_a_cached_modules_data_type_is_seen_by_a_warm_run() {
fn a_cycle_through_the_checked_file_is_located() {
fn a_dependency_between_libraries_through_the_command_line() {
fn a_library_file_named_prim_is_refused_as_a_module() {
fn a_library_that_cannot_be_checked_at_all_is_exit_2() {
fn a_mention_that_is_none_says_nothing_against_the_file() {
fn a_project_file_mounts_another_project_at_a_path() {
fn a_project_files_key_that_antt_does_not_read_is_ignored_aloud() {
fn a_type_named_like_a_child_module_has_one_verdict_whatever_the_order_and_the_cache() {
fn an_advised_import_names_the_module_whole() {
fn an_import_with_errors_fails_the_file_whichever_library_it_is_of() {
fn an_imports_hole_is_on_the_closing_line() {
fn basic() -> PathBuf {
fn check_finds_the_project_file_from_inside_the_library() {
fn the_named_files_lines_come_first() {
fn what_only_looks_like_part_of_a_library_is_refused_aloud() {
mod common;
use common::{LibSummary, lib_summary, own};
use std::path::PathBuf;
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
