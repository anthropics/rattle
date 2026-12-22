




















































                    "block_parameters",
                    "clean",
                    "counters",
                    "elaborated_this_run",
                    "elaboration_from_cache",
                    "kernel_checked",
                    "on_trust",
                    "on_trust_elsewhere",
                    "origin",
                    "reused",
                    "reused_declarations",
                    .is_some_and(|n| n.to_string_lossy() == format!("t.{module}.oantt"))
                    // (no record holds it)
                    // (not a record pack, nor a record of what was judged, which a check of a directory makes)
                    by_module[2] += 1;
                    by_module[3] += of[0];
                    by_module[4] += of[1];
                    let (p, q) = (x.get(k).unwrap_or(&null), y.get(k).unwrap_or(&null));
                    let null = serde_json::Value::Null;
                    o.remove(k);
                    out.push((p.clone(), std::fs::read(&p).expect("read")));
                    todo.push(p);
                    walk(p, q, &format!("{at}.{k}"), out);
                    walk(p, q, &format!("{at}[{i}]"), out);
                    || (d == self.cache && p.to_string_lossy().ends_with(".oantt"))
                 g : (a b : T) → Eq a b\ng a b = ?\n\n{below}"
                "--@ holes []\n".to_string()
                "." => text(&warm).0.contains("note: `idle` is an `abbrev`"),
                "{header}\ndata T : Type 0 where\n  l : T\n\nabbrev Eq : T → T → Type 0\nEq a b = (i : 𝕀) → T [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
                "{name}, step {step}: {}",
                "{target}"
                && !err.contains(" 2 of 2 imported module(s)"),
                && !err.contains("bug in antt")
                && !out.contains("internal"),
                && err.contains(" 1 of 2 imported module(s)") == (args[1] != ".")
                .all(|said| !said.contains(" stands for ") && !said.contains(" waits for ")),
                .expect("a line")
                .iter()
                .iter()
                .position(|&b| b == b'\n')
                ] {
                _ => text(&warm).1.contains("note: 1 note(s) or warning(s) in 1"),
                false => {
                for (i, (p, q)) in x.iter().zip(y).enumerate() {
                for k in [
                for k in x.keys().chain(y.keys().filter(|k| !x.contains_key(*k))) {
                if p.is_dir() {
                let p = e.path();
                line.to_string()
                o.values_mut().for_each(strip);
                p.file_name()
                sans_summaries(&text(&from_source).1),
                sans_summaries(&text(&warm).1),
                serde_json::json!(["t.Base.plus-zero"])
                serde_json::json!(["t.Base.plus-zero"])
                text(&from_source).0
                text(&from_source).0.contains(word),
                true => (by_module[0], by_module[1]) = (by_module[0] + 1, by_module[1] + of[0]),
                v["declarations"][0]["depends_on_holes"],
                v["trust"]["assumed"],
                {
                || l.contains("; 1 unchanged, loaded from the cache"))
                }
                }
                }
                }
                }
                } else if !artifacts
             abbrev pub Same : Type 0\nSame = Id ℕ (suc (suc zero)) (suc (suc zero))\n"
             p = let x : ℕ = unfold shut in (let y : shut = zero in y) in let q : Path ℕ x x = cc in (zero, ?)\n"
             pub data T : Type 0 where\n  l : T\n\nabbrev pub Eq : T → T → Type 0\nEq a b = a ≡ b\n\n\
             pub record R : Type 1 where\n  pub ◌≡◌ : T → T → Type 0\n\nabbrev pub r : R\nr = record {{ ◌≡◌ = λ a b. T }}\n"
             {more}g : (a b : T) → Eq a b\ng a b = ?\n"
            !out.contains("NotStructural")
            !out.contains(words) && !err.contains(words),
            !text(&warm).1.contains("not cacheable"),
            "",
            "",
            "(unfolded: Path T a b)",
            "--@ imports-written Nowhere\n".to_string()
            "abbrev pub Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n",
            "Base",
            "below",
            "C",
            "data B : Type 0 where\n  t : B\n  f : B\n\nabbrev idle : Type 1\nidle = Type 0\n\nB-isSet : IsSet B\nunfolding idle\nB-isSet = hlevel\n\n{BASE}"
            "from t.A use N, z\n\npub h : N\nh = ?\n\npub idle : N\nidle = z\n",
            "from t.A use N\nfrom t.H use idle\n\npub c : N\nc = idle\n",
            "from t.A use N\nfrom t.K use k\n\npub up : N\nup = k\n",
            "from t.Base use Path\n\ndata T : Type 0 where\n  l : T\n\nabbrev Eq : T → T → Type 0\nEq a b = Path T a b\n\n\
            "from t.Base use ℕ, zero, suc\n\nshut : Type 0\nshut = {shut}\n\np : ℕ × ℕ\n\
            "H",
            "infix 4 ◌≡◌\nabbrev pub ◌≡◌ {{ℓ}} : {{A : Type ℓ}} → A → A → Type ℓ\n◌≡◌ {{A = A}} a b = {body}\n\n\
            "Lib",
            "Mid",
            "open r use Z as Zed\n\npub Path : Type 1\nPath = Type 0\n",
            "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n{third}\n\
            "pub mod A\npub mod H\npub mod K\npub mod T\npub mod U\npub mod C\npub mod Z\n",
            "pub record R : Type 2 where\n  pub Path : Type 1\n  pub Z : Type 1\n\nabbrev pub r : R\nr = record { Path = Type 0 ; Z = Type 0 }\n",
            "qualifier",
            "T",
            "use t.Base as Path\nfrom t.Mid use R, r\n",
            "{args:?} changed a checked artifact"
            "{args:?}"
            "{args:?}: {err}"
            "{BASE}\nmutual\n  data Tree : Type 0 where\n    node : Forest → Tree\n  data Forest : Type 0 where\n    nil : Forest\n    cons : Tree → Forest → Forest\n\nabbrev mutual\n  size : Tree → ℕ\n  size (node f) = suc (sizes f)\n\n  sizes : Forest → ℕ\n  sizes nil = zero\n  sizes (cons t f) = ?\n\ndata B : Type 0 where\n  t : B\n  f : B\n\nabbrev idle : Type 1\nidle = Type 0\n\nB-isSet : IsSet B\nunfolding idle\nB-isSet = hlevel\n\nabbrev last : ℕ\nlast = ?\n"
            "{BASE}\npub data O : Type 0 where\n  none : O\n  some : ℕ → O\n\nabbrev pub pick : O → ℕ → ℕ\npick none zero = zero\npick none (suc m) = m\npick (some k) zero = k\npick (some k) (suc m) = m\n\nabbrev pub wrap : ℕ → ℕ → ℕ\nwrap k m = pick (some k) m\n{more}"
            "{BASE}\npub data Z : Type 0 where\n  pos : ℕ → Z\n  neg : ℕ → Z\n\nabbrev pub add : Z → ℕ → ℕ\nadd (pos zero) m = m\nadd (pos (suc n)) m = suc (add (pos n) m)\nadd (neg n) m = m\n\nabbrev pub twice : Z → ℕ → ℕ\ntwice (pos zero) m = m\ntwice (pos (suc n)) m = suc (suc (twice (pos n) m))\ntwice (neg n) m = m\n"
            "{cache:?}"
            "{flag:?}"
            "{out}{err}"
            "{run}: {out}{err}"
            "{run}: {out}{err}"
            "{run}: {out}{err}"
            "{target}"
            "{}",
            && !stderr.contains("not cacheable")
            && stderr.contains(", 2 of 3 declaration group(s) of this file"),
            && stderr.contains(", 3 of 3 declaration group(s) of this file"),
            && warm.contains(totals),
            &["--allow-holes"][..],
            &["report", "--allow-holes"][..],
            &["src/Top.antt"][..],
            &format!("`idf {{A = ?}} (suc zero)`, which waits: fill the hole (another note on {n} marks the place). Until then ")
            (&plain, "(unfolded: Path T a b)"),
            (&plain, "(unfolded: Path T a b)"),
            (&plain, "(unfolded: Path T a b)"),
            (&taken, "(unfolded: Prim.Path T a b)"),
            (&taken, "(unfolded: Prim.Path T a b)"),
            (Array(x), Array(y)) if x.len() == y.len() => {
            (Object(x), Object(y)) => {
            )
            );
            );
            );
            );
            + 1;
            + bytes[pos..]
            .and_then(|ds| ds.iter().find(|d| d["name"] == "p"))
            .and_then(|m| m["declaration_reports"].as_array())
            .args(["check", "--allow-holes", "-j", "1", "."])
            .args([&["check"], flags, &["."]].concat())
            .args(args)
            .clone();
            .cloned()
            .collect()
            .collect()
            .collect();
            .collect();
            .current_dir(&rig.project)
            .current_dir(&rig.project)
            .current_dir(&self.project)
            .env("ANTT_CACHE_DEBUG", "1")
            .env("ANTT_CACHE_DEBUG", "1")
            .env("ANTT_CACHE_DIR", &rig.cache)
            .env("ANTT_CACHE_DIR", &rig.cache)
            .env("ANTT_CACHE_DIR", &self.cache)
            .env_remove("ANTT_CACHE_DEBUG")
            .expect("antt runs")
            .expect("antt runs");
            .expect("antt runs");
            .expect("p")
            .filter(|n| n["kind"] == "waiting-term" || n["kind"] == "waited-for")
            .filter(|word| !word.is_empty())
            .filter_map(|line| line.strip_prefix("antt: cache: all told: "))
            .find(|d| d["name"] == "p")
            .find(|m| m["name"] == "t.Waits")
            .find(|p| {
            .map(|line| line[begins.len()..].to_string())
            .map(|word| word.parse().expect("a number"))
            .output()
            .output()
            .output()
            .unwrap_or_else(|| panic!("no artifact of {module}"))
            .unwrap_or_else(|| panic!("{run}: no report of `p`: {doc}"));
            0,
            [""; 0],
            [&out, &err]
            _ => out.push(format!("{at}: {a} / {b}")),
            _ => {}
            _ if a == b => {}
            assert!(
            assert!(cached.contains(word), "{cached}");
            assert!(told, "{target}: {:?}", text(&warm));
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(cached, text(&from_source).0);
            assert_eq!(cached, text(&from_source).0, "{name}, step {step}");
            assert_eq!(differences(&report(&warm), &report(&from_source)), [""; 0]);
            assert_eq!(text(&warm).0, text(&from_source).0, "{target}");
            behind_the_records,
            break;
            cache: fresh(&format!("{tag}-cache")),
            differences(&report(&out), &report(&from_source)),
            for e in std::fs::read_dir(&d).into_iter().flatten().flatten() {
            format!(
            if line.starts_with("--@ holes ") {
            ITEM,
            ITEM,
            ITEM,
            let _ = std::fs::remove_file(self.cache.join(record));
            let cached = text(&rig.antt(&["check", "--allow-holes", "src/Top.antt"])).0;
            let cached = text(&rig.antt(&["check", "--allow-holes", "src/Top.antt"])).0;
            let from_source = rig.antt(&["check", "--allow-holes", "--no-cache", "src/Top.antt"]);
            let from_source = rig.antt(&["check", "--allow-holes", "--no-cache", "src/Top.antt"]);
            let of = numbers(&line[line.find(": loaded (").expect("found")..]);
            let told = match target {
            let v: serde_json::Value = serde_json::from_slice(&warm.stdout).unwrap();
            line.to_string()
            loaded.all(|l| l.starts_with("./src/Lib.antt: ")
            match line.ends_with("kernel items, admitted on trust)") {
            more,
            OTHER,
            out.contains(words) || err.contains(words),
            PATH,
            project: fresh(&format!("{tag}-project")),
            rests_on(0),
            rig.antt(&["check", "--allow-holes", "."]).status.code(),
            rig.antt(&[&["report", "--no-cache"][..], flag, &["src/Top.antt"]].concat());
            rig.antt(&[&[args[0], "--no-cache"][..], &args[args.len() - 1..]].concat());
            rig.files(true) == before,
            rig.write("Base", &base(body));
            rig.write("Top", text_now);
            rig.write("Top", text_now);
            rig.write(name, text);
            sans_summaries(&text(&from_source).1),
            sans_summaries(&text(&from_source).1),
            sans_summaries(&text(&out).1),
            sans_summaries(&text(&warm).1),
            self.forget_the_records();
            serde_json::json!(["t.Base.plus-zero", "t.Top.first", "t.Top.second"]),
            serde_json::json!(["t.Base.plus-zero"]),
            serde_json::Value::Array(a) => a.iter_mut().for_each(strip),
            serde_json::Value::Object(o) => {
            Some(0)
            text(&warm).1
            top(", ◌≡◌", "open r use ◌≡◌\n"),
            }
            }
            }
            }
            }
            }
            } else {
            })
            };
        "abbrev pub Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n",
        "Above",
        "Above",
        "Base",
        "Base",
        "Base",
        "Base",
        "Base",
        "data ℕ : Type 0 where
        "from t.Base use Same\n\nabbrev pub same : Same\nsame = ?h\n",
        "from t.Base use T\n\nabbrev pub lem : T\nlem = λ n p. ?\n",
        "from t.Base use ℕ, suc, pos, add, twice\n\nabbrev pub lem : (n m : ℕ) → Id ℕ (add (pos (suc n)) m) m\nlem n m = ?\n\nabbrev pub lem2 : (n m : ℕ) → Id ℕ (twice (pos (suc n)) m) m\nlem2 n m = ?\n",
        "from t.Base use ℕ, suc\nfrom t.Mid use mid\n\npub side : ℕ\nside = suc (suc mid)\n",
        "from t.Base use ℕ, suc\nfrom t.Mid use mid\n\npub side : ℕ\nside = suc mid\n",
        "from t.Base use ℕ, two\n\nabbrev pub same : Id ℕ two two\nsame = ?h\n",
        "from t.Base use ℕ, wrap\n\nabbrev pub lem : (k m : ℕ) → Id ℕ (wrap k m) m\nlem k m = ?\n",
        "from t.Base use ℕ, zero, plus, plus-zero\n\nabbrev pub uses : Id ℕ (plus zero zero) zero\nuses = plus-zero zero\n",
        "from t.Base use ℕ, zero, plus\nfrom t.Mid use twice\n\nabbrev pub at-zero : Id ℕ (plus (plus zero zero) zero) (plus zero zero)\nat-zero = twice zero\n\nabbrev pub clean : ℕ\nclean = plus zero zero\n",
        "from t.Base use ℕ, zero, suc\n\npub mid : ℕ\nmid = suc zero\n",
        "from t.Base use ℕ, zero\n\npub mid : ℕ\nmid = zero\n",
        "from t.Base use ℕ, zero\n\npub side : ℕ\nside = zero\n",
        "from t.Sketch use ℕ, zero, g\n\nabbrev pub q : ℕ\nq = zero\n",
        "from t.Waits use ℕ, p\n\nabbrev pub q : ℕ\nq = p\n",
        "Mid",
        "Mid",
        "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub data P : ℕ → Type 0 where\n  p : (n : ℕ) → P n\n\nabbrev pub g : (n : ℕ) → {m : ℕ} → P m → ℕ\ng = ?\n",
        "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub plus : ℕ → ℕ → ℕ\nplus zero m = m\nplus (suc n) m = suc (plus n m)\n\npub idle : ℕ\nidle = plus zero zero\n",
        "pub mod Base\npub mod Mid\npub mod Side\npub mod Top\n",
        "Side",
        "Side",
        "Side",
        "Sides",
        "Sketch",
        "the goals no longer show {n}: {warm}"
        "Top",
        "Top",
        "Top",
        "Top",
        "Top",
        "Top",
        "Top",
        "{cold}{warm}"
        "{own:?}"
        "{stderr}"
        "{stderr}"
        "{stdout}"
        "{told:?}"
        "{told:?}"
        "{told:?}"
        "{told:?}"
        "{warm}"
        "{warm}"
        "{warm}"
        "{warm}"
        "{words}"
        "{}",
        &format!(
        &format!(
        &format!(
        &format!("{top}\npub three : ℕ\nthree = suc (suc one)\n"),
        &rig.project,
        (
        (
        (
        (
        (
        (
        (
        (
        ("A", "pub data N : Type 0 where\n  z : N\n  s : N → N\n"),
        ("check", "."),
        ("check", "app/App.antt"),
        ("K", k),
        ("open", ITEM, "", ITEM, "open r use Path\n"),
        ("report", "app/App.antt"),
        ("U", "from t.K use D\n\npub u : D → D\nu d = d\n"),
        ("Z", "from t.A use N, z\n\npub q : N\nq = z\n"),
        (&*turned, top(", ◌≡◌", ""), "(unfolded: Path T b a)"),
        (&[][..], 1, serde_json::json!([])),
        (&cold.0, sans_summaries(&cold.1)),
        (&warm.0, sans_summaries(&warm.1))
        (by_module[2], by_module[3]),
        (by_need, at_openings),
        (line.split(|c: char| !c.is_ascii_digit()))
        (numbers(counts), rest.to_string(), by_module)
        (of(said, module).iter()).any(|line| line.starts_with("loaded ("))
        (p, notes)
        (PATH, top("", ""), "(unfolded: Path T a b)"),
        (said.lines().filter(|line| line.starts_with(&begins)))
        (self.files(true).into_iter().map(|(p, _)| p))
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
        .concat();
        .enumerate()
        .expect("the note's first words");
        .filter(|l| !l.contains("declaration(s) admitted")))
        .into_iter()
        .join(format!("antt-holes-cached-{tag}-{}", common::unique()))
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .replace("↦ a", "↦ x")
        .replace("↦ b", "↦ a")
        .replace("↦ x", "↦ b");
        .split_once(" stands for ")
        // (In the first run none of the three is loaded whole; groups without holes may come from their records. The
        // (the import is read: a run that refused the `use` line would not print the words either)
        // root is loaded: it has no hole and imports nothing, since a `mod` line loads nothing. Its own line and
        // the summary's count say so. The second run takes `Mid` from the file that the first has made.)
        [&[cmd, "--allow-holes"][..], rest].concat()
        ]
        ]
        _,
        _,
        _bodies_given,
        _bodies_left,
        arena,
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(out.contains("goal ?xp in `x`"), "{out}{err}");
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(below["message"], above["message"]);
        assert_eq!(checked.status.code(), Some(0), "{run}: {out}{err}");
        assert_eq!(cold.status.code(), Some(0), "{:?}", text(&cold));
        assert_eq!(cold.status.code(), Some(0), "{:?}", text(&cold));
        assert_eq!(line(below), line(above) + 2);
        assert_eq!(lines.len(), 1, "{said}");
        assert_eq!(out.status.code(), Some(1), "{args:?}");
        assert_eq!(out.status.code(), Some(code), "{flag:?}");
        assert_eq!(p["goal_count"], 2, "{run}: {p}");
        assert_eq!(p["notes"], serde_json::json!([]), "{run}: {p}");
        assert_eq!(rests_on(1), serde_json::json!([]), "{cache:?}");
        assert_eq!(text(&out).0, text(&from_source).0, "{args:?}");
        assert_eq!(text(&warm).0, text(&from_source).0, "{target}");
        assert_eq!(v["declarations"][0]["reused"], reused, "{cache:?}");
        assert_eq!(v["declarations"][0]["status"], "admitted", "{cache:?}");
        assert_eq!(v["trust"]["assumed"], assumed, "{flag:?}");
        at_openings,
        by_need,
        cold.contains(pointer) && warm.contains(pointer),
        Command::new(common::antt_program())
        common::write(rig.project.join("antt-project.json"), r#"{"name":"t"}"#).expect("written");
        common::write(self.project.join(format!("src/{module}.antt")), text).expect("written");
        dependency(Rig::on("dependency", behind_the_records));
        doc["declarations"][1].clone()
        entered,
        for (body, text_now, word) in [&by_it, &other, &by_it] {
        for (name, text) in [("Base", BASE), ("Mid", MID), ("Top", TOP)] {
        for (step, (text_now, word)) in [
        for line in said.lines().filter(|line| line.contains(": loaded (")) {
        for record in ["judged", "judged-with-holes"] {
        format!(
        format!(
        format!(
        format!(
        format!(
        format!("from t.Base use T, Eq, r{more}\n\ng : (a b : T) → Eq a b\ng a b = ?\n\n{below}")
        format!("{BASE}\nabbrev pub T : Type 0\nT = (n : ℕ) → Id ℕ n (suc n) → Id ℕ n n\n{more}")
        held > 0 && at_openings > 0 && entered >= at_openings,
        held,
        if cmd == "report" {
        if line.starts_with("--@ body ") {
        if line.starts_with("--@ imports-written ") {
        if self.behind_the_records {
        let (counts, rest) = lines[0].split_at(end);
        let (out, err) = text(&checked);
        let (out, err) = text(&rig.antt(&["check", "--allow-holes", "src/Above.antt"]));
        let (out, err) = text(&rig.antt(&["check", "--allow-holes", "src/Sketch.antt"]));
        let (plain, taken) = (top(header, below), top(other_header, other_below));
        let _ = std::fs::remove_dir_all(&self.cache);
        let _ = std::fs::remove_dir_all(&self.project);
        let all = [
        let at = lines[0].find("; arena: ").expect("the arena") + "; arena: ".len();
        let begins = format!("antt: cache: t.{module}: ");
        let checked = rig.antt(&["check", "--allow-holes", "src/Above.antt"]);
        let cold = rig.antt(&[&["check"][..], &flags].concat());
        let cold = rig.antt(&[cmd, "--allow-holes", target]);
        let doc = rig.antt(&["report", "--allow-holes", "src/Above.antt"]);
        let doc: serde_json::Value = serde_json::from_slice(&doc.stdout).expect("a report");
        let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("a report");
        let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("a report");
        let end = lines[0][at..].find(" nodes").expect("its nodes") + at + " nodes".len();
        let end = pos
        let err = text(&out).1;
        let flags = ["--allow-holes", target];
        let from_source =
        let from_source =
        let from_source = rig.antt(&[&["check", "--no-cache"][..], &flags].concat());
        let from_source = rig.antt(&[cmd, "--allow-holes", "--no-cache", target]);
        let line = std::str::from_utf8(&bytes[pos..end]).expect("text");
        let lines: Vec<&str> = (said.lines())
        let mut by_module = [0; 5];
        let mut loaded = err.lines().filter(|l| l.contains("loaded from the cache"));
        let mut out = Vec::new();
        let mut todo = vec![self.cache.clone()];
        let notes: Vec<serde_json::Value> = (p["notes"].as_array().expect("notes").iter())
        let out = Command::new(common::antt_program())
        let out = Command::new(common::antt_program())
        let out = rig.antt(&["report", "--allow-holes", "src/Get.antt"]);
        let out = rig.antt(&["report", "--allow-holes", "src/Waits.antt"]);
        let out = rig.antt(&[&["report", "--allow-holes"], cache, &["src/Top.antt"]].concat());
        let out = rig.antt(&[&["report"][..], flag, &["src/Top.antt"]].concat());
        let out = rig.antt(args);
        let p = (doc["declarations"].as_array().expect("declarations").iter())
        let p = (doc["modules"].as_array().expect("modules").iter())
        let rests = "abbrev pub rests : Id ℕ (plus (plus one zero) zero) (plus one zero)\nrests = twice one\n";
        let rests_on = |k: usize| v["declarations"][k]["depends_on_holes"].clone();
        let rig = Rig {
        let rig = Rig::new("forged");
        let rig = Rig::new(&format!("path-{name}"));
        let said = String::from_utf8_lossy(&out.stderr).into_owned();
        let top = |header: &str, below: &str| {
        let v: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        let v: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
        let warm = rig.antt(&[&["check"][..], &flags].concat());
        let warm = rig.antt(&[cmd, "--allow-holes", target]);
        loaded(&warm, "K") && loaded(&warm, "T") && loaded(&warm, "U"),
        match (a, b) {
        match v {
        nodes,
        nodes_at_openings > 0 && nodes >= nodes_at_openings && nodes < arena,
        nodes_at_openings,
        order(Rig::on("order", behind_the_records));
        out
        out.extend(change(line).into_bytes());
        out.sort();
        own.0.contains(" stands for `idf {A = ?} (suc zero)`"),
        panic!("ten numbers: {told:?}")
        pos = end;
        r#"{"name":"app","src":"app","mounts":{"t":"src"}}"#,
        report(&rig.antt(&all))
        rest.starts_with(
        rig
        rig.antt(&["check", "--allow-holes", "."]).status.code(),
        rig.antt(&["check", "--allow-holes", "."]).status.code(),
        rig.forget_the_records();
        rig.project.join("app/App.antt"),
        rig.project.join("src/Lib.antt"),
        rig.write(
        rig.write(
        rig.write("Top", &format!("{TOP}\n{rests}"));
        rig.write(name, text);
        Rig::on(tag, false)
        sans_summaries(&stderr),
        sans_summaries(&text(&from_source).1)
        sans_summaries(&text(&from_source).1)
        sans_summaries(&text(&out).1),
        serde_json::from_slice(&rig.antt(&["report", "src/Top.antt"]).stdout).unwrap();
        serde_json::json!(["t.Base.plus-zero", "t.Top.first", "t.Top.second"])
        served(Rig::on("served", behind_the_records));
        Some(0)
        Some(0)
        std::fs::create_dir_all(rig.project.join("src")).expect("mkdir");
        std::fs::remove_file(rig.cache.join(format!("t.{module}.oantt"))).expect("removed");
        std::fs::remove_file(rig.project.join(format!("src/{gone}.antt"))).expect("removed");
        stderr.contains("2 declaration(s) admitted, 0 rejected, 1 with holes")
        stderr.contains(": 2 of 2 imported module(s)")
        stdout.contains("?here") || stdout.contains("second/?0"),
        String::from_utf8_lossy(&out.stderr).into_owned()
        String::from_utf8_lossy(&out.stderr).into_owned(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        told[1] > 0 && told[2] > 0 && told[2] <= told[11],
        unflagged(Rig::on("unflagged", behind_the_records));
        use serde_json::Value::{Array, Object};
        v["trust"]["assumed"],
        warm.1
        warm.1.contains("5 of 5 declaration group(s) of this file"),
        warm.contains("4 module(s) (2 with holes; 4 unchanged, loaded from the cache")
        warm.contains("4 unchanged, loaded from the cache"),
        warm.contains("4 unchanged, loaded from the cache"),
        warm["goals"].to_string().contains(n),
        while let Some(d) = todo.pop() {
        whole,
        with_header_lines(&rig.artifact_of("Base"), &|line| {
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
        } else {
        } else {
        });
        };
        };
    (
    (err.lines()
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
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    .collect::<Vec<_>>()
    .expect("written");
    .expect("written");
    .join("\n")
    // (`plus` and `idle` stay out)
    // (a second function whose motives read as the first one's do)
    // (else this would not be trying what it is for: words that a record carried to another place)
    // (four modules: the three and the root)
    // (it goes on by need: `idle` still stays out)
    // (It is of the road behind the records: where nothing is edited the modules would else stand, and none would be loaded or left.)
    // (last, so that the first round above finds nothing in the cache) the module's own check has them
    // (loaded or elaborated, the goals are counted and not shown, and the library's line says how to see them)
    // (nothing edited: what rests on the hole is loaded, what cannot is left)
    // (without their files: so small an edit would get no copies)
    // `Mid` is made first, for which `Base` is opened by need; then `Side` and `Top`, neither above the other, with two jobs: so a copy is made after something was opened
    // from source; into an empty cache; out of it
    // items at the openings, items that the files hold)
    // line and no column, so they are as true as they were, installed or not.
    // no hole any more
    // not even its list of imports: forged, it changes nothing for such a run, and stays
    // the directory: cold, then every module loaded, the same counts
    // the file: its imports loaded, and its own groups installed, holes and all, once their goals have been worked out
    // the line's twelve numbers and what follows them; and the same counts made of the run's lines on each module: loaded whole (modules, items), opened by need (modules,
    // the report: the same data, the same assumptions by name
    // Two lines are put in above. The notes' spans move with the declaration; their WORDS count no
    // which hole: the second note stands at it
    /// `behind_the_records`: both records of what was judged are removed from the cache directory before each run, so that every module is visited.
    /// Every file of the cache directory with its bytes; `artifacts`: the checked artifacts at the modules' first places only.
    /// the records of what was judged are removed before each run
    ] = told[..]
    ] {
    ] {
    ] {
    ] {
    ];
    all_told(&["--allow-holes", "-j", "1"]);
    all_told(&["-j", "1"]);
    all_told(&["-j", "1"]);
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
    assert!(!after.contains("ℕ 2 2") && after.contains("suc"), "{after}");
    assert!(!after.contains(two), "{after}");
    assert!(!loaded(&edited, "C"), "{edited}");
    assert!(!loaded(&warm, "C") && !loaded(&warm, "Z"), "{warm}");
    assert!(again.contains(", 2 of 2 declaration group(s)"), "{again}");
    assert!(beside.contains("(unfolded: Prim.Path T a b)"), "{beside}");
    assert!(by_module[4] > told[5], "{told:?} {by_module:?}");
    assert!(cold.contains(counts) && cold.contains(totals), "{cold}");
    assert!(differ.is_empty(), "{differ:#?}");
    assert!(elaborated, "PREMISE: {edited}");
    assert!(entered < by_module[4], "{told:?} {by_module:?}");
    assert!(first.contains("(unfolded: Path T a b)"), "{first}");
    assert!(first.contains(", 1 of 3 declaration group(s)"), "{first}");
    assert!(first.contains("pick (some k) m"), "{first}");
    assert!(first.contains("suc (add (pos n) m)"), "{first}");
    assert!(first.contains("suc (suc (twice (pos n) m))"), "{first}");
    assert!(first.contains("ℕ 2 2"), "{first}");
    assert!(first.contains(two), "{first}");
    assert!(kept && again.1.contains("1 rejected"), "{}", again.1);
    assert!(loaded(&edited, "T") && loaded(&edited, "U"), "{edited}");
    assert!(std::fs::read(&top).unwrap() == forged);
    assert!(String::from_utf8_lossy(&file).contains("\"counted\":true"));
    assert!(told[5] >= told[6] && told[6] > 0, "{told:?}");
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!((told[0], told[1]), (by_module[0], by_module[1]), "{told:?}");
    assert_eq!((whole, by_need), (0, 2), "{told:?}");
    assert_eq!([&cold["reused"], &warm["reused"]], [false, true], "{warm}");
    assert_eq!(after, text(&from_source).0);
    assert_eq!(after, text(&from_source).0);
    assert_eq!(after, text(&from_source).0);
    assert_eq!(after, text(&from_source).0);
    assert_eq!(before.len(), 4, "{before:?}");
    assert_eq!(beside, text(&rig.antt(&from_source)).0);
    assert_eq!(cold["goals"], warm["goals"]);
    assert_eq!(cold["goals"][0]["records"][0]["variable"], "d", "{cold}");
    assert_eq!(cold["reused"], false, "{cold}");
    assert_eq!(differences(&report(&out), &report(&from_source)), [""; 0]);
    assert_eq!(differences(&report(&out), &report(&from_source)), [""; 0]);
    assert_eq!(first, text(&from_source).0);
    assert_eq!(first.0, again.0);
    assert_eq!(listed, 1);
    assert_eq!(moved["reused"], true, "{moved}");
    assert_eq!(out.status.code(), from_source.status.code(), "{stderr}");
    assert_eq!(out.status.code(), Some(0), "{stderr}");
    assert_eq!(out.status.code(), Some(0), "{warm}");
    assert_eq!(rest, "");
    assert_eq!(rest, "");
    assert_eq!(rest, "");
    assert_eq!(rig.antt(&flags).status.code(), Some(0));
    assert_eq!(rig.antt(&flags).status.code(), Some(0));
    assert_eq!(rig.antt(&flags).status.code(), Some(1));
    assert_eq!(said, said_again);
    assert_eq!(said.len(), 2, "{cold}");
    assert_eq!(said[1]["message"], format!("{n} waits for this hole."));
    assert_eq!(said[1]["span"]["start"], serde_json::json!([9, 26]));
    assert_eq!(said_below.len(), 2, "{moved}");
    assert_eq!(stdout, text(&from_source).0);
    assert_eq!(stdout, text(&from_source).0);
    assert_eq!(text(&after).0, first);
    assert_eq!(text(&after).0, text(&from_source).0);
    assert_eq!(text(&after).0, text(&rig.antt(&from_source)).0);
    assert_eq!(text(&out).0, text(&from_source).0);
    assert_eq!(text(&rig.antt(&flags)).0, first);
    assert_eq!(text(&rig.antt(&flags)).0, first);
    assert_eq!(text(&rig.antt(&flags)).0, first);
    assert_eq!(text(&rig.antt(&flags)).0, first);
    assert_eq!(text(&rig.antt(&flags)).0, first);
    assert_eq!(told.len(), 12, "{told:?}");
    assert_eq!(told[0], 3, "{told:?}");
    assert_eq!(told[3], 1, "{told:?}");
    assert_eq!(v["trust"]["assumed"], serde_json::json!([]));
    assert_eq!(v["trust"]["clean"], false);
    assert_eq!(v["verdict"], "accepted:with-holes");
    assert_eq!(warm["reused"], true, "{warm}");
    assert_ne!(after, first);
    assert_ne!(after, first);
    behind_the_records: bool,
    cache: PathBuf,
    common::lay_project(
    common::write(
    common::write(
    common::write(&top, &before.iter().find(|(p, _)| *p == top).unwrap().1).unwrap();
    common::write(path, out).expect("written");
    const ITEM: &str = "from t.Base use Path\nfrom t.Mid use R, r\n";
    const OTHER: &str = "open r use Z as Zed\n\n";
    const PATH: &str = "(i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]";
    else {
    fn antt(&self, args: &[&str]) -> Output {
    fn artifact_of(&self, module: &str) -> PathBuf {
    fn drop(&mut self) {
    fn files(&self, artifacts: bool) -> Vec<(PathBuf, Vec<u8>)> {
    fn forget_the_records(&self) {
    fn new(tag: &str) -> Rig {
    fn on(tag: &str, behind_the_records: bool) -> Rig {
    fn strip(v: &mut serde_json::Value) {
    fn walk(a: &serde_json::Value, b: &serde_json::Value, at: &str, out: &mut Vec<String>) {
    fn write(&self, module: &str, text: &str) {
    for (below, above) in said_below.iter().zip(&said) {
    for (cache, reused) in [(&["--no-cache"][..], false), (&[], false), (&[], true)] {
    for (cmd, target) in [
    for (flag, code, assumed) in [
    for (name, header, below, other_header, other_below) in rows {
    for (name, text) in [
    for (out, err) in [&cold, &warm] {
    for args in [&["check", "."][..], &["check", "src/Top.antt"]] {
    for behind_the_records in [false, true] {
    for behind_the_records in [false, true] {
    for behind_the_records in [false, true] {
    for behind_the_records in [false, true] {
    for gone in ["Base", "Mid", "Top"] {
    for module in ["Side", "Top"] {
    for other in [
    for run in ["cold", "warm"] {
    for run in ["cold", "warm"] {
    for run in ["first", "again"] {
    for target in [".", "src/Top.antt"] {
    let ((cold, said), (warm, said_again)) = (run(), run());
    let (_, again) = text(&rig.antt(&flags));
    let (cold, warm) = (run(), run());
    let (cold, warm) = (run(), run());
    let (moved, said_below) = run();
    let (mut out, mut pos) = (Vec::new(), 0);
    let (n, rest) = words
    let (stdout, stderr) = text(&out);
    let (stdout, stderr) = text(&out);
    let (told, rest, by_module) = all_told(&["--allow-holes", "-j", "1"]);
    let (told, rest, by_module) = all_told(&["-j", "1"]);
    let (told, rest, by_module) = all_told(&["-j", "2"]);
    let [
    let [first, again] = [(); 2].map(|()| text(&rig.antt(&["check", "src/Top.antt"])));
    let after = rig.antt(&["check", "--allow-holes", "src/Top.antt"]);
    let after = rig.antt(&flags);
    let after = text(&rig.antt(&flags)).0;
    let after = text(&rig.antt(&flags)).0;
    let after = text(&rig.antt(&flags)).0;
    let after = text(&rig.antt(&flags)).0;
    let all_told = |flags: &[&str]| -> (Vec<usize>, String, [usize; 5]) {
    let base = |body: &str| {
    let base = |more: &str| {
    let base = |more: &str| {
    let base = |third: &str| {
    let base = |two: &str| format!("{BASE}\nabbrev pub two : ℕ\ntwo = {two}\n");
    let before = rig.files(true);
    let beside = text(&rig.antt(&flags)).0;
    let by_it = (PATH, top(", ◌≡◌", ""), "(unfolded: a ≡ b)");
    let bytes = std::fs::read(path).expect("the artifact");
    let cold = text(&rig.antt(&flags("check", &["."]))).1;
    let counts = "4 module(s) (2 with holes";
    let differ = differences(&reports(&[]), &reports(&["--no-cache"]));
    let edited = said_of_the_cache();
    let elaborated = (of(&edited, "K").iter()).any(|line| line.starts_with("elaborating"));
    let file = std::fs::read(rig.artifact_of("Top")).expect("written");
    let first = text(&rig.antt(&flags("check", &["src/Top.antt"]))).1;
    let first = text(&rig.antt(&flags)).0;
    let first = text(&rig.antt(&flags)).0;
    let first = text(&rig.antt(&flags)).0;
    let first = text(&rig.antt(&flags)).0;
    let first = text(&rig.antt(&flags)).0;
    let first = text(&rig.antt(&flags)).0;
    let flags = ["check", "--allow-holes", "src/Top.antt"];
    let flags = ["check", "--allow-holes", "src/Top.antt"];
    let flags = ["check", "--allow-holes", "src/Top.antt"];
    let flags = ["check", "--allow-holes", "src/Top.antt"];
    let flags = ["check", "--allow-holes", "src/Top.antt"];
    let flags = ["check", "--allow-holes", "src/Top.antt"];
    let flags = ["check", "--allow-holes", "src/Top.antt"];
    let flags = ["check", "--allow-holes", "src/Top.antt"];
    let flags = |cmd: &'static str, rest: &[&'static str]| -> Vec<&'static str> {
    let forged = std::fs::read(&top).unwrap();
    let from_source = ["check", "--allow-holes", "--no-cache", "src/Top.antt"];
    let from_source = rig.antt(&["check", "--allow-holes", "--no-cache", "src/Top.antt"]);
    let from_source = rig.antt(&["check", "--allow-holes", "--no-cache", "src/Top.antt"]);
    let from_source = rig.antt(&["check", "--allow-holes", "--no-cache", "src/Top.antt"]);
    let from_source = rig.antt(&["check", "--allow-holes", "--no-cache", "src/Top.antt"]);
    let from_source = rig.antt(&["check", "--allow-holes", "--no-cache", "src/Top.antt"]);
    let from_source = rig.antt(&["check", "--allow-holes", "--no-cache", "src/Top.antt"]);
    let from_source = rig.antt(&["check", "--allow-holes", "--no-cache", "src/Top.antt"]);
    let from_source = rig.antt(&["check", "--allow-holes", "--no-cache", "src/Top.antt"]);
    let from_source = rig.antt(&["check", "--no-cache", "."]);
    let from_source = rig.antt(&["report", "--allow-holes", "--no-cache", "src/Top.antt"]);
    let from_source = rig.antt(&["report", "--allow-holes", "--no-cache", "src/Top.antt"]);
    let k = "from t.A use N\nfrom t.H use h\n\npub k : N\nk = h\n\npub data D : Type 0 where\n  mk : Id N h h → D\n";
    let kept = again.1.contains(", 2 of 2 declaration group(s)");
    let line = |n: &serde_json::Value| n["span"]["start"][0].as_u64().expect("a line");
    let listed = record.windows(9).filter(|it| it == b"t.P.C.h\":").count();
    let loaded = |said: &str, module: &str| {
    let mut out = Vec::new();
    let mut v = serde_json::from_slice(&out.stdout).expect("one JSON document");
    let numbers = |line: &str| -> Vec<usize> {
    let of = |said: &str, module: &str| -> Vec<String> {
    let out = antt_elab::artifact::resealed(&out).expect("a body line");
    let out = rig.antt(&["check", "."]);
    let out = rig.antt(&["report", "--allow-holes", "src/Top.antt"]);
    let out = rig.antt(&flags("check", &["."]));
    let out = rig.antt(&flags("check", &["src/Top.antt"]));
    let out = rig.antt(&flags("report", &["src/Top.antt"]));
    let out = rig.antt(&flags);
    let own = text(&rig.antt(&["check", "--allow-holes", "src/Waits.antt"]));
    let pointer = "; to see the goals: `--goals`, or `antt check --allow-holes` on a module's file";
    let record = std::fs::read(rig.cache.join("judged-with-holes")).expect("written");
    let refused = "(let u : Path ℕ zero (suc zero) = cc in zero)";
    let reports = |more: &[&str]| {
    let rig = Rig::new("child");
    let rig = Rig::new("closure");
    let rig = Rig::new("counted");
    let rig = Rig::new("filled");
    let rig = Rig::new("implicit-binders-imported");
    let rig = Rig::new("normal");
    let rig = Rig::new("operator");
    let rig = Rig::new("path");
    let rig = Rig::new("removes");
    let rig = Rig::new("roads");
    let rig = Rig::new("shape");
    let rig = Rig::new("sides");
    let rig = Rig::new("spelled");
    let rig = Rig::new("unfold-in");
    let rig = Rig::new("unlisted-fields");
    let rig = Rig::new("waiting-term");
    let rig = Rig::new("waiting-term-imported");
    let rig = Rig::new("written-call");
    let rig = Rig::on("waits", true);
    let rows = [
    let run = || text(&rig.antt(&["check", "--allow-holes", "src/Sides.antt"]));
    let run = || {
    let run = || {
    let said_of_the_cache = || {
    let text = "record Df (A : Type 0) : Type 0 where\n  value : A\n\nget : (A : Type 0) ⦃d : Df A⦄ → A\nget A ⦃d⦄ = ?\n";
    let top = "from t.Base use ℕ, zero, suc\nfrom t.Mid use mid\n\npub one : ℕ\none = suc mid\n";
    let top = rig.artifact_of("Top");
    let top = |more: &str, below: &str| {
    let top = |more: &str| {
    let totals = "4 declaration(s) admitted, 3 with holes admitted by their signatures (--allow-holes), 0 not";
    let turned = PATH
    let two = "ℕ 2 2";
    let v = "abbrev pub v : Type 1\nv = ";
    let v: serde_json::Value =
    let v: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    let warm = said_of_the_cache();
    let warm = text(&out).1;
    let warm = text(&rig.antt(&["check", "--allow-holes", "."])).1;
    let warm = text(&rig.antt(&["check", "--allow-holes", "."])).1;
    let with = |shut: &str| {
    let words = "is the signature's implicit argument";
    let words = said[0]["message"].as_str().expect("a message");
    option_env!("CARGO_TARGET_TMPDIR")
    out
    out.extend_from_slice(&bytes[pos..]);
    project: PathBuf,
    rig.antt(&["check", "--allow-holes", "-j", "1", "."]);
    rig.forget_the_records();
    rig.write(
    rig.write(
    rig.write(
    rig.write(
    rig.write(
    rig.write(
    rig.write(
    rig.write(
    rig.write(
    rig.write(
    rig.write(
    rig.write(
    rig.write(
    rig.write(
    rig.write(
    rig.write(
    rig.write(
    rig.write(
    rig.write(
    rig.write(
    rig.write(
    rig.write("A", &format!("from t.P use v as p\n\n{v}p\n"));
    rig.write("Base", &base("  other : ℕ\n"));
    rig.write("Base", &base(""));
    rig.write("Base", &base(""));
    rig.write("Base", &base(""));
    rig.write("Base", &base("\npub data M : Type 0 where\n  some : M\n"));
    rig.write("Base", &base("\npub data M : Type 0 where\n  suc : M\n"));
    rig.write("Base", &base("suc (suc zero)"));
    rig.write("Base", &base("suc zero"));
    rig.write("Get", text);
    rig.write("K", &format!("{k}\npub k2 : N\nk2 = t.Z.q\n"));
    rig.write("P", &format!("pub mod C\n\n{v}t.P.C.v\n"));
    rig.write("P/C", &format!("{v}Type 0\n\npub h : Type 1\nh = ?\n"));
    rig.write("Top", &format!("{top}\npub two : ℕ\ntwo = suc one\n"));
    rig.write("Top", &top(""));
    rig.write("Top", &top(""));
    rig.write("Top", &top("pub Path : Type 1\nPath = Type 0\n\n"));
    rig.write("Top", &TOP.replace("first n = ?", "first n = refl"));
    rig.write("Top", &with("ℕ × ℕ"));
    rig.write("Top", &with("ℕ"));
    rig.write("Top", &with("ℕ").replace('?', refused));
    rig.write("Top", top);
    rig.write("Waits", &format!("-- a line\n-- and another\n{WAITS}"));
    rig.write("Waits", WAITS);
    rig.write("Waits", WAITS);
    said_of_the_cache();
    std::fs::create_dir_all(rig.project.join("app")).expect("mkdir");
    std::fs::create_dir_all(rig.project.join("src/P")).expect("mkdir");
    strip(&mut v);
    v
    walk(a, b, "", &mut out);
    while bytes[pos..].starts_with(b"--@ ") {
    with_header_lines(&top, &|line| {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    };
    };
    };
    };
    };
    };
  suc : ℕ → ℕ
  zero : ℕ
",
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
//!
//! A check of a DIRECTORY under the flag goes by the records of what was judged: from the second run on a module that reaches nothing that has changed stands, unopened, and its
//! A library with HOLES is served from the cache under `--allow-holes`: a module
//! all of whose declarations are admitted or stand in by their signatures gets a checked artifact
//! file is judged and loaded, which is what those tests were written for. (`cli_with_holes.rs` holds what the command says where modules stand.)
//! file is not looked at. So the tests here that check the directory more than once run on both roads ([`Rig::on`]): with the records; and behind them, where every module is visited and its
//! that states its holes, a holed declaration gets a record, and the modules above cache too.
//! uses nothing of it and leaves the files alone. No assumption comes in unreported.
//! What a warm run prints and reports is what a run from source does. A run WITHOUT the flag
///   declaration is looked at.
/// (`DeclReport::notes_without_goals`): cold, and from the cache.
/// - `below`: a declaration of the name below the goal, refused, with an `open` line between, at which the groups above are admitted before the
/// - `open`: a line below the goal brings a field `Path`. The text is accepted: such a line may hide what a `use` line brings.
/// - `qualifier`: the header's line turns from `from t.Base use Path` into `use t.Base as Path`.
/// - Under `--allow-holes`, nothing edited, the records of what was judged removed: `Base` states a hole, and `Mid` and `Top` rest on one or state one: all three are loaded whole.
/// - With a chain of modules edited and `-j 2`: it is printed once.
/// - With no hole, and `Top` edited: the two others are opened by need, and not all of `Base` enters.
/// `ANTT_CACHE_DEBUG` says at the end of a check how the session's terms came in (docs/packaging.md): how many modules were loaded whole and how many opened by need, and HOW MANY
/// `Base` has a hole; `Mid`, without one, rests on it; `Top` has two holes and an admitted lemma.
/// `x`'s term waits for a hole, so a metavariable stands for it, and the goal further on shows that.
/// A `mutual` block with a hole in one member is cached whole (every member stands in by its
/// A cached module that rests on a hole is loaded, so that it can be told so; one that cannot rest on it is left unopened. A module may have TWO TURNS: `K` is
/// A call that has fired on one argument and waits on another is shown as it stands written, with the argument that has been used up. How a constructor
/// A check of the folder only counts goals, and leaves nothing that a check of the file shows in their place.
/// A declaration that is installed from the cache shows the `?N` that it showed, so it must still say
/// A DEPENDENCY library's module with a hole, loaded into the dependent's session, where its names
/// A goal shows a closed number in digits while its type is shaped like the natural numbers. That shape is a read of
/// A goal shows its type's normal form, which goes through bodies the declaration's elaboration never
/// A goal writes a type of paths as `Path`, and as `Prim.Path` where the bare word means something else. The header brings a library's own `Path`, which
/// A goal writes a type of paths by an operator only while the file can write that. The text goes there and back over one cache: the header brings the
/// A hole two modules down is named by what rests on it, from source and from the cache alike, and
/// A holes line emptied, with the digest made again, brings no assumption into the kernel unreported: the reader
/// A module that is only IMPORTED has its goals counted, not shown. So the notes that explain nothing
/// A report as data, without what says how things came in or how long they took.
/// a run from source says, and leaves every checked artifact as it was; the next run under the
/// A run without `--allow-holes` takes nothing from a file with holes or from one above it, says what
/// A sketch whose recursion is on its second argument, with a call that passes something else, `id (g k)`, at the first, is recorded like any other:
/// an imported module, whose terms are made from its text in the first run and read from the cache in the second: the goal reads alike.
/// and would not see one that a record dropped.
/// are spelled with the library's: the directory check, the file check and the report say what
/// as whoever can write the cache directory can.
/// but what its goals show are left out too, in the text and in the report
/// child, whose names begin with `P`'s.
/// computed again.
/// edited, and now names by a path a module that has not had its turn, so it waits for that one. What of `K` rests on the hole is asked after each of its turns, and not after the
/// first alone, when nothing of it was in the kernel: else `T`, whose file stands, would be left, and a host would read "no holes" of `up`. So would `U`, which rests on the hole
/// flag is as warm as before.
/// here, so the verdict and the named assumptions are those of a run from source.
/// How a goal spells a constructor depends on which other data types have one of that name. That
/// in that argument is spelled is a read of the goal's record too, though the normal form's term no longer holds it.
/// is a read of its record too: a second `suc` declared in the import changes the goal's text.
/// is made again and writes the constructors out.
/// ITEMS entered on each road, with the nodes that they took. The line's counts are held to the lines that the same run prints of each module.
/// not by what does not.
/// One hole filled: that declaration is elaborated, the file's other hole is installed with its goal.
/// one of the kind `waited-for`). The other tests of those notes run without the cache,
/// opened. They are reads of its record all the same: when such a body changes, the goal is
/// operator or not, an `open` line below the goal takes its name, the library gives it another body.
/// reads as the prelude's. A declaration of that name comes above the goal: it is refused, since the header has the name, and to a reader it hides the
/// refuses an item with no body that its file does not report, under the flag and without it. `Top` needs that item
/// signature), and a loaded module's notes and holes come in file order, as an elaborated one's do.
/// So is the note on a goal's implicit binders: it speaks of "this goal". The module's own check has it, cold and from the cache.
/// stderr without the summary lines, which say how each module came in.
/// That is a read of the goal's record, so the record made beside the declaration is not taken for the mended text.
/// The artifact at `path` with each header line put through `change` and its head and digest lines made again,
/// The call that a fired clause leaves in a nested match is read off the eliminator's closure, by a term of the function's body. The function stands in
/// The constant of the `unfold … in` is read by `cc`, and is not admitted beside a hole or a refusal.
/// the goal's record too, though `Top` names neither `ℕ` nor a constructor of it: when `ℕ` gains a constructor, the goal
/// the second run takes every group from the cache, and says what the first said.
/// The test above, on one of the two roads.
/// The test above, on one of the two roads.
/// The test above, on one of the two roads.
/// The test above, on one of the two roads.
/// they say from source, the notes of its admitted declarations included.
/// Three more things that take the bare word `Path` from the header's item, and give it back when they go, with no line of the goal's declaration
/// through a data type of `K`.
/// touched and nothing above it declared. Each row: the header, what stands below the goal before, and the same two after. The text goes there and back
/// twice over one cache, and after each step a run over the cache says what a run from source says.
/// what that stands for, and where what it waits for is (s7 §7.2, a note of the kind `waiting-term` and
/// What the record lists as resting on a hole in `P` is of `P`'s items alone. `A` brings `P` before its child. So one process begins `P`, finds the path, and meanwhile checks the
/// Where two reports differ: the paths, each with both values.
/// word all the same, so the goal has the longer word. Then the declaration goes. While it stands the header gives no way to write the word for one item.
abbrev g : ℕ → ℕ
abbrev h : ℕ → ℕ
abbrev id : {A : Type 0} → A → A
abbrev x : ℕ → ℕ → ℕ
const BASE: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev pub plus : ℕ → ℕ → ℕ\nplus zero m = m\nplus (suc n) m = suc (plus n m)\n\nabbrev pub plus-zero : (n : ℕ) → Id ℕ (plus n zero) n\nplus-zero n = ?\n";
const MID: &str = "from t.Base use ℕ, zero, plus, plus-zero\n\nabbrev pub twice : (n : ℕ) → Id ℕ (plus (plus n zero) zero) (plus n zero)\ntwice n = plus-zero (plus n zero)\n";
const TOP: &str = "from t.Base use ℕ, zero, suc, plus\nfrom t.Mid use twice\n\nabbrev pub one : ℕ\none = suc zero\n\nabbrev pub first : (n : ℕ) → Id ℕ (plus zero n) n\nfirst n = ?\n\nabbrev pub second : (n : ℕ) → Id ℕ (plus one n) (suc n)\nsecond n = ?here\n";
const WAITS: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev idf : {A : Type 0} → A → A\nidf x = x\n\nabbrev pub p : ℕ\np = let x : ℕ = idf {A = ?} (suc zero) in ?\n";
fn a_call_that_is_read_off_a_closure_reads_alike_from_the_cache() {
fn a_dependency_librarys_holed_module_is_loaded_and_reported_as_from_source() {
fn a_files_goals_are_whole_after_a_check_of_the_folder() {
fn a_forged_holes_line_brings_no_assumption_in_unreported() {
fn a_goals_normal_form_follows_a_body_it_went_through() {
fn a_goals_number_goes_by_the_shape_of_its_declaration() {
fn a_goals_operator_for_a_type_of_paths_follows_the_header_and_the_library() {
fn a_goals_text_follows_how_a_constructor_in_a_written_call_is_spelled() {
fn a_goals_text_follows_how_a_constructor_is_spelled() {
fn a_goals_word_for_a_type_of_paths_follows_a_refused_declaration_of_that_name() {
fn a_goals_word_for_a_type_of_paths_follows_whatever_takes_the_word_from_the_header() {
fn a_hole_two_modules_down_is_named_from_the_cache_too() {
fn a_mutual_block_with_a_hole_is_cached_and_a_loaded_modules_reports_are_in_file_order() {
fn a_reused_declaration_still_says_what_its_metavariable_stands_for() {
fn a_reused_goal_keeps_a_record_whose_fields_are_not_listed() {
fn a_run_without_the_flag_uses_nothing_holed_and_leaves_the_files_alone() {
fn a_sketch_that_reads_the_constant_of_an_unfold_in_is_cached() {
fn a_sketch_that_recurses_on_its_second_argument_is_served_from_the_cache() {
fn a_tree_of_holes_is_served_from_the_cache_and_says_what_a_run_from_source_says() {
fn an_imported_module_s_note_on_a_goals_implicit_binders_is_left_out_with_the_goal() {
fn an_imported_module_s_notes_on_what_its_goals_show_are_left_out_with_the_goals() {
fn dependency(rig: Rig) {
fn differences(a: &serde_json::Value, b: &serde_json::Value) -> Vec<String> {
fn filling_one_hole_elaborates_that_declaration_alone() {
fn fresh(tag: &str) -> PathBuf {
fn order(rig: Rig) {
fn report(out: &Output) -> serde_json::Value {
fn sans_summaries(err: &str) -> String {
fn served(rig: Rig) {
fn text(out: &Output) -> (String, String) {
fn the_cache_says_how_the_sessions_terms_came_in() {
fn the_record_does_not_list_a_childs_hole_for_its_parent() {
fn unflagged(rig: Rig) {
fn what_stands_above_a_module_that_waited_for_another_is_still_loaded_for_the_hole_beneath() {
fn with_header_lines(path: &Path, change: &dyn Fn(&str) -> String) {
g n = h n
h (suc n) = n
h zero = zero
id a = a
impl Drop for Rig {
impl Rig {
mod common;
struct Rig {
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
x (suc m) (suc k) = x m k
x (suc m) zero = ?xp
x zero (suc k) = x (id (g k)) k
x zero zero = zero
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
