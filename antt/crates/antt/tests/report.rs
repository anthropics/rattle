





























                        "lengths differ ({} vs {} lines)",
                        *x = serde_json::json!(0);
                        .is_some_and(|f| f.split_whitespace().any(|f| f == "--allow-holes"))
                        pretty.lines().count()
                        r.starts_with("message:") || r.starts_with("nf:") || r.starts_with("flags:")
                        want.lines().count(),
                        zero(x, all_numbers || k == "steps");
                        || k.ends_with("_peak_bytes")
                        || k.ends_with("_peak_charged_bytes")
                        || k.ends_with("_steps")
                        || k.starts_with("metas_")
                    "{}: stdout is not JSON ({e}); stderr: {}",
                    )
                    .expect("a name")
                    .join(format!("antt-test-cache-{}", common::unique())),
                    .join(format!("antt-test-cache-{}", common::unique())),
                    .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
                    .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
                    .or_else(|| n["name"].as_str())
                    .to_string()
                    format!(
                    if k.ends_with("_micros")
                    l.trim().strip_prefix("-- ").is_some_and(|r| {
                    r.starts_with("message:") || r.starts_with("nf:") || r.starts_with("flags:")
                    r.strip_prefix("flags:")
                    rel.display(),
                    std::thread::sleep(std::time::Duration::from_millis(20))
                    String::from_utf8_lossy(&out.stderr)
                    {
                    }
                    } else {
                    })
                "ANTT_CACHE_DIR",
                "ANTT_CACHE_DIR",
                "clauses",
                "confirmation",
                "signature",
                "terms",
                "unification",
                "zonking"
                "{} differs from {}: {first}",
                "{}: a `-- flags:` line must stand right after line 1",
                && a["memory"]["kernel_peak_bytes"].as_u64() > Some(0),
                ));
                .any(|f| !f.to_string_lossy().ends_with(".decls.oantt")),
                .any(|l| l.trim().starts_with("-- flags:"))
                .any(|r| {
                .args(args)
                .current_dir(&dir)
                .enumerate()
                .env("ANTT_CACHE_DIR", cache)
                .env_remove("ANTT_CACHE_DEBUG")
                .find(|(_, (a, b))| a != b)
                .find(|d| d["name"] == name)
                .iter()
                .iter()
                .join(format!("antt-test-cache-{}", common::unique())),
                .join(format!("antt-test-cache-{}", common::unique())),
                .join(format!("antt-test-cache-{}", common::unique())),
                .lines()
                .map(|(i, (a, b))| format!("line {}:\n  golden: {a}\n  actual: {b}", i + 1))
                .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
                .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
                .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
                .map_while(|l| l.trim().strip_prefix("-- "))
                .output()
                .skip(1)
                .skip(1)
                .skip_while(|l| {
                .take_while(|r| {
                .unwrap_or_else(|| panic!("no {name}")),
                .unwrap_or_else(|| {
                .zip(pretty.lines())
                // (a fresh, private artifact cache per command, under cargo's target tmp dir: the
                // (a fresh, private artifact cache per command, under cargo's target tmp dir: the
                // (likewise: `a_report_gives_each_declarations_toil_beside_its_limit`)
                // (likewise: `a_report_gives_the_largest_single_task_beside_the_sums`)
                // (likewise: `a_report_says_where_the_elaborations_steps_went`)
                // test neither reads another build's artifacts nor depends on which test ran first)
                // test neither reads another build's artifacts nor depends on which test ran first)
                continue;
                copy_dir(&p, &q);
                copy_dir(&p, &q);
                Err(e) if e.kind() == std::io::ErrorKind::ExecutableFileBusy => {
                failures.push(format!(
                files_under(&e.path(), out);
                for (k, x) in m.iter_mut() {
                golden.strip_prefix(&root).unwrap_or(golden).display()
                n.as_str()
                option_env!("CARGO_TARGET_TMPDIR")
                option_env!("CARGO_TARGET_TMPDIR")
                out => return out.expect("the variant runs"),
                out.push(e.path());
                out.push(p);
                peak(n, &format!("{task}_peak_bytes")),
                peak(n, &format!("{task}_peak_charged_bytes")),
                rel.display()
                rel.display(),
                std::fs::copy(&p, &q).expect("copy");
                std::fs::copy(&p, &q).expect("copy");
                steps.remove("largest_task");
                steps.remove("phases");
                steps.remove("spent");
                steps.remove("toil");
                walk(&p, out);
                }
                }
                })
                })
                })
                });
             abbrev f : (A : Type 0) (x : A) → P A x\nf A «use» = {body}\n"
            "--allow-holes",
            "--no-cache",
            ":15:35: note: this stands under a face or hypothesis that can never hold here"
            "antt-project.json",
            "ANTT_CACHE_DIR",
            "ANTT_CACHE_DIR",
            "ANTT_CACHE_DIR",
            "assumed",
            "can never hold here (it reads `i = 0 ∧ i = 1`), so it is not checked or used"
            "clauses_unconfirmed",
            "data P (A : Type 0) : A → Type 0 where\n  p : (a : A) → P A a\n\n\
            "depends_on_unadmitted",
            "errors",
            "from L.Base use ℕ, zero, suc, Q, q\n\nr : Q (suc (suc zero))\nr = q\n\nt : Q L.function\nt = r\n",
            "from L.Base use ℕ, zero, suc\n\nunfoldable pub function : ℕ\nfunction = suc (suc zero)\n",
            "from p.Low.Broken use 𝟙\n\nabbrev pub id : 𝟙 → 𝟙\nid x = x\n",
            "from p.Low.Holes use 𝟚, tt, later\n\nabbrev pub lt : 𝟚\nlt = later tt\n",
            "from p.Low.Nat use ℕ, zero, suc, two\n\nabbrev pub three : ℕ\nthree = suc two\n",
            "from p.Low.Noted use 𝟛, a\n\nabbrev pub aa : 𝟛\naa = a\n",
            "from p.Low.Two use Two, ff, tt, not\n\npub record Box : Type 0 where\n  pub it : Two\n\npub data Three : Type 0 where\n  a b c : Three\n\nabbrev pub x : Two\nx = {body}\n\nabbrev pub y : Box\ny = record {{ it = x }}\n\nabbrev pub flip : Two → Two\nflip t = go t\n  where\n    go : Two → Two\n    go u = not u\n\nabbrev pub same : Id {{0}} Two (flip ff) tt\nsame = refl\n\nmutual\n  pub data S0 : Type 0 where\n    c00 : S0\n    c01 : S1 → S0\n  pub data S1 : Type 0 where\n    c10 : S1\n    c11 : S0 → S1\n\nabbrev pub s : S1\ns = c10\n\nabbrev pub bad : Two\nbad = Two\n\nabbrev pub x : Two\nx = tt\n"
            "from package.p.Low.Clean use 𝟜, p, flip\n\nabbrev pub pp : 𝟜\npp = flip (flip p)\n",
            "goal_count",
            "kind",
            "l/B.antt",
            "l/Base.antt",
            "l/Lib.antt",
            "name",
            "notes",
            "obligations",
            "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev idle : Type 1\nidle = Type 0\n\npub ℕ-isSet : IsSet ℕ\nunfolding idle\nℕ-isSet = hlevel\n\nabbrev pub two : ℕ\ntwo = suc (suc zero)\n\nabbrev bad : ℕ\nbad = ℕ\n\nabbrev worse : ℕ\nworse = suc bad\n",
            "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub data Q : ℕ → Type 0 where\n  q : Q (suc (suc zero))\n",
            "pub data 𝟙 : Type 0 where\n  ★ : 𝟙\n\noops : 𝟙\noops = (★\n",
            "pub data 𝟚 : Type 0 where\n  ff : 𝟚\n  tt : 𝟚\n\nabbrev pub later : 𝟚 → 𝟚\nlater n = ?\n",
            "pub data 𝟛 : Type 0 where\n  a : 𝟛\n  b : 𝟛\n  c : 𝟛\n\nabbrev idle : Type 1\nidle = Type 0\n\npub 𝟛-isSet : IsSet 𝟛\nunfolding idle\n𝟛-isSet = hlevel\n",
            "pub data 𝟜 : Type 0 where\n  p : 𝟜\n  q : 𝟜\n\nabbrev pub flip : 𝟜 → 𝟜\nflip p = q\nflip q = p\n",
            "pub mod Base\nmod B\nunfoldable pub from L.B use function\n",
            "report",
            "signature_carries": [],
            "signature_carries": [{"definition": up, "mentions": 2, "unused_parameters": 3}],
            "span",
            "src/App/Holes.antt",
            "src/App/Use.antt",
            "src/App/UseBroken.antt",
            "src/App/UseClean.antt",
            "src/App/UseHoles.antt",
            "src/App/UseNoted.antt",
            "src/Low/Broken.antt",
            "src/Low/Clean.antt",
            "src/Low/Holes.antt",
            "src/Low/Nat.antt",
            "src/Low/Noted.antt",
            "status"
            "taken": ["n", "m", "w", "k"],
            "taken": ["n", "m", "w", "k"],
            "u/Lib.antt",
            "unused": ["k"],
            "unused": ["m", "w", "k"],
            "used_by_the_body_alone": ["m", "w"],
            "used_by_the_body_alone": ["n"],
            "{a}"
            "{d}"
            "{file_key}"
            "{m}"
            "{n}: {d}"
            "{span}"
            "{}",
            "{}",
            "{}",
            "{}: {stamped:?} against {build}",
            && err.contains("has no build id")
            && err.contains("runs without the cache"),
            && files
            && said.contains("% went to comparisons (unification)")
            && said.contains("which is where a computation that blows up shows")
            && said.ends_with("; `--step-limit N` sets the step limit"),
            && stdout.contains(" — what to try: docs/slow-checks.md in antt's source tree"),
            )
            )
            ));
            ));
            );
            .all(|a| is_hash(&a["interface_hash"]) && is_hash(&a["body_hash"])),
            .all(|o| o == "loaded from the cache")
            .any(|a| a["memory"]["elaboration_peak_bytes"] != a["memory"]["kernel_peak_bytes"]),
            .arg("Blocks.antt")
            .arg("Calls.antt")
            .arg("report")
            .arg("report")
            .arg("report")
            .arg("report")
            .arg("report")
            .arg("report")
            .arg("report")
            .arg("report")
            .arg("src/App/Use.antt")
            .arg("src/Spent.antt")
            .arg(&file)
            .arg(&file)
            .arg(&file)
            .arg(command)
            .arg(file)
            .args(["--no-cache", "Largest.antt"])
            .args(["--no-cache", "Phases.antt"])
            .args(["report", "--allow-holes", "Guess.antt"])
            .args(["report", "--no-cache", "--allow-holes"])
            .args(["report", "--no-cache"])
            .args(args)
            .args(args)
            .args(args)
            .args(args)
            .args(arguments)
            .args(flags)
            .args(flags)
            .args(flags)
            .args(flags)
            .args(flags)
            .args(flags)
            .args(flags)
            .as_array()
            .as_str()
            .as_str()
            .as_str()
            .as_u64()
            .clone()
            .clone()
            .clone()
            .clone()
            .clone()
            .clone()
            .clone()
            .clone()
            .clone()
            .clone()
            .code()
            .collect()
            .collect()
            .collect()
            .collect()
            .collect()
            .collect::<Vec<_>>(),
            .collect::<Vec<_>>();
            .contains("generated from this declaration"),
            .current_dir(&dir)
            .current_dir(&dir)
            .current_dir(&dir)
            .current_dir(&dir)
            .current_dir(&dir)
            .current_dir(&dir)
            .current_dir(&dir)
            .current_dir(&dir)
            .current_dir(&dir)
            .current_dir(&dir)
            .current_dir(&dir)
            .current_dir(&root)
            .env(
            .env(
            .env("ANTT_CACHE_DIR", &cache)
            .env("ANTT_CACHE_DIR", &cache)
            .env("ANTT_CACHE_DIR", &cache)
            .env("ANTT_CACHE_DIR", &cache)
            .env("ANTT_CACHE_DIR", dir.join("cache"))
            .env("ANTT_CACHE_DIR", dir.join("cache"))
            .env("ANTT_CACHE_DIR", dir.join("cache"))
            .env_remove("XDG_RUNTIME_DIR")
            .env_remove("XDG_RUNTIME_DIR")
            .env_remove("XDG_RUNTIME_DIR")
            .env_remove("XDG_RUNTIME_DIR")
            .env_remove("XDG_RUNTIME_DIR")
            .env_remove("XDG_RUNTIME_DIR")
            .expect("a list")
            .expect("antt runs")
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
            .expect("antt runs");
            .expect("antt runs");
            .expect("antt runs");
            .expect("antt.kernel_build")
            .expect("dear")
            .expect("declared")
            .expect("exited")
            .expect("heavy")
            .expect("two")
            .filter(|w| w.starts_with("antt-checked-"))
            .find(|d| d["name"] == "heavy")
            .find(|d| d["name"] == n)
            .find(|d| d["name"] == name)
            .find(|d| d["name"] == name)
            .find(|d| d["name"] == name)
            .find(|d| d["name"] == name)
            .find(|d| d["name"] == name)
            .find(|d| d["name"] == name)
            .find(|m| m["name"] == name)
            .is_some_and(|m| m.starts_with("`idle` is an `abbrev`")),
            .is_some_and(|s| s.len() == 64 && s.bytes().all(|b| b.is_ascii_hexdigit()))
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter())
            .map(|(k, v)| (k.clone(), v.as_u64().expect("a number")))
            .map(|a| a["name"].as_str().expect("a name").to_string())
            .map(|d| d["memory"][decl_key].as_u64().unwrap())
            .map(|d| d["steps"]["toil"].clone())
            .map(|m| m["origin"].as_str().expect("origin").to_string())
            .map(|n| n.as_str().expect("a name").to_string())
            .map(|n| {
            .max()
            .output()
            .output()
            .output()
            .output()
            .output()
            .output()
            .output()
            .output()
            .output()
            .output()
            .output()
            .output()
            .output()
            .output()
            .output()
            .split(char::is_whitespace)
            .status
            .to_string()
            .unwrap()
            .unwrap();
            .unwrap_or_else(|| panic!("`{name}` is not listed in {m}"))
            .unwrap_or_else(|| panic!("no declaration {name}"))
            .unwrap_or_else(|| panic!("no entry for {name} in {doc}"));
            .unwrap_or_else(|| panic!("no {name}"))
            .unwrap_or_else(|| panic!("no {name}"))
            .unwrap_or_else(|| panic!("no {name}"))
            .unwrap_or_else(|| panic!("no {name}"))["steps"]["toil"]
            .unwrap_or_else(|| panic!("{n}"))["memory"][which]
            .unwrap_or_else(|| panic!("{n}.memory.{which}"))
            // (a fresh, private artifact cache per command, under cargo's target tmp dir: the
            // (a fresh, private artifact cache per command, under cargo's target tmp dir: the
            // (a fresh, private artifact cache per command, under cargo's target tmp dir: the
            // (figures an author reads to make a proof cheaper, all numbers:
            // (into the repository's own fixtures, whose `mod` lines are written by hand)
            // `a_report_splits_elaboration_steps_by_phase` pins what they must satisfy)
            // test neither reads another build's artifacts nor depends on which test ran first)
            // test neither reads another build's artifacts nor depends on which test ran first)
            // test neither reads another build's artifacts nor depends on which test ran first)
            // the first differing line, for a readable failure
            [
            ]
            _ => {}
            a["memory"]["elaboration_peak_bytes"].as_u64() > Some(0)
            assert!(charged >= rows, "{n}, {task}: {charged} against {rows}");
            assert!(number(&largest[sum]) <= number(&steps[sum]), "{d}");
            assert_eq!(number(&largest[sum]) == 0, number(&steps[sum]) == 0, "{d}");
            by_phase.keys().map(String::as_str).collect::<Vec<_>>(),
            by_phase.values().sum::<u64>(),
            cmd.arg("--allow-holes");
            continue;
            continue;
            d.remove("depends_on");
            d.remove("kernel");
            d["steps"]["elaboration"].as_u64().expect("steps"),
            decls
            doc["counters"][file_key].as_u64(),
            Err(e) => {
            f.display()
            failures.push(format!(
            failures.push(format!(
            if e.path().is_dir() {
            if let Some(steps) = d.get_mut("steps").and_then(|s| s.as_object_mut()) {
            if p.is_dir() {
            if p.is_dir() {
            if p.is_dir() {
            keys.contains_key("stopped") && keys.contains_key("declaration_reports"),
            let (p, q) = (e.path(), to.join(e.file_name()));
            let (p, q) = (e.path(), to.join(e.file_name()));
            let (rows, charged) = (
            let _ = std::fs::remove_dir_all(&self.0);
            let first = want
            match Command::new(exe)
            Ok(v) => antt_elab::report::keys_sorted(normalized(v)),
            option_env!("CARGO_TARGET_TMPDIR")
            option_env!("CARGO_TARGET_TMPDIR")
            option_env!("CARGO_TARGET_TMPDIR")
            out.status.code(),
            out.status.code(),
            out.status.code(),
            out.status.code(),
            peak(n, "elaboration_peak_bytes") > 0 || n == "ℕ",
            r#"{"name": "U", "src": "u", "mounts": {"L": "l"}}"#,
            return;
            s.lines()
            s.lines()
            serde_json::Value::Array(a) => a.iter_mut().for_each(|x| zero(x, all_numbers)),
            serde_json::Value::Number(_) if all_numbers => *v = serde_json::json!(0),
            serde_json::Value::Object(m) => {
            Some(0),
            Some(exit),
            Some(exit),
            Some(largest),
            span["file"].as_str().is_some_and(|f| f.ends_with(tail)),
            stamped.iter().all(|w| w.ends_with(build)),
            std::fs::write(golden, &pretty).expect("golden written");
            String::from_utf8_lossy(&out.stderr)
            String::from_utf8_lossy(&out.stderr)
            String::from_utf8_lossy(&out.stderr)
            String::from_utf8_lossy(&out.stderr).into_owned(),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            {
            }
            }
            }
            }
            }
            }
            }
            }
            } else if p.to_string_lossy().ends_with(".report.json") {
            } else {
            } else {
            } else {
            })
         (lc : (a b c : ℕ) → f a (f b c) ≡ f b (f a c)) (a b p q r s t u v w x y : ℕ)\n  \
         abbrev heavy : Id ℕ (ten * (ten * ten)) (ten * ten * ten)\nheavy = refl\n",
         abbrev id : {A : Type 0} → A → A\nid a = a\n\n\
         abbrev plain : Id ℕ (ten * ten) (ten * ten)\nplain = refl\n\n\
         abbrev plain : ℕ\nplain = id (id (suc zero))\n\n\
         abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a\nrefl {a = a} = λ _. a\n\n\
         abbrev small : Id ℕ (ten + ten) (ten + ten)\nsmall = refl\n\n\
         abbrev ten : ℕ\nten = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))\n\n\
         abbrev ten : ℕ\nten = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))\n\n\
         abbrev ten : ℕ\nten = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))\n\n\
         abbrev ten : ℕ\nten = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))\n\n\
         abbrev twice : Two → Id ℕ (ten * (ten * ten)) (ten * ten * ten)\ntwice ff = refl\ntwice tt = refl\n",
         data P : Ty → Type 0 where\n  mkP : (T : Ty) → P T\n\n\
         data Q : Ty → Type 0 where\n  mkQ : (T : Ty) → Q T\n\n\
         data Two : Type 0 where\n  ff tt : Two\n\n\
         data Way : ℕ → ℕ → Type 0 where\n  base : Way zero zero\n  more : (n m : ℕ) → Way n m → Way (suc n) (suc n)\n\n\
         f : ℕ → ℕ\nf n = n\n\ng : ℕ → ℕ\ng n = ?\n\n\
         infix 4 ◌≡◌\nabbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]\n\n\
         infixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + m = m\nsuc n + m = suc (n + m)\n\n\
         infixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + m = m\nsuc n + m = suc (n + m)\n\n\
         infixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + m = m\nsuc n + m = suc (n + m)\n\n\
         infixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + m = m\nsuc n + m = suc (n + m)\n\n\
         infixl 7 ◌*◌\nabbrev ◌*◌ : ℕ → ℕ → ℕ\nzero * m = zero\nsuc n * m = m + n * m\n\n\
         infixl 7 ◌*◌\nabbrev ◌*◌ : ℕ → ℕ → ℕ\nzero * m = zero\nsuc n * m = m + n * m\n\n\
         infixl 7 ◌*◌\nabbrev ◌*◌ : ℕ → ℕ → ℕ\nzero * m = zero\nsuc n * m = m + n * m\n\n\
         infixl 7 ◌*◌\nabbrev ◌*◌ : ℕ → ℕ → ℕ\nzero * m = zero\nsuc n * m = m + n * m\n\n\
         mod _ (T : Ty) (pf : P T) where\n  abbrev h : Ty\n  h = arr T T\n\n  lem : Q h\n  lem = mkQ (arr T T)\n",
         mod _ {n m : ℕ} (w : Way n m) (k : ℕ) where\n  up : ℕ\n  up = suc n\n\n  step : Way up up → Way (suc n) (suc n)\n  step _ = more n m w\n",
         Of : Id ℕ (ten * (ten * ten)) (ten * ten * ten) → Type 0\nOf p = ℕ\n\nabbrev dear : Of refl → ℕ\ndear x = zero\n",
         Of : Id ℕ (ten * ten * (ten * ten)) (ten * (ten * ten) * ten) → Type 0\nOf p = ℕ\n\nabbrev dear : Of refl → ℕ\ndear x = zero\n",
         probed : T (f zero) → E\nprobed q = {! assumption !}\n";
         refused : T (g zero) → T (f zero) → E\nrefused p q = assumption\n\n\
         two : (f : ℕ → ℕ → ℕ) (ac : (a b c : ℕ) → f (f a b) c ≡ f a (f b c)) (cm : (a b : ℕ) → f a b ≡ f b a)\n    \
         two f ac cm lc a b p q r s t u v w x y = (simp cm refl , simp (ac, cm, lc) refl)\n";
         → (f a b ≡ f b a) × (f (f a b) (f p (f q (f r (f s (f t (f u (f v (f w (f x y))))))))) ≡ f (f y (f x w)) (f (f (f q p) (f (f v u) a)) (f (f t r) (f s b))))\n\
        !mentioned.iter().any(|n| n.ends_with(".@abbrev")),
        "a project whose modules are accepted or with holes → 0"
        "a skipped declaration under the flag → 1"
        "accepted:with-holes → 0"
        "data N : Type 0 where\n  z : N\n\nabbrev «in» : {«use» : Type 0} → «use» → N\n«in» x = z\n\nabbrev s : N\ns = «in» _\n",
        "data Ty : Type 0 where\n  unit : Ty\n  arr : Ty → Ty → Ty\n\n\
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev oops : ℕ\noops = nope\n\nabbrev todo : ℕ\ntodo = suc ?k\n\nabbrev two : ℕ\ntwo = suc (suc zero)\n\nabbrev dead : (i : 𝕀) → [ i = 0 ] → ℕ\ndead i = [ i = 0 ↦ zero | i = 1 ↦ zero ]\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n\nabbrev double : ℕ → ℕ\ndouble zero = zero\ndouble (suc n) = suc (suc (double n))\n\nabbrev ten : ℕ\nten = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))\nabbrev many : ℕ\nmany = double (double (double (double (double (double (double (double (double (double ten)))))))))\n\nabbrev big : Id {0} ℕ (double (double many)) (double many + double many)\nbig = refl\n\nabbrev small : Id {0} ℕ (suc zero + suc zero) (suc (suc zero))\nsmall = refl\n",
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nabbrev ◌+◌ : ℕ → ℕ → ℕ\nzero + n = n\nsuc m + n = suc (m + n)\n\nabbrev small : ℕ\nsmall = zero\n\nabbrev sixteen : ℕ\nsixteen = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))))\n\nabbrev big : ℕ\nbig = ((sixteen + sixteen) + (sixteen + sixteen)) + ((sixteen + sixteen) + (sixteen + sixteen))\n\nabbrev T : ℕ → Type 0\nT zero = ℕ\nT (suc n) = T n\n\nabbrev computes : T big\ncomputes = zero\n\nabbrev after : ℕ\nafter = zero\n\nabbrev heavy : ℕ → ℕ\nheavy y = ((y + sixteen) + (sixteen + sixteen)) + ((sixteen + y) + (sixteen + sixteen))\n\nabbrev thin : ℕ → ℕ\nthin x = go x\n  where\n    go : ℕ → ℕ\n    go y = ((y + sixteen) + (sixteen + sixteen)) + ((sixteen + y) + (sixteen + sixteen))\n",
        "every declaration installed from the cache, not re-elaborated"
        "expected the report goldens under fixtures/surface, found {}",
        "from p.Low.Two use Two, tt\n\nabbrev pub later : Two → Two\nlater n = ?\n\nabbrev pub uses : Two\nuses = later tt\n",
        "located at `big`"
        "p.Low.Noted",
        "pick an existing core fixture for the refusal check"
        "pub data Two : Type 0 where\n  ff tt : Two\n\nabbrev pub not : Two → Two\nnot ff = tt\nnot tt = ff\n",
        "src/App/Holes.antt",
        "src/Low/Two.antt",
        "the flag on a core file is a usage error"
        "the run wrote artifacts and record packs: {files:?}"
        "the same file without the flag → 1"
        "Toil.antt",
        "{build}"
        "{build}"
        "{data}"
        "{dear:?}"
        "{dear}"
        "{doc}"
        "{doc}"
        "{doc}"
        "{doc}"
        "{doc}"
        "{doc}"
        "{doc}"
        "{d}"
        "{err}"
        "{first}"
        "{flip}"
        "{flip}"
        "{flip}"
        "{lines}"
        "{mentioned:?}"
        "{msg}"
        "{nat}"
        "{nat}"
        "{notes:?}"
        "{plain:?}"
        "{plain}"
        "{plus:?}"
        "{s1}"
        "{said}"
        "{same}"
        "{spent}"
        "{spent}"
        "{stdout}"
        "{stdout}"
        "{stdout}{stderr}"
        "{stopped}"
        "{stopped}"
        "{task}: {stopped}"
        "{twice}"
        "{typed}"
        "{t}"
        "{warm}"
        "{x}"
        "{y}"
        "{} report golden(s) out of date (ANTT_BLESS_REPORT_GOLDENS=1 renews them — read the diff):\n{}",
        "{}",
        &["--no-cache", "--step-limit", &limit],
        &["report", "src/Top.antt"],
        &base.join("cache-of-other"),
        &dir,
        &dir,
        &file,
        &file,
        &file,
        &file,
        &other,
        &report(&["--no-cache", "src/App/UseNoted.antt"], 0),
        &workspace_root().join("fixtures/surface/libraries/incr"),
        &workspace_root().join("fixtures/surface/libraries/incr"),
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
        ("admitted".into(), "rejected".into())
        ("antt-project.json", "{ \"name\": \"p\" }\n"),
        ("elab_peak_bytes", "elaboration_peak_bytes"),
        ("elab_peak_charged_bytes", "elaboration_peak_charged_bytes"),
        ("kernel_peak_bytes", "kernel_peak_bytes"),
        ("kernel_peak_charged_bytes", "kernel_peak_charged_bytes"),
        ("l/antt-project.json", r#"{"name": "L", "src": "."}"#),
        (&"simp".into(), &"simp".into())
        (&dear["tactic"], &cheap["tactic"]),
        (&false.into(), &true.into())
        (&recorded["reused"], &reused["reused"]),
        (0, 0)
        (0, 0),
        (at(most), at(most / 10 * 9)),
        (d["steps"]["phases"].as_object().expect("phases").iter())
        (decls.iter().find(|d| d["name"] == "dear"))
        (decls.iter().find(|d| d["name"] == "two"))
        (decls.iter().find(|d| d["name"] == name))
        (doc["declarations"].as_array().expect("declarations").iter())
        (doc["declarations"].as_array().expect("declarations").iter())
        (doc["declarations"].as_array().expect("declarations").iter())
        (doc["declarations"].as_array().expect("declarations").iter())
        (doc["declarations"].as_array().expect("declarations").iter())
        (doc["declarations"].as_array().expect("declarations").iter())
        (doc["declarations"].as_array().expect("declarations").iter())
        (hashed.iter())
        (list.as_array().expect("a list").iter())
        (m["declaration_reports"].as_array().expect("a list").iter())
        (nat["declaration_reports"]
        (plain["clauses"], plain["confirmation"]),
        (steps("oops", "elaboration"), steps("oops", "kernel")),
        (v.as_array().expect("a list").iter())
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
        .all(|d| d["name"] != "two"),
        .arg("check")
        .arg("report")
        .arg(&file)
        .arg(&file)
        .arg(&file)
        .arg(&file)
        .arg(dir.join("u/Lib.antt"))
        .args([
        .args(["report", "--no-cache"])
        .args(["report", "--no-cache"])
        .args(["report", "--no-cache"])
        .args(["report", "src/Top.antt"])
        .as_array()
        .as_array()
        .as_array()
        .as_array()
        .as_array()
        .as_array()
        .as_array()
        .as_str()
        .as_str()
        .canonicalize()
        .clone();
        .collect();
        .collect();
        .collect();
        .collect();
        .count();
        .current_dir(&dir)
        .current_dir(&dir)
        .env(
        .env(
        .env("ANTT_CACHE_DIR", &cache)
        .env("ANTT_CACHE_DIR", &cache)
        .env_remove("XDG_RUNTIME_DIR")
        .expect("a name")
        .expect("a table");
        .expect("antt runs");
        .expect("antt runs");
        .expect("antt runs");
        .expect("antt runs");
        .expect("antt runs");
        .expect("antt runs");
        .expect("antt runs");
        .expect("antt.kernel_build");
        .expect("auxiliaries");
        .expect("declarations")
        .expect("declarations")
        .expect("declarations")
        .expect("one JSON document");
        .expect("two tasks");
        .expect("workspace root")
        .expect("ℕ")
        .filter(|d| d["reused"] == true)
        .find(|d| d["name"] == "ℕ")
        .flatten())
        .into_iter()
        .into_iter()
        .iter()
        .iter()
        .iter()
        .iter())
        .iter())
        .join("../..")
        .join(format!("antt-report-build-bin-{}", std::process::id()));
        .map(String::as_str)
        .map(|a| a["name"].as_str().expect("a name").to_string())
        .map(|b| format!("{b:02x}"))
        .map(|d| d["steps"]["kernel"].as_u64().unwrap())
        .map(|e| e["name"].as_str().expect("a name"))
        .map(|task| (task, largest[task].as_u64().expect("a number")))
        .map_or_else(|| base.clone(), std::path::PathBuf::from)
        .max_by_key(|(_, steps)| *steps)
        .output()
        .output()
        .output()
        .output()
        .output()
        .output()
        .output()
        .rsplit_once(".bid-")
        .strip_prefix("src-")
        .sum();
        .to_string();
        .unwrap()
        .unwrap_or_else(|e| panic!("{e}: {}", String::from_utf8_lossy(&out.stderr)));
        .unwrap_or_else(|| panic!("{build}"));
        .unwrap_or_else(|| panic!("{build}"));
        // (a flags line past the header block would be ignored silently: refuse it)
        // (neither ℕ's elaboration nor its check holds a value)
        // a fixture whose header carries `-- flags: --allow-holes` is reported under that
        // flag (fixtures/README.md "Surface-language fixtures")
        0,
        0,
        1,
        1,
        2,
        5_000 < so_far && so_far < number(&dear["steps"]),
        [
        ["p.App.Holes.later", "p.Low.Two.Two"]
        ["p.App.Use.Box", "p.App.Use.x"],
        ["p.App.Use.S0", "p.App.Use.S1"],
        ["p.Low.Two.Two", "p.Low.Two.not"],
        ["p.Low.Two.Two", "p.Low.Two.not"],
        ["Prim.Id", "p.App.Use.flip", "p.Low.Two.Two"],
        ]
        ])
        antt.remove("kernel_build");
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(!modules.is_empty());
        assert!(!rows.is_empty() && rows.len() <= 5, "{spent}");
        assert!(!stamped.is_empty(), "{}: no build stamp", f.display());
        assert!(figures.windows(2).all(|w| w[0] >= w[1]), "{spent}");
        assert!(peak(n, "kernel_peak_bytes") > 0 || n == "ℕ", "{n}: {d}");
        assert!(spent["solved_late"].is_array(), "{spent}");
        assert!(t["kernel"].as_u64() <= t["allowed"].as_u64(), "{d}");
        assert!(t["kernel"].is_u64() && t["elaboration"].is_u64(), "{d}");
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(a["memory"], b["memory"], "{}", a["name"]);
        assert_eq!(a["memory"], b["memory"], "{}", a["name"]);
        assert_eq!(a["name"], b["name"]);
        assert_eq!(all(doc), all(&anew));
        assert_eq!(d["status"], "admitted", "{d}");
        assert_eq!(is["reused"], true, "{name}: {is}");
        assert_eq!(m["elaborated_this_run"], false, "{m}");
        assert_eq!(m["reused_declarations"], 0, "{m}");
        assert_eq!(out.status.code(), Some(0));
        assert_eq!(spent["task_steps"], d["steps"]["elaboration"], "{d}");
        assert_eq!(t["allowed"], 1_600_000_000u64, "{d}");
        assert_eq!(was["depends_on"], is["depends_on"], "{name}");
        assert_eq!(was["depends_on"], is["depends_on"], "{other}");
        assert_eq!(was["kernel"], decl(&second, name)["kernel"], "{name}");
        assert_eq!(was["kernel"], is["kernel"], "{name}");
        assert_eq!(was["kernel"], is["kernel"], "{other}");
        assert_eq!(was["reused"], false, "{name}");
        borne["unfolded"],
        build
        build_of(&run(&copy, &["report", "src/Top.antt"], &cache)),
        by_name("oops")["errors"][0]["span"]["start"],
        by_phase.values().sum::<u64>(),
        change(&mut b);
        cmd.current_dir(&root).arg("report");
        cmd.env(
        Command::new(common::antt_program())
        Command::new(common::antt_program())
        common::write(&file, text(body)).unwrap();
        common::write(&p, b).expect("write a variant");
        common::write(&p, text).expect("write");
        common::write(&p, text).expect("write");
        d["steps"]["elaboration"].as_u64().expect("steps"),
        dear["unification"] > 10 * (dear.values().sum::<u64>() - dear["unification"]),
        decl(&cold, "step")["block_parameters"],
        decl(&cold, "up")["block_parameters"],
        decl(&report(&["--step-limit", &limit.to_string()]), "twice")["status"].clone()
        decls
        dir.join("Blocks.antt"),
        dir.join("Largest.antt"),
        dir.join("Phases.antt"),
        dir.join("src/Spent.antt"),
        dir.join("Toil.antt"),
        dir.join("Tw.antt"),
        doc
        doc["antt"]["kernel_build"]
        doc["declarations"].as_array().map(Vec::len),
        entries.sort();
        err.contains("antt cannot tell which build it is")
        err["span"]["start"],
        exe.len() >= 16 && exe.bytes().all(|b| b.is_ascii_hexdigit()),
        failures.is_empty(),
        failures.join("\n")
        failures.len(),
        first["declarations"].as_array().expect("declarations"),
        firsts
        fn drop(&mut self) {
        for _ in 0..50 {
        for d in decls.iter_mut().filter_map(|d| d.as_object_mut()) {
        for e in std::fs::read_dir(dir).expect("read_dir").flatten() {
        for e in std::fs::read_dir(from).expect("read_dir").flatten() {
        for e in std::fs::read_dir(from).expect("read_dir").flatten() {
        for p in entries {
        for sum in ["elaboration", "kernel"] {
        for task in ["elaboration", "kernel"] {
        format!(
        format!(
        goldens.len()
        goldens.len() >= 4,
        hash.len() == 64 && hash.bytes().all(|b| b.is_ascii_hexdigit()),
        hashed
        if bless {
        if flagged {
        if std::fs::read_to_string(&fixture).is_ok_and(|s| {
        if want != pretty {
        keys,
        largest["elaboration"].as_u64().unwrap(),
        largest["kernel"].as_u64().unwrap(),
        let (steps, largest) = (&d["steps"], &d["steps"]["largest_task"]);
        let (was, is) = (decl(&elaborated, name), decl(&installed, name));
        let (was, is) = (decl(&first, other), decl(&second, other));
        let by_phase = phases(d);
        let bytes = std::fs::read(f).expect("read");
        let decls = doc["declarations"].as_array().expect("declarations");
        let decls = doc["declarations"].as_array().expect("declarations");
        let decls = doc["declarations"].as_array().expect("declarations");
        let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("one document");
        let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("one document");
        let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("one document");
        let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("report is JSON");
        let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("stdout is JSON");
        let figures: Vec<u64> = rows.iter().map(|r| number(&r["times"])).collect();
        let fixture = golden.with_extension("").with_extension("antt");
        let flagged = std::fs::read_to_string(&fixture).is_ok_and(|s| {
        let got: serde_json::Value = match serde_json::from_slice(&out.stdout) {
        let keys = m.as_object().expect("an object");
        let largest = decls
        let m = (doc["modules"].as_array().expect("modules").iter())
        let modules = doc["modules"].as_array().expect("modules");
        let mut b = bytes.clone();
        let mut cmd = Command::new(common::antt_program());
        let mut entries: Vec<_> = entries.filter_map(Result::ok).map(|e| e.path()).collect();
        let n = d["name"].as_str().unwrap();
        let Ok(entries) = std::fs::read_dir(dir) else {
        let out = cmd.arg(rel).output().expect("antt runs");
        let out = Command::new(common::antt_program())
        let out = Command::new(common::antt_program())
        let out = Command::new(common::antt_program())
        let out = Command::new(common::antt_program())
        let out = Command::new(common::antt_program())
        let out = Command::new(common::antt_program())
        let out = Command::new(common::antt_program())
        let out = Command::new(common::antt_program())
        let out = Command::new(common::antt_program())
        let out = Command::new(common::antt_program())
        let out = Command::new(common::antt_program())
        let out = Command::new(common::antt_program())
        let p = bin_dir.join(name);
        let p = dir.join(path);
        let p = dir.join(path);
        let path = dir.join(file);
        let pretty = serde_json::to_string_pretty(&got).expect("serializes") + "\n";
        let ran = Command::new(common::antt_program())
        let rel = fixture.strip_prefix(&root).expect("under the root");
        let rows = spent["unfolded"].as_array().expect("a table");
        let spent = &d["steps"]["spent"];
        let stamped = text
        let t = &d["steps"]["toil"];
        let text = String::from_utf8_lossy(&bytes);
        let want = std::fs::read_to_string(golden).expect("golden readable");
        lines.contains(&format!("Q ({h} T pf)")) && !lines.contains("h.@abbrev"),
        listed(&cold, "𝟛-isSet")["notes"].as_array().map(Vec::len),
        listed,
        m.clone()
        match v {
        modules
        msg.contains("stopped at the step limit (2000 steps") && msg.contains("--step-limit"),
        named(".decls.oantt")
        names(&decl(&holes, "uses")["depends_on"]),
        names(&flip["depends_on"]),
        names(&s1["kernel"]["sorts"]),
        names(&same["depends_on"]),
        names(&x["depends_on"]),
        names(&y["depends_on"]),
        nat["errors"][0]["message"]
        notes[0]["message"]
        notes[0]["message"].as_str().unwrap().contains(
        number(&dear["steps"]) + number(&cheap["steps"]) <= number(&spent["task_steps"]),
        number(&dear["steps"]) > 4 * number(&cheap["steps"]),
        number(&largest["kernel"]) < number(&twice["steps"]["kernel"]),
        origins(&second)
        out.status.code(),
        p
        panic!("two calls, two rows: {spent}");
        panic!("{} stayed busy", exe.display());
        peak("after", "elaboration_peak_bytes"),
        peak("after", "kernel_peak_bytes"),
        peak("after", "kernel_peak_charged_bytes"),
        peak("computes", "elaboration_peak_bytes") > peak("small", "elaboration_peak_bytes"),
        peak("heavy", "kernel_peak_bytes") > peak("small", "kernel_peak_bytes"),
        peak("small", "elaboration_peak_bytes"),
        peak("small", "kernel_peak_bytes"),
        peak("small", "kernel_peak_charged_bytes"),
        peak("thin", "kernel_peak_bytes") >= peak("heavy", "kernel_peak_bytes"),
        phases(
        plain["steps"]["largest_task"]["kernel"], plain["steps"]["kernel"],
        plus["clauses"] > 0 && plus["confirmation"] > 0 && plus["terms"] > 0,
        reused,
        run(&["check", "--allow-holes", core]),
        run(&["check", "--allow-holes", holed]),
        run(&["check", "--allow-holes", library]),
        run(&["check", "--allow-holes", sig_hole]),
        run(&["check", holed]),
        s0["kernel"]["interface_hash"],
        s1["kernel"]["interface_hash"]
        said.contains(" — of its 2000 steps, ")
        second["declarations"].as_array().expect("declarations"),
        second["declarations"].as_array().map_or(0, Vec::len)
        second["origin"],
        serde_json::from_slice(&out.stdout).expect("one JSON document")
        serde_json::from_slice(&out.stdout).expect("one JSON document")
        serde_json::from_slice(&out.stdout).expect("one JSON document")
        serde_json::from_slice(&out.stdout).expect("one JSON document")
        serde_json::from_slice(&out.stdout).expect("report is JSON")
        serde_json::from_slice(&out.stdout).expect("report is JSON")
        serde_json::from_slice(&out.stdout).expect("stdout is JSON")
        serde_json::from_slice(&run("report", flags).stdout).expect("one JSON document")
        serde_json::json!([19, 8]),
        serde_json::json!([6, 8])
        serde_json::json!([{"spelled": "L.function", "whole": "L.B.function", "module": "L.B"}])
        serde_json::json!({
        serde_json::json!({
        Some(0),
        Some(0),
        Some(1)
        Some(1),
        std::env::temp_dir().join(format!("antt-report-trial-spelled-{}", std::process::id()));
        std::fs::create_dir_all(p.parent().expect("a parent")).expect("mkdir");
        std::fs::create_dir_all(p.parent().expect("a parent")).expect("mkdir");
        std::fs::create_dir_all(path.parent().expect("a folder")).unwrap();
        std::fs::create_dir_all(to).expect("mkdir");
        std::fs::create_dir_all(to).expect("mkdir");
        std::fs::set_permissions(&p, std::fs::Permissions::from_mode(0o755)).expect("chmod");
        std::fs::write(path, text).unwrap();
        std::path::Path::new(&root).join(core).exists(),
        stdout.contains(
        stdout.contains(":19:8: ResourceLimit: in `big`: ")
        stdout.contains(":1:6: ResourceLimit: ") && !stderr.contains("panicked"),
        stopped["steps"]["toil"][task].is_null(),
        String::from_utf8(ran.stdout).expect("UTF-8")
        String::from_utf8_lossy(&out.stderr)
        t["unfolding_help"]["added"][0]["written_as"], "L.function",
        text[begins(&rows[0])..].starts_with("simp (ac, cm, lc) refl"),
        text[begins(dear)..].starts_with("simp (ac, cm, lc) refl"),
        typed.contains("(T : Ty) → (pf : P T) → Q (h T pf)"),
        use std::os::unix::fs::PermissionsExt;
        v.as_str()
        warm["declaration_reports"].as_array().map(Vec::len),
        x2["kernel"]["interface_hash"],
        x["kernel"]["interface_hash"]
        }
        }
        }
        }
        }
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
        }) {
        });
        };
        };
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
    .expect("a second x");
    .expect("dear");
    .expect("write");
    .expect("write");
    .expect("write");
    .expect("write");
    .expect("write");
    .expect("write");
    .find(|d| d["name"] == "dear")
    .find(|entry| entry["form"] == "a-trial-bore-the-hint-out")
    .rfind(|d| d["name"] == "x")
    .unwrap();
    .unwrap();
    .unwrap();
    .unwrap();
    .unwrap_or_else(|| panic!("{t}"));
    // "src-<64 hex digits>.bid-<hex digits>"
    // (`x` is left out: `decl` finds the first of the two, and the refused second makes its
    // (a declaration's `kernel` hashes move with every change to what it elaborates to, and its
    // (an admitted declaration with a note and no goal: the whole object, key for key)
    // (and so written it is read: the constructor at the variable, by the name that the context gives)
    // (behind its mark, `abbrev `)
    // (beside the test binaries, where files may be run; a copy just written can be "busy" for a
    // (from the cache: no record holds it)
    // (its type names the imported data type, its body the imported function and a constructor
    // (some declaration tells the two figures apart, so the record cannot have swapped them unseen)
    // (the build's stamp is another with every relink of the binary: no golden holds it)
    // (the kernel's check of ℕ takes no step: no field has a type to check, and what the kernel derives is not checked in the
    // (the line of what holds `lem`'s body: its type has all the blocks' parameters, so the sibling is written by its name)
    // (three copies of the binary: gone however the test ends)
    // (what has a hole says that its clauses were not held against what they compile to; what only rests on it does not)
    // (which names `x` and never looks into it), stay
    // (with no cache nothing is on trust: this `false` is for the rejected `bad`)
    // `bad`: rejected, one TypeMismatch, located in the MODULE's file at `bad`'s body; the object
    // `big` compares 2,560 spelled as `double x` and as `x + x` (x = 1,280) — different heads,
    // `depends_on` with the prelude's names: `a_report_carries_the_kernels_view_of_each_declaration`
    // `twice` is admitted at a limit equal to its largest task, and refused at nine tenths of it
    // `where`-function and `not`, and its terms name `flip`, the data type and the prelude's
    // a call that is under way when the task stops at a limit has its row, with its steps up to there
    // a copy, with another date, is the same build
    // a data declaration of the file itself: one hash, no body, nothing it depends on
    // a data declaration's generated definitions (§6.7: ap, NoConfusion, …) are tasks of their
    // a declaration admitted by its signature alone (--allow-holes): the kernel holds it with no
    // a declaration skipped because of it keeps its own object, naming what it waits for (the
    // a declaration taken from the cache's records has the recording run's table
    // a declaration taken from the cache's records has the recording run's tables
    // a definition generated from a data declaration (§6.7) that meets the limit is that
    // a definition with a `where`-function: the lifted function is one of its `auxiliary`
    // a first report into an empty cache elaborates its imports and caches them; the second reads
    // a function by clauses: the kernel checks its written clauses in one task and admits it in another
    // a limit below what the built-in preludes themselves take is still a limit on the user's
    // a module's entry, which must HAVE both new keys (indexing a missing key gives null)
    // a reused declaration reports the recording run's figures: its `memory` is the first
    // a small limit: `big` is refused at its name, `small` after it is admitted
    // a task of under 10,000 steps leaves none
    // a wholly admitted import with a note is listed when elaborated. Loaded from its checked
    // an admitted declaration with nothing to say (`two`) is not listed
    // an import that does not parse: its stop error, located in ITS file, and no declaration
    // an import with nothing to report: no stop error and an empty list
    // and the file's own origin says so: every declaration of Top was installed, none elaborated
    // and the refusal says it in words
    // another body for `x`: its body hash moves; its interface hash, and everything of `y`
    // artifact it says where it came from and lists the same declaration with the same note: the
    // artifact keeps its module's notes (s7 §7.1)
    // as the text's summary line does, and how many goals its own report lists
    // at most five rows, the largest first
    // body, and what uses it lists it
    // both tasks ran for an admitted one, neither for a
    // clauses that match: compiled, their right-hand sides elaborated, and confirmed
    // counted, not timed: a second run says the same
    // counters per declaration and summed: no metavariables in this file; steps add up
    // declaration's ResourceLimit, naming the definition — not an internal error
    // declaration's, and neither names the other as a dependency
    // declarations, not a checker that fails to start: the first declaration is refused
    // definitions' checks: `thin`'s body is one application, its `where` function has `heavy`'s body
    // entries, its hashes are listed under the same name, what IT mentions counts as the
    // equal only as normal forms: thousands of steps whatever the unfolding order; `small` a handful
    // every declaration carries its cost in kernel steps, elaboration and kernel check apart:
    // group's fate the scope checker's, not the cache's)
    // has exactly the documented keys
    // identity type only
    // its items came in on trust
    // left out when it prints the same), an id, no context under no binders, no boundary
    // moment while another thread's child still holds it open)
    // name with the block's sorts and the block's one hash, and a dependent of the second sort
    // names the item by its first
    // no cache: everything elaborated here
    // nor for the refused SECOND declaration of `x`, which does not get the first one's view
    // nothing is carried from one declaration to the next: the same declaration after `computes`
    // of that type: items of module Low.Two, under that module's name)
    // one all-variable clause: no clause compiler
    // one byte of the id changed: another build (run over a cache of its own: it would replace
    // one task each: the largest is the sum
    // own, summed apart; nothing is generated for a function
    // pins what they must satisfy, no golden holds them)
    // records: they say so, and carry the view the elaborating run gave
    // refused by the step limit, set below its largest task: that task says nothing
    // report's, carried by the record
    // said
    // scope error, only the elaborator's for one with holes
    // sha1, type 3, "GNU"
    // stopped at the limit, it still says it
    // stopped at the limit: the figures still add up, and say what it was doing
    // task's books)
    // text folds such a cascade into one line)
    // text under a face that can never hold where it stands gets a note, in the JSON and in the text
    // the cost of a closed computation is the comparison's (in a type the elaborator makes it itself: spec §4.1)
    // the count equals the number of its declarations marked "reused"
    // the dearest first, which is the second in the text; each at its own call
    // the default limit: everything is admitted
    // the first report wrote Top's record pack, and the second installed Top's groups from it:
    // the first's files, which are looked at below)
    // the id is the one in the file's note, found here by its header: a 4-byte name, a 20-byte
    // the implicit argument that an obligation stands for, and the function whose argument it is
    // the importer's own declarations are all admitted; the verdict is the module's doing
    // the kernel's figure is the largest over a declaration's own check and its auxiliary
    // the limit follows the step limit
    // the note on the idle name is under its declaration, which is admitted
    // the note's type changed, so that the file has no build id: checked without the cache, and
    // the rejected declaration: the kernel holds nothing for it
    // the signature stood on its own; the goal is §7.2's shape: a `Shown` type (its normal form
    // the sorts of a `mutual` data block are ONE kernel item: each is reported under its own
    // the sums are unfolded most often
    // the text front door says the same
    // them back
    // through the cache: the first run fills it, and the second tells what the first stored
    // under --allow-holes an import's holed declaration says that it stands in by its signature,
    // usage
    // variants of the executable, each run on the same file over the same cache
    // what a task's memory limit is held against is the rows at least
    // what the terms NAME, not what checking them unfolded: `same`'s check runs `flip`, its
    // whichever of its tasks crossed the limit reports the step that crossed
    // with the cache on, a second run installs the unchanged declarations from the file's
    ] {
    ] {
    ] {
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
    assert!(!doc["stopped"].is_null(), "{doc}");
    assert!(!listed.is_empty(), "{flip}");
    assert!(!probed.contains("does-not-unfold"), "{probed}");
    assert!(by_phase["unification"] > 1000, "{d}");
    assert!(cheap["steps"]["spent"].is_null(), "{cheap}");
    assert!(decl(&cold, "ℕ").get("block_parameters").is_none());
    assert!(doc["stopped"].is_null());
    assert!(goal["cofibration"].is_null() && goal["probe"].is_null());
    assert!(goal["goal"].get("normal").is_none(), "{goal}");
    assert!(is_hash(&later["kernel"]["interface_hash"]));
    assert!(is_hash(&record["kernel"]["interface_hash"]));
    assert!(is_hash(&three["kernel"]["interface_hash"]));
    assert!(is_hash(&x["kernel"]["interface_hash"]) && is_hash(&x["kernel"]["body_hash"]));
    assert!(mentioned.contains(&h), "{mentioned:?}");
    assert!(names(&again["depends_on"]).is_empty());
    assert!(names(&bad["depends_on"]).is_empty());
    assert!(names(&s1["depends_on"]).is_empty(), "{s1}");
    assert!(names(&three["depends_on"]).is_empty(), "{three}");
    assert!(number(&cheap["steps"]) > 0, "{spent}");
    assert!(number(&spent["unfolded"][0]["times"]) > 100, "{spent}");
    assert!(origins(&cold).iter().all(|o| o == "elaborated this run"));
    assert!(origins(&first).iter().all(|o| o == "elaborated this run"));
    assert!(plain["signature"] > 0 && plain["terms"] > 0, "{plain:?}");
    assert!(reused > 0, "{second}");
    assert!(run("check", &[]).status.success());
    assert!(steps("todo", "elaboration") > 0);
    assert!(steps("two", "elaboration") > 0 && steps("two", "kernel") > 0);
    assert!(steps("ℕ", "generated") > steps("ℕ", "kernel"));
    assert!(text[begins(cheap)..].starts_with("simp cm refl"), "{cheap}");
    assert!(warm.get("block_parameters").is_none(), "{warm}");
    assert!(warm.to_string().contains("may name them: `f`"), "{warm}");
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
    assert_eq!(again["kernel"], serde_json::Value::Null, "{again}");
    assert_eq!(again["status"], "rejected", "{again}");
    assert_eq!(bad["goal_count"], 0);
    assert_eq!(bad["kernel"], serde_json::Value::Null);
    assert_eq!(bad["status"], "rejected");
    assert_eq!(bad["status"], "rejected");
    assert_eq!(broken["elaborated_this_run"], false, "{broken}");
    assert_eq!(by_name("big")["status"], "rejected");
    assert_eq!(by_name("dead")["errors"], serde_json::json!([]));
    assert_eq!(by_name("dead")["status"], "admitted");
    assert_eq!(by_name("oops")["errors"][0]["kind"], "Scope");
    assert_eq!(by_name("oops")["kind"], "definition");
    assert_eq!(by_name("oops")["status"], "rejected");
    assert_eq!(by_name("small")["status"], "admitted");
    assert_eq!(by_name("ten")["status"], "admitted");
    assert_eq!(by_name("todo")["signature"], "admitted");
    assert_eq!(by_name("todo")["status"], "has-holes");
    assert_eq!(by_name("two")["counters"]["metas_created"], 0);
    assert_eq!(by_name("two")["status"], "admitted");
    assert_eq!(by_name("ℕ")["kind"], "data");
    assert_eq!(by_name("ℕ")["signature"], "admitted");
    assert_eq!(by_name("ℕ")["status"], "admitted");
    assert_eq!(clean["declaration_reports"], serde_json::json!([]));
    assert_eq!(clean["origin"], "elaborated this run");
    assert_eq!(clean["stopped"], serde_json::Value::Null);
    assert_eq!(code, Some(0), "{stdout}{stderr}");
    assert_eq!(code, Some(2), "{stderr}");
    assert_eq!(code, Some(3));
    assert_eq!(code, Some(3));
    assert_eq!(code, Some(3));
    assert_eq!(code, Some(3), "{stdout}{stderr}");
    assert_eq!(cold["elaborated_this_run"], true);
    assert_eq!(cold["elaborated_this_run"], true);
    assert_eq!(cold["errors"], warm["errors"]);
    assert_eq!(cold["origin"], "elaborated this run");
    assert_eq!(cold["origin"], "elaborated this run");
    assert_eq!(cold["reused_declarations"], 0);
    assert_eq!(d["status"], "rejected", "{d}");
    assert_eq!(data["status"], "admitted");
    assert_eq!(dear["gave_the_term"], true, "{dear}");
    assert_eq!(decl(&holes, "uses")["clauses_unconfirmed"], false);
    assert_eq!(doc["counters"]["kernel_steps"].as_u64(), Some(total));
    assert_eq!(doc["elaborated_this_run"], false, "{doc}");
    assert_eq!(doc["origin"], "stopped before any declaration", "{doc}");
    assert_eq!(doc["reused_declarations"], 0, "{doc}");
    assert_eq!(doc["verdict"], "accepted", "{doc}");
    assert_eq!(doc["verdict"], "rejected:user");
    assert_eq!(doc["verdict"], "rejected:user");
    assert_eq!(e.max(k), 2000, "elaboration {e}, kernel {k}");
    assert_eq!(err["kind"], "ResourceLimit");
    assert_eq!(errors.len(), 1, "{bad}");
    assert_eq!(errors[0]["kind"], "TypeMismatch");
    assert_eq!(errors[0]["span"]["start"][0], 16, "{bad}");
    assert_eq!(exe, hex, "{build}");
    assert_eq!(first["elaborated_this_run"], true);
    assert_eq!(first["origin"], "elaborated this run");
    assert_eq!(first["reused_declarations"], 0);
    assert_eq!(goal["boundary"], serde_json::json!([]));
    assert_eq!(goal["context"], serde_json::json!([]));
    assert_eq!(goal["goal"]["glued"], "P A «use»");
    assert_eq!(goal["goal"]["glued"], "ℕ");
    assert_eq!(goal["id"], "todo/?0");
    assert_eq!(goal["name"], "k");
    assert_eq!(later["assumed"], true);
    assert_eq!(later["assumed"], true, "{later}");
    assert_eq!(later["clauses_unconfirmed"], true);
    assert_eq!(later["clauses_unconfirmed"], true, "{later}");
    assert_eq!(later["goal_count"], 1);
    assert_eq!(later["kernel"]["body_hash"], serde_json::Value::Null);
    assert_eq!(later["kernel"]["item"], "def", "{later}");
    assert_eq!(later["status"], "has-holes");
    assert_eq!(listed(&warm, "𝟛-isSet"), listed(&cold, "𝟛-isSet"), "{warm}");
    assert_eq!(listed(&warm, "𝟛-isSet")["status"], "admitted");
    assert_eq!(names(&decl("h")["auxiliary"]), [format!("{h}.@abbrev")]);
    assert_eq!(names(&decl(&first, "s")["depends_on"]), ["p.App.Use.S0"]);
    assert_eq!(names(&record["depends_on"]), ["p.Low.Two.Two"], "{record}");
    assert_eq!(names(&x2["depends_on"]), names(&x["depends_on"]));
    assert_eq!(names, ["A", "«use»"], "{goal}");
    assert_eq!(nat["errors"][0]["kind"], "ResourceLimit", "{nat}");
    assert_eq!(nat["kernel_checked"], false);
    assert_eq!(nat["status"], "rejected");
    assert_eq!(nat["stopped"], serde_json::Value::Null);
    assert_eq!(nat["verdict"], "rejected:user");
    assert_eq!(notes.len(), 1, "{data}");
    assert_eq!(notes.len(), 1, "{notes:?}");
    assert_eq!(notes[0]["span"]["start"], serde_json::json!([15, 35]));
    assert_eq!(origin["binder"], "«use»", "{doc}");
    assert_eq!(origin["head"], "«in»", "{doc}");
    assert_eq!(other_build.len(), build.len(), "{other_build}");
    assert_eq!(out.status.code(), Some(0));
    assert_eq!(out.status.code(), Some(0), "{err}");
    assert_eq!(out.status.code(), Some(1), "a rejected declaration: exit 1");
    assert_eq!(record["kernel"]["body_hash"], serde_json::Value::Null);
    assert_eq!(record["kernel"]["item"], "record", "{record}");
    assert_eq!(recorded["reused"], false, "{recorded}");
    assert_eq!(recorded["steps"], whole["steps"]);
    assert_eq!(recorded["steps"], whole["steps"]);
    assert_eq!(reused["reused"], true, "{reused}");
    assert_eq!(reused["steps"], whole["steps"]);
    assert_eq!(reused["steps"], whole["steps"]);
    assert_eq!(rows.len(), 2, "{stopped}");
    assert_eq!(rows[0]["gave_the_term"], false, "{stopped}");
    assert_eq!(rows[1]["span"], cheap["span"], "{stopped}");
    assert_eq!(run(&["check", library]), 1);
    assert_eq!(run(&["report", "--allow-holes", report_fx]), 0);
    assert_eq!(run(&["report", report_fx]), 1);
    assert_eq!(s0["kernel"]["sorts"], s1["kernel"]["sorts"]);
    assert_eq!(s1["kernel"]["name"], "p.App.Use.S1", "{s1}");
    assert_eq!(same["status"], "admitted", "{same}");
    assert_eq!(second["elaborated_this_run"], false);
    assert_eq!(second["reused_declarations"], reused);
    assert_eq!(spent["unfolded"][0]["definition"], "p.Spent.◌+◌", "{spent}");
    assert_eq!(std::fs::read_dir(&empty).expect("read_dir").count(), 0);
    assert_eq!(steps("todo", "kernel"), 0);
    assert_eq!(steps("two", "generated"), 0);
    assert_eq!(steps("ℕ", "kernel"), 0);
    assert_eq!(stopped["status"], "rejected", "{stopped}");
    assert_eq!(stopped["status"], "rejected", "{stopped}");
    assert_eq!(stopped["status"], "rejected", "{stopped}");
    assert_eq!(stopped["steps"]["spent"]["task_steps"], 30000, "{stopped}");
    assert_eq!(three["kernel"]["body_hash"], serde_json::Value::Null);
    assert_eq!(three["kernel"]["item"], "data", "{three}");
    assert_eq!(three["kernel"]["name"], "p.App.Use.Three");
    assert_eq!(toil(&lower, "heavy")["allowed"], 32_000_000u64);
    assert_eq!(warm["elaborated_this_run"], false);
    assert_eq!(warm["kernel_checked"], false);
    assert_eq!(warm["origin"], "loaded from the cache");
    assert_eq!(warm["reused"], true, "{warm}");
    assert_eq!(warm["reused"], true, "{warm}");
    assert_eq!(warm["stopped"], serde_json::Value::Null);
    assert_eq!(whole["status"], "admitted", "{whole}");
    assert_eq!(whole["status"], "admitted", "{whole}");
    assert_eq!(worse["depends_on_unadmitted"], serde_json::json!(["bad"]));
    assert_eq!(worse["status"], "skipped");
    assert_eq!(x["kernel"]["item"], "def", "{x}");
    assert_eq!(x["kernel"]["name"], "p.App.Use.x");
    assert_ne!(broken["stopped"], serde_json::Value::Null, "{broken}");
    assert_ne!(other_build, build);
    assert_ne!(x2["kernel"]["body_hash"], x["kernel"]["body_hash"]);
    common::scratch_project(&dir);
    common::scratch_project(&dir);
    common::scratch_project(&dir);
    common::scratch_project(&dir);
    common::scratch_project(&dir);
    common::scratch_project(&dir);
    common::scratch_project(&dir);
    common::scratch_project(&dir);
    common::scratch_project(&dir);
    common::scratch_project(&dir);
    common::scratch_project(&dir);
    common::scratch_project(&dir);
    common::write(
    common::write(
    common::write(
    common::write(
    common::write(
    common::write(
    common::write(
    common::write(
    common::write(
    common::write(
    common::write(&file, "f : (\n").expect("write");
    common::write(dir.join("antt-project.json"), project).expect("write");
    common::write(dir.join("Calls.antt"), text).expect("write");
    common::write(dir.join("Guess.antt"), text).expect("write");
    copy_dir(
    copy_dir(
    doc
    files_under(&cache, &mut files);
    fn copy_dir(from: &std::path::Path, to: &std::path::Path) {
    fn copy_dir(from: &std::path::Path, to: &std::path::Path) {
    fn files_under(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
    fn walk(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
    fn zero(v: &mut serde_json::Value, all_numbers: bool) {
    for (a, b) in decls.iter().zip(again["declarations"].as_array().unwrap()) {
    for (a, b) in firsts.iter().zip(seconds) {
    for (file, text) in [
    for (file_key, decl_key) in [
    for (path, text) in [
    for d in anew["declarations"].as_array().expect("declarations") {
    for d in decls {
    for d in decls {
    for d in doc["declarations"].as_array().expect("declarations") {
    for d in whole["declarations"].as_array().expect("declarations") {
    for doc in [&first, &second] {
    for f in &files {
    for golden in &goldens {
    for m in second["modules"].as_array().expect("modules") {
    for n in ["big", "heavy"] {
    for name in ["Box", "Three", "y", "flip", "same", "S0", "S1", "s"] {
    for other in ["Box", "Three", "y", "flip", "same", "S0", "S1", "s", "bad"] {
    holds(&stopped);
    holds(&whole);
    if let Some(antt) = doc.get_mut("antt").and_then(|a| a.as_object_mut()) {
    if let Some(decls) = doc.get_mut("declarations").and_then(|d| d.as_array_mut()) {
    impl Drop for Remove {
    in_file(&bad["span"], "src/Low/Nat.antt");
    in_file(&broken["stopped"]["span"], "src/Low/Broken.antt");
    in_file(&errors[0]["span"], "src/Low/Nat.antt");
    in_file(&notes[0]["span"], "src/Low/Nat.antt");
    keys.sort_unstable();
    let (code, _, stderr) = run(&["check", "--step-limit", "lots"]);
    let (code, stdout, _) = run(&["check", "--step-limit", "2000"]);
    let (code, stdout, _) = run(&["report", "--step-limit", "110"]);
    let (code, stdout, _) = run(&["report", "--step-limit", "2000"]);
    let (code, stdout, stderr) = run(&["check", "--step-limit", "1"]);
    let (code, stdout, stderr) = run(&["check"]);
    let (cold, warm) = (of("refused"), of("refused"));
    let (dir, cache) = (base.join("incr"), base.join("cache"));
    let (dir, cache) = (base.join("incr"), base.join("cache"));
    let (dir, cache) = (base.join("p"), base.join("cache"));
    let (dir, cache) = (base.join("p"), base.join("cache"));
    let (dir, cache) = (base.join("p"), base.join("cache"));
    let (e, k) = (
    let (first, second) = (report(&[], "Toil.antt"), report(&[], "Toil.antt"));
    let (firsts, seconds) = (
    let (recorded, reused) = (dear(&[]), dear(&[]));
    let (recorded, reused) = (two(&[]), two(&[]));
    let (s0, s1) = (decl(&first, "S0"), decl(&first, "S1"));
    let (sources, exe) = build
    let (task, most) = ["elaboration", "kernel"]
    let [dear, cheap] = &rows[..] else {
    let _ = std::fs::remove_dir_all(&base);
    let _ = std::fs::remove_dir_all(&base);
    let _ = std::fs::remove_dir_all(&base);
    let _ = std::fs::remove_dir_all(&base);
    let _ = std::fs::remove_dir_all(&base);
    let _ = std::fs::remove_dir_all(&base);
    let _ = std::fs::remove_dir_all(&base);
    let _ = std::fs::remove_dir_all(&base);
    let _ = std::fs::remove_dir_all(&base);
    let _ = std::fs::remove_dir_all(&base);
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
    let _remove = Remove(bin_dir.clone());
    let again = (first["declarations"]
    let again = report();
    let all = |doc: &serde_json::Value| -> Vec<serde_json::Value> {
    let anew = report(&["--no-cache"], "Toil.antt");
    let at = |limit: u64| {
    let bad = decl(&first, "bad");
    let bad = listed(&nat, "bad");
    let base = std::env::temp_dir().join(format!("antt-report-build-{}", std::process::id()));
    let base = std::env::temp_dir().join(format!("antt-report-imports-{}", std::process::id()));
    let base = std::env::temp_dir().join(format!("antt-report-kernel-{}", std::process::id()));
    let base = std::env::temp_dir().join(format!("antt-report-origin-{}", std::process::id()));
    let base = std::env::temp_dir().join(format!("antt-report-toil-{}", std::process::id()));
    let begins = |row: &serde_json::Value| number(&row["span"]["bytes"][0]) as usize;
    let bin_dir = option_env!("CARGO_TARGET_TMPDIR")
    let bless = std::env::var_os("ANTT_BLESS_REPORT_GOLDENS").is_some();
    let borne = (t["errors"][0]["matter"]["added"]
    let broken = entry(&doc, "p.Low.Broken");
    let build = doc["antt"]["kernel_build"]
    let build_of = |out: &std::process::Output| -> String {
    let by_name = |n: &str| decls.iter().find(|d| d["name"] == n).expect(n);
    let by_name = |n: &str| decls.iter().find(|d| d["name"] == n).expect(n);
    let by_phase = phases(d);
    let bytes = std::fs::read(common::antt_program()).expect("the binary");
    let cheap = dear(&["--no-cache", "--step-limit", "2000"]);
    let clean = entry(&doc, "p.Low.Clean");
    let cold = entry(
    let cold = report(&["--no-cache", "src/Top.antt"]);
    let cold = report(&["--no-cache"]);
    let copy = variant("copy", &|_| {});
    let core = "fixtures/accept/core/Church.core.antt";
    let d = (stopped["declarations"]
    let data = listed(&nat, "ℕ-isSet");
    let dear = decl("dear");
    let dear = |flags: &[&str]| -> serde_json::Value {
    let decl = |doc: &serde_json::Value, name: &str| -> serde_json::Value {
    let decl = |doc: &serde_json::Value, name: &str| -> serde_json::Value {
    let decl = |doc: &serde_json::Value, name: &str| -> serde_json::Value {
    let decl = |doc: &serde_json::Value| -> serde_json::Value {
    let decl = |name: &str| -> serde_json::Value {
    let decl = |name: &str| {
    let declarations = report["declarations"].as_array().expect("a list");
    let decls = doc["declarations"].as_array().expect("declarations");
    let decls = doc["declarations"].as_array().expect("declarations");
    let decls = doc["declarations"].as_array().expect("declarations");
    let decls = doc["declarations"].as_array().expect("declarations");
    let dir =
    let dir = std::env::temp_dir().join(format!("antt-memory-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-report-blocks-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-report-calls-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-report-escape-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-report-guess-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-report-largest-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-report-phases-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-report-spent-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-report-stopped-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-report-twin-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-report-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-steps-{}", std::process::id()));
    let doc = report("?");
    let doc = report(&["--no-cache", "--allow-holes", "src/App/UseHoles.antt"], 0);
    let doc = report(&["--no-cache", "src/App/Use.antt"], 1);
    let doc = report(&["--no-cache", "src/App/UseBroken.antt"], 1);
    let doc = report(&["--no-cache", "src/App/UseClean.antt"], 0);
    let doc = report(&[]);
    let doc = report(&format!("p {}", names[1]));
    let doc = report();
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout)
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("report is JSON");
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("stdout is JSON");
    let doc: serde_json::Value = serde_json::from_slice(&out.stdout).expect("stdout is JSON");
    let doc: serde_json::Value = serde_json::from_str(&run(&["report", "--no-cache", "Tw.antt"]))
    let doc: serde_json::Value = serde_json::from_str(&stdout).expect("stdout is JSON");
    let doc: serde_json::Value = serde_json::from_str(&stdout).expect("stdout is JSON");
    let elaborated = report_with(&[], 1);
    let empty = base.join("cache-of-none");
    let entry = |doc: &serde_json::Value, name: &str| -> serde_json::Value {
    let err = &by_name("big")["errors"][0];
    let err = String::from_utf8_lossy(&out.stderr).into_owned();
    let errors = bad["errors"].as_array().expect("errors");
    let file = dir.join("Broken.antt");
    let file = dir.join("e.antt");
    let file = dir.join("m.antt");
    let file = dir.join("r.antt");
    let file = dir.join("s.antt");
    let first = report(&["src/Top.antt"]);
    let first = report(1);
    let flip = decl(&first, "flip");
    let goal = &by_name("todo")["goals"][0];
    let goal = &doc["declarations"][1]["goals"][0];
    let h = decl("h")["kernel"]["name"]
    let hash = sources
    let hashed = flip["kernel"]["auxiliaries"]
    let header = b"\x04\0\0\0\x14\0\0\0\x03\0\0\0GNU\0";
    let hex: String = (bytes[id_at..id_at + 20].iter())
    let holds = |d: &serde_json::Value| {
    let holed = "fixtures/surface/accept/holes/HoledDefinitionUsedByLaterOnes.antt";
    let holes: serde_json::Value = serde_json::from_slice(&out.stdout).expect("one JSON document");
    let id_at = note + header.len();
    let in_file = |span: &serde_json::Value, tail: &str| {
    let installed = report_with(&[], 1);
    let is_hash = |v: &serde_json::Value| {
    let largest = &by_name("big")["steps"]["largest_task"];
    let largest = &twice["steps"]["largest_task"];
    let largest = decl(&anew)["steps"]["largest_task"].clone();
    let later = decl(&holes, "later");
    let later = listed(&entry(&doc, "p.Low.Holes"), "later");
    let library = "fixtures/surface/libraries/holes";
    let limit = (most / 10 * 9).to_string();
    let lines = decl("lem")["auxiliary"].to_string();
    let listed = |m: &serde_json::Value, name: &str| -> serde_json::Value {
    let listed: Vec<String> = (flip["auxiliary"].as_array().expect("auxiliary").iter())
    let lower = report(&["--no-cache", "--step-limit", "1000000"], "Toil.antt");
    let mentioned = names(&decl("lem")["depends_on"]);
    let most = number(&largest["elaboration"]).max(number(&largest["kernel"]));
    let msg = err["message"].as_str().unwrap();
    let mut failures = Vec::new();
    let mut files = Vec::new();
    let mut goldens = Vec::new();
    let mut keys: Vec<&str> = (bad.as_object().expect("an object").keys())
    let named = |end: &str| files.iter().any(|f| f.to_string_lossy().ends_with(end));
    let names = |list: &serde_json::Value| -> Vec<String> {
    let names = |v: &serde_json::Value| -> Vec<String> {
    let names: Vec<&str> = (goal["context"].as_array().expect("a context").iter())
    let nat = doc["declarations"]
    let nat = entry(&doc, "p.Low.Nat");
    let none = variant("no-id", &|b| b[note + 8] = 0x7f);
    let note = (bytes.windows(header.len()).position(|w| w == header)).expect("a build id note");
    let notes = by_name("dead")["notes"].as_array().expect("notes");
    let notes = data["notes"].as_array().expect("notes");
    let number = |v: &serde_json::Value| v.as_u64().expect("a number");
    let number = |v: &serde_json::Value| v.as_u64().expect("a number");
    let number = |v: &serde_json::Value| v.as_u64().expect("a number");
    let of = |name: &str| -> serde_json::Value {
    let origin = &doc["declarations"][2]["obligations"][0]["origin"];
    let origins = |doc: &serde_json::Value| -> Vec<String> {
    let other = variant("other-id", &|b| b[id_at] ^= 1);
    let other_build = build_of(&out);
    let out = Command::new(common::antt_program())
    let out = Command::new(common::antt_program())
    let out = Command::new(common::antt_program())
    let out = Command::new(common::antt_program())
    let out = Command::new(common::antt_program())
    let out = Command::new(common::antt_program())
    let out = run(
    let out = run(&none, &["check", "src/Top.antt"], &empty);
    let peak = |n: &str, which: &str| {
    let phases = |d: &serde_json::Value| -> std::collections::BTreeMap<String, u64> {
    let plain = decl("plain");
    let plain = decl(&whole, "plain");
    let plus = decl("◌+◌");
    let probed = of("probed").to_string();
    let project = "{ \"name\": \"p\" }\n";
    let record = decl(&first, "Box");
    let report = |args: &[&str], exit: i32| -> serde_json::Value {
    let report = |args: &[&str]| -> serde_json::Value {
    let report = |body: &str| -> serde_json::Value {
    let report = |exit: i32| report_with(&["--no-cache"], exit);
    let report = |flags: &[&str], file: &str| -> serde_json::Value {
    let report = |flags: &[&str]| -> serde_json::Value {
    let report = |flags: &[&str]| -> serde_json::Value {
    let report = |flags: &[&str]| -> serde_json::Value {
    let report = || {
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).expect("a report");
    let report_fx = "fixtures/surface/report/HoledDefinitionAdmittedBySignature.antt";
    let report_with = |flags: &[&str], exit: i32| -> serde_json::Value {
    let reused = second["declarations"]
    let root = workspace_root();
    let root = workspace_root();
    let rows = spent["tactic_calls"].as_array().expect("a table");
    let rows = stopped["steps"]["spent"]["tactic_calls"]
    let run = |args: &[&str]| -> i32 {
    let run = |args: &[&str]| {
    let run = |arguments: &[&str]| {
    let run = |command: &str, flags: &[&str]| {
    let run = |exe: &std::path::Path, args: &[&str], cache: &std::path::Path| {
    let said = d["errors"][0]["message"].as_str().expect("a message");
    let same = decl(&first, "same");
    let second = report(&["src/Top.antt"]);
    let second = report(1);
    let sig_hole = "fixtures/surface/reject/holes/HoleInASignatureIsNeverAdmitted.antt";
    let so_far = number(&rows[0]["steps"]);
    let spent = &whole["steps"]["spent"];
    let spent = &whole["steps"]["spent"];
    let stdout = String::from_utf8_lossy(&text.stdout);
    let steps = |n: &str, part: &str| by_name(n)["steps"][part].as_u64().expect("a count");
    let stopped = dear(&["--no-cache", "--step-limit", "30000"]);
    let stopped = decl(&report(
    let stopped = report(&["--step-limit", "2000"]);
    let stopped = two(&["--no-cache", "--step-limit", "12000"]);
    let t = (declarations.iter().find(|d| d["name"] == "t")).expect("declared");
    let text = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n\
    let text = "data ℕ : Type 0 where\n  zero : ℕ\n\ndata T (n : ℕ) : Type 0 where\n  t : T n\n\ndata E : Type 0 where\n\n\
    let text = Command::new(common::antt_program())
    let text = |body: &str| {
    let three = decl(&first, "Three");
    let toil = |doc: &serde_json::Value, name: &str| -> serde_json::Value {
    let total: u64 = decls
    let twice = decl(&whole, "twice");
    let two = |flags: &[&str]| -> serde_json::Value {
    let typed = run(&["type", "--no-cache", "Tw.antt", "lem"]);
    let up = decl(&cold, "up")["kernel"]["name"].clone();
    let user = |body: &str| {
    let variant = |name: &str, change: &dyn Fn(&mut Vec<u8>)| -> std::path::PathBuf {
    let warm = decl(&report(&[]), "step");
    let warm = entry(&report(&["src/App/UseNoted.antt"], 0), "p.Low.Noted");
    let whole = dear(&["--no-cache"]);
    let whole = report(&[]);
    let whole = two(&["--no-cache"]);
    let worse = listed(&nat, "worse");
    let write = |path: &str, text: &str| {
    let x = decl(&first, "x");
    let x2 = decl(&second, "x");
    let y = decl(&first, "y");
    report(&["src/App/UseNoted.antt"], 0);
    std::fs::create_dir_all(&bin_dir).expect("mkdir");
    std::fs::create_dir_all(&cache).expect("mkdir cache");
    std::fs::create_dir_all(&cache).expect("mkdir cache");
    std::fs::create_dir_all(&cache).expect("mkdir cache");
    std::fs::create_dir_all(&cache).expect("mkdir cache");
    std::fs::create_dir_all(&dir).expect("mkdir");
    std::fs::create_dir_all(&dir).expect("mkdir");
    std::fs::create_dir_all(&dir).expect("mkdir");
    std::fs::create_dir_all(&dir).expect("mkdir");
    std::fs::create_dir_all(&dir).expect("mkdir");
    std::fs::create_dir_all(&dir).expect("mkdir");
    std::fs::create_dir_all(&dir).expect("mkdir");
    std::fs::create_dir_all(&dir).expect("mkdir");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::create_dir_all(&empty).expect("mkdir");
    std::fs::create_dir_all(dir.join("src")).expect("mkdir");
    std::fs::remove_dir_all(&dir).ok();
    std::fs::remove_dir_all(&dir).ok();
    std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
    struct Remove(std::path::PathBuf);
    walk(&root.join("fixtures/surface"), &mut goldens);
    write(
    write(
    write("antt-project.json", "{ \"name\": \"p\" }\n");
    write("src/App/Use.antt", &user("not ff"));
    write("src/App/Use.antt", &user("not tt"));
    zero(&mut doc, false);
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[cfg(target_os = "linux")]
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
//! `--step-limit N` bounds every declaration's tasks. The report's SHAPE is pinned by the
//! `.report.json` goldens beside a few surface fixtures (`report_goldens`).
//! `antt report FILE` writes one JSON document (docs/elaborator/s7-report-and-formatter.md
//! structured goals and obligations, counters, and the same verdict `antt check` exits with;
//! §7.1–§7.2): parseable, one entry per declaration with kind, signature, status, located errors,
/// "origin", as a module in that state does.
/// `--allow-holes` and the exit status (docs/tooling.md): 0 when the
/// `--step-limit N`: a declaration whose check takes more than
/// `antt report` of a file carries, in each imported module's entry, what `antt check`'s text
/// `antt report` says where each module's figures come from: an imported module "loaded from the
/// `block_parameters` (s7 §7.1): which parameters of its blocks a definition uses, and what its signature carries. The key is absent
/// `decided_by` edit — which the fixture's own header (its verdict) does not. To renew one after
/// `report`; the same trees WITHOUT the flag exit 1 — the finishing line is unchanged —; and the
/// `steps.largest_task` (s7 §7.1): the step limit is held against each task of a declaration, not
/// `steps.phases` (s7 §7.1): a declaration's elaboration steps by what they were spent on. They add up
/// `steps.spent.tactic_calls` (s7 §7.1): the dearest calls of tactics in a declaration, each with the steps of its own work, which is what a call's
/// `steps.spent` (s7 §7.1): which definitions a declaration's elaboration unfolded most often, also where it stops at the step limit.
/// `steps.toil` (s7 §7.1): the most toil that one task of a declaration reported, beside the limit that each task is held to,
/// a declaration came: here one is admitted at that limit and refused well below it.
/// A file that stops before its first declaration (here: it does not parse) says so in its
/// A goal's context names a variable as a text writes it. A variable whose name is a reserved word is written with the escape, `«use»`,
/// a peak's value, `a_report_carries_each_declarations_peak_store_bytes` pins what they must satisfy),
/// A twin goes by its `abbrev`'s name wherever a report or an answer speaks of what a text mentions: in `depends_on`, and in `antt type`, where
/// against the sums `steps.elaboration` and `steps.kernel`. So the largest task says how near the limit
/// against, which is at least the rows.
/// an intended change, run with `ANTT_BLESS_REPORT_GOLDENS=1` and READ the diff before
/// and the build's stamp removed.
/// between runs), the step counts (a function of the program, but of the whole checker too: no
/// bound on steps is held against.
/// cache" is as whichever run wrote its artifact left it, and "reused_declarations" counts the
/// checker printed (fixtures/README.md).
/// checking them unfolded; the sorts of a `mutual` data block are one item; a declaration
/// committing: a golden is expected output argued in the fixture's comments, not whatever the
/// declaration the kernel holds nothing for (a rejected one, a refused second declaration of a
/// declaration's own line can write. Here that name is found only when the checking loop has ended: the module that declares the definition is private, and the library's root
/// declarations, of the reported file and of each module elaborated this run, that were
/// Each declaration's `memory` carries the peak row bytes of its elaboration task's store and of
/// Each of the file's own declarations carries the KERNEL's view of it: `kernel` (the item's
/// elaborator was compiled from, joined with this executable's build id. It is the very
/// Every `X.report.json` under `fixtures/surface/` is the report of the fixture `X.antt` beside
/// flag is refused (2) on a core-format file, which has no holes.
/// golden pins them, so that a kernel change does not rewrite every golden; `schedule_oracle.rs`
/// hash, and the same for each definition its `auxiliary` list names) and `depends_on` (the kernel
/// here and not kept under fixtures/surface/libraries/, whose gate requires every imported module
/// holds them to be the same from run to run) the counts of metavariables and the peak store bytes (likewise; no test pins
/// in the report's context as in the goal beside it, so that the name can be pasted at the hole.
/// installed from a record pack instead of being elaborated.
/// installed from the cache's records carries the same view as the run that elaborated it.
/// it covers does: editing a body moves that definition's body hash and nothing else; a
/// it, run from the workspace root (so the `file` fields are the fixture's relative path), with
/// kind, its kernel name, its interface hash and, for a definition with a checked body, its body
/// limit refused says nothing.
/// module under that module's name). A hash is 64 hexadecimal digits and moves exactly when what
/// N kernel steps is that declaration's located `ResourceLimit` rejection naming the count and the
/// name) has `kernel` null and no dependencies. The list is what the terms NAME, not what
/// names of every other admitted item these mention directly, sorted; items of an imported
/// option, in the report and in `check`'s text, and the declarations after it are still checked;
/// passes it on.
/// prints of that module's declarations and of what stopped it (s7 §7.1). The project is written
/// record pack alike, which is what another build's reader refuses them by.
/// second run, and the file's `counters` carry the largest of each. Beside each stands the most that the task's memory limit was held
/// stamp that every file this binary writes into the cache carries, a module's artifact and its
/// the `*_micros` counters, the step counts and the peak store bytes zeroed (`normalized`). A golden pins the report's shape and content for that program
/// the blocks' parameters are the type's leading binders. It is listed under its own name among the `abbrev`'s auxiliary definitions.
/// the kernel's check of it: not zero, larger for the declaration that builds more, the same on a
/// The report names the build that made it, `antt.kernel_build`: a hash of the sources the
/// The report with what the golden does not pin zeroed: the wall-clock counters (they vary
/// the same file under the default limit is accepted. A malformed N is a usage error.
/// The workspace root (`fixtures/` lives there): two above this crate's manifest.
/// to `steps.elaboration`, also for a declaration that stops at the step limit, and each kind of
/// to be admitted.
/// verdict is `accepted` or `accepted:with-holes`, 1 otherwise, for `check` (file and project) and
/// What a refusal guesses costs it no record beside a hole, and a probe tells no guess.
/// What a trial run unfolded stands in the refusal's `matter` too, under `added`, and each definition is spelled there as `unfolding_help` spells it: by the name that the
/// where there is nothing to tell, and for a declaration that was installed from the cache.
/// which is 32 rows for each step of the step limit. It comes back from the cache as it went in. A task that the step
/// work shows where it is done. (`surface_steps_oracle.rs` holds every surface fixture to the sum.)
/// — context entries, `Shown` pairs, boundary faces, obligations with their `stuck` reason and
fn a_contexts_variable_is_named_as_a_text_writes_it() {
fn a_guess_costs_no_record_and_a_probe_tells_none() {
fn a_report_carries_an_imported_modules_diagnostics() {
fn a_report_carries_each_declarations_peak_store_bytes() {
fn a_report_carries_the_kernels_view_of_each_declaration() {
fn a_report_gives_each_declarations_toil_beside_its_limit() {
fn a_report_gives_the_largest_single_task_beside_the_sums() {
fn a_report_names_its_build_and_the_cache_files_carry_that_stamp() {
fn a_report_of_a_file_that_stops_before_any_declaration_says_so() {
fn a_report_says_where_each_module_came_from() {
fn a_report_says_where_the_elaborations_steps_went() {
fn a_report_says_which_block_parameters_a_definition_uses() {
fn a_report_splits_elaboration_steps_by_phase() {
fn a_report_tells_the_dearest_calls_of_tactics() {
fn a_twin_goes_by_its_abbrevs_name() {
fn allow_holes_exit_status() {
fn normalized(mut doc: serde_json::Value) -> serde_json::Value {
fn report_goldens() {
fn report_is_one_json_document() {
fn step_limit_refuses_the_expensive_declaration_only() {
fn what_a_trial_unfolded_is_spelled_in_the_matter_as_the_help_spells_it() {
fn workspace_root() -> std::path::PathBuf {
mod common;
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
}
}
}
