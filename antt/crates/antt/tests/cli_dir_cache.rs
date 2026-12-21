





























                            .expect("a line")
                            .iter()
                            .position(|&b| b == b'\n')
                        + 1;
                        + bytes[pos..]
                        .any(|k| line.starts_with(k))
                        .iter()
                        break;
                        continue;
                    "-j {jobs}, {run} run: {module}: {err}"
                    .collect::<Vec<_>>()
                    .contains("met a limit of this run, which ends it. The file is left as it is.")
                    .expect("under the cache")
                    .filter(|part| !part.contains("from the cache"))
                    .join("; ")
                    .lines()
                    .next()
                    .strip_prefix(cache)
                    .to_path_buf();
                    .to_string();
                    .unwrap_or("")
                    cache.join(format!("p.{module}.oantt")).exists(),
                    e.path().strip_prefix(cache).unwrap().to_path_buf(),
                    if ["--@ seal ", "--@ limits ", "--@ head ", "--@ digest "]
                    if line.starts_with("--@ body ") {
                    kept.extend(line.as_bytes());
                    left,
                    let end = pos
                    let line = String::from_utf8_lossy(&bytes[pos..end]).into_owned();
                    pos = end;
                    std::fs::read(e.path()).unwrap(),
                    {
                    }
                    }
                  cached them, and those that cached what rests on them, checked with native code enabled";
                "antt-test-step-limit-same-{tag}-{}",
                "these are this run's steps: {probe}"
                && !p.to_string_lossy().ends_with(".decls.oantt")
                && !small.contains("panicked"),
                && small
                && small.contains("antt: installing `")
                (
                (l.replace(", 0 with holes", "").split("; "))
                (None, Some(note)) if l.starts_with("  ") => *note += &format!("\n{l}"),
                (p, head)
                (rel, std::fs::read(&p).expect("a cache file"))
                (Some((line_colon, _)), _) => notes.push(l[line_colon..].to_string()),
                )
                );
                .and_then(|at| l[..at].rmatch_indices(':').nth(1));
                .and_then(|f| f.set_modified(old))
                .arg(&dir)
                .args(["check", "-j", jobs])
                .env("ANTT_CACHE_DIR", &cache)
                .env_remove("ANTT_CACHE_DEBUG")
                .expect("age it");
                .expect("antt runs");
                .find(": note: ")
                .open(&p)
                .output()
                .to_string(),
                .write(true)
                // the header's lines, the two kinds above left out; then the body
                _ => {}
                abbrev pub same : (i : 𝕀) → Two [ i = 0 ↦ y | i = 1 ↦ ff ]\nsame = λ _. ff\n";
                artifacts(&p, root, out);
                assert_eq!(
                common::remove_file(p).unwrap();
                common::unique()
                kept.extend(&bytes[pos..]);
                let bytes = std::fs::read(&p).expect("a file");
                let head = String::from_utf8_lossy(&std::fs::read(&p).unwrap())
                let mut kept = Vec::new();
                let mut pos = 0;
                let p = e.path();
                let rel = p
                library or of what it reaches; ";
                out.push((p.strip_prefix(root).expect("under it").to_path_buf(), kept));
                probe["name"].as_str().expect("a name").to_string(),
                probe["reused"], false,
                probe["steps"]["elaboration"].as_u64().expect("steps"),
                probe["steps"]["kernel"].as_u64().expect("steps"),
                while bytes[pos..].starts_with(b"--@ ") {
                }
            !err.contains("antt: cache:"),
            "--@ antt-source-only {format}\n--@ kernel another-build\n{source}\n--@ why RoundTrip(\"the loader panicked\")\n"
            "; from the cache ON TRUST, neither elaborated nor checked again (--no-cache checks everything): 2 of 2 imported module(s)"
            "; {modules} of the unchanged module(s) not opened: "
            "a complaint about the cache:\n{err}"
            "a temporary left behind: {}",
            "abbrev pub y : p.Two.Two\ny = p.Two.ff\n",
            "antt check -j {jobs} into an empty directory:\n{err}"
            "antt check -j {jobs} wrote no cache directory at {}:\n{err}",
            "antt-project.json".to_string(),
            "app/antt-project.json",
            "app/antt-project.json",
            "app/antt-project.json",
            "app/src/Main.antt",
            "app/src/Main.antt",
            "app/src/Main.antt",
            "base/src/Data/Bad.antt",
            "base/src/Data/Flip.antt",
            "base/src/Data/Two.antt",
            "base/src/Data/Two.antt",
            "base/src/Data/Two.antt",
            "from base.Data.Bad use ok\nfrom base.Data.Two use Two\n\nabbrev pub x : Two\nx = ok\n",
            "from base.Data.Flip use flip\nfrom base.Data.Two use Two, tt\n\nabbrev pub x : Two\nx = flip tt\n",
            "from base.Data.Two use Two, ff, tt\n\nabbrev pub flip : Two → Two\nflip ff = tt\nflip tt = ff\n",
            "from base.Data.Two use Two, tt\n\nabbrev pub ok : Two\nok = tt\n\nabbrev pub bad : Two\nbad = Two\n",
            "from base.Data.Two use Two, tt\n\nabbrev pub x : Two\nx = tt\n",
            "from lib.Data.Flip use flip\nfrom lib.Data.Two use Two, tt\n\nabbrev pub x : Two\nx = flip tt\n",
            "from lib.Data.Two use Two, ff, tt\n\nabbrev pub flip : Two → Two\nflip ff = tt\nflip tt = ff\n",
            "from p.C0 use N, s\nfrom p.C1 use {cites}\nfrom p.L use l\n\nabbrev pub w : N\nw = s l\n\nabbrev pub y : N\ny = {cites}\n"
            "from p.Data.Nat use ℕ, zero\n\nabbrev pub z : ℕ\nz = zero\n",
            "from p.Two use Two, ff\n\nabbrev pub x : Two\nx = ff\n",
            "from p.Two use Two, ff\n\nabbrev pub x : Two\nx = ff\n",
            "from p.Two use Two, tt\n\nabbrev pub x : Two\nx = tt\n",
            "from p.Two use Two\n\nabbrev pub y : Two\ny = nothing-of-that-name\n",
            "pub data One : Type 0 where\n  one : One\n",
            "pub data Two : Type 0 where\n  ff : Two\n  tt : Two\n\nabbrev pub y : Two\ny = {y}\n"
            "pub data Two : Type 0 where\n  ff tt : Two\n",
            "pub data Two : Type 0 where\n  ff tt : Two\n",
            "pub data Two : Type 0 where\n  ff tt : Two\n",
            "pub data Two : Type 0 where\n  ff tt : Two\n",
            "pub data Two : Type 0 where\n  ff tt : Two\n",
            "pub data Two : Type 0 where\n  ff tt : Two\n",
            "pub data Two : Type 0 where\n  ff tt : Two\n",
            "pub data Two : Type 0 where\n  ff tt : Two\n\nabbrev pub not : Two → Two\nnot ff = tt\nnot tt = ff\n"
            "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev idle : Type 1\nidle = Type 0\n\npub ℕ-isSet : IsSet ℕ\nunfolding idle\nℕ-isSet = hlevel\n",
            "src/Bad.antt",
            "src/ByAPath.antt",
            "src/Data/Flip.antt",
            "src/Data/Nat.antt",
            "src/Data/Two.antt",
            "src/Main.antt",
            "src/Other.antt",
            "src/Two.antt",
            "src/Two.antt",
            "src/Two.antt",
            "src/Two.antt".to_string(),
            "src/Use.antt",
            "src/Use.antt",
            "src/Use.antt",
            "src/Use.antt",
            "{flags:?}"
            "{root}: {err}"
            "{small}"
            "{warm}"
            "{} differs between the two runs: {} against {} bytes, first different byte at offset {:?}; {places}; compare `antt print` of the two files",
            "{} does not print whole: {}",
            "{}",
            && !err.contains("not cacheable"),
            && !small.contains("panicked")
            && !small.contains("source-only"),
            && !whole.contains("panicked"),
            && !whole.contains("the others when they are asked for")
            && cold.contains("; nothing from the cache (2 imported module(s) elaborated)"),
            && healing.contains(" kernel item(s) were not checked again)"),
            && said.contains("and an arena of 65536 nodes, fit none of them"),
            && said.contains(&format!("{groups} declaration group(s)")),
            && small.contains("met a limit of this run, which ends it. The file is left as it is.")
            && warm.contains(": 2 of 2 imported module(s)"),
            && whole.contains("met a limit of this run, which ends it. The file is left as it is.")
            (
            (cold_std.modules, cold_std.modules),
            (s.loaded, s.modules),
            )
            ))
            );
            .any(|l| l.contains("reached through `app`'s dependencies) not admitted in full")),
            .any(|l| l.starts_with("--   interface ") || l.starts_with("--   scope ")),
            .arg("check")
            .arg("check")
            .arg("check")
            .arg("check")
            .arg("check")
            .arg("check")
            .arg("check")
            .arg("check")
            .arg("check")
            .arg("check")
            .arg("check")
            .arg("check")
            .arg("check")
            .arg("check")
            .arg("print")
            .arg("report")
            .arg(&dir)
            .arg(&dir)
            .arg(&dir)
            .arg(&dir)
            .arg(&dir)
            .arg(&dir)
            .arg(&file)
            .arg(dir)
            .arg(dir.join("app"))
            .arg(dir.join(root))
            .arg(dir.join(root).join("app"))
            .arg(f)
            .arg(stdlib())
            .arg(stdlib())
            .arg(stdlib())
            .arg(stdlib())
            .arg(stdlib())
            .arg(stdlib())
            .arg(stdlib().join("src/HLevel.antt"))
            .args(["check", "-j", "4"])
            .args(["check", "-j", jobs])
            .args(["check", "-j", jobs])
            .args(["check", "-j", n])
            .args(args)
            .args(args)
            .args(args)
            .args(args)
            .args(flag)
            .args(flags)
            .args(flags)
            .args(flags)
            .args(flags)
            .args(flags)
            .args(flags)
            .as_array()
            .as_array()
            .collect()
            .collect()
            .collect()
            .collect();
            .collect();
            .collect();
            .collect::<Vec<_>>()
            .count()
            .count()
            .current_dir(dir.join("src"))
            .current_dir(dir.join("src"))
            .env("ANTT_CACHE_DEBUG", "1")
            .env("ANTT_CACHE_DEBUG", "1")
            .env("ANTT_CACHE_DEBUG", "1")
            .env("ANTT_CACHE_DEBUG", "1")
            .env("ANTT_CACHE_DEBUG", "1")
            .env("ANTT_CACHE_DIR", &cache)
            .env("ANTT_CACHE_DIR", &cache)
            .env("ANTT_CACHE_DIR", &cache)
            .env("ANTT_CACHE_DIR", &cache)
            .env("ANTT_CACHE_DIR", &cache)
            .env("ANTT_CACHE_DIR", &cache)
            .env("ANTT_CACHE_DIR", &cache)
            .env("ANTT_CACHE_DIR", &cache)
            .env("ANTT_CACHE_DIR", &cache)
            .env("ANTT_CACHE_DIR", &cache)
            .env("ANTT_CACHE_DIR", &cache)
            .env("ANTT_CACHE_DIR", &cache)
            .env("ANTT_CACHE_DIR", &cache)
            .env("ANTT_CACHE_DIR", &cache)
            .env("ANTT_CACHE_DIR", &cache)
            .env("ANTT_CACHE_DIR", cache)
            .env("ANTT_CACHE_DIR", cache)
            .env("ANTT_CACHE_DIR", cache)
            .env("ANTT_CACHE_DIR", dir.join("cache"))
            .env("ANTT_CACHE_DIR", dir.join("cache"))
            .env("ANTT_CACHE_DIR", dir.join("cache"))
            .env("ANTT_CACHE_DIR", dir.join("cache"))
            .env_remove("ANTT_CACHE_DEBUG")
            .env_remove("ANTT_CACHE_DEBUG")
            .env_remove("ANTT_CACHE_DEBUG")
            .env_remove("ANTT_CACHE_DEBUG")
            .env_remove("ANTT_CACHE_DEBUG")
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
            .expect("antt runs");
            .expect("antt runs");
            .expect("antt runs");
            .expect("antt runs");
            .expect("antt runs");
            .expect("antt runs");
            .expect("antt runs");
            .expect("antt runs");
            .expect("antt runs");
            .expect("antt starts")
            .expect("cache dir")
            .expect("declarations")
            .expect("modules")
            .expect("the cache directory")
            .filter(|(_, head)| head.starts_with("--@ antt-source-only"))
            .filter(|l| l.contains("Bad.antt"))
            .filter(|p| *p != cache.join("judged") && !p.ends_with("built-in"))
            .filter(|p| p.extension().is_some_and(|x| x == "oantt"))
            .flat_map(in_or_under)
            .flat_map(in_or_under)
            .flat_map(in_or_under)
            .flat_map(in_or_under)
            .flatten()
            .flatten()
            .flatten()
            .iter()
            .iter()
            .iter()
            .iter())
            .join(format!(
            .join(format!("antt-test-bytes-{tag}-{}", common::unique()))
            .join(format!("antt-test-shared-{tag}-{}", common::unique()))
            .lines()
            .lines()
            .map(|e| e.path())
            .map(|e| e.path())
            .map(|e| {
            .map(|e| {
            .map(|l| l.split(" (unchanged since").next().unwrap_or(l))
            .map(|l| l.split(", in ").next().unwrap_or(l).to_string())
            .map(|l| {
            .map(|m| m["kernel_checked"].as_bool().expect("kernel_checked"))
            .map(|p| {
            .map_or_else(std::env::temp_dir, PathBuf::from)
            .map_or_else(std::env::temp_dir, PathBuf::from)
            .map_or_else(std::env::temp_dir, PathBuf::from)
            .matches("could not write to the cache directory")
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
            .output()
            .output()
            .output()
            .output()
            .output()
            .output()
            .output()
            .spawn()
            .stderr(std::process::Stdio::piped())
            .stdout(std::process::Stdio::null())
            .unwrap()
            // (its lines would read as complaints below)
            _ => panic!("{code:?} at run {runs}: {after}"),
            assert!(err.contains("verdicts are unaffected"), "{err}");
            assert_eq!(
            assert_eq!((code, &out), (code0, &out0), "-j {threads}: {err}");
            assert_eq!((code, &out), (code0, &out0), "{err}");
            assert_eq!(out.status.code(), Some(0), "-j {jobs}, {run} run: {err}");
            assert_eq!(probe["status"], "admitted", "{probe}");
            assert_eq!(said(&err), 1, "-j {threads}: {err}");
            assert_eq!(said(&err), 1, "{err}");
            bytes == other,
            bytes.len(),
            c.args(["-j", n]);
            cache.display()
            cache.is_dir(),
            common::write(p, text).unwrap();
            f.display()
            f.display(),
            f.extension().is_some_and(|x| x == "oantt"),
            first.unwrap_or(bytes.len().min(other.len()))
            for (module, left) in [("Use", false), ("ByAPath", false), ("Other", true)] {
            if !p.to_string_lossy().ends_with(".decls.oantt") {
            if p.is_dir() {
            let (code, out, err) = run(target, Some(&unwritable));
            let (code, out, err) = run_on(target, Some(&unwritable), Some(threads));
            let begins = l
            let err = String::from_utf8_lossy(&out.stderr);
            let n = p.file_name().unwrap().to_string_lossy().into_owned();
            let nested = nest(300).replace("ff", &over);
            let nested = nest(300).replace("ff", &over);
            let out = Command::new(common::antt_program())
            let p = dir.join(root).join(rel);
            let p = e.path();
            match (begins, notes.last_mut()) {
            modules > 1 && loaded == 0,
            n.ends_with("Int.oantt") && !n.ends_with(".decls.oantt")
            None => c.arg("--no-cache"),
            of_bad.iter().any(|l| l.contains("1 rejected")),
            other.len(),
            out.status.code(),
            out.status.code(),
            out.status.code(),
            out.status.code(),
            out.status.code(),
            out.status.code(),
            out.status.code(),
            over = format!("x{d}");
            over = format!("x{d}");
            probe["goals"].clone(),
            probe["steps"]["elaboration"].clone(),
            r#"{"name": "app", "mounts": {"base": "../base"}}"#,
            r#"{"name": "app", "mounts": {"base": "../base"}}"#,
            r#"{"name": "app", "mounts": {"base": "../base"}}"#,
            r#"{"name":"p"}"#.to_string(),
            rel.display(),
            serde_json::from_slice(&out.stdout).expect("the report is one JSON document");
            small.contains("term arena is full")
            Some(0) => break,
            Some(0),
            Some(0),
            Some(3) if runs < 12 => {}
            Some(d) => c.env("ANTT_CACHE_DIR", d),
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::create_dir_all(to.join(&at).parent().unwrap()).unwrap();
            std::fs::File::options()
            std::fs::write(to.join(at), bytes).unwrap();
            String::from_utf8_lossy(&out.stderr)
            String::from_utf8_lossy(&out.stderr)
            String::from_utf8_lossy(&out.stderr).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stdout).into_owned(),
            text += &format!("\nabbrev pub x{d} : Two\nx{d} = {nested}\n");
            text += &format!("\nabbrev x{d} : Two\nx{d} = {nested}\n");
            warm.contains("Data.Flip: loaded") && warm.contains("Data.Two: loaded"),
            {
            }
            }
            }
            }
            } else if p.to_string_lossy().ends_with(".oantt")
            })
            })
            })
            })
         abbrev dbl : N → N\ndbl z = z\ndbl (s n) = s (s (dbl n))\n\nabbrev spin : N → N\nspin z = z\nspin (s n) = spin n\n\n\
         abbrev f : N → N\nf x = g x {dear}\n\nabbrev h : N → N\nh x = g {dear} x\n\npub lem : (x : N) → P (f x) (h x)\nlem x = mk (f x) (h x)\n"
         abbrev pub body : List Stmt\nbody = op 0 3 ∷ op 1 4 ∷ op 2 5 ∷ op 3 6 ∷ []\n"
         abbrev pub Cell : Type 0\nCell = ℕ × ℕ\n\nabbrev pub St : Type 0\nSt = List Cell\n\nabbrev pub hd : St → Cell\nhd [] = (0, 0)\nhd (x ∷ xs) = x\n\n\
         abbrev pub f : ℕ → ℕ\nf z = ap (λ x. suc (suc (suc (suc x))))\n\nabbrev pub g : ℕ → ℕ\ng z = ap (λ x. suc (suc (suc x)))\n",
         abbrev pub probe : (need : (x y : ℕ) → x ≡ y → ℕ) (lam : (ℕ → ℕ) → ℕ) (two h : ℕ → ℕ → ℕ) → ℕ\nprobe need lam two h =\n  let k : ℕ = _ in\n  \
         abbrev pub probe-argument : (f g : ℕ → ℕ) (n m : ℕ) (h : (x : ℕ) → g x ≡ x) → {goal}\nprobe-argument f g n m h =\n  simp h (refl , (refl , (refl , (refl , refl))))\n\n\
         abbrev pub probe-order : (f g : ℕ → ℕ) (n m : ℕ) (cm : (x y : ℕ) → x + y ≡ y + x) → {goal}\nprobe-order f g n m cm =\n  simp cm (refl , (refl , (refl , (refl , refl))))\n"
         abbrev pub refl {{ℓ}} : {{A : Type ℓ}} {{a : A}} → a ≡ a\nrefl {{a = a}} = λ _. a\n\ninfixr 5 ◌∷◌\npub data List (A : Type 0) : Type 0 where\n  [] : List A\n  ◌∷◌ : A → List A → List A\n\n\
         abbrev pub refl {ℓ} : {A : Type ℓ} {x : A} → x ≡ x\nrefl {x = x} = λ i. x\n\n\
         abbrev pub tl : St → St\ntl [] = []\ntl (x ∷ xs) = xs\n\nabbrev pub rd : ℕ → St → Cell\nrd zero u = hd u\nrd (suc n) u = rd n (tl u)\n\n\
         abbrev pub wr : ℕ → Cell → St → St\nwr zero c u = c ∷ tl u\nwr (suc n) c u = hd u ∷ wr n c (tl u)\n\nabbrev pub setV : ℕ → Cell → Cell\nsetV v c = (v, c.1)\n\n\
         pub data Stmt : Type 0 where\n  op : ℕ → ℕ → Stmt\n\nabbrev pub wpS : (ℕ → ℕ) → List Stmt → (St → Type 0) → St → Type 0\nwpS g [] Ψ u = Ψ u\n\
         two (lam (λ z. need k (h _ (two (f z) (g z))) refl)) (need k (h zero (two (f zero) (g zero))) refl)\n",
         wpS g (op k d ∷ ss) Ψ u = (g (rd 2 u).0 ≡ g (rd 2 u).0) × {statement}\n\nabbrev pub End : ℕ → St → Type 0\nEnd n u = rd 1 u ≡ (n, 0)\n\n\
        !dead_old_long.exists() && !dead_old_long_records.exists(),
        !trusted_imports.is_empty() && trusted_imports.iter().all(|c| !c),
        !warm.contains(" rejected,"),
        "  let k ",
        "  rw e h\n",
        "  simp ",
        "[needs a calm machine] {}",
        "a file whose last part is no hex number stays"
        "a fresh temporary stays (its writer may be alive where this process cannot see its pid)"
        "a temporary of something that is no cached file stays"
        "a warm check says different lines on one thread (left) and on four (right), timings aside"
        "A's artifact is loaded whole:\n{said}"
        "A's declaration groups come from their records:\n{said}"
        "at least one kernel item per declaration: {items} for {admitted}
        "at least one read of another module (Nat's) in words:\n{printed}"
        "cold:\n{cold}"
        "data M : Type 0 where\n  o : M\n  t : M → M\n\nabbrev d : M → M\nd o = o\nd (t n) = t (t (d n))\n\nabbrev all : M → M\nall o = o\nall (t n) = all n\n\nabbrev l' : Id M (all ({open}t o{close})) o\nl' = refl\n"
        "from p.A use ℕ, T, mk\n\ninfix 4 ◌≡◌\nabbrev pub ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev pub probe : (f g : ℕ → ℕ) (p : Id {0} (ℕ → ℕ) f g) (R : Type 0) (Q : ℕ → Type 0) (n m : ℕ) (e : n ≡ m)\n  → (Q m → T.NoConfusion {0} R (mk f) (mk g) (T.ap_mk f g p))\n  → Q n → T.NoConfusion {0} R (mk f) (mk g) (T.ap_mk f g p)\nprobe f g p R Q n m e h =\n  rw e h\n",
        "from p.A use ℕ, zero, f, g\n\ninfix 4 ◌≡◌\nabbrev pub ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]\n\n\
        "from p.C0 use N, s, k0, f0, lone0\n\nabbrev pub k1 : N\nk1 = f0 k0\n\npub f1 : N → N\nf1 n = f0 n\n\nabbrev pub lone1 : N\nlone1 = s lone0\n",
        "from Prim.Native.Nat use ℕ, zero, suc, ◌+◌\n\ninfix 4 ◌≡◌\nabbrev pub ◌≡◌ {{ℓ}} : {{A : Type ℓ}} → A → A → Type ℓ\n◌≡◌ {{A = A}} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]\n\n\
        "from Prim.Native.Nat use ℕ, ◌+◌\nfrom p.A use ◌≡◌, refl, List, [], ◌∷◌, wpS, End, body\n\n\
        "no line of the warm `-j 4` check says \"loaded from the cache\":\n{four:#?}"
        "no module was elaborated on the warm run:\n{warm}"
        "no record of what was judged"
        "not one artifact for each of the {modules} modules; {places}"
        "one line per unopened module:
        "pruning",
        "pub data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev pub k0 : N\nk0 = z\n\npub f0 : N → N\nf0 n = n\n\nabbrev pub lone0 : N\nlone0 = s k0\n",
        "pub data N : Type 0 where\n  z : N\n  s : N → N\n\npub data P : N → N → Type 0 where\n  mk : (a b : N) → P a b\n\npub g : N → N → N\ng a b = a\n\n\
        "pub data Two : Type 0 where\n  ff tt : Two\n-- edited\n",
        "pub data Two : Type 0 where\n  ff tt : Two\n\nabbrev pub not : Two → Two\nnot ff = tt\nnot tt = ff\n",
        "pub data Two : Type 1 where\n  ff tt : Two\n",
        "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub ap : (ℕ → ℕ) → ℕ\nap k = k zero\n\n\
        "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub data T : Type 0 where\n  mk : (ℕ → ℕ) → T\n",
        "pub mod A1\npub mod A2\npub mod B1\npub mod B2\n",
        "pub mod C0\npub mod C1\npub mod L\npub mod U1\npub mod U2\npub mod U3\n",
        "rw",
        "simp",
        "src/C0.antt",
        "src/C1.antt",
        "src/Lib.antt",
        "src/Lib.antt",
        "src/Two.antt",
        "steps of the probes: A elaborated, A's artifact loaded"
        "steps of the probes: A elaborated, A's groups installed"
        "the -j 1 run's files are under {}, the -j 2 run's under {} (both left in place)",
        "the file reads otherwise after the other root"
        "the reads listing closes the print-out:\n{printed}"
        "the two runs leave other files"
        "the two runs left different files (left: -j 1, right: -j 2); {places}"
        "the two runs saw different modules"
        "warm (imports loaded from their artifacts, the opened operator still infixr 7):\n{warm}"
        "warm: every module loaded, the same declarations admitted\ncold:\n{cold}\nwarm:\n{warm}"
        "{checked}"
        "{cold:?}"
        "{cold}"
        "{err}"
        "{from_app:?}"
        "{healing}"
        "{healing}"
        "{said}"
        "{said}"
        "{second}"
        "{small}"
        "{trusted_imports:?}"
        "{warm}"
        "{warm}"
        "{warm}"
        "{warm}"
        "{whole}"
        "{}",
        "{}",
        "{}\n{}",
        &a,
        &b,
        &m07,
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
        (
        (
        (
        ("antt-project.json", &*project("")),
        ("antt-project.json", project),
        ("antt-project.json", r#"{"name":"lib"}"#),
        ("antt-project.json", r#"{"name":"p"}"#),
        ("antt-project.json", r#"{"name":"p"}"#),
        ("antt-project.json", r#"{"name":"p"}"#),
        ("antt-project.json", r#"{"name":"p"}"#),
        ("antt-project.json", r#"{"name":"p"}"#),
        ("app/user.antt", user),
        ("app/user/b/X.antt", &*x("ff")),
        ("b/antt-project.json", r#"{"name":"b","src":"."}"#),
        ("b/X.antt", &*x("tt")),
        ("base/antt-project.json", r#"{"name":"base"}"#),
        ("base/antt-project.json", r#"{"name":"base"}"#),
        ("base/antt-project.json", r#"{"name":"base"}"#),
        ("blocker", "a regular file where a directory is wanted\n"),
        ("src/A.antt", &a),
        ("src/A.antt", a),
        ("src/B.antt", b),
        ("src/B.antt", b),
        ("src/U1.antt", "lone1"),
        ("src/U2.antt", "k1"),
        ("src/U3.antt", "lone1"),
        (alone.0, walked.0),
        (modules, modules - 1, admitted),
        (modules, modules, admitted),
        (notes, err)
        (of_bad, err)
        (out.status.code(), said(&out.stdout) + &said(&out.stderr))
        (s.modules, s.loaded)
        (Some(0), Some(0)),
        (String::from_utf8_lossy(&out.stdout).into_owned(), err)
        (String::from_utf8_lossy(&out.stdout).into_owned(), err)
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
        ..app(0)
        ..cold
        ..own(2, 0, 1)
        ..own(2, loaded, 1)
        ..s
        .arg("print")
        .arg("print")
        .arg(&artifact)
        .arg(dir.join(last))
        .arg(stdlib())
        .args(["check", "--no-cache"])
        .args(SMALL)
        .collect();
        .collect();
        .collect();
        .count();
        .env("ANTT_CACHE_DEBUG", "1")
        .env("ANTT_CACHE_DIR", &cache)
        .env("ANTT_CACHE_DIR", &cache)
        .expect("an artifact records its source's hash")
        .expect("antt runs");
        .expect("antt runs");
        .expect("antt runs");
        .expect("cache dir")
        .expect("Int's artifact in the cache");
        .expect("M07's artifact");
        .expect("the project file");
        .filter(|d| d["name"].as_str().is_some_and(|n| n.starts_with("probe")))
        .filter(|l| l.contains(" kernel item(s) were not checked again)"))
        .find(|(p, _)| p.file_name().is_some_and(|n| n == "p.M07.oantt"))
        .find(|l| l.starts_with("--@ source "))
        .find(|p| {
        .flat_map(in_or_under)
        .flat_map(|m| (0..10).map(move |d| (m, d)))
        .flatten()
        .into_iter()
        .join("../../fixtures/surface/libraries/basic/src/App/OpenMonoid.antt");
        .join(format!("antt-test-declared-dep-{}", std::process::id()));
        .join(format!("antt-test-dircache-{}", common::unique()));
        .join(format!("antt-test-native-cache-{}", common::unique()));
        .join(format!("antt-test-opencache-{}", common::unique()));
        .join(format!("antt-test-step-limit-cache-{}", common::unique()));
        .lines()
        .lines()
        .map(|(m, d)| format!("\nabbrev y{m}x{d} : Two\ny{m}x{d} = M{m:02}.x{d}\n"))
        .map(|e| e.path())
        .map(|m| format!("use p.M{m:02}\n"))
        .map(|probe| {
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .output()
        .output()
        .output()
        .to_string();
        // (a rejected declaration in a module nothing imports: the directory check then has
        // (at the idle name: line 9, the eleventh character)
        // (each over the one before, so that no two share their nodes)
        // (each over the one before, so that no two share their nodes)
        // (how many modules it LOADED depends on who wrote what first: anything from none to all)
        // (what is said of Bad, but for how much of it came from the cache this time)
        // one of its own (`-j 2`), whatever the machine's default
        // something on stdout and exits 1, with or without a cache)
        // the same whether a module's record pack is saved on the calling thread (`-j 1`) or on
        1,
        14,
        2,
        4,
        a.keys().collect::<Vec<_>>(),
        a.keys().filter(|p| !pack(p) && !record(p)).count(),
        all
        all.sort();
        alone.2,
        artifacts(&cache, &cache, &mut files);
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(!after.contains(": not reused"), "{after}");
        assert!(!head.source_only && head.skipped.is_none());
        assert!(!probes.is_empty(), "a probe is reported");
        assert!(!warm.lines().any(anew), "{warm}");
        assert!(a.1 == b.1, "{}", a.0.display());
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(&out, answer, "{query}");
        assert_eq!((code0, said(&err0)), (Some(exit), 0), "{err0}");
        assert_eq!((m, a), (modules, admitted), "{err}");
        assert_eq!(code, Some(0), "{flags:?}: {said}");
        assert_eq!(code, Some(0), "{said}");
        assert_eq!(code, Some(3), "{small}");
        assert_eq!(errors.matches("(in `bad`)").count(), 1, "{root}: {errors}");
        assert_eq!(head.refused, ["bad"]);
        assert_eq!(out.status.code(), Some(0), "antt check -j {jobs}:\n{err}");
        assert_eq!(out.status.code(), Some(0), "antt check -j {n}:\n{err}");
        assert_eq!(out.status.code(), Some(0), "{args:?}: {err}");
        assert_eq!(out.status.code(), Some(0), "{args:?}: {err}");
        assert_eq!(out.status.code(), Some(0), "{err}");
        assert_eq!(out.status.code(), Some(0), "{err}");
        assert_eq!(out.status.code(), Some(0), "{err}");
        assert_eq!(out.status.code(), Some(0), "{err}");
        assert_eq!(out.status.code(), Some(0), "{err}");
        assert_eq!(out.status.code(), Some(0), "{err}");
        assert_eq!(out.status.code(), Some(0), "{flags:?}");
        assert_eq!(out.status.code(), Some(0), "{flags:?}: {err}");
        assert_eq!(out.status.code(), Some(0), "{root}: {err}");
        assert_eq!(out.status.code(), Some(0), "{said}");
        assert_eq!(out.status.code(), Some(1), "{root}: {err}");
        assert_eq!(out0.is_empty(), exit == 0, "{out0}");
        assert_eq!(probe["reused"], false, "{probe}");
        assert_eq!(probe["status"], "has-holes", "{probe}");
        at_default.iter().map(|f| &f.0).collect::<Vec<_>>(),
        b.keys().collect::<Vec<_>>(),
        c.arg("check");
        cache_files()
        check(&two, "2"),
        checked.contains(
        cold.contains("3 declaration(s) admitted, 0 rejected")
        cold.find("library `base`:") < cold.find("library `app`:"),
        Command::new(common::antt_program())
        common::write(&p, b"partial").expect("plant");
        common::write(b, text.replace(within, &format!("  -- {mark}\n{within}"))).unwrap();
        common::write(p, text).unwrap();
        common::write(p, text).unwrap();
        common::write(p, text).unwrap();
        common::write(p, text).unwrap();
        common::write(p, text).unwrap();
        common::write(p, text).unwrap();
        common::write(p, text).unwrap();
        common::write(p, text).unwrap();
        common::write(p, text).unwrap();
        common::write(p, text).unwrap();
        common::write(p, text).unwrap();
        common::write(p, text).unwrap();
        common::write(p, text).unwrap();
        count("the time of the thread that chooses"),
        dead_young.exists(),
        deps: 1,
        deps: 2,
        deps_loaded: 0,
        deps_loaded: 0,
        deps_loaded: 1,
        deps_loaded: 2,
        deps_loaded: s.deps,
        dir.join("antt-project.json"),
        dir.join("base/src/Data/Two.antt"),
        dir.join("base/src/Data/Two.antt"),
        doc["modules"]
        elaborated, by_groups,
        elaborated, whole,
        err
        err
        err
        err
        err
        err
        Err(_) => vec![entry],
        err.contains("; 1 imported module(s) elaborated but not written to the cache")
        err.lines()
        false,
        files
        files
        files(&one) == files(&four),
        files.push((format!("src/M{m:02}.antt"), text));
        files.sort();
        files.sort();
        files_in(&alone)
        filled(&["--step-limit", "100000000"], "raised"),
        filled(&[], "default"),
        for (at, bytes) in files(&filled) {
        for (p, _) in cache_files() {
        for (rel, text) in files {
        for _ in 0..2 {
        for d in 0..10 {
        for d in 0..10 {
        for e in std::fs::read_dir(dir).expect("a directory").flatten() {
        for l in String::from_utf8_lossy(&out.stdout).lines() {
        for run in ["first", "second"] {
        for threads in ["1", "2"] {
        format!(
        format!(
        format!(
        format!("from p.{of} use N, z\n\nabbrev pub v{edit} : N\nv{edit} = z\n")
        format!("long/{digest}.oantt.tmp.{dead_pid}.18a2f0c3d4e5f60b"),
        format!("p.Two.oantt.tmp.{dead_pid}.18a2f0c3d4e5f609"),
        format!("records/long/{digest}.decls.oantt.tmp.{dead_pid}.18a2f0c3d4e5f60c"),
        format!("records/p.Use.decls.oantt.tmp.{dead_pid}.18a2f0c3d4e5f608"),
        found
        four.iter().any(|l| l.contains("loaded from the cache")),
        fresh.1
        fresh.1.contains("user.antt") && fresh.1.contains("in `same`"),
        from_app
        healing.contains(" kernel item(s) admitted on trust, not checked again)")
        if age_it {
        if let Some(n) = threads {
        items >= admitted,
        left() == written,
        left.iter().map(as_alone).collect::<Vec<_>>(),
        let (_, rest) = said.split_once("bytes held, ")?;
        let (code, after) = run(&["-j", "1", "--arena-nodes", "65536"]);
        let (code, said) = run(&SMALL);
        let (code, said) = run(flags, dir);
        let (code, small) = run(&["-j", jobs, "--arena-nodes", "65536"]);
        let (code0, out0, err0) = run(target, None);
        let (m, _, a) = summary(&err);
        let (modules, loaded, _) = summary(&err);
        let (out, warm) = run(&[query, file, "x"]);
        let _ = std::fs::remove_dir_all(&cache);
        let _ = std::fs::remove_file(cache.join("judged"));
        let anew = |it: &str| it.contains("lib.Data.") && it.contains("elaborating");
        let b = dir.join("src/B.antt");
        let cache = dir.join(format!("cache-{jobs}"));
        let cache = fresh(tag);
        let doc: serde_json::Value =
        let err = said(p);
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        let errors = String::from_utf8_lossy(&out.stdout).into_owned();
        let first = bytes.iter().zip(other).position(|(x, y)| x != y);
        let found = std::fs::read(cache.join("base.Data.Bad.oantt")).expect("a file");
        let head = antt_elab::artifact::Header::parse(&found).expect("a head");
        let json: serde_json::Value = serde_json::from_str(&report).expect("the report is JSON");
        let json: serde_json::Value = serde_json::from_str(report).expect("the report is JSON");
        let mut all: Vec<_> = (std::fs::read_dir(cache).unwrap().flatten())
        let mut c = Command::new(common::antt_program());
        let mut files = Vec::new();
        let mut files: Vec<PathBuf> = std::fs::read_dir(cache)
        let mut notes: Vec<String> = Vec::new();
        let mut over = "ff".to_string();
        let mut over = "ff".to_string();
        let mut text = "from p.Two use Two, ff, not\n".to_string();
        let mut text = "from p.Two use Two, ff, not\n".to_string();
        let of_bad: Vec<String> = err
        let other = &b[rel];
        let out = c.arg(dir.join(target)).output().expect("antt runs");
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
        let out = p.wait_with_output().expect("antt ends");
        let p = cache.join(name);
        let p = dir.join(rel);
        let p = dir.join(rel);
        let p = dir.join(rel);
        let p = dir.join(rel);
        let p = dir.join(rel);
        let p = dir.join(rel);
        let p = dir.join(rel);
        let p = dir.join(rel);
        let p = dir.join(rel);
        let p = dir.join(rel);
        let p = dir.join(rel);
        let p = dir.join(rel);
        let p = dir.join(rel);
        let probe = &json["declarations"][0];
        let probes: Vec<(String, u64, u64)> = (json["declarations"]
        let s = lib_summary(&accepted(flags, stdlib()), "std");
        let s = lib_summary(stderr, "base");
        let said = String::from_utf8_lossy(&out.stderr).into_owned();
        let said = |b: &[u8]| String::from_utf8_lossy(b).into_owned();
        let text = std::fs::read_to_string(&b).unwrap();
        line.contains("not opened: this run's kernel saw none of their"),
        loaded: 2,
        loaded: s.modules,
        match cache {
        match code {
        matches!(&cold[..], [n] if n.starts_with(":9:11: note: `idle` is an") && n.ends_with("(in `ℕ-isSet`)")),
        modules
        modules,
        modules,
        not_a_cached_files.exists(),
        Ok(held) => held.flatten().collect(),
        one, four,
        one.display(),
        option_env!("CARGO_TARGET_TMPDIR")
        option_env!("CARGO_TARGET_TMPDIR")
        option_env!("CARGO_TARGET_TMPDIR")
        other_number.exists(),
        out.status.code(),
        p
        per_module, modules,
        place("src/A1.antt", &above("B1", edits[0]));
        place("src/A2.antt", &above("B2", edits[1]));
        place(at, &format!("{}\nabbrev pub v : N\nv = w\n", upper(cites)));
        place(at, &upper(cites));
        printed
        printed.contains("-- reads of other modules' items ("),
        probes
        project(r#","mounts":{"b":"b"}"#),
        r#"{"name":"p"}"#,
        r#"{"name":"p"}"#,
        r#"{"native-extensions":["nat"],"name":"p"}"#,
        raised.iter().map(|f| &f.0).collect::<Vec<_>>()
        rest.split(' ').next()?.parse::<usize>().ok()
        said
        said.contains(": 1 of 1 imported module(s)"),
        said.contains("from the cache ON TRUST")
        said.contains("its artifact states limits of ")
        said.contains("the time of the thread that chooses")
        second.contains("Two.antt: 1 declaration(s) admitted (unchanged since it was last checked: loaded from the cache"),
        shared.join("judged").is_file(),
        small.matches("term arena is full").count() == 1
        Some(0),
        some.iter().for_each(place);
        std::env::temp_dir().join(format!("antt-dircache-{tag}-steps-{}", std::process::id()));
        std::fs::create_dir_all(cache.join("p.Two.oantt")).unwrap();
        std::fs::create_dir_all(p.parent().expect("a folder")).expect("its folder");
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        std::fs::read_dir(&cache)
        std::fs::read_dir(cache)
        stderr
        String::from_utf8_lossy(&out.stderr)
        String::from_utf8_lossy(&out.stdout).into_owned()
        summary(&err)
        summary(&healing),
        summary(&warm),
        true,
        true,
        true,
        two.display()
        walked.2
        walked.2
        warm.contains("3 declaration(s) admitted, 0 rejected")
        warm.contains("antt: removed 5 stale temporary file(s)"),
        warm.contains("Data.Flip: loaded") && warm.contains("Data.Two: loaded"),
        warm.contains(&format!(
        whole.matches("term arena is full").count() == 1
        write(&format!("src/M{m:02}.antt"), &text);
        }
        }
        }
        }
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
        };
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
    .unwrap();
    .unwrap();
    .unwrap();
    .unwrap();
    // "two files a module" and says why)
    // (a check of the directory leaves A's file, and none for B, which has a hole)
    // (a check of the file A leaves its records alone)
    // (an import's note is counted)
    // (and the record of what was judged and the built-in modules' file: `antt print` below is not for them)
    // (app's root and its one module over the one module of base that it imports; cold, when the run elaborates that
    // (app's root and its one module, with one declaration, over the two modules of base that it imports)
    // (base's root, `Data`, and the two under it)
    // (beside them the record of what was judged and the built-in modules' file, whose bytes are held below like every file's)
    // (dependencies first: base's summary line precedes app's though the file lists app first)
    // (format 12); Main is held by its reads likewise; the verdict and count stand
    // (four modules: the root, `Data`, `Data.Nat`, `Use`; four declarations: ℕ, `idle`,
    // (from nothing it does not fit)
    // (from nothing the run elaborates base's modules, once for both libraries)
    // (it filled while the modules were loading, not before the first of them)
    // (its own source line, so that the build is all that makes the marker stale)
    // (nor did it install a group from a record that the run with more room wrote)
    // (nothing was checked in that run, so native code answered in no check of it: that is said, and that modules which
    // (of base's two modules that app reaches, how many the run took from the cache)
    // (of modules whose names have over 128 bytes: `Cache::folders`)
    // (of the project's three libraries two are looked at: the bridge, and the standard library under it)
    // (PREMISE: modules were walked on threads, and the check did not start over)
    // (said once: the command's panic hook leaves the limit to the command's own report)
    // (stdout's notes from their line and column on, `:1:10: note: …`: the file is named
    // (that check has left A's artifact too)
    // (the same where every module that is reached is loaded whole, as for a print of one file: there an import line is enough)
    // (the standard library imports no extension, and its line has no such clause)
    // (Under the same arena: a record's key carries it. What a refused run got through has its artifact again, so each
    // (what is refused is `same`, and nothing else is at fault)
    // (what the module that was elaborated reaches was loaded, and the rest was not opened)
    // (with `Two` and the root)
    // (with nothing changed no cached module is opened, so the small arena is never filled)
    // `antt info` (on `flip` in `x = flip tt`) answers the same over the cache, loading both
    // `antt print` of one of the artifacts just written: header lines (the reads line among
    // `antt report` says per imported module whether THIS run's kernel checked it: false for
    // `ℕ-isSet` and `z`)
    // a comment added to base's leaf: Two is elaborated (its source changed) and Flip, which imports
    // a marker for M07 as another build writes one when its loader panics
    // a pid that is gone: a finished child's
    // a second checkout of the same sources is warm at once
    // all are read before that: the same modules load and the same lines are said, timing aside
    // and a later check loads every module from it
    // and so is the first checkout, moved
    // and that run took nothing from the runs that have the flag
    // another text in one place: that place elaborates it, and then the other place its own
    // arena fills in one of them, and later runs still install them
    // arena, and together they hold more than it has room for.
    // base's leaf moved to another UNIVERSE (its export set unchanged, its declaration's hash
    // base's own session writes it; app's session then meets the file
    // by its own project file the bridge needs no flag, and takes what the runs under the flag left
    // check of that library loads them all, and so does one under the flag
    // declares something), each whole, and no temporary
    // did write a cache directory (what it printed is in every message)
    // each of the four gains a declaration; that of `L` takes some seven million steps, or so small an edit would get no copies
    // Each run elaborates the five modules that are new and leaves the others unopened. So every file states the small
    // every file of a cache directory, by its path below it
    // every import (all loaded: the directory checks above cached them), true
    // extension, and a key is not inherited. So this run goes by a project file
    // file, and the summary says how many that this run's kernel did not see
    // ground truth is one flag away
    // import all the others and to cite their definitions. So it is elaborated, and each definition is loaded before the declaration that cites it.)
    // import the extension's module were taken from the cache. They were left unopened)
    // it, is LOADED — Two moved below it, but none of its recorded reads of it reads differently
    // library `b`'s `X`, where `y` is `tt`
    // not): Flip read Two's interface and Main read Flip's — both elaborated again BY THEIR READS,
    // on a full one both load them and answer the same
    // on an empty cache a query elaborates the imports and caches them
    // one artifact a module, and record packs among the files (the test beside this one pins
    // one cold check at `-j jobs`: what it reported, after requiring that it loaded nothing and
    // One more comment line inside each probe, so that it is elaborated again. A comment below it
    // one too, then warm, then with `Main` alone elaborated)
    // only declare them, are loaded)
    // relative to the project by a directory check and as given by a file check; and stderr. A long note goes on in lines that are two
    // run gets further than the last, until one gets through.)
    // six at once over one empty directory
    // source's hash, not by the project's path, so this run meets the files that the runs above left.)
    // spaces in.)
    // still the child's
    // that mounts the bridge and names none. A cached file goes by its library's and module's name and its
    // the child's `X`, where `y` is `ff`
    // the file check's own line counts its import as the directory's failure, not the module's
    // the file check: Use elaborated (it is the checked file), Data.Nat loaded
    // The first road from the cache: a check of the FILE A leaves its declarations' records. A is
    // the refused run: said as a limit, with the file it was loading, and nothing retired. (The last module is edited to
    // the same for a record: with the artifacts gone every group is installed from its record, the
    // The second road: a check of the DIRECTORY leaves A's artifact, which is loaded whole.
    // the standard library's files were written under the flag and need no extension: a plain
    // the sweep leaves the check alone: the two modules and the root load from the cache
    // their own sources untouched, and still admitted (a `mod` line loads nothing: the modules above them, which
    // them), the items, then the module's recorded reads of other modules in words (format 12)
    // then read again, and its groups are installed from those records.
    // what is left (pinned as it is)
    // what is left: the files that the check alone left (an artifact for each module, and a record pack for each that
    // what one check alone says, over a directory of its own
    // what the two queries answer with the cache off
    // with `-j 1` each artifact is read when the import graph reaches its module; with more threads
    // with no cache
    // with no extension on: refused, naming the flag, whatever the cache holds. (The bridge's own project file names its
    // with nothing to elaborate no module is opened: each line says so, with the number of the kernel items in the
    // would leave its record good, and the report would give the steps of the run that wrote it.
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
    ];
    ];
    ];
    a: &str,
    antt(&["check", "-j", "1", ".."]);
    antt(&["check", ".."]);
    antt(&["check", "A.antt"]);
    antt(&["check", "A.antt"]);
    antt(&["check", "A.antt"]);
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
    assert!(!cold.contains("stale temporary"), "{cold}");
    assert!(!dead_old.exists() && !dead_old_records.exists(), "{warm}");
    assert!(!dead_old_lines.exists(), "{warm}");
    assert!(!line.contains(cached), "{said}");
    assert!(!nocache.contains("trust"), "{nocache}");
    assert!(!off.contains("antt: cache:"), "{off}");
    assert!(!on_threads([2, 1]), "one is edited");
    assert!(!on_threads([2, 2]), "a chain is edited");
    assert!(!run().contains("stale temporary"));
    assert!(!said.contains("antt: installing `"), "{said}");
    assert!(!unopened.contains(": loaded ("), "{unopened}");
    assert!(!unwritable.exists());
    assert!(a.keys().any(pack), "no record pack was written; {places}");
    assert!(at_default.len() > 1);
    assert!(cold.contains("Data.Flip: elaborating"), "{cold}");
    assert!(cold.modules >= 1 && cold.loaded == 0 && cold.admitted > 0 && cold.rejected == 0);
    assert!(cold_std.modules > 1);
    assert!(err.contains(": 1 of 1 imported module(s)"), "{err}");
    assert!(err.contains(counted), "{err}");
    assert!(info_off.contains("flip : Two → Two"), "{info_off}");
    assert!(kernel_checked(Some("--no-cache")).iter().all(|c| *c));
    assert!(left() == written);
    assert!(left.len() > modules, "{left:#?}");
    assert!(line.contains(want) && line.contains(cached), "{said}");
    assert!(live_old.exists(), "a live process's temporary stays");
    assert!(modules > 1 && admitted > 0, "{cold}");
    assert!(modules > 1 && loaded == 0 && admitted > 0);
    assert!(modules > 1 && loaded == 0 && admitted > 0, "{lone}");
    assert!(nf.trim().ends_with("ff"), "{nf}");
    assert!(of_file.is_empty(), "{of_file:?}");
    assert!(on_threads([1, 1]), "[needs a calm machine] both are edited");
    assert!(other_shape.exists(), "a file of another shape stays");
    assert!(printed.contains("--@ reads complete "), "{printed}");
    assert!(repeats.is_some(), "the command, repeated, never passed");
    assert!(said.contains("pass `--allow-native-ext nat`"), "{said}");
    assert!(small.contains(": loaded ("), "{small}");
    assert!(ty.trim().ends_with("Two"), "{ty}");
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
    assert_eq!((cache_files().len(), markers()), (artifacts, 0), "{small}");
    assert_eq!((cache_files().len(), markers()), (artifacts, 0), "{whole}");
    assert_eq!((fresh, cached), (Some(3), Some(3)), "{said}");
    assert_eq!((modules, loaded), (3, 3), "{warm}");
    assert_eq!((modules, taken), (MODULES + 2, MODULES + 2), "{unopened}");
    assert_eq!(a.keys().filter(|p| record(p)).count(), 2, "{places}");
    assert_eq!(again, from_base);
    assert_eq!(alone.1, walked.1);
    assert_eq!(base(&cold), (4, 0), "{cold}");
    assert_eq!(base(&edited), (4, 3), "{edited}");
    assert_eq!(base(&moved), (4, 2), "{moved}");
    assert_eq!(base(&warm), (4, 4), "{warm}");
    assert_eq!(both(&accepted(&[], bridge())), all_loaded);
    assert_eq!(both(&accepted(&nat, bridge())), all_loaded);
    assert_eq!(both(&said), all_loaded);
    assert_eq!(check(&[]), (modules, 0, admitted));
    assert_eq!(check(&[]), (modules, modules, admitted));
    assert_eq!(check(&[]), fresh);
    assert_eq!(check(&[]).0, Some(0));
    assert_eq!(check(&raised), (modules, modules, admitted));
    assert_eq!(check(&raised), (modules, modules, admitted));
    assert_eq!(check_app("moved"), main_again);
    assert_eq!(check_app("moved"), warm);
    assert_eq!(check_app("one"), cold);
    assert_eq!(check_app("one"), warm);
    assert_eq!(check_app("one"), warm);
    assert_eq!(check_app("two"), main_again);
    assert_eq!(check_app("two"), warm);
    assert_eq!(code, Some(0), "{cold}");
    assert_eq!(code, Some(0), "{healed}");
    assert_eq!(code, Some(0), "{healing}");
    assert_eq!(code, Some(0), "{said}");
    assert_eq!(code, Some(0), "{said}");
    assert_eq!(code, Some(0), "{unopened}");
    assert_eq!(code, Some(0), "{warm}");
    assert_eq!(code, Some(0), "{warm}");
    assert_eq!(code, Some(1), "{said}");
    assert_eq!(code, Some(3), "{fresh}");
    assert_eq!(code, Some(3), "{small}");
    assert_eq!(code, Some(3), "{whole}");
    assert_eq!(cold_nf, nf);
    assert_eq!(count("the check starts over"), 0, "{}", walked.2);
    assert_eq!(elaborated, shown(antt(&["report", "B.antt"])));
    assert_eq!(elaborated, shown(antt(&["report", "B.antt"])));
    assert_eq!(entered(&walked.2), entered(&alone.2), "{}", walked.2);
    assert_eq!(fresh.0, Some(0), "{}", fresh.1);
    assert_eq!(fresh.0, Some(1), "{}", fresh.1);
    assert_eq!(info_on, info_off);
    assert_eq!(lib_summary(&cold, "app"), from_nothing, "{cold}");
    assert_eq!(lib_summary(&edited, "app"), with(1, app(2)), "{edited}");
    assert_eq!(lib_summary(&err, "p"), own(4, 0, 4), "{err}");
    assert_eq!(lib_summary(&err, "p"), own(4, 4, 4), "{err}");
    assert_eq!(lib_summary(&moved, "app"), warm, "{moved}");
    assert_eq!(lib_summary(&moved, "app"), with(0, app(1)), "{moved}");
    assert_eq!(lib_summary(&moved, "base"), own(3, 3, 1), "{moved}");
    assert_eq!(lib_summary(&run(), "app"), app(2));
    assert_eq!(lib_summary(&second, "app"), warm, "{second}");
    assert_eq!(lib_summary(&second, "base"), own(3, 3, 1), "{second}");
    assert_eq!(lib_summary(&warm, "app"), app(2), "{warm}");
    assert_eq!(loaded, 0, "a cold cache loads nothing:\n{cold}");
    assert_eq!(markers(), 0);
    assert_eq!(run("app").0, from_app);
    assert_eq!(run(&["--no-cache", "--arena-nodes", "65536"]).0, Some(3));
    assert_eq!(summary(&healed), (modules, modules, admitted), "{healed}");
    assert_eq!(summary(&nocache), (modules, 0, admitted), "{nocache}");
    assert_eq!(summary(&warm), (modules, modules, admitted), "{warm}");
    assert_eq!(summary(&warm), (modules, modules, admitted), "{warm}");
    assert_eq!(summary(&warm), (modules, modules, admitted), "{warm}");
    assert_eq!(warm, cold, "{err}");
    b: &str,
    common::remove_file(dir.join("app/user/b.antt")).unwrap();
    common::write(
    common::write(
    common::write(
    common::write(
    common::write(dir.join("two/app/src/Main.antt"), main).unwrap();
    common::write(dir.join(last), format!("{others}{text}")).unwrap();
    common::write(dir.join(last), format!("{others}{text}{cited}")).unwrap();
    common::write(dir.join(last), text).unwrap();
    common::write(dir.join(last), text).unwrap();
    const MODULES: usize = 48;
    const SMALL: [&str; 2] = ["--arena-nodes", "65536"];
    files[..2].iter().for_each(place);
    fn artifacts(dir: &std::path::Path, root: &std::path::Path, out: &mut Vec<(PathBuf, Vec<u8>)>) {
    for (a, b) in at_default.iter().zip(&raised) {
    for (at, cites) in uppers {
    for (at, cites) in uppers {
    for (query, answer) in [("nf", &nf), ("type", &ty)] {
    for (rel, bytes) in &a {
    for (rel, text) in [
    for (rel, text) in [
    for (rel, text) in [
    for (rel, text) in [
    for (rel, text) in [
    for (rel, text) in [
    for (rel, text) in [
    for (rel, text) in [
    for (rel, text) in [
    for (rel, text) in [
    for (target, exit) in [("src/Use.antt", 0), (".", 1)] {
    for f in &left {
    for flags in [&[][..], &nat[..]] {
    for jobs in ["1", "2", "4"] {
    for jobs in ["1", "4"] {
    for m in 0..40 {
    for m in 0..MODULES {
    for p in six {
    for runs in 1.. {
    for some in files[2..].chunks(5) {
    for to in [&one, &four] {
    gone.wait().expect("true ends");
    groups: usize,
    let (_, _, err) = run("src/Use.antt", Some(&unwritable));
    let (_, checked) = run(&["check", file]);
    let (_, said) = antt(&["check", "B.antt"]);
    let (_, said) = antt(&["check", "B.antt"]);
    let (a, b) = (files(&one), files(&two));
    let (again, second) = run("base");
    let (alone, walked) = (run(&one, "1"), run(&four, "4"));
    let (at_default, raised) = (
    let (cached, said) = run(&["--arena-nodes", "65536"]);
    let (code, _, said) = run(&filled, "1");
    let (code, cold) = run(&[]);
    let (code, fresh) = run(&["--no-cache", "--arena-nodes", "65536"]);
    let (code, healed) = run(&[]);
    let (code, healing) = run(&[]);
    let (code, said) = check(&[]);
    let (code, said) = run(&[], bare.clone());
    let (code, small) = run(&SMALL);
    let (code, unopened) = run(&SMALL);
    let (code, warm) = run(&[]);
    let (code, warm) = run(&[]);
    let (code, whole) = (out.status.code(), String::from_utf8_lossy(&out.stderr));
    let (cold, cold_std) = both(&accepted(&nat, bridge()));
    let (cold, err) = run(&[project]);
    let (cold_nf, cold) = run(&["nf", file, "x"]);
    let (fresh, _) = run(&["--no-cache", "--arena-nodes", "65536"]);
    let (from_app, _) = run("app");
    let (from_base, _) = run("base");
    let (info_off, _) = run(&["info", "--no-cache", &spec]);
    let (info_on, warm) = run(&["info", &spec]);
    let (last, text) = files.last().expect("the last module");
    let (m07, head) = cache_files()
    let (modules, _, admitted) = summary(&cold);
    let (modules, loaded, _) = summary(&warm);
    let (modules, loaded, admitted) = check(&raised);
    let (modules, loaded, admitted) = summary(&cold);
    let (modules, loaded, admitted) = summary(&lone);
    let (modules, taken, admitted) = summary(&unopened);
    let (nf, off) = run(&["nf", "--no-cache", file, "x"]);
    let (of_file, err) = run(&[file.as_os_str()]);
    let (one, four) = (with_jobs("1"), with_jobs("4"));
    let (one, two) = (fresh("j1"), fresh("j2"));
    let (open, close) = ("d (".repeat(20), ")".repeat(20));
    let (project, file) = (dir.as_os_str(), dir.join("src/Use.antt"));
    let (ty, _) = run(&["type", "--no-cache", file, "x"]);
    let (warm, err) = run(&[project]);
    let [filled, one, four] = ["filled", "one", "four"].map(|name| dir.join(name));
    let _ = std::fs::remove_dir_all(&alone);
    let _ = std::fs::remove_dir_all(&bare);
    let _ = std::fs::remove_dir_all(&cache);
    let _ = std::fs::remove_dir_all(&cache);
    let _ = std::fs::remove_dir_all(&cache);
    let _ = std::fs::remove_dir_all(&cache);
    let _ = std::fs::remove_dir_all(&cache);
    let _ = std::fs::remove_dir_all(&cache);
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
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::remove_dir_all(&one);
    let _ = std::fs::remove_dir_all(&shared);
    let _ = std::fs::remove_dir_all(&two);
    let _ = std::fs::remove_dir_all(dir.join("cache"));
    let a = format!(
    let a = format!(
    let above = |of: &str, edit: u32| {
    let accepted = |flags: &[&str], dir: PathBuf| {
    let all_loaded = (warm(cold), warm(cold_std));
    let alone = fresh("alone");
    let antt = |args: &[&str]| {
    let antt = |args: &[&str]| {
    let app = |loaded| LibSummary {
    let artifact = std::fs::read_dir(&cache)
    let artifacts = cache_files().len();
    let as_alone = |f: &PathBuf| alone.join(f.strip_prefix(&shared).expect("below it"));
    let b = "from p.A use N, lem\n\nprobe : (x : N) → N\nprobe x = let e = lem x in ?\n";
    let b = format!(
    let bare = cache.with_extension("no-key");
    let base = |stderr: &str| {
    let below = "pub data N : Type 0 where\n  z : N\n";
    let both = |said: &str| (lib_summary(said, "native"), lib_summary(said, "std"));
    let bridge = || stdlib().join("native");
    let by_groups = steps_of_the_probes(&antt(&["report", "B.antt"]).0);
    let cache = dir.join("cache");
    let cache = dir.join("cache");
    let cache = dir.join("cache");
    let cache = dir.join("cache");
    let cache = dir.join("cache");
    let cache = dir.join("cache");
    let cache = dir.join("cache");
    let cache = dir.join("cache");
    let cache = option_env!("CARGO_TARGET_TMPDIR")
    let cache = option_env!("CARGO_TARGET_TMPDIR")
    let cache = option_env!("CARGO_TARGET_TMPDIR")
    let cache = option_env!("CARGO_TARGET_TMPDIR")
    let cache_files = || -> Vec<(PathBuf, String)> {
    let cached = " module(s) taken from the cache import an extension's module themselves: the runs that \
    let check = |cache: &PathBuf, jobs: &str| -> usize {
    let check = |cache: &PathBuf| {
    let check = |flags: &[&str]| {
    let check = |flags: &[&str]| {
    let check_app = |root: &str| lib_summary(&run(root), "app");
    let cited: String = (0..MODULES - 1)
    let cold = LibSummary {
    let cold = run();
    let cold = run();
    let cold = run();
    let cold = run();
    let count = |words: &str| walked.2.matches(words).count();
    let counted = ": note: 1 note(s) or warning(s) in 1 imported module(s)";
    let dead_old = plant(format!("p.Use.oantt.tmp.{dead_pid}.18a2f0c3d4e5f607"), true);
    let dead_old_lines = plant(format!("judged.tmp.{dead_pid}.18a2f0c3d4e5f60d"), true);
    let dead_old_long = plant(
    let dead_old_long_records = plant(
    let dead_old_records = plant(
    let dead_pid = gone.id();
    let dead_young = plant(
    let dear = format!(
    let dear = format!("(spin {}(s z){})", "(dbl ".repeat(11), ")".repeat(11));
    let digest = "0".repeat(64);
    let dir =
    let dir = option_env!("CARGO_TARGET_TMPDIR")
    let dir = std::env::temp_dir().join(format!("antt-blocked-place-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-dircache-arena-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-dircache-deps-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-dircache-hand-over-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-dircache-marker-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-dircache-notes-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-dircache-own-below-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-dircache-places-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-dircache-queries-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-dircache-room-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-dircache-sweep-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-dircache-twins-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-unwritable-{}", std::process::id()));
    let edited = run();
    let elaborated = shown(antt(&["report", "--no-cache", "B.antt"]));
    let elaborated = steps_of_the_probes(&antt(&["report", "--no-cache", "B.antt"]).0);
    let entered = |said: &str| {
    let file = main.to_str().unwrap();
    let file = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
    let files = [
    let files = |cache: &PathBuf| -> std::collections::BTreeMap<PathBuf, Vec<u8>> {
    let files = |cache: &std::path::Path| -> Vec<(PathBuf, Vec<u8>)> {
    let files_in = |cache: &PathBuf| -> Vec<PathBuf> {
    let filled = |flags: &[&str], tag: &str| {
    let format = head.rsplit(' ').next().unwrap_or("").to_string();
    let fresh = check(&["--no-cache"]);
    let fresh = check(&["--no-cache"]);
    let fresh = |tag: &str| {
    let fresh = |tag: &str| {
    let fresh = |tag: &str| {
    let from_nothing = LibSummary {
    let goal = "wpS g body (End (f n)) ((0, 0) ∷ (f n, 0) ∷ (m, 0) ∷ [])";
    let items = summary_num(&warm, " item(s) (--no-cache checks everything)");
    let kernel_checked = |flag: Option<&str>| -> Vec<bool> {
    let left = files_in(&shared);
    let left = || {
    let libraries = serde_json::json!({"name": "bare", "src": ".", "mounts": {"native": native}});
    let line = (said.lines().find(|l| l.contains("library `native`"))).expect("its summary");
    let line = (said.lines().find(|l| l.contains("library `std`"))).expect("its summary");
    let live_old = plant(format!("p.Two.oantt.tmp.{live_pid}.18a2f0c3d4e5f60a"), true);
    let live_pid = std::process::id();
    let lone = said(check(&alone));
    let low = "from p.C0 use N\nfrom p.C1 use k1\n\nabbrev pub l : N\nl = k1\n";
    let main = "from base.Data.Two use Two, ff\n\nabbrev pub x : Two\nx = ff\n";
    let main = dir.join("src/Main.antt");
    let main_again = LibSummary { loaded: 1, ..warm };
    let markers = || {
    let modules = check(&one, "1");
    let moved = run("moved");
    let moved = run();
    let mut files = vec![
    let mut gone = Command::new("true").spawn().expect("true runs");
    let nat = ["--allow-native-ext", "nat"];
    let native = std::fs::canonicalize(stdlib().join("native")).expect("a folder");
    let nest = |depth: usize| format!("{}ff{}", "not (".repeat(depth), ")".repeat(depth));
    let nest = |depth: usize| format!("{}ff{}", "not (".repeat(depth), ")".repeat(depth));
    let nocache = String::from_utf8_lossy(&out.stderr).into_owned();
    let not_a_cached_files = plant(format!("p.Use.tmp.{dead_pid}.18a2f0c3d4e5f607"), true);
    let old = std::time::SystemTime::now() - std::time::Duration::from_secs(3600);
    let on_threads = |edits: [u32; 2]| {
    let other_number = plant(format!("p.Use.oantt.tmp.{dead_pid}.not-hex"), true);
    let other_shape = plant("notes.tmp.txt".to_string(), true);
    let others: String = (0..MODULES - 1)
    let out = Command::new(common::antt_program())
    let out = Command::new(common::antt_program())
    let out = Command::new(common::antt_program())
    let pack = |p: &PathBuf| p.to_string_lossy().ends_with(".decls.oantt");
    let per_module = warm
    let place = |(rel, text): &(String, String)| {
    let place = |rel: &str, text: &str| common::write(dir.join(rel), text).unwrap();
    let place = |rel: &str, text: &str| {
    let place = |root: &str| {
    let places = format!(
    let plant = |name: String, age_it: bool| {
    let printed = String::from_utf8_lossy(&out.stdout).into_owned();
    let project = |deps: &str| format!(r#"{{"name":"app","src":"app"{deps}}}"#);
    let raised = ["--step-limit", "100000000"];
    let record = |p: &PathBuf| p.ends_with("judged") || p.ends_with("built-in");
    let records_alone = || {
    let repeats = (1..12).find(|_| run(&["--arena-nodes", "65536"]).0 == Some(0));
    let run = |args: &[&std::ffi::OsStr]| {
    let run = |args: &[&str]| {
    let run = |cache: &std::path::Path, jobs: &str| {
    let run = |flags: &[&str], dir: PathBuf| {
    let run = |flags: &[&str]| {
    let run = |flags: &[&str]| {
    let run = |root: &str| {
    let run = |root: &str| {
    let run = |target: &str, cache: Option<&std::path::Path>| run_on(target, cache, None);
    let run = || {
    let run = || {
    let run = || {
    let run = || {
    let run_on = |target: &str, cache: Option<&std::path::Path>, threads: Option<&str>| {
    let said = accepted(&nat, bridge());
    let said = |p: std::process::Child| {
    let said = |stderr: &str| {
    let second = run("two");
    let shared = fresh("six");
    let shown = |report: String| {
    let six: Vec<_> = (0..6).map(|_| check(&shared)).collect();
    let source = String::from_utf8_lossy(&std::fs::read(&m07).unwrap())
    let spec = format!("{file}:5:5");
    let statement = "wpS g ss Ψ (wr 2 (setV ((rd 2 u).0 + (rd 1 u).0) (rd 2 u)) (wr d (setV ((rd 2 u).0 + k) (rd d u)) u))";
    let steps_of_the_probes = |report: &str| -> Vec<(String, u64, u64)> {
    let touch_b = |mark: &str| {
    let trusted_imports = kernel_checked(None);
    let unwritable = dir.join("blocker/cache");
    let upper = |cites: &str| {
    let uppers = [
    let user = "from b.X use Two, ff, y\n\n\
    let want = "it answered in none of the checks by which this session admitted an item of this \
    let warm = LibSummary {
    let warm = run();
    let warm = run();
    let warm = run();
    let warm = run();
    let warm = said(check(&shared));
    let warm = |s: LibSummary| LibSummary {
    let whole = steps_of_the_probes(&antt(&["report", "B.antt"]).0);
    let with = |deps_loaded, app: LibSummary| LibSummary { deps_loaded, ..app };
    let with_jobs = |n: &str| {
    let write = |rel: &str, text: &str| {
    let written = left();
    let x = |y: &str| {
    match std::fs::read_dir(entry.path()) {
    on_threads([0, 0]);
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lib")
    place(
    place(
    place(
    place(
    place("antt-project.json", r#"{"name":"p"}"#);
    place("antt-project.json", r#"{"name":"p"}"#);
    place("one");
    place("src/B1.antt", below);
    place("src/B2.antt", &format!("{below}  s : N → N\n"));
    place("src/B2.antt", below);
    place("src/L.antt", &format!("{low}\n{dear}"));
    place("src/L.antt", low);
    place("two");
    project: &str,
    records_alone();
    std::fs::create_dir_all(&bare).expect("a folder for the project file");
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::remove_dir_all(dir.join("app/user/b")).unwrap();
    std::fs::rename(dir.join("one"), dir.join("moved")).unwrap();
    std::fs::write(bare.join("antt-project.json"), libraries.to_string())
    std::fs::write(bare.join("Lib.antt"), "").expect("an empty root");
    tag: &str,
    the_probes_take_the_same_steps_over_an_import_elaborated_and_loaded(
    the_probes_take_the_same_steps_over_an_import_elaborated_and_loaded(
    the_probes_take_the_same_steps_over_an_import_elaborated_and_loaded(
    touch_b("thrice");
    touch_b("twice");
    within: &str,
    write(
    write("antt-project.json", r#"{"name":"p"}"#);
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! (nothing is elaborated, every kernel item is admitted on trust, and it says so) and reports the
//! `a_library_check_loads_its_own_unchanged_modules_and_re_elaborates_above_an_edit`) does not.
//! `antt check DIR` over a library twice against one artifact cache (docs/packaging.md §4.3a):
//! same number of declarations admitted. Goes through the real binary and file system, which the in-process
//! test of the same property (`antt-elab`'s `tests/modules.rs`,
//! the first run elaborates every module and writes its artifact, the second LOADS every module
/// (`records`).
/// (library fixture `basic`) parses an opened operator by the fixity Data.Monoid's record body
/// (nothing it read of it moved — format 12), and app's session loads both and holds its own
/// `--step-limit` leaves the cache on: a run under a raised limit fills it, the next loads every
/// `antt info` loads them too.
/// `antt nf` and `antt type` check the file over the same cache as `antt check`: asked on an empty
/// `base.` names; warm, everything is loaded in both sessions; after a COMMENT is added to one of
/// `base`'s modules, base's session re-elaborates that module and LOADS the module above it
/// `rw` whose goal unfolds `T.NoConfusion` and `T.ap_mk`, two items that antt generates for `T`.
/// `user` has a child `b`, and names the child's `X` by `use b.X`. Then `app` declares a dependency on a library `b`, which has an `X` of its own: the child is nearer than a
/// A cache directory that cannot be written costs one line on stderr and nothing else: the same
/// A cache filled under the default arena is not taken by a run whose arena is smaller: that
/// A checked file is found by its module's name, wherever the module's source lies.
/// A declaration takes the same elaboration steps whether the module that it imports was elaborated
/// a directory check that loads a module from the cache prints the notes its cached file kept,
/// A FILE check warm elaborates the file itself against its imports' ARTIFACTS: App.OpenMonoid
/// A module with a rejected declaration gets a checked file in part from whichever library's session
/// A native extension leaves the cache on. The bridge library, which needs `nat` and names it in its project file, and the
/// A term arena too small for the library (`--arena-nodes 65536`) fills while a cached module
/// An entry of a cache directory if it is a file (a checked file), what it holds if it is a folder
/// applied to, and the two terms that the order on terms compares are gone through once for each node, not once for each mention. What is
/// argument's node, and installed from their records they do not. What the print remembers of it must not serve both.
/// build's files name that build in their `--@ kernel` header line, by design.)
/// by their reads, each in its own library's session; the same is admitted throughout.
/// cache they fill it, so the check that follows loads every import; asked on a full one they load
/// cacheable", which is about a module's content), and every later run says it again. The
/// Checks the project of `A.antt` and `B.antt`, which imports it, three times: with A elaborated in the same run, with A's declaration groups installed
/// command again gets further, and in the end passes, where a run without the cache never does.
/// declared (`infixr 7`), which only the field's artifact entry carries warm (surface-syntax.md
/// directory here can be created by nobody, root included: its parent is a regular file.
/// Elaborated, the two hold one term for the field type's codomain; from the cache, each has its
/// elaborates them again and leaves files that serve both.
/// empty cache directories, one at `-j 1` and one at `-j 2` (what `-j` changes on an empty cache is
/// end. The standard library checked into two empty caches, at the default limit and at twice
/// every import themselves (the cache's debug lines show it) and answer as they do with it off.
/// fault: the refused run has written files, which state its own arena, for the modules that it got through. So the same
/// file prints (which checks its digest), no temporary is left, a later check loads every module.
/// files over, and harms none of them: the next ordinary check takes every module from the cache. WHAT IS LEFT of the
/// files, which need no extension, serve runs under `--allow-native-ext` and without it.
/// from their records, and with A's artifact loaded whole. Each declaration of B whose name begins with `probe` must be admitted and take the
/// in the same run or came from the cache (docs/packaging.md §4.3a, "Identity"). `probe` is one
/// installed, where later runs under the same arena go on installing. A source-only marker that another build left for such a case is stale to this one:
/// it, leaves the same artifacts but for the line that states the limit and the digest line.
/// it. (An idle name on an `unfolding` line leaves one note.)
/// library, so the line means what it meant (docs/packaging.md §2.2). Then the child goes, and the same line names the library's `X`. At each step the check over
/// LOADING BY NEED GOES ON IN WALKS. One module low in the graph is stale, and three above it, which are walked side by side and cite what was left out.
/// loads, in a run that has something to elaborate that cites it. (The cache was filled under that same arena, a few
/// many; anything else of that shape, or of another shape, stays.
/// meets it first. The file states the refusal, so the other library's session, meeting it, elaborates the module from
/// module by its reads; after the declaration moves universe, the modules above are re-elaborated
/// module; the default, which is below the limit the files state,
/// modules a run: a run does not take a file whose maker had more room.) That is this run's limit, not a fault of the file that happened to be loading: the run is
/// must cost the steps that finding it cost.
/// one check replaces it with an artifact.
/// One module's place in the cache directory cannot take a file: a folder is in the way. A module that names it, by a `use` line or by a whole
/// one term or two copies of it, which is what differs between a module that was elaborated and one that was loaded.
/// own. The search for `rw`'s motive remembers what it found for a term, so a remembered answer
/// pack. Each reports the counts a check alone reports, and what they leave behind is whole: every
/// path alone, is left neither a file nor a marker, on one thread or on several. A module beside
/// reads the same throughout, and the sound module beside it is cached and loaded as usual.
/// refused (exit 3), says which file that was and how to tell whether the cache is at fault,
/// refused as it is with no cache, and leaves the files it could not use for the runs that can. The standard library's
/// rejected module would still load the others warm, but exits 1).
/// retires nothing, and the next ordinary check loads every module. The same for a record being
/// run ends with the exit status of a run without the cache under the same flag, 3: out of room. It says why it passed the
/// same steps each time, in elaboration and in the kernel. `within` is text that stands at the start of a line inside each of them. A has `groups` declaration groups.
/// separate processes of one executable check the standard library where it stands into two
/// Several antt PROCESSES may use one cache directory at the same time: six start together on the
/// shared there is shared among the VALUES of the call, which come of evaluating the goal. It must not turn on whether `wpS`, `rd` and `wr` hold
/// So over one cache directory a second checkout of a project, and a project moved elsewhere, load
/// source as well and says it is not admitted in full. Both say the same on every run, the file
/// standard library over one EMPTY directory, racing to write every module's artifact and record
/// standard library under it: one run fills the cache, the next takes every module from it. A run with NO extension on is
/// takes `base` FIRST (dependencies before dependents) and, cold, `app`'s session already LOADS
/// Temporaries left in the cache by interrupted checks (`<name>.oantt.tmp.<pid>.<number>`) are removed
/// the cache says what a check without it says.
/// the first place then does so again: the directory holds one file a module.
/// the lines a check that elaborates the module prints, and so does a check of a file that imports
/// the same bytes, artifacts and record packs alike. (One executable on one machine: another
/// The same for `simp` where what it works on is a graph in memory: what stood at a place, what an equation is
/// The same for a print that unfolds two private definitions which hold one closed argument, too dear to compute twice in one print. Elaborated or loaded whole, the two share that
/// The same for what a read-back finds that a term mentions. `k` is pruned of `z`, so `f z` and `g z` are unfolded and their λs looked into. The two bodies end in the same nodes, or in two copies of them.
/// The standard library: a project every module of which is admitted (a library with a
/// the two modules of base that it imports from the artifacts base's own check just wrote — one artifact per module,
/// them is cached.
/// Two edited modules are walked side by side also where each imports a cached module of its own. One edited module, or a chain of them, stays on one thread.
/// Two libraries in one project (`app` depends on `base`; the file lists app first): the check
/// verdicts, the same exit code, the imports counted as "could not be cached" (not as "not
/// What antt writes into its cache does not depend on the process that wrote it or on `-j`: two
/// What nothing cites (`f1`) stays out. The run says and saves what a run at `-j 1` does.
/// what the first place's check wrote. A checkout whose text differs elaborates what differs, and
/// What the rule above rests on: under a higher step limit the same elaboration runs to the same
/// when a directory check starts, if their process is gone and they are old, and the check says how
/// Wherever antt prints an elaborated module's notes it prints a loaded module's, the same lines:
/// whether a module's record pack is saved on a thread of its own), and leave the same files with
/// whichever session meets it (format 13) — instead of elaborating them again under their
/// §2.2 "record", open) — admitted cold, it must be admitted warm with both imports loaded.
fn a_dependency_declared_in_the_project_file_changes_no_path_that_a_child_heads() {
fn a_dependency_library_s_modules_are_loaded_and_re_elaborated_only_when_what_they_read_moves() {
fn a_file_in_part_that_one_root_wrote_is_met_by_the_other() {
fn a_goal_is_shown_alike_over_an_import_that_was_elaborated_and_one_that_was_loaded() {
fn a_higher_step_limit_leaves_the_same_artifacts() {
fn a_loaded_modules_notes_are_printed_as_when_it_was_elaborated() {
fn a_native_extension_leaves_the_cache_on() {
fn a_pruning_takes_the_same_steps_over_an_import_that_was_elaborated_and_one_that_was_loaded() {
fn a_run_with_less_room_than_the_caches_maker_says_what_a_run_without_the_cache_says() {
fn a_second_checkout_and_a_moved_root_load_what_the_first_wrote() {
fn a_second_directory_check_takes_every_module_from_the_cache_and_admits_the_same() {
fn a_simp_takes_the_same_steps_over_an_import_that_was_elaborated_and_one_that_was_loaded() {
fn a_step_limit_leaves_the_cache_on() {
fn a_warm_file_check_parses_an_opened_operator_by_the_fixity_its_artifact_carries() {
fn an_arena_that_fills_while_a_cached_module_loads_retires_no_artifact() {
fn an_rw_takes_the_same_steps_over_an_import_that_was_elaborated_and_one_that_was_loaded() {
fn an_unwritable_cache_directory_is_said_once_and_changes_nothing_else() {
fn edited_modules_over_cached_imports_of_their_own_are_walked_on_threads() {
fn in_or_under(entry: std::fs::DirEntry) -> Vec<std::fs::DirEntry> {
fn loading_by_need_goes_on_in_walks() {
fn nf_type_and_info_use_the_checked_module_cache() {
fn nothing_is_left_above_a_module_whose_file_cannot_be_written_on_any_number_of_jobs() {
fn several_processes_share_one_cache_directory_at_once() {
fn stale_temporaries_in_the_cache_are_swept_when_a_directory_check_starts() {
fn stdlib() -> PathBuf {
fn the_probes_take_the_same_steps_over_an_import_elaborated_and_loaded(
fn two_processes_write_the_same_bytes() {
mod common;
use common::{LibSummary, lib_summary, own, summary, summary_num};
use std::path::PathBuf;
use std::process::Command;
{warm}"
{warm}"
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
