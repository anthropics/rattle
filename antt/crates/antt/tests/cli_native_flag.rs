



























































































































                    "" => antt_terms::native::NativeSet::none_of(registry),
                    .expect("nat is offered"),
                    .select("nat")
                    let modules = antt_elab::session::ProjectModules::new(project.clone(), 0);
                    names => registry.select(names).expect("a set"),
                    Ok(("p.Sums".to_string(), Box::new(modules)))
                !stderr.contains("declaration(s) admitted"),
                "--allow-native-ext",
                "--allow-native-ext",
                "--allow-native-ext",
                "--step-limit",
                "5",
                "`◌+◌` (of `{module}`) does not unfold here: write `simp unary_clauses"
                "check",
                "expected one library",
                "list",
                "nat",
                "native code enabled (nat: --allow-native-ext): what it computes is trusted, not checked"
                "NativeCode: native code enabled (nat: ",
                "NativeCode: native code enabled (nat: ",
                "nope",
                "report",
                "textDocument": {"uri": uri, "version": version}, "contentChanges": [{"text": text}]}}));
                "the project file has changed",
                "there is no native extension of that name",
                "uri": uri, "languageId": "antt", "version": 1, "text": source}}}),
                "{args:?}"
                "{key} {args:?}: {stderr}"
                "{key} {args:?}: {stdout}{stderr}"
                "{key} {args:?}: {stdout}{stderr}"
                "{text}: {told:?}"
                "{}".to_string(),
                "{}: {}",
                && !l.starts_with("--")
                && !l.starts_with("from ")
                && !l.starts_with("use ")
                && !rests_on.contains(&"Prim.Native.Nat.◌*◌".into()),
                &*at,
                &*at,
                &*at,
                ("string", None, Some("12"))
                (checked.stopped.iter()).chain(checked.decls.iter().flat_map(|d| &d.errors));
                (extension.spelled(), extension.whole(), digits.text()),
                ..antt_elab::session::CheckOptions::on(stack)
                ..antt_elab::session::CheckOptions::on(stack)
                ..antt_elab::session::CheckOptions::on(stack)
                .arg("check")
                .arg(&dir)
                .args(args)
                .args(flag.iter().flatten())
                .contains(r#"expected "native-extensions": [ extension names … ]"#),
                .current_dir(&dir)
                .env("ANTT_CACHE_DIR", &cache)
                .env("ANTT_CACHE_DIR", dir.join("cache"))
                .expect("antt runs");
                .join(format!("antt-test-cache-{}", common::unique())),
                .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
                .output()
                .output();
                .to_string(),
                .to_string(),
                .with_natives(match selected {
                .with_resolver(Box::new(move |_, _| {
                1,
                _ => panic!("{}", claim.errors[0].words()),
                abbrev refl : {A : Type 0} {a : A} → a ≡ a\nrefl {a = a} = λ _. a\n\n";
                abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0\n◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\n\
                d["code"].as_str().unwrap(),
                d["message"].as_str().unwrap()
                every numeral apart. `rw (e)` does read it so; or list an equation about that numeral";
                f,
                f,
                format!("{}{}", text(&out).0, text(&out).1),
                m.retain(|k, _| !k.ends_with("_micros"));
                m.values_mut().for_each(scrub);
                natives: antt_terms::native::NativeRegistry::new(antt_native::ALL)
                natives: antt_terms::native::NativeSet::none_of(registry),
                natives: registry.select("nat,char,string").expect("a set"),
                None => surface,
                note.starts_with(&format!("ProjectChanged: {named}")),
                numeral as a constructor applied to a smaller numeral (`5` as `suc 4`), since rewriting again and again would take \
                out.status.code(),
                out.status.code(),
                project_file_with(NAT_KEY),
                project_file_with(NAT_KEY),
                project_file_with(r#","native-extensions":["int"]"#),
                r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{uri}","languageId":"antt","version":1,"text":{source}}}}}}}"#
                report_without_trust(&flagged),
                report_without_trust(&plain),
                serde_json::json!(["nat", "list"])
                Some(2),
                Some(by) => surface.with_enablers(by),
                Some(Matter::TypeMismatch(finding)) => (**finding).clone(),
                stderr.matches(why).count(),
                trust_of(&flagged)["native_extensions"],
                })
                }));
             abbrev above : PF {long} 7 → ℕ\nabove other = 1\n\n\
             abbrev below : PF 7 {long} → ℕ\nbelow other = 1\n\n\
             abbrev beside : PF {long} {long}1 → ℕ\nbeside other = 1\n\n\
             abbrev computed : PF 1 (3 ^ 49000) → ℕ\ncomputed other = 1\n"
             bad : (a : ℕ) → P (a + k)\nbad a = q a\n"
             data P : ℕ → Type 0 where\n  mk : (n : ℕ) → P n\n\nk : ℕ\nk = 3\n\n\
             data PF (k : ℕ) : ℕ → Type 0 where\n  pf : PF k k\n  other : {{n : ℕ}} → PF k n\n\n\
             q : (a : ℕ) → P (k + a)\nq a = mk (k + a)\n\n\
            !l.is_empty()
            !said.contains("internal error") && !said.contains("panicked"),
            !said.contains("not marked `unfoldable`"),
            !text(&antt(&flagged)).1.contains("native code enabled"),
            "",
            "",
            "",
            "--allow-native-ext",
            "--allow-native-ext",
            "--no-cache",
            "`omega h` also reads a term `h`",
            "`omega` may prove what is wanted",
            "`P (n + 1)` (expected) and `P n` (found)",
            "`Path ℕ 5 6` (expected) and `Path ℕ 5 5` (found)",
            "`Path ℕ 5 6` (expected) and `Path ℕ 5 5` (found)",
            "a + suc n",
            "a spelling that stands in the header too",
            "A/Prim/Native/Nat",
            "abbrev next : ℕ → ℕ\nnext n = n + 1\n\nt : (P : ℕ → Type 0) (n : ℕ) → P n → P (next n)\nt P n p = p\n",
            "abbrev pub sum : Id Prim.Native.Nat.ℕ (Prim.Native.Nat.◌+◌ 2 3) 5\nsum = {body}\n"
            "abbrev pub zero : Type 0\nzero = Unit\n",
            "after a name that ends in the word data",
            "antt-project.json",
            "ANTT_CACHE_DIR",
            "app/Lib.antt",
            "base/Lib.antt",
            "base/Sums.antt",
            "Bound",
            "c : 2 + 3 ≡ 6\nc = refl\n",
            "c : ◌≡◌ {A = ℕ → ℕ → ℕ} (λ x y. x + 0) (λ x y. y)\nc = refl\n",
            "check",
            "Closed",
            "data Bool : Type 0 where\n  true false : Bool\n\nabbrev not2 : Bool → Bool → Bool\nnot2 true _ = false\nnot2 false _ = true\n\nabbrev p : Id Bool {calls} true\np = refl\n"
            "data Prim : Type 0 where\n  p0 : Prim\n\n",
            "Dropped",
            "False",
            "from base use r\n\nabbrev pub a : Type 1\na = r\n",
            "from p.A use Prim.Native.Nat.zero as z\n\nabbrev pub k : Id _ Prim.Native.Nat.zero Prim.Native.Nat.zero\nk = refl\n".to_string(),
            "from p.D use k\n\nabbrev pub e : Id _ k k\ne = refl\n",
            "from Prim.Native.Nat use ℕ as ℕᴺ, ◌+◌ as ◌+ᴺ◌\n\nabbrev pub sum : Id ℕᴺ (2 +ᴺ 3) 5\nsum = refl\n"
            "from Prim.Native.Nat use ℕ as ℕᴺ, ◌+◌ as ◌+ᴺ◌\n\nabbrev sum : Id ℕᴺ (2 +ᴺ 3) 5\nsum = refl\n",
            "from Prim.Native.Nat use ℕ, zero, suc, ◌+◌\n\n{own}\
            "from Prim.Native.Nat use ℕ, zero, suc, ◌^◌\n\n\
            "g : ℕ → ℕ\ng n = n\n\nabbrev k : ℕ → ℕ → ℕ\nk a b = a\n\nc : k 5 (g 1) ≡ 6\nc = refl\n",
            "given twice",
            "has an empty one",
            "host-project",
            "host-set",
            "host-set-own",
            "Inside",
            "it answered in none of the checks by which this session admitted an item {of_these}"
            "it answered in the checks of 1 kernel item(s) {of_these}"
            "name it too (nat,char,string)",
            "nat",
            "nat",
            "nat",
            "nat",
            "nat: by the program that runs antt",
            "nat: the host's build",
            "NativeCode: native code enabled ({said}): what it computes is trusted, not checked"
            "package.Prim.Native.Nat",
            "pub mod Sums\n\nabbrev pub r : Type 1\nr = Type 0\n",
            "report",
            "src/E.antt",
            "src/Sums.antt",
            "Stuck",
            "t : ((n i : ℕ) → i < n → (n - (i + 1)) < (n - i)) → (n i : ℕ) → i < n → n < n\nt falls n i more = falls n i more\n",
            "t : (a n : ℕ) → a + suc n ≡ suc (a + n)\nt a n = refl\n",
            "t : (f : ℕ → ℕ) (a n : ℕ) → f (a + suc n) ≡ f (suc (a + n))\nt f a n = refl\n",
            "takes a comma-separated list of extension names (nat, list, char, string)",
            "takes a comma-separated list of extension names (nat, list, char, string)",
            "the same key"
            "there is no native extension of that name",
            "TypeMismatch",
            "Under",
            "use p.A\n\npub k : Type 0\nk = A.data Prim.Native.Nat.ℕ\n".to_string(),
            "what stands between them may be `compare` (`Prim.Native.Nat.compare`). Then: a native operation computes only at literals. Rewrite by its laws: the modules below `Prim.Native.Nat` state the clauses of the operations (`use Prim.Native.Nat.compare`, then `compare.suc-suc`; likewise `div` and `mod`; `bit_and-bitwise`, `shift_right-div` and their kin stand in `Prim.Native.Nat` itself)"
            "What this refusal may wait on and no module but its own may unfold: `◌+◌` (`Prim.Native.Nat.◌+◌`)."
            "which this run has not enabled; to enable it, add {key} at the top level of "
            "which this run has not enabled; to enable it, {flag}, or check this file inside a project whose antt-project.json has {key} at its top level"
            "{:?}",
            "{args:?}: {said}"
            "{args:?}: {stdout}{stderr}"
            "{args:?}: {}",
            "{args:?}: {}",
            "{cmd}: {line}"
            "{command} {place}: {said}"
            "{command} {place}: {}",
            "{enabled}"
            "{flagged:?}"
            "{flagged_args:?}: {}",
            "{f}"
            "{module}: {said}"
            "{module}: {said}"
            "{name}: {h}"
            "{name}: {nf}{said}"
            "{name}: {rests_on:?}"
            "{name}: {said}"
            "{name}: {said}"
            "{name}: {said}"
            "{name}: {said}"
            "{name}: {said}"
            "{printed}"
            "{said}{err}"
            "{what}: {said}"
            &"may-not-unfold".into(),
            && !said.contains("unary_clauses"),
            && said.contains("pass `--allow-native-ext nat`"),
            && string.contains(r#"["nat", "char", "string"]"#),
            &0.into(),
            &["check", "--no-cache", "."],
            &["check", "-j", "2", "."],
            &["check", "."][..],
            &["check", "src/E.antt"],
            &["check", dir.to_str().unwrap()][..],
            &["check", file.to_str().unwrap()][..],
            &["info", file.to_str().unwrap()][..],
            &["report", "src/E.antt"],
            &["report", file.to_str().unwrap()][..],
            &["tokens", file.to_str().unwrap()][..],
            &["type", file.to_str().unwrap(), "sum"][..],
            &deep,
            &diagnostics[0]["kind"],
            &diagnostics[0]["message"]
            &diagnostics[0]["severity"],
            &keyword,
            &serde_json::json!(
            &serde_json::json!("information"),
            &serde_json::json!("NativeCode"),
            &serde_json::Value::Null
            (
            (
            (
            (
            (
            ("{".to_string(), &*at, "not valid JSON"),
            (&"admitted".into(), &runs.into(), &line.into()),
            (&h["outcome"], &h["runs"], &h["line"]),
            )
            )
            )
            )),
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
            *read,
            ..
            .1
            .arg("lsp")
            .arg(&dir)
            .args(args)
            .chain([path])
            .chain(flags)
            .chain(more.iter().copied())
            .collect()
            .collect()
            .collect();
            .collect();
            .contains("1 native extension(s) enabled (--allow-native-ext, or the project file)"),
            .env("ANTT_CACHE_DIR", &cache)
            .env("ANTT_CACHE_DIR", dir.join("cache"))
            .expect("antt lsp starts");
            .expect("antt runs")
            .expect("written");
            .filter_map(|m| m["params"]["diagnostics"].as_array())
            .find(|a| a["item"] == format!("accept.Arithmetic.{decl}"))
            .find(|d| d["name"] == name)
            .find(|l| l.starts_with("  --allow-native-ext EXT,…: "))
            .flatten())
            .into_iter()
            .map(str::len)
            .map(|a| (a["operations"].clone(), a["literals"].clone()))
            .map(|entry| entry["form"].as_str().unwrap_or_default().to_string())
            .map(|m| format!("Content-Length: {}\r\n\r\n{m}", m.len()))
            .map(|n| n["message"].as_str().expect("a message").to_string())
            .max())
            .output()
            .spawn()
            .split(|c: char| !c.is_ascii_digit())
            .stderr(std::process::Stdio::piped())
            .stdin(std::process::Stdio::piped())
            .stdout(std::process::Stdio::piped())
            .unwrap_or_else(|| panic!("no {name}"))
            .unwrap_or_else(|| panic!("no {name}"));
            .unwrap_or_else(|| panic!("{cmd}: {stdout}"));
            .with_natives(antt_terms::native::NativeSet::none_of(registry));
            .write_all(input.as_bytes())
            // (a fresh, private artifact cache per command, under cargo's target tmp dir: the
            // (the rule set has no clause of `compare`)
            // a forgotten list is not read from the next switch
            // report takes its flags anywhere too
            // test neither reads another build's artifacts nor depends on which test ran first)
            ],
            ],
            _ => {}
            advised,
            analysis.diagnostics().iter().map(of).collect::<Vec<_>>()
            antt_lsp::Server::new(&front_ends).looking_every(std::time::Duration::ZERO);
            assert!(
            assert!(
            assert!(!says(&saved, "ProjectChanged"), "{text}: {saved:?}");
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            assert!(said.contains(r#""severity":3"#), "{said}");
            assert!(says(&saved, then), "{text}: {saved:?}");
            assert!(trust_of(&plain).get("native_operations").is_none());
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!((written.text(), by.spelled()), (Some("\"ab\""), "char"));
            assert_eq!(code, Some(1), "{what}, without the key, {args:?}: {said}");
            assert_eq!(deterministic(&plain), deterministic(&flagged), "{args:?}");
            assert_eq!(kept, before, "{text}: what was shown is still shown");
            assert_eq!(out.status.code(), Some(0), "{printed}: {:?}", text(&out));
            assert_eq!(said.matches(r#""severity""#).count(), 1, "{said}");
            assert_eq!(trust_of(&flagged)["clean"], false);
            assert_eq!(trust_of(&plain)["clean"], true);
            assert_eq!(trust_of(&plain)["native_extensions"], serde_json::json!([]));
            bad.errors[0].words().into_owned()
            continue;
            edit_then_save(2, NAT_KEY),
            errors.map(|e| e.render(src)).collect::<Vec<_>>().join("\n")
            false,
            false,
            false,
            false,
            file.to_str().expect("a path in UTF-8"),
            file.to_str().expect("a path in UTF-8"),
            flagged.status.code(),
            format!(
            format!(
            format!("Same {{A = {record}}} (let x : {at} = record {{ k = {written} }} in x) → ℕ");
            format!("{stdout}{stderr}")
            format!("{}.{stem}", module.name)
            json!({"jsonrpc": "2.0", "method": "textDocument/didOpen", "params": {"textDocument": {
            kept,
            let (code, said) = check(args);
            let (note, kept) = told.split_last().expect("diagnostics are published");
            let (stdout, stderr) = text(&out);
            let analysis = surface.analyze(file.to_str().unwrap(), &source);
            let bad = c.decls.iter().find(|d| d.name == "bad").expect("bad");
            let before = published(&server.handle(save.clone()));
            let by = not_read_by.expect("the type is bound to an extension");
            let c = antt_elab::session::check_path(&path, &src, opts);
            let checked = antt_elab::session::check_file_with(src, opts);
            let checked = antt_elab::session::check_file_with(src, opts);
            let claim = (checked.decls.iter().find(|d| d.name == "claim")).expect("declared");
            let errors =
            let flag = on.then_some(["--allow-native-ext", "nat"]);
            let of = |d: &antt_ide::Diagnostic| format!("{}: {}", d.kind, d.message);
            let opts = antt_elab::session::CheckOptions {
            let opts = antt_elab::session::CheckOptions {
            let opts = antt_elab::session::CheckOptions {
            let out = antt(&["check", "--no-cache", file.to_str().unwrap()]);
            let out = antt(args);
            let out = Command::new(common::antt_program())
            let out = Command::new(env!("CARGO_BIN_EXE_antt"))
            let pasted = format!("{ABOVE}{}", t("again", printed.trim()));
            let path = dir.join(file);
            let path = entry.expect("an entry").path();
            let project = antt_elab::project::Project::read(&dir.join("antt-project.json"));
            let project = project.expect("a project");
            let registry = antt_terms::native::NativeRegistry::new(antt_native::ALL);
            let registry = antt_terms::native::NativeRegistry::new(antt_native::ALL);
            let registry = antt_terms::native::NativeRegistry::new(antt_native::ALL);
            let saved = published(&server.handle(save.clone()));
            let stem = path.file_stem().expect("a file").to_string_lossy();
            let surface = antt_elab::ide::Surface::on_stack(stack)
            let surface = match by {
            let text = format!("{source}-- {version}\n");
            let told = published(&server.handle(hover.clone()));
            match claim.errors[0].message.matter() {
            name == "Under",
            names.contains(&"nat") && names.contains(&"list"),
            NAT_KEY,
            NAT_KEY,
            nf.trim().ends_with(ends) && nf.len() < 40_000,
            None,
            None,
            not_read_by,
            option_env!("CARGO_TARGET_TMPDIR")
            out.expect("antt runs").status.code()
            out.status.code(),
            plain.status.code(),
            printed.contains(&format!("let x : {at} = record {{k = {shown}}} in x")),
            published(&server.handle(save.clone()))
            r#""list" requires "nat"; name it too (nat,list)"#,
            r#""message":"native code enabled (nat: \"native-extensions\" in the project file): what it computes is trusted, not checked""#,
            r#""nat" is named twice"#,
            r#""native-extensions" names "int", and there is no native extension of that name; the available ones are nat, list"#,
            r#""native-extensions" names "list", which requires "nat"; name it too"#,
            r#""native-extensions" names "nat" twice"#,
            r#"(list: "native-extensions" in the project file; nat: --allow-native-ext)"#
            r#","native-extensions":["int"]"#,
            r#","native-extensions":["int"]"#,
            r#","native-extensions":["list"]"#,
            r#","native-extensions":["nat","nat"]"#,
            r#"nat: by the project's "native-extensions""#,
            r#"no native extension is named "int"; the available ones are nat, list"#,
            r#"no native extension is named "nope""#,
            r#"no native extension is named "tsil""#,
            r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}"#
            r#"{"jsonrpc":"2.0","id":2,"method":"shutdown"}"#.to_string(),
            r#"{"jsonrpc":"2.0","method":"exit"}"#.to_string(),
            r#"{"jsonrpc":"2.0","method":"initialized","params":{}}"#.to_string(),
            r#"{"name": "app", "src": "app", "mounts": {"base": "base"}}"#,
            report_without_trust(&flagged),
            report_without_trust(&plain),
            rests_on.contains(&"Prim.Native.Nat.ℕ.no_confusion".into())
            said.contains("--allow-native-ext") && said.contains("native-extensions"),
            said.contains("look first"),
            said.contains("note: the two sides may simply be different."),
            said.contains("taken from the cache import an extension's module"),
            said.contains("textDocument/publishDiagnostics"),
            said.contains("TypeMismatch") && said.contains(first_line),
            said.contains(&format!(
            said.matches("unary_clauses at h").count(),
            said.trim().ends_with("`--proofs` computes them"),
            serde_json::json!([]),
            serde_json::Value::Array(a) => a.iter_mut().for_each(scrub),
            serde_json::Value::Object(m) => {
            server.handle(json!({"jsonrpc": "2.0", "method": "textDocument/didChange", "params": {
            shown.chars().take(600).collect::<String>()
            shown.contains(mark),
            Some(own.clone()),
            Some(status),
            Some(status),
            Some(status),
            std::env::temp_dir().join(format!("antt-native-leans-{n}-{}", std::process::id()));
            std::fs::create_dir_all(path.parent().expect("a folder")).expect("folders");
            std::fs::write(&file, pasted).expect("written");
            std::fs::write(&project, &text).unwrap();
            std::fs::write(&project, project_file_with(key)).unwrap();
            std::fs::write(path, text).expect("written");
            text(&flagged).1
            text(&out)
            text(&out).1
            text(&out).1.contains("native code enabled (nat:"),
            text(&plain).1
            true,
            true,
            true,
            true,
            true,
            trust_of(&report)["native_warnings"],
            usize::from(advised),
            vec![
            vec![
            vec!["check", "--allow-native-ext", "--allow-holes", f],
            vec!["check", "--allow-native-ext", "list", f],
            vec!["check", "--allow-native-ext", "nat,", f],
            vec!["check", "--allow-native-ext", "nat,int", f],
            vec!["check", "--allow-native-ext", "nat,nat", f],
            vec!["check", "--allow-native-ext", "string", f],
            vec!["check", f, "--allow-native-ext"],
            vec!["report", "--allow-native-ext", "tsil", f],
            Vec::<String>::new(),
            write(&format!("src/{name}.antt"), text);
            written,
            }
            }
            };
            };
            };
            };
         a : Id ℕ (suc (2 ^ 16610)) (suc (2 ^ 16610))\na = refl\n\n\
         abbrev leb : ℕ → ℕ → Bool\n\
         abbrev Pick : Ordering → Type 0\nPick Ordering.lt = ℕ\nPick Ordering.eq = ℕ × ℕ\nPick Ordering.gt = ℕ\n\n\
         abbrev Pick : ℕ → Type 0\nPick zero = ℕ\nPick (suc n) = ℕ → ℕ\n\n\
         abbrev Q : ℕ → Type 0\nQ n = Pick (n + 1)\n\n\
         abbrev T : Bool → Type 0\nT true = Prim.Unit\nT false = Empty\n\n\
         b : Id ℕ (suc (2 ^ 100000)) (suc (2 ^ 100000))\nb = refl\n\n\
         bad : (n : ℕ) → Q n → ℕ\nbad n q = q 3\n",
         c : Id ℕ (suc (2 ^ 300000)) (suc (2 ^ 300000))\nc = refl\n",
         data Bool : Type 0 where\n  false true : Bool\n\ndata Empty : Type 0 where\n\n\
         data Fits : ℕ → ℕ → Type 0 where\n  lit : {a b : ℕ} → T (leb a b) → Fits a b\n\n\
         fits : Id ℕ (2 ^ 100000) 7\nfits = ?a\n\n\
         free : (n : ℕ) → Id Ordering (compare n 3) Ordering.eq\nfree n = refl\n",
         leb a b = elim (Prim.Native.Nat.compare a b) [ Ordering.lt ↦ true | Ordering.eq ↦ true | Ordering.gt ↦ false ]\n\n\
         mistaken : Id ℕ (suc (2 ^ 8388608)) 7\nmistaken = refl\n\n\
         of the kernel item(s) this session admitted\n"
         pair : Pick (compare two' 2)\npair = (1 , 1)\n\n\
         q : (a : ℕ) → P (a + 2)\nq a = mk (a + 2)\n\nbad : (a : ℕ) → P (2 + a)\nbad a = q a\n",
         same : Id Ordering (compare (suc (two' + 1)) (three' + 1)) Ordering.eq\nsame = refl\n\n\
         too-long : Id ℕ (2 ^ 300000) 7\ntoo-long = ?b\n",
         two' : ℕ\ntwo' = 2\n\nthree' : ℕ\nthree' = 3\n\n\
         x : Fits 6000000000 (2 ^ 32)\nx = lit tt\n",
        !said.contains("the two sides may simply be different"),
        "--allow-holes",
        "--allow-native-ext",
        "--allow-native-ext",
        "--allow-native-ext",
        "--allow-native-ext",
        "--allow-native-ext",
        "--allow-native-ext",
        "--allow-native-ext",
        "--allow-native-ext",
        "--allow-native-ext",
        "--no-cache",
        "--no-cache",
        "--no-cache",
        "--no-cache",
        "--no-cache",
        "--step-limit",
        "6000000",
        "; native code enabled (nat: --allow-native-ext): it answered in the checks of {answered} \
        "a-types-head",
        "check",
        "check",
        "check",
        "check",
        "from p.Sums use sum\n\nabbrev pub again : Id _ sum sum\nagain = refl\n",
        "from Prim.Native.Nat use ℕ, suc, ◌+◌, compare, Ordering\n\n\
        "from Prim.Native.Nat use ℕ, suc, ◌^◌\n\n\
        "from Prim.Native.Nat use ℕ, suc, ◌^◌\n\n\
        "from Prim.Native.Nat use ℕ, zero, suc
        "from Prim.Native.Nat use ℕ, zero, suc, ◌+◌\n\n\
        "from Prim.Native.Nat use ℕ, ◌+◌\n\ndata P : ℕ → Type 0 where\n  mk : (n : ℕ) → P n\n\n\
        "from Prim.Native.Nat use ℕ, ◌^◌, Ordering\n\n\
        "from Prim.Native.Nat use ℕ, ◌^◌\n\nabbrev large : ℕ\nlarge = 2 ^ 300000\n",
        "nat",
        "nat",
        "nat",
        "nat",
        "nat",
        "nat",
        "nat",
        "nat",
        "nat",
        "nf",
        "nf",
        "report",
        "report",
        "report",
        "textDocument": {"uri": uri}, "position": {"line": 0, "character": 0}}});
        "textDocument": {"uri": uri}}});
        "the refusal names the flag: {out}{err}"
        "two",
        "x",
        "{:?}",
        "{doc}"
        "{h}"
        "{matter}"
        "{matter}"
        "{nat}"
        "{out}{err}"
        "{refusal}"
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{said}"
        "{stdout}"
        "{stdout}"
        "{stdout}{stderr}"
        "{stdout}{stderr}"
        "{stdout}{stderr}"
        "{string}"
        "{trust}"
        "{trust}"
        "{trust}"
        "{trust}"
        "{}",
        "{}",
        "{}",
        &["check", dir.to_str().unwrap()][..],
        &["check", file.to_str().unwrap()][..],
        &["info", &at][..],
        &["info", file][..],
        &["tokens", file][..],
        &file,
        &file,
        &file,
        &file,
        &file,
        &file,
        &file,
        &hovers,
        &nest,
        &whole,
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
        (
        (
        (
        (
        ("", "--allow-native-ext nat"),
        ("", "Prim.Native.Nat"),
        ("a data type Prim brought", &data, format!("from p.A use Prim\n\n{K}"), false),
        ("a plain path", &[], K.to_string(), true),
        ("A", "pub mod Prim\n"),
        ("A/Prim", "pub mod Native\n"),
        ("A/Prim/Native", "pub mod Nat\n"),
        ("above", 500_000),
        ("an item brought as Prim", &item, format!("from p.A use x as Prim\n\n{K}"), false),
        ("an item of Prim brought as Prim", &[], format!("from Prim use Unit as Prim\n\n{K}"), false),
        ("antt-project.json", project_file_with(key)),
        ("as_written", "open_same (product + 1)", true),
        ("base/antt-project.json", r#"{"name": "base", "src": "."}"#),
        ("below", 500_000),
        ("beside a group line for the module", &[], format!("from Prim.Native.Nat use zero\n\n{K}"), true),
        ("beside use Prim", &[], format!("use Prim\n\n{K}"), true),
        ("both", vec![op("◌%◌"), op("◌/◌")]),
        ("cases", "1", false),
        ("computed", "at 1 Prim.Native.Nat.gt)", false),
        ("computed", 6_000_000),
        ("F 0", "R1", "λ a. a", "λ {A} a. a"),
        ("F 1", "R2", "λ A a. a", "λ A a. a"),
        ("F 2", "R1", "λ a. a", "λ {A} a. a"),
        ("Fs \"\"", "R1", "λ a. a", "λ {A} a. a"),
        ("Fs \"a\"", "R1", "λ a. a", "λ A a. a"),
        ("Grind", "grind"),
        ("GrindQf", "first_of (grind_qf, assumption)"),
        ("handed_on", "(1, handed_is_small)", true),
        ("hidden", one_step, false),
        ("host-project-own", NAT_KEY, "", Some(own), "nat: Host.toml"),
        ("impossible", "elim (never n h) as (λ x. ℕ) [ ]", true),
        ("info", &*first, "‹nat literal of 2077 bytes›"),
        ("info", &*second, "‹nat literal of 12501 bytes›"),
        ("info", &*third, "‹nat literal of 37501 bytes›"),
        ("max_assoc", ")", true),
        ("Omega", "first_of (omega, assumption)"),
        ("own", "(5, bound 1)", true),
        ("p.Sums.far", "1000000", "(5, p.Sums.the_long_way 300000)\n"),
        ("p.Sums.far", "64000000", tagged.as_str()),
        ("p.Sums.near", "1000000", tagged.as_str()),
        ("p.Sums.on_a_line", "λ i. 1)", false),
        ("p.Sums.with_a_secret", "zero-le {n = 0}", false),
        ("pair", 1, "unfolding two'"),
        ("passed_on", one_step, false),
        ("ran", "zero-le {n = 200})", false),
        ("same", 2, "unfolding two' three'"),
        ("shut", one_step, false),
        ("src/Lib.antt", "pub mod Sums\n".to_string()),
        ("suc-folds", vec![]),
        ("sum", vec![op("◌+◌")]),
        ("the first segment escaped", &[], K.replace("Prim.Native", "«Prim».Native"), true),
        ("the last segment escaped", &[], K.replace("Native.Nat", "Native.«Nat»"), true),
        ("the middle segment escaped", &[], K.replace("Native.Nat", "«Native».Nat"), true),
        ("through", "3", false),
        ("tokens", hovers, "‹nat literal of 37501 bytes›"),
        ("unfolded", "on_a_line.1)", true),
        ("waits", "↦ 1 ]", true),
        (&"rejected".into(), &"ResourceLimit".into()),
        (&beside["status"], &beside["errors"][0]["kind"]),
        (&h["outcome"], &h["runs"], &h["line"]),
        (answers.as_array().expect("a list").iter())
        (d["notes"].as_array().expect("a list").iter())
        (declarations.into_iter())
        (declarations.iter().find(|d| d["name"] == name)).unwrap_or_else(|| panic!("no {name}"))
        (list.as_array().into_iter().flatten())
        (modules.iter()).all(|m| m["name"] != antt_native::nat::MODULE_NAME),
        (out.iter()
        (said.lines().find(|l| l.contains(&name))).unwrap_or_else(|| panic!("{name}: {said}"))
        (said.lines().find(|l| l.contains(&name))).unwrap_or_else(|| panic!("{name}: {said}"))
        (server.stdin.take().expect("stdin"))
        (text
        (vec!["check", core.to_str().unwrap()], 0),
        (vec!["check", project.to_str().unwrap()], 1),
        (vec!["check", surface.to_str().unwrap()], 0),
        (vec!["print", core.to_str().unwrap()], 0),
        (vec!["report", surface.to_str().unwrap()], 0),
        (vec!["type", surface.to_str().unwrap(), "two"], 0),
        )
        ) && !said.contains("Mark it so")
        )) && stdout.contains(&format!("antt-project.json, or {flag}")),
        )),
        )),
        )),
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
        .0
        .args(args)
        .collect()
        .collect::<Vec<_>>()
        .env(
        .expect("a declaration");
        .expect("antt runs")
        .expect("the file names ℕ, as ℕᴺ");
        .expect(&said);
        .filter(|l| !l.contains("_micros\""))
        .find(|(_, l)| {
        .find(|entry| entry["form"] == "hints-on-unfolding-dropped")
        .find(|l| l.contains("in `mistaken`"))
        .join("\n")
        .join(format!("antt-inner-split-{}", common::unique()));
        .join(format!("antt-inverted-{}", common::unique()));
        .join(format!("antt-native-shown-call-{}", std::process::id()));
        .lines()
        .lines()
        .map(|d| {
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .output()
        .rfind(|t| t["token"]["text"] == "ℕᴺ" && t["token"]["kind"] == "data-type")
        .unwrap_or(0)
        .unwrap_or_else(|| panic!("{matter}"));
        // (a core file is no module of the project: the list is not asked for it)
        // (it is information, severity 3, and the only diagnostic of a document that is accepted; where no extension is
        // (pasted as a signature, the print is admitted)
        // (so that `beside` is soon at its limit)
        // (the closing line tells of a file that was taken from the cache and leans on an extension)
        // (The error's own words. The two sides wait on `k` too: where they wait on native operations alone, a note says what to do and this hint is
        // (the rule is not for native operations alone: `g` is abstract, and `k` drops its call)
        // (the types do not show the operation)
        // after FILE, as scripts write it; names in any order, blanks allowed
        // an edit is analyzed when it arrives. The save that follows it analyzes the text again only if a file has
        // changed since, and the project file is such a file
        // diagnostics say once it is saved
        // each text of the project file in turn, with how the note names the file, and what the document's
        // enabled it is not said)
        // says in its `trust` object which extensions the run enabled, in registration order
        // taken out.)
        // the project summary's wall-clock tail is on stderr) — but for one thing: `antt report`
        // what is printed is a function of the file and of nothing the flag changes yet (stdout;
        ] {
        ] {
        ] {
        ]);
        ]);
        ];
        abbrev F : ℕ → Type 1\nF zero = R1\nF (suc zero) = R2\nF (suc (suc n)) = R1\n\n\
        abbrev Fs : String → Type 1\nFs [] = R1\nFs (c ∷ s) = R1\n\n";
        abbrev Same : {A : Type 1} → A → Type 1\nSame {A = A} a = A\n\n\
        antt(&args)
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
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
        assert!(!said.contains("not unfold"), "{name}: {said}");
        assert!(!said.contains("warning"), "{enabled}: {said}");
        assert!(!stdout.contains("has not enabled"), "{args:?}: {stdout}");
        assert!(digits(&shown) < 90_309, "{command} {place}");
        assert!(out.status.success(), "{command} {place}: {said}");
        assert!(said.contains(by_file), "{args:?}: {said}");
        assert!(said.contains(said_of_it), "{key}: {said}{err}");
        assert!(says(&opened, "--allow-native-ext nat"), "{opened:?}");
        assert!(says(&without, "--allow-native-ext nat"), "{without:?}");
        assert!(stderr.contains(expect), "{args:?}: {stderr}");
        assert!(steps < most, "{name}: {steps} elaboration steps");
        assert!(text(&out).0.contains("(10000000000000000 steps a task"));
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
        assert_eq!(asked(decl), want, "{decl}: {answers}");
        assert_eq!(cold, wanted, "{what}, with the key: {said}");
        assert_eq!(d["status"], "admitted", "{d}");
        assert_eq!(d["status"], "admitted", "{name}: {}", d["errors"]);
        assert_eq!(d["status"], "rejected", "{d}");
        assert_eq!(enabled, usize::from(key == NAT_KEY), "{key}: {said}{err}");
        assert_eq!(it, nf, "{name} {limit}");
        assert_eq!(messages, [want], "{tag}");
        assert_eq!(on_disk, listed);
        assert_eq!(out.status.code(), Some(0), "{:?}", text(&out));
        assert_eq!(out.status.code(), Some(0), "{:?}", text(&out));
        assert_eq!(out.status.code(), Some(0), "{again}: {:?}", text(&out));
        assert_eq!(out.status.code(), Some(0), "{args:?}: {said}");
        assert_eq!(out.status.code(), Some(0), "{args:?}: {stdout}{stderr}");
        assert_eq!(out.status.code(), Some(0), "{key}: {:?}", text(&out));
        assert_eq!(out.status.code(), Some(0), "{said}{err}");
        assert_eq!(out.status.code(), Some(1), "{args:?}: {said}");
        assert_eq!(out.status.code(), Some(2), "{args:?}: {stderr}");
        assert_eq!(out.status.code(), Some(2), "{args:?}: {stdout}{stderr}");
        assert_eq!(out.status.code(), Some(3), "{}", text(&out).1);
        assert_eq!(plain.status.code(), Some(0), "{f}: {}", text(&plain).1);
        assert_eq!(seen, [1, 0, 1, 0].map(Some), "{name}");
        assert_eq!(server.handle(hover.clone()).len(), 1, "nothing has changed");
        assert_eq!(stderr.matches(note).count(), 1, "{args:?}: {stderr}");
        assert_eq!(warm, wanted, "{what}, with the key, over the cache: {said}");
        bare.to_str().unwrap(),
        beside["errors"]
        Command::new(common::antt_program())
        common::scratch_project(&dir);
        common::write(&file, &src).unwrap();
        common::write(&file, format!("{head}{declaration}")).unwrap();
        common::write(dir.join("Below.antt"), below).unwrap();
        common::write(dir.join("Lib.antt"), "pub mod Below\n").unwrap();
        computed("too-long")
        computed("too-long").starts_with("Id {0} ℕ ‹nat literal of 37501 bytes› …[cut: "),
        d["goals"][0]["computed"].as_str().expect(name).to_string()
        d["unfolding_help"].clone()
        dir.join("src/Over.antt"),
        dir.to_str().unwrap(),
        doc["diagnostics"]
        file.to_str().expect("a path in UTF-8"),
        file.to_str().expect("a path in UTF-8"),
        file.to_str().expect("a path in UTF-8"),
        file.to_str().expect("a path in UTF-8"),
        file.to_str().expect("a path in UTF-8"),
        file.to_str().unwrap(),
        Finding::NotALiteralOfTheExtension { extension, digits } => {
        Finding::QuotedTextHasNoMeaning {
        flagged_args.extend(["--allow-native-ext", "list, nat"]);
        for (name, text) in others.iter() {
        for (text, named, then) in [
        for args in [
        for args in [
        format!(
        format!(
        format!("{out}{err}").contains("--allow-native-ext nat"),
        forms(&matter["reason"]).contains(&"do-not-unfold".to_string()),
        host: "the host's build".to_string(),
        if args[0] == "report" {
        if at != "Fs \"a\"" {
        if key == NAT_KEY {
        let (_, stderr) = text(&out);
        let (cold, said) = check(&["check", "."]);
        let (nf, said) = text(&antt(&["nf", path, name]));
        let (said, err) = text(&out);
        let (shown, said) = text(&out);
        let (stdout, _) = text(&out);
        let (stdout, stderr) = text(&out);
        let (stdout, stderr) = text(&out);
        let (warm, said) = check(&["check", "."]);
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&dir);
        let again = format!("again : {ty}unfolding more handed\nagain = {nf}");
        let args: Vec<&str> = [command]
        let at = format!("the project file (now {}), or one", project.display());
        let below = format!("pub t : (A : Type 0) → A → A\nt A x = {call}\n");
        let cache = dir.join("cache");
        let check = |args: &[&str]| {
        let checked = antt(&["check", "--allow-native-ext", enabled, f]);
        let core = dir.join("src/Plain.core.antt");
        let d = (declarations.iter().find(|d| d["name"] == name))
        let d = declaration("native/accept/RewritingBesideNumerals.antt", name);
        let d = declarations.iter().find(|d| d["name"] == name).expect(name);
        let d = declared(name);
        let declarations = report["declarations"].as_array().expect("a list").clone();
        let declarations = report["declarations"].as_array().expect("a list");
        let declarations = report["declarations"].as_array().expect("a list");
        let dir =
        let dir = project_with("bad", key);
        let dir = project_with("lsp", key);
        let dir = project_with(tag, key);
        let dir = std::env::temp_dir().join(format!("antt-call-{name}-{}", std::process::id()));
        let enabled = said.matches("native code enabled").count();
        let f = file.to_str().unwrap();
        let file = dir.join("src/Sums.antt");
        let file = dir.join("src/Sums.antt");
        let file = dir.join("src/Sums.antt");
        let file = dir.join(format!("{name}.antt"));
        let file = fixtures().join(file);
        let file = format!(r#"{{"name":"app","mounts":{{"p":".."}}{key}}}"#);
        let flagged = [&[args[0], "--allow-native-ext", "nat"][..], &args[1..]].concat();
        let flagged = antt(&["report", "--no-cache", "--allow-native-ext", "nat", f]);
        let flagged = antt(&flagged_args);
        let flags = ["--allow-native-ext", "nat", "--step-limit", &most, of];
        let folder = modules.join(module.name.rsplit('.').next().expect("a name"));
        let front_ends: [&dyn antt_ide::FrontEnd; 1] = [&surface];
        let h = help(name);
        let input: String = (messages.iter())
        let it = text(&antt(&["nf", "--step-limit", limit, path, name])).0;
        let lib: String = (tops.map(|(name, _)| format!("pub mod {name}\n"))).collect();
        let line = (stdout.lines())
        let messages = [
        let messages = antt_terms::with_large_stack(move |stack| {
        let mut edit_then_save = |version: u32, key: &str| {
        let mut flagged_args = args.clone();
        let mut listed: Vec<&str> = extension.children().iter().map(|c| c.name).collect();
        let mut on_disk: Vec<String> = texts.map(named).collect();
        let mut server =
        let mut server = Command::new(common::antt_program())
        let name = format!("library `{library}`");
        let name = format!("library `{library}`");
        let named = |entry: std::io::Result<std::fs::DirEntry>| {
        let names = line.rsplit_once("This build has: ").expect("the names").1;
        let names: Vec<&str> = names.split(", ").collect();
        let of = of.to_str().expect("a path in UTF-8");
        let opened = published(&server.handle(
        let out = antt(&[
        let out = antt(&[
        let out = antt(&["check", core.to_str().unwrap()]);
        let out = antt(&["check", path]);
        let out = antt(&["type", file.to_str().unwrap(), "t"]);
        let out = antt(&[&["report", "--no-cache"], &flags[..]].concat());
        let out = antt(&[cmd, "--help"]);
        let out = antt(&[command, "--allow-native-ext", "nat", place]);
        let out = antt(&args);
        let out = antt(args);
        let out = antt(args);
        let out = antt(args);
        let out = antt(args);
        let out = check(&["check"]);
        let out = check(args);
        let out = server.wait_with_output().expect("antt lsp ends");
        let path = dir.join(file);
        let path = dir.join(file);
        let path = file.clone();
        let plain = antt(&["report", "--no-cache", f]);
        let plain = antt(&args);
        let printed = text(&out).0;
        let registry = antt_terms::native::NativeRegistry::new(antt_native::ALL);
        let report = antt(&["report", "--allow-native-ext", enabled, f]);
        let report: serde_json::Value = serde_json::from_slice(&out.stdout).expect("a report");
        let rests_on = d["depends_on"].as_array().expect("a list");
        let run = |on: bool| {
        let said = antt_terms::with_large_stack(move |stack| {
        let said = format!("{}{}", text(&checked).0, text(&checked).1);
        let said = format!("{}{}", text(&out).0, text(&out).1);
        let said = text(&out).0;
        let said = text(&out).1;
        let says = |said: &[String], what: &str| said.iter().any(|d| d.contains(what));
        let seen = [false, true, false, true].map(run);
        let Some(module) = extension.module() else {
        let source = serde_json::to_string(&std::fs::read_to_string(&file).unwrap()).unwrap();
        let source = std::fs::read_to_string(&file).unwrap();
        let src = format!(
        let steps = d["steps"]["elaboration"].as_u64().expect("a count");
        let surface = antt_elab::ide::Surface::on_stack(stack)
        let t = |name: &str, ty: &str| format!("abbrev {name} : {ty}\n{name} u = zero\n");
        let text = "use p.Sums\n\nabbrev pub a : Type 1\na = Type 0\n";
        let text = format!(
        let texts = std::fs::read_dir(folder).into_iter().flatten();
        let tops = others.iter().filter(|(name, _)| !name.contains('/'));
        let ty =
        let ty = text(&antt(&["type", path, name])).0;
        let uri = format!("file://{}", file.display());
        let want = format!(
        let want = Some((serde_json::json!(ops), nat.clone()));
        let wanted = if *read { Some(0) } else { Some(1) };
        let without = edit_then_save(3, "");
        let write = |file: &str, text: &str| {
        line("app").contains("with 1 module(s) of its dependencies"),
        line("app").contains(&format!(
        line("base").contains(&format!(
        line("native").contains("it answered in the checks of "),
        listed.sort();
        match v {
        nat.contains(&format!(
        on_disk.sort();
        other => panic!("{other:?}"),
        other => panic!("{other:?}"),
        out.contains("type:") && !out.contains("--allow-native-ext"),
        project: "Host.toml".to_string(),
        r#","native-extensions":["nat","char","string"]"#,
        r#"Sums.antt: note: native code enabled (nat: "native-extensions" in the project file)"#;
        record R1 : Type 1 where\n  k : {A : Type 0} → A → A\n\nrecord R2 : Type 1 where\n  k : (A : Type 0) → A → A\n\n\
        refusal.contains("`‹nat literal of 1048577 bytes› …[cut: "),
        said.contains(
        said.contains(
        said.contains(
        said.contains("0 declaration(s) admitted, 1 rejected"),
        said.contains("9 declaration(s) admitted, 0 rejected, 0 with holes, 1 with undetermined"),
        said.contains("; native code enabled (nat: --allow-native-ext): "),
        said.contains("`Empty`") && said.contains("`Unit {0}`"),
        said.contains("add `from Prim.Native.Nat use ℕ` at the top of the file"),
        said.contains("module `Prim.Native.Nat`: it belongs to the native extension `nat`, which this run has not enabled; ")
        serde_json::from_slice(&run("report", &[]).stdout).expect("a report");
        serde_json::json!(["nat"]),
        serde_json::json!(["nat"]),
        serde_json::json!(["nat"]),
        serde_json::json!([]),
        serde_json::json!(antt_native::nat::OPS)
        server.handle(json!({"jsonrpc": "2.0", "id": 1, "method": "initialize", "params": {}}));
        std::fs::create_dir_all(&dir).unwrap();
        std::fs::create_dir_all(app.join("src")).expect("folders");
        std::fs::create_dir_all(path.parent().expect("a folder")).expect("folders");
        std::fs::create_dir_all(path.parent().expect("a folder")).expect("folders");
        std::fs::write(&core, "").expect("written");
        std::fs::write(&file, &whole).expect("written");
        std::fs::write(&file, format!("{ABOVE}{}", t("t", &ty))).expect("written");
        std::fs::write(&file, format!("{whole}\n{again}")).expect("written");
        std::fs::write(&file, text).expect("written");
        std::fs::write(&project, project_file_with(NAT_KEY)).unwrap();
        std::fs::write(app.join("antt-project.json"), file).expect("written");
        std::fs::write(app.join("src/Lib.antt"), text).expect("written");
        std::fs::write(dir.join("antt-project.json"), project_file_with(key)).expect("written")
        std::fs::write(path, text).expect("written");
        std::fs::write(path, text).expect("written");
        stdout.contains("\n  list ") && stdout.contains("(requires nat)"),
        stdout.contains("native extensions, for --allow-native-ext"),
        stdout.contains("which this run has not enabled"),
        stdout.contains("which this run has not enabled"),
        stdout.contains(&format!(
        string.contains("`--allow-native-ext nat,char,string`")
        String::from_utf8_lossy(&o.stderr).into_owned(),
        String::from_utf8_lossy(&o.stdout).into_owned(),
        surface.to_str().unwrap(),
        taken_back["why"]["form"], "the-note-says-what-to-do",
        text(&out)
        text(&out)
        text(&out).1
        trust["native_extensions"],
        trust["native_extensions"],
        trust["native_extensions_by_the_project_file"],
        trust["native_extensions_by_the_project_file"],
        trust_of(&report)["native_operations"],
        write(
        write("antt-project.json", &project_file_with(""));
        write("antt-project.json", &project_file_with(NAT_KEY));
        write("src/D.antt", text_of_d);
        write("src/Lib.antt", &format!("{lib}pub mod D\npub mod E\n"));
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } => {
        } else {
        })
        })
        })
        })
        });
        });
        };
        };
        };
        };
        };
        };
    (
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
    .1;
    .expect("written");
    .expect("written");
    .unwrap();
    .unwrap();
    .unwrap();
    .unwrap();
    .unwrap();
    .unwrap();
    .unwrap();
    .unwrap();
    .unwrap();
    // (2 ^ 100000 has 30,103 digits, which a goal's 65,536 bytes hold; 2 ^ 300000 has 90,309)
    // (2 ^ 8388608 + 1 has 8,388,609 bits: a megabyte and a byte)
    // (`3 ^ 49000` is charged some 780,000 steps each time that it is computed. `2 ^ 49000` would not do: it is
    // (`e` met the numeral here too, but it was applied elsewhere in the goal)
    // (`refl` stands in column 5 of lines 4, 7 and 10)
    // (a constructor that a shown call is built with is folded as any other is: not `le (suc 1) m`)
    // (a library whose fixtures include must-reject modules: exit 1 with or without the flag)
    // (a module above it, which names nothing of the extension)
    // (an editor's command is told the same among the file's diagnostics, and no note says that native code is enabled)
    // (an item is named as the kernel names it: under the fixture's module)
    // (and in a session over no project)
    // (and nobody is told to mark it `unfoldable`)
    // (app's line counts one module of its dependencies, the root)
    // (beside such a print the proofs have a share of the limit)
    // (in a file of its own: `antt nf` wants every declaration of its file admitted)
    // (no print checks at a type that is shut for the file)
    // (nothing is wrong with the file: its one diagnostic is the information that native code is enabled, and by what)
    // (the key is said only of a run that enabled an extension)
    // (the text ends with the mark, and says that it is cut there; a text that is cut has its levels written, as ever)
    // (this refusal compares nothing, so its note does not speak of two sides)
    // (what it is, the other modules, the text, and whether it is read where the extension is enabled)
    // (what the one document's diagnostics hold: that native code is enabled and by what, and nothing else; the refusal of the
    // (with the extensions that it requires)
    // a command's own help names them all on the flag's line
    // a name of the extension's module, whose text is compiled in, is placed in that text, under the module's name
    // a normal form that no limit serves says so
    // a project: one line per library, each of its own items and of what it reaches, though one session holds both
    // a shift of some 770 steps.)
    // an unknown name is the usage error that the other commands give
    // and in which kernel items' own checks it answered: operations for `sum` and `both`, only
    // before FILE too, and for nf
    // called with nothing, antt prints the same text on stderr with exit 2
    // each extension by what enabled it
    // Hovers have a smaller cap than goals, and a program's a larger one. A build with debug assertions prints each hover a second time with no cap and holds
    // import; the list that cannot be had)
    // literals for `suc-folds`
    // nf's note; the commands of an editor
    // not enabled: the kept file is not taken, and the text is refused, in the words that a `use` line gets
    // nothing is admitted here, whatever native code was asked on the way to the refusal
    // one line per extension antt-native ships, in its order, requirements stated
    // the commands of an editor print no summary: a note says what no flag shows, and under the flag nothing is added
    // the extensions that ship draw no warning (docs/native-extensions.md, "The warning")
    // the first declaration's name: behind its marks, on the first line that is neither a comment, a `use` line nor blank
    // the longest run of digits in a text
    // the messages of the diagnostics that `out` publishes, each behind its code
    // the module is no file, so it is not among the modules that the report lists
    // the path that a goal's line shows, and the same written out
    // the report says which definitions take the extension's word
    // the report: not clean, and who enabled what
    // the two equal, so a literal reads alike under every cap: one of 5,001 digits or of 30,103 is written or left out, one of 90,309 is the mark.
    // under the flag as well, the flag is named: it would have sufficed
    // under the flag, a name of the module used without the import is told which import brings it
    // what the file's blanks were filled with is asked under the flag too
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
    ] {
    ] {
    ] {
    ] {
    ] {
    ]))
    ]);
    ]);
    ]);
    ]);
    ]);
    ]);
    ]);
    ]);
    ];
    ];
    antt_terms::with_large_stack(move |stack| {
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
    assert!(!message.contains("computes only at literals"), "{message}");
    assert!(!said.contains("--proofs"), "{said}");
    assert!(!stderr.contains("native code enabled"), "{stderr}");
    assert!(!summary(0, &["check", &plain]).contains("native code"));
    assert!(answered > 0);
    assert!(declared.contains("data ℕ"), "{declared}");
    assert!(digits(refusal) < 10, "{refusal}");
    assert!(fillings.status.success(), "{:?}", text(&fillings));
    assert!(line("std").contains(none), "{said}");
    assert!(message.contains(first), "{message}");
    assert!(message.contains(said), "{message}");
    assert!(said.contains("(computed: P (le 2 m))"), "{said}");
    assert!(said.contains("(computed: P (suc (len xs)))"), "{said}");
    assert!(said.contains("(computed: P (suc (len2 xs)))"), "{said}");
    assert!(said.contains("(nat, list: --allow-native-ext)"), "{said}");
    assert!(said.contains("from Prim.Native.Nat use ℕ, ◌+◌"), "{said}");
    assert!(said.contains("one operation alone was charged"), "{said}");
    assert!(said.contains("P (suc (dot (vcons 2 vnil) w))"), "{said}");
    assert!(said.contains("so it may not read back"), "{said}");
    assert!(said.contains("unsolved ?0 in `c`"), "{said}");
    assert!(said.contains("⊢ one 0 m ≡ 6"), "{said}");
    assert!(said.contains(&want), "{said}");
    assert!(said.contains(&want), "{said}");
    assert!(said.contains(none), "{said}");
    assert!(stderr.contains("\n  nat "), "{stderr}");
    assert!(stdout.contains("--allow-native-ext EXT,…"), "{stdout}");
    assert!(stdout.contains("\n  nat "), "{stdout}");
    assert!(told.contains(&whole), "{told:?}");
    assert!(trust.get("native_warnings").is_none(), "{trust}");
    assert!(untold.contains(&whole), "{untold:?}");
    assert!(with.status.success(), "{err}");
    assert!(with.status.success(), "{out}{err}");
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(check(&["check"]).status.code(), Some(0));
    assert_eq!(diagnostics.len(), 1, "{}", doc["diagnostics"]);
    assert_eq!(digits(&computed("fits")), 30_103);
    assert_eq!(digits(&nf), 90_309, "{} bytes; {said}", nf.len());
    assert_eq!(doubled, "(16777216, zero-le {n = 16777216})\n");
    assert_eq!(flagged.status.code(), Some(0), "{}", text(&flagged).1);
    assert_eq!(h["shut"][0]["definition"], "Prim.Native.Nat.compare", "{h}");
    assert_eq!(matter["code"], "type-of-a-term", "{bad}");
    assert_eq!(nf, "(1, open_same 1)\n");
    assert_eq!(nf, "(5, suc-le-suc (zero-le {n = 4}))\n");
    assert_eq!(out.status.code(), Some(0), "{:?}", text(&out));
    assert_eq!(out.status.code(), Some(0), "{:?}", text(&out));
    assert_eq!(out.status.code(), Some(0), "{said}");
    assert_eq!(out.status.code(), Some(0), "{stderr}");
    assert_eq!(out.status.code(), Some(0), "{}", text(&out).1);
    assert_eq!(out.status.code(), Some(1), "{stdout}{stderr}");
    assert_eq!(out.status.code(), Some(1), "{stdout}{stderr}");
    assert_eq!(out.status.code(), Some(2));
    assert_eq!(out.status.code(), Some(3));
    assert_eq!(plain.status.code(), Some(1), "{}", text(&plain).1);
    assert_eq!(report["verdict"], "step-limit");
    assert_eq!(said.matches(line).count(), 1, "{said}");
    assert_eq!(tagged, "(5, zero-le {n = 0})\n");
    assert_eq!(text(&nf).0.trim(), "774706380", "{}", text(&nf).1);
    assert_eq!(there["file"], "prelude:Prim.Native.Nat", "{nat}");
    assert_eq!(trust["clean"], false, "{trust}");
    assert_eq!(trust["clean"], false, "{trust}");
    assert_eq!(unknown.status.code(), Some(2), "{:?}", text(&unknown));
    Command::new(common::antt_program())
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
    common::write(&bare, "abbrev x : ℕ\nx = 5\n").unwrap();
    common::write(&bare, wide).unwrap();
    common::write(&file, format!("{big}{}", String::from_iter(claims))).unwrap();
    const ABOVE: &str = "from Prim.Native.Nat use ℕ, zero, suc\nfrom Prim.Native.String use String, [], ◌∷◌\n\n\
    const K: &str = "pub k : Prim.Native.Nat.ℕ\nk = Prim.Native.Nat.◌+◌ 2 3\n";
    dir
    doc
    doc.as_object_mut().expect("an object").remove("trust");
    doc["trust"].clone()
    fn scrub(v: &mut serde_json::Value) {
    for (args, expect) in [
    for (args, status) in [
    for (at, record, written, shown) in [
    for (command, place, mark) in [
    for (decl, ops) in [
    for (file, text) in [
    for (file, text) in [
    for (key, said_of_it) in [
    for (key, why) in [
    for (n, (what, others, text_of_d, read)) in cases.iter().enumerate() {
    for (name, call) in [
    for (name, declaration, first_line, advised) in [
    for (name, ends, kept) in [
    for (name, limit, nf) in [
    for (name, most) in [
    for (name, runs, line) in [
    for (own, module) in [
    for (tag, key, selected, by, said) in [
    for _ in 0..2 {
    for args in [
    for args in [
    for args in [&["check", dir_arg][..], &["check", file][..]] {
    for args in [&["check"][..], &["check", "--no-cache"]] {
    for cmd in ["check", "print", "nf", "type", "info", "tokens", "report"] {
    for enabled in ["nat", "nat,char,string"] {
    for extension in antt_native::ALL {
    for file in [lib.join("Path.antt"), lib.join("Circle/Winding.antt"), nest] {
    for of in [&file, &dir] {
    format!(r#"{{"name":"p"{key}}}"#)
    key("");
    key(NAT_KEY);
    let (_, stderr) = text(&out);
    let (dir_arg, file) = (dir.to_str().unwrap(), dir.join("src/Sums.antt"));
    let (first, second, third) = (at(4), at(7), at(10));
    let (line, text_of_it) = (src.lines().enumerate())
    let (nf, said) = text(&antt(&["nf", "--allow-native-ext", "nat", whole, "large"]));
    let (nf, said) = text(&antt(&["nf", "--proofs", path, "own"]));
    let (nf, said) = text(&antt(&["nf", path, "p.Sums.bounded"]));
    let (out, err) = text(&checked);
    let (out, err) = text(&checked);
    let (out, err) = text(&with);
    let (out, err) = text(&with);
    let (out, err) = text(&without);
    let (project, file) = (dir.join("antt-project.json"), dir.join("src/Sums.antt"));
    let (said, _) = text(&run("check", &[]));
    let (stdout, stderr) = text(&antt(&["info", "--json", &at]));
    let (stdout, stderr) = text(&out);
    let (stdout, stderr) = text(&out);
    let (stdout, stderr) = text(&out);
    let (whole, path) = (format!("pub mod Sums\n{source}"), file.to_str().unwrap());
    let _ = std::fs::remove_dir_all(&dep);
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
    let answered = answers.as_array().expect("a list").len();
    let answers = trust_of(&report)["native_answers"].clone();
    let answers = trust_of(&report)["native_answers"].clone();
    let app = dep.join("app");
    let asked = |decl: &str| {
    let at = format!("{file}:3:12");
    let at = format!("{file}:{}:{column}", line + 1);
    let at = format!("{}:1:1", dir.join("src/Sums.antt").display());
    let at = |line: u32| format!("{hovers}:{line}:5");
    let bad = (declarations.iter().find(|d| d["name"] == "bad")).expect("declared");
    let bare = dir.join("Bare.antt");
    let below = "mod Inner
    let beside = declared("beside");
    let big = "from Prim.Native.Nat use ℕ, ◌+◌, ◌^◌\n\nabbrev big : ℕ\nbig = 2 ^ 2 ^ 40\n";
    let by_file = r#"; native code enabled (nat: "native-extensions" in the project file): it answered in the checks of 1 "#;
    let cache = dir.join("cache");
    let calls = (0..256).fold("true".to_string(), |t, _| format!("(not2 {t} true)"));
    let cases: [Case<'_>; 11] = [
    let check = |args: &[&str]| {
    let checked = antt(&["check", "--allow-holes", "--allow-native-ext", "nat", file]);
    let checked = antt(&["check", "--allow-native-ext", "nat", file]);
    let claims = (1..=12).map(|k| format!("\nt{k} : Id ℕ big (big + {k})\nt{k} = refl\n"));
    let column = text_of_it.len() - name.len() + 1;
    let computed = |name: &str| {
    let core = fixtures().join("accept/core/Church.core.antt");
    let data = [("A", "pub data Prim : Type 0 where\n  c : Prim\n")];
    let declaration = |file: &str, name: &str| {
    let declarations = report["declarations"].as_array().expect("a list");
    let declarations = report["declarations"].as_array().expect("a list");
    let declared = module.lines().nth(line - 1).expect("a line of the text");
    let declared = |name: &str| {
    let deep = [
    let dep = project_with("dep", NAT_KEY);
    let diagnostics = doc["diagnostics"].as_array().expect("a list");
    let digits = |text: &str| {
    let dir = option_env!("CARGO_TARGET_TMPDIR")
    let dir = option_env!("CARGO_TARGET_TMPDIR")
    let dir = option_env!("CARGO_TARGET_TMPDIR")
    let dir = project_with(
    let dir = project_with("both", r#","native-extensions":["nat","list"]"#);
    let dir = project_with("by-a-path", NAT_KEY);
    let dir = project_with("form", r#","native-extensions":"nat""#);
    let dir = project_with("lsp-open", "");
    let dir = project_with("off", "");
    let dir = project_with("on", NAT_KEY);
    let dir = project_with("proofs", NAT_KEY);
    let dir = std::env::temp_dir().join(format!("antt-native-apart-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-native-false-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-native-flag-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-native-help-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-native-hidden-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-native-key-{tag}-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-native-mark-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-native-reach-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-native-settled-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-native-steps-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-native-stuck-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-native-sums-{}", std::process::id()));
    let dir = std::env::temp_dir().join(format!("antt-native-taken-back-{}", std::process::id()));
    let doc: serde_json::Value = serde_json::from_slice(&o.stdout).expect("one JSON document");
    let doc: serde_json::Value = serde_json::from_slice(&report.stdout).expect("one JSON document");
    let doc: serde_json::Value = serde_json::from_str(&out).expect("JSON");
    let doubled = text(&antt(&["nf", "--whole", path, "doubled"])).0;
    let f = file.to_str().unwrap();
    let f = surface.to_str().unwrap();
    let file = dir.join("False.antt");
    let file = dir.join("Hidden.antt");
    let file = dir.join("Lib.antt");
    let file = dir.join("Lib.antt");
    let file = dir.join("Long.antt");
    let file = dir.join("Marks.antt");
    let file = dir.join("src/Lib.antt");
    let file = dir.join("src/Lib.antt");
    let file = dir.join("src/Sums.antt");
    let file = dir.join("src/Sums.antt");
    let file = dir.join("src/Sums.antt");
    let file = dir.join("Stuck.antt");
    let file = dir.join("Stuck.antt");
    let file = dir.join("Sums.antt");
    let file = dir.join("Sums.antt");
    let file = file.to_str().expect("a path in UTF-8");
    let file = file.to_str().expect("a path");
    let file = file.to_str().expect("a path");
    let file = file.to_str().unwrap();
    let file = fixtures().join("native/accept/Arithmetic.antt");
    let file = fixtures().join("native/accept/Arithmetic.antt");
    let file = |f: &str| fixtures().join(f).to_str().unwrap().to_owned();
    let fillings = antt(&["info", "--allow-native-ext", "nat", file]);
    let first = "use `rw (e)`, or list an equation about the numeral; write the argument";
    let flag = "pass `--allow-native-ext nat` to an `antt` command";
    let flagged = antt(&["check", "--allow-native-ext", "nat", f]);
    let flags = ["--no-cache", "--allow-holes", "--allow-native-ext", "nat"];
    let forms = |list: &serde_json::Value| -> Vec<String> {
    let found = |src: &'static str| {
    let h = help("free");
    let head = "from Prim.Native.Nat use ℕ, suc, ◌+◌, ◌-◌, ◌<◌\n\ninfix 4 ◌≡◌\n\
    let help = |name: &str| {
    let hover = json!({"jsonrpc": "2.0", "id": 2, "method": "textDocument/hover", "params": {
    let hovers = dir.join("Hovers.antt");
    let hovers = hovers.to_str().expect("a path in UTF-8");
    let inner = "from Prim.Native.Nat use suc-le-suc, zero-le, ℕ, ◌≤◌
    let item = [("A", "abbrev pub x : Type 0\nx = Unit\n")];
    let key = r#""native-extensions": ["nat"]"#;
    let key = |key: &str| {
    let keyword = [("A", "abbrev pub «data» : Type 0 → Type 0\n«data» x = x\n")];
    let lib = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lib/src");
    let line = "write `simp unary_clauses at h` to rewrite the type of a term `h`";
    let line = there["line"].as_u64().expect("a line") as usize;
    let line = |library: &str| {
    let line = |library: &str| {
    let long = format!("1{}", "0".repeat(43_999));
    let marks = ["unfoldable ", "abbrev ", "pub "];
    let matter = &bad["errors"][0]["matter"];
    let message = bad["errors"][0]["message"].as_str().expect("words");
    let message = refused["errors"][0]["message"].as_str().expect("a message");
    let module = include_str!("../../antt-native/modules/Nat.antt");
    let modules = doc["modules"].as_array().expect("a list");
    let modules = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../antt-native/modules");
    let most = u64::MAX.to_string();
    let mut doc: serde_json::Value = serde_json::from_slice(&o.stdout).expect("one JSON document");
    let name = (marks.iter()).fold(text_of_it, |l, mark| l.strip_prefix(mark).unwrap_or(l));
    let nat = (doc["tokens"].as_array().expect("a list").iter())
    let nat = said("from Prim.Native.Nat use ℕ\n");
    let nat = serde_json::json!([antt_native::nat::SORT]);
    let nest = dir.join("Nest.antt");
    let nf = antt(&["nf", "--allow-native-ext", "nat", f, "answer"]);
    let none = "it answered in none of the checks by which this session admitted an item";
    let note =
    let notes = |name: &str| -> Vec<String> {
    let of_these = "of this library or of what it reaches";
    let one_step = "suc-le-suc (zero-le {n = 0}))";
    let op = |name: &str| format!("{}.{name}", antt_native::nat::MODULE_NAME);
    let out = antt(&[
    let out = antt(&[
    let out = antt(&[
    let out = antt(&[
    let out = antt(&[
    let out = antt(&[
    let out = antt(&[
    let out = antt(&[
    let out = antt(&["--help"]);
    let out = antt(&["check", "--allow-holes", file.to_str().unwrap()]);
    let out = antt(&["check", "--allow-native-ext", "nat", bare.to_str().unwrap()]);
    let out = antt(&["check", "--allow-native-ext", "nat", dir.to_str().unwrap()]);
    let out = antt(&["check", app.to_str().unwrap()]);
    let out = antt(&["check", app.to_str().unwrap()]);
    let out = antt(&["check", dir.to_str().unwrap()]);
    let out = antt(&["type", file, "sum"]);
    let out = antt(&[]);
    let own = Enablers {
    let path = file.to_str().expect("a path in UTF-8");
    let plain = antt(&["check", f]);
    let plain = file("surface/accept/core/Naturals.antt");
    let project = fixtures().join("surface/libraries/basic");
    let project = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lib/native");
    let project = project.to_str().unwrap();
    let project = r#"{"name": "scratch", "src": "."}"#;
    let project = r#"{"name": "scratch", "src": "."}"#;
    let published = |out: &[Value]| -> Vec<String> {
    let refusal = said
    let refused = declaration("native/reject/SimpDoesNotPeelANumeral.antt", "by-simp");
    let report = antt(&["report", "--allow-native-ext", "nat", &uses]);
    let report = antt(&["report", "--allow-native-ext", "nat", f]);
    let report = antt(&["report", file]);
    let report: serde_json::Value =
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).expect("a report");
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).expect("a report");
    let report: serde_json::Value = serde_json::from_slice(&out.stdout).expect("a report");
    let run = |command: &str, more: &[&str]| {
    let said = "`simp` did not apply `e` at a part where a numeral stands in the place of a constructor in `e`: it does not read a \
    let said = format!("{out}{err}");
    let said = format!("{out}{err}");
    let said = format!("{}{}", text(&out).0, text(&out).1);
    let said = format!("{}{}", text(&out).0, text(&out).1);
    let said = format!("{}{}", text(&out).0, text(&out).1);
    let said = format!("{}{}", text(&plain).0, text(&plain).1);
    let said = summary(0, &["check", "--allow-native-ext", "list,nat", &plain]);
    let said = summary(0, &["check", "--allow-native-ext", "nat", &uses]);
    let said = summary(0, &["check", "--allow-native-ext", "nat", project]);
    let said = summary(1, &["check", "--allow-native-ext", "nat", &wrong]);
    let said = text(&antt(&[
    let said = text(&antt(&["check", "--allow-native-ext", "nat", file])).1;
    let said = text(&antt(&["check", "--allow-native-ext", "nat,list", file])).1;
    let said = text(&out).0;
    let said = text(&out).0;
    let said = text(&out).0;
    let said = text(&out).1;
    let said = text(&out).1;
    let said = |src: &'static str| {
    let save = json!({"jsonrpc": "2.0", "method": "textDocument/didSave", "params": {
    let shown = "Id Prim.Native.Nat.ℕ (Prim.Native.Nat.◌+◌ 2 3) 5";
    let source = "from Prim.Native.Nat use max, suc, suc-le-suc, zero, zero-le, ℕ, ◌+◌, ◌<◌, ◌≤◌
    let source = "from Prim.Native.Nat use ℕ, zero, suc
    let source = "from Prim.Native.Nat use ℕ, zero, suc, ◌+◌, ◌*◌
    let source = std::fs::read_to_string(&file).unwrap();
    let src = std::fs::read_to_string(file).expect("the fixture");
    let string = said("from Prim.Native.String use String\n");
    let summary = |status: i32, args: &[&str]| {
    let surface = fixtures().join("surface/accept/core/Naturals.antt");
    let surface = fixtures().join("surface/accept/core/Naturals.antt");
    let tagged = text(&antt(&["nf", path, "p.Sums.tagged"])).0;
    let taken_back = (matter["added"].as_array().into_iter().flatten())
    let there = &nat["definitions"][0];
    let told = notes("a-numeral-is-told");
    let trust = trust_of(&antt(&["report", "--allow-native-ext", "nat", file]));
    let trust = trust_of(&antt(&["report", f]));
    let trust = trust_of(&antt(&["report", file.to_str().unwrap()]));
    let trust = trust_of(&report);
    let unknown = antt(&["info", "--allow-native-ext", "nope", &at]);
    let untold = notes("an-equation-that-was-applied-is-not-told");
    let uri = format!("file://{}", file.display());
    let uses = file("native/accept/Arithmetic.antt");
    let want = format!(
    let want = format!("; native code enabled (nat, list: --allow-native-ext): {none}\n");
    let whole = "`simp` made 1 round(s) on the goal and never applied `d`".to_string();
    let whole = dir.join("Whole.antt");
    let whole = format!("`simp` made 1 round(s) on the goal and never applied `e`. {said}");
    let whole = whole.to_str().expect("a path in UTF-8");
    let wide = "from Prim.Native.Nat use ℕ, ◌^◌\n\nx : ℕ\nx = 2 ^ (2 ^ 31)\n";
    let with = antt(&["info", "--allow-native-ext", "nat", &at]);
    let with = antt(&["tokens", "--allow-native-ext", "nat", file]);
    let without = antt(&["info", &at]);
    let write = |body: &str| {
    let write = |key: &str| {
    let wrong = file("native/reject/WrongSum.antt");
    match found("from Prim.Native.Char use Char\n\nclaim : Char\nclaim = \"ab\"\n") {
    match found("from Prim.Native.String use String\n\nclaim : String\nclaim = 12\n") {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../fixtures")
    scrub(&mut doc);
    std::fs::create_dir_all(&dir).expect("a folder");
    std::fs::create_dir_all(&dir).expect("a folder");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::create_dir_all(dir.join("src")).expect("mkdir");
    std::fs::create_dir_all(dir.join("src/Sums")).expect("made");
    std::fs::remove_dir_all(&dir).unwrap();
    std::fs::write(
    std::fs::write(
    std::fs::write(&file, source).expect("the text");
    std::fs::write(&file, source).expect("the text");
    std::fs::write(dir.join("antt-project.json"), project).expect("the project file");
    std::fs::write(dir.join("antt-project.json"), project).expect("the project file");
    std::fs::write(dir.join("antt-project.json"), r#"{"name":"s"}"#).expect("written");
    std::fs::write(dir.join("src/Lib.antt"), "pub mod Sums\npub mod Over\n").expect("written");
    std::fs::write(dir.join("src/Sums.antt"), below).expect("written");
    std::fs::write(dir.join("src/Sums/Inner.antt"), inner).expect("written");
    text(o)
    type Case<'a> = (&'a str, &'a [(&'a str, &'a str)], String, bool);
    use antt_elab::matter::Matter;
    use antt_elab::matter::type_mismatch::Finding;
    use antt_elab::session::Enablers;
    use antt_ide::FrontEnd as _;
    use serde_json::{Value, json};
    use std::io::Write;
    write("");
    write("?h");
    write("refl");
    write(&format!("let h : {shown} = refl in h"));
    write(NAT_KEY);
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    };
    };
    };
  abbrev len : L A → ℕ
  abbrev len2 : L A → ℕ
  at : (n : ℕ) → Ordering → At n
  at : ℕ
  balance : ℕ
  cons : A → L A → L A
  len (cons x xs) = suc (len xs)
  len nil = zero
  len2 (cons x xs) = suc (len2 xs)
  len2 nil = suc (suc zero)
  nil : L A
  secret : Secret
  tag : Tag n
  vcons : {n : ℕ} → ℕ → Vec n → Vec (suc n)
  vnil : Vec zero
  within : balance ≤ 10000000
",
";
";
";
";
";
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
//! `--allow-native-ext` through the built
//! `--help` lists the compiled-in extensions under the flag; a well-formed list is accepted by
//! `trust` and a surface file's or a library's summary line, which name the extensions enabled, and
//! binary:
//! check (surface file, core file, project), print, type, nf and report and, for a file that
//! imports no extension's module, changes neither verdict nor output (but for `antt report`'s
//! is importable under the flag and refused, naming the flag, without it. The registry's
//! own rules are unit-tested in `antt_terms::native`; this pins the command line's wiring.
//! requirement, a missing list and a repeated flag are usage errors that say why; `nat`'s module
//! the note of `nf` and `type`, which counts them); an unknown name, a missing
/// `"native-extensions": ["nat"]` in the project file enables the extension for every command on the project, with no
/// `antt check` checks it, and without it the import is refused there as it is by `antt check`.
/// `antt check`'s summary line for a surface file or a library shows a sign whenever `antt report`
/// `antt info` and `antt tokens` take the flag: under it a file that imports `nat`'s module is analyzed as
/// `antt nf` leaves a proof as the calls that give it, and the print reads back. What takes a proof apart still computes. A call is opened if the file cannot
/// `antt report`'s document without its wall-clock counters and without its `trust` object (which
/// `Prim.Axiom` is not named so.
/// `simp` does not take a numeral of `nat` apart. It names an
/// `suc 3` fits, so that the blank must stay open and the text must not be refused with a mismatch).
/// `use` line. Where the extension is not enabled the path is refused: with no cache, and over the cache that the run with the key left.
/// A call at constructors of the native numbers is shown with literals: on terms, and off a closure at an indexed family.
/// A call of `omega`, `grind` or `grind_qf` imports the extension, so one cache serves runs with the flag and without.
/// A case of a function that is a closed constructor form of a native type, `len nil = zero`, is held by a value as a literal, `0`. The function's stuck
/// a file that imports no extension's
/// a host can have it say words of its own (`Surface::with_enablers`).
/// A key of another form than a list of names makes the project file unreadable, which every command reports in its own
/// A list that cannot be had is a usage error, said once, and nothing is checked.
/// A literal that a native extension's type does not read: a Rust caller gets the extension by its name, and the literal as it is written. No word of the
/// A native extension's module is named by its whole path, with no `use` line. antt prints its items so where the file has
/// A native operation that a mismatch may wait on is told as one, with the line to write, also where something of the file's is spelled like `Prim`. Its
/// A numeral that is too long for the display that would show it is not written out in decimal to be cut: a mark stands for it, which says how large it is.
/// A program that embeds antt may have no flag `--allow-native-ext`, and its project may stand in no file. Under a resolver of the host's
/// A project on disk: library `p`, whose one module beside its root takes an answer of `nat`'s; `key` stands at the top of its
/// A stuck call of a native operation does not end the search for what a refusal waits on (spec §4.14, "What a refusal asked for"). No
/// A task that meets the limit by one charge counts all of it. Under the largest limit that can be written such counts are still added up, and the limit that is told is the one that holds.
/// A test of two numerals that is false is told as the empty type that it computes to. The comparison has to wait for `lit`'s implicit arguments.
/// A type that is stuck on a native operation: the note under the refusal that wanted it in head form names the operation and the line to write, and
/// An open document is told when its project file has changed since it was analyzed, and its next save goes by the
/// and a run without the key would take that file. (The look reads a path with an
/// being numerals, under a constructor and under another operation too, one definition for each trial run. That holds for a comparison
/// call is known again all the same, and a numeral of two constructors too.
/// characters, before anything is parsed, and the reader of names goes down one only if the loader has told of its module. So where the
/// each of these texts that the look misses would leave a file with no `natives` line,
/// Each text in the folder of an extension's module is a child that the extension lists: the second opinion goes by the folder.
/// equation that this kept out: in its refusal if it applied nothing, otherwise in the note on the equations that it never applied.
/// error's `matter` still holds the hint's clause, and an entry of `added` takes it back, with the reason.
/// escape in it too.)
/// flag. What is printed says that native code answered, as under the flag, and what enabled it.
/// is rewritten between two answers.
/// itself: `p`'s module is refused in `app`'s check, and accepted once `app`'s file names the extension too.
/// kernel items' checks native code answered (the report's own count). Without the flag it says
/// literal that is held against such a type has its implicit binder in braces, and the print reads back. Of the two records one binds `A` implicitly and one explicitly, under
/// loader's look misses a path, the path is refused, with the key too. If the reader did not ask,
/// module and nothing else of `base`. The root goes by the library's name alone, which every name in `base` begins with:
/// module but its own may unfold `compare`, and it computes once its arguments are numerals: so the refusal asks for what keeps them from
/// module gets the same report, step counts included, whatever is enabled. Two library modules
/// module is then stated behind `package.`. What is asked of the module's name, whether it is a native extension's, is asked of the
/// name as it is, and not as it is stated: else the refusal would say "not marked `unfoldable`", which nobody can mend.
/// names the native extensions a run enabled: the one thing the flag is MEANT to change there).
/// Native numbers under an eliminator: a native call as what is taken apart (`a`), as a case (`b`), and round a field that is not known (`c`, where
/// new words. Run in this process, on the server and the front end that `antt lsp` puts together, so that the file
/// No run without the extension takes a checked file that leans on it, however the text names the module. The loader looks for such paths by
/// no shorter name for them, and what it prints is read back. The run and the report say that native code is enabled, as with a
/// nothing of them.
/// numeral of 44,000 digits against a short one costs what the short one costs, and no operation of `nat`'s is tried at the long one. A numeral
/// of a project that does not is told both remedies.
/// On a library's line the count is of the items of the modules that are reported for it. `app` imports `base`'s root
/// one field's name: a wrong case would show a brace that antt refuses. A literal is opened only where each field of its constructor is again a literal of the same extension:
/// One that fits is written whole. A print that has no bound, `antt nf`'s, writes every digit.
/// own, the editor's note on native code names neither, for an extension of the host's set and for one that the project names; and
/// project file.
/// second sentence says which extension it was.
/// square of the smaller. The run ends at the step limit, which is "could not tell" and no refusal of the text.
/// stdout without the report's wall-clock counters (`elab_micros`, `kernel_micros`), the one
/// that failed and for a type that is wanted in head form. Where nothing keeps them but a variable, it asks for the operation, as before.
/// that is said once.
/// that the index COMPUTES, `3 ^ 49000`, is computed a few times at most. Two LONG numerals are not told apart: the steps would go with the
/// The `trust` object of `antt report`'s document.
/// The advice on a native operation that does not unfold stands only where it can bear on the refusal, and once.
/// the empty string is, and `"a"`, whose first field is a character, is not, so there the print stays plain, and is not pasted.
/// the item of `base.Sums` in whose check native code answered is still none of `app`'s.
/// The key is the checked project's own. `app` lists the library `p`, whose own project file names `nat`, and names nothing
/// The language server takes no flag. A document of a project whose file names the extension is analyzed with it; one
/// The printer computes a type's head as the kernel does, through a native literal too: `F 0` is the case of `zero`, and `F 2` that of `suc`, at `1`. So a record
/// The text of [`project_with`]'s project file.
/// thing in it that differs between two runs of one file
/// To the compiler of matches a numeral is so many `suc`s. It tells two numerals apart by taking a `suc` off each until one of them is `zero`, so a
/// Two sides that compute to different closed values differ for good: `2 + 3` is not `6`, whatever is rewritten, so nothing is advised. Two sides in
/// way, with exit 2.
/// What lets one cached file serve runs with the flag and without:
/// Where a refusal waits on native operations alone, the note under it says what to do, and the refusal's own hint is taken out of its words. The report says so as data: the
/// which an operation is still stuck may be equal by its laws, or not, and antt cannot tell: the note says that first, and then what to do. At a fact about numbers the refusal names `omega` instead.
/// whose counts once moved, and the nest of two-argument calls that was once quadratic under the flag.
/// Without key or flag the extension's module is refused, and the refusal names both remedies.
/// would say `trust.clean: false` for an extension: which were enabled, and in how many admitted
/// write it, or if the print would not check with it.
a : (m : ℕ) → one 1 m ≡ 7
a : (x y : ℕ) → Tag (sign (x + y)) → ℕ
a m = ap suc ?
a x y t = of-a-sum _ _ t
abbrev ap : (f : ℕ → ℕ) {a b : ℕ} → a ≡ b → f a ≡ f b
abbrev dot : {n : ℕ} → Vec n → Vec n → ℕ
abbrev le : ℕ → ℕ → ℕ
abbrev one : ℕ → ℕ → ℕ
abbrev pub steps : {m n : ℕ} → m ≤ n → ℕ
abbrev sign : ℕ → ℕ
abbrev step : (ℕ → ℕ) → ℕ → ℕ
abbrev twice : ℕ → ℕ
abbrev ◌≡◌ : ℕ → ℕ → Type 0
ap f p = λ i. f (p i)
as_written : product + 1 ≤ product + 1
as_written = open_same (product + 1)
at_least_zero : (n : ℕ) → 0 ≤ n
at_least_zero n = zero-le
at_steps (suc-le-suc h) = at (suc (steps h)) gt
at_steps zero-le = at 0 lt
b : (P : ℕ → Type 0) (x : ℕ) (w : Vec 1) → P (dot (vcons 1 (vcons 2 vnil)) (vcons x w))
b : (x : ℕ) → Tag (twice x) → ℕ
b P x w = ?
b x t = of-twice _ t
below_one = suc-le-suc zero-le
bound : (n : ℕ) → n ≤ more n
bound n = omega
bounded = (1, open_same 1)
Bounded = (n : ℕ) × (n ≤ n)
c : (g : ℕ → ℕ) → Tag (sign (g 4)) → ℕ
c g t = of-a-step g _ t
cases : ℕ
cases = Prim.Native.Nat.Arith.max_cases 3 4 ℕ (λ _ _. 1) (λ _ _. 2)
computed : (p : 1 ≤ 1) × At (steps p)
computed = (open_same 1, at_steps (open_same 1))
const NAT_KEY: &str = r#","native-extensions":["nat"]"#;
data L (A : Type 0) : Type 0 where
data Secret : Type 0 where
data Tag (n : ℕ) : Type 0 where
data Vec : ℕ → Type 0 where
depth (suc-le-suc h) = suc (depth h)
depth : {m n : ℕ} → m ≤ n → ℕ
depth zero-le = zero
dot (vcons x v) (vcons y w) = suc (dot v w)
dot vnil vnil = zero
doubled : (n : ℕ) × (0 ≤ n)
doubled = twice 24
far = (5, the_long_way 300000)
fn a_blank_is_found_under_an_eliminator_at_native_numbers() {
fn a_call_at_an_inner_split_is_shown_at_native_numbers() {
fn a_call_of_a_tactic_of_arithmetic_imports_the_extension() {
fn a_dependencys_key_is_not_inherited() {
fn a_false_test_of_two_numerals_is_told_as_the_empty_type() {
fn a_hint_that_the_note_makes_needless_is_taken_back_as_data() {
fn a_hosts_user_is_told_who_enabled_native_code_in_words_that_fit_the_host() {
fn a_key_of_another_form_makes_the_project_file_unreadable() {
fn a_key_that_cannot_be_had_is_a_usage_error() {
fn a_librarys_line_counts_no_native_answer_in_a_module_that_it_does_not_reach() {
fn a_literal_that_an_extension_does_not_read_names_the_extension_as_data() {
fn a_long_numeral_against_a_short_one_is_told_apart_without_its_square() {
fn a_native_module_is_named_by_its_path_with_no_use_line() {
fn a_native_operation_is_told_as_one_where_something_hides_prim() {
fn a_normal_form_leaves_a_proof_as_its_calls() {
fn a_numeral_too_long_for_its_display_is_shown_as_a_mark() {
fn a_stuck_call_is_shown_though_a_case_of_its_function_is_read_back_as_a_literal() {
fn a_type_that_is_computed_from_a_native_literal_tells_a_literals_record() {
fn a_type_that_is_stuck_on_a_native_operation_is_told_the_line_to_write() {
fn a_well_formed_list_is_accepted_everywhere_and_changes_no_verdict() {
fn an_open_document_is_told_that_its_project_file_has_changed() {
fn antt(args: &[&str]) -> Output {
fn counts_at_the_largest_step_limit_are_summed() {
fn deterministic(o: &Output) -> String {
fn enabling_an_extension_moves_no_step_of_a_file_that_imports_nothing() {
fn fixtures() -> PathBuf {
fn help_lists_every_extension_under_the_flag() {
fn info_and_tokens_take_the_flag() {
fn malformed_lists_are_usage_errors_that_say_why() {
fn no_run_without_the_extension_takes_a_file_that_leans_on_it() {
fn project_file_with(key: &str) -> String {
fn project_with(tag: &str, key: &str) -> PathBuf {
fn report_without_trust(o: &Output) -> serde_json::Value {
fn simp_names_an_equation_that_a_numeral_kept_out() {
fn text(o: &Output) -> (String, String) {
fn the_advice_on_a_native_operation_is_not_given_where_nothing_waits() {
fn the_children_that_ship_are_the_texts_in_the_modules_folders() {
fn the_language_server_goes_by_the_project_file() {
fn the_nat_module_is_imported_under_the_flag_and_refused_without_it() {
fn the_project_files_key_enables_an_extension_and_the_run_says_so() {
fn the_summary_line_says_what_rests_on_native_code() {
fn the_unfolding_help_passes_over_a_native_operation() {
fn trust_of(o: &Output) -> serde_json::Value {
fn without_key_or_flag_the_refusal_names_both() {
from p.Sums use At, at_steps, below_one, on_a_line, one, open_same, privately, steps
from p.Sums use handed, handed_is_small, passed, passed_is_small, product, product_fits
from Prim.Native.Nat use Ordering, gt, lt, suc, suc-le-suc, zero, zero-le, ℕ, ◌*◌, ◌≤◌
g : (P : ℕ → Type 0) (x : ℕ) (xs : L ℕ) → P (len (cons x xs))
g P x xs = ?
given A a = zero-le
h : (P : ℕ → Type 0) (x : ℕ) (xs : L ℕ) → P (len2 (cons x xs))
h P x xs = ?
handed = 1
handed_is_small = suc-le-suc zero-le
handed_on : (n : ℕ) × (n ≤ 1)
handed_on = (handed, handed_is_small)
hidden : (n : ℕ) × (n ≤ n)
hidden = privately
huge : Account
huge = record { balance = 5000000; within = omega }
impossible : (n : ℕ) → n < 0 → ℕ
impossible n h = absurd (never n h)
infix 4 ◌≡◌
k : (P : ℕ → Type 0) (m : ℕ) → P (le (suc (suc (suc zero))) (suc m))
k P m = ?
keeps : (c : Counter) → 0 ≤ c.at → 0 ≤ (tick c).at
keeps c h = zero-le
le (suc n) (suc m) = le n m
le (suc n) zero = suc zero
le zero m = zero
max_assoc : (a b c : ℕ) → Path ℕ (max (max a b) c) (max a (max b c))
max_assoc = omega
mod _ {A : Type 0} where
mod common;
more : ℕ → ℕ
more n = n + 4
multiplied : (n : ℕ) × (n ≤ 100000000)
multiplied = (product, product_fits)
near = (5, the_long_way 10)
never : (n : ℕ) → n < 0 → ⊥
never n h = omega
of-a-step : (g : ℕ → ℕ) (n : ℕ) → Tag (step g n) → ℕ
of-a-step g n t = n
of-a-sum : (m n : ℕ) → Tag (sign (m + n)) → ℕ
of-a-sum m n t = m
of-twice : (n : ℕ) → Tag (twice n) → ℕ
of-twice n t = n
on_a_line = (open_same 1, λ i. 1)
one (suc n) m = suc (one n m)
one = 1
one zero (suc m) = m
one zero zero = zero
open_same n = same n
own : (n : ℕ) × (1 ≤ n)
own = (more 1, bound 1)
passed = 1
passed_is_small = suc-le-suc zero-le
passed_on : (n : ℕ) × (n ≤ 1)
passed_on = (passed, passed_is_small)
privately = (1, same 1)
product = 4 * 1024
product_fits = omega
pub at_steps : {m n : ℕ} (p : m ≤ n) → At (steps p)
pub below_one : one ≤ 1
pub bounded : Bounded
pub Bounded : Type 0
pub data At : ℕ → Type 0 where
pub far : Tagged
pub from Inner use handed_is_small
pub from Inner use passed, passed_is_small
pub given : (A : Type 0) → A → 0 ≤ 0
pub handed_is_small : handed ≤ 1
pub near : Tagged
pub on_a_line : (p : 1 ≤ 1) × Path ℕ (steps p) 1
pub one : ℕ
pub open_same : (n : ℕ) → n ≤ n
pub passed_is_small : passed ≤ 1
pub privately : (n : ℕ) × (n ≤ n)
pub product : ℕ
pub product_fits : product ≤ 100000000
pub tagged : Tagged
pub Tagged : Type 0
pub the_long_way : ℕ → 0 ≤ 0
pub with_a_secret : 0 ≤ 0
ran : (c : Counter) × (0 ≤ c.at)
ran = run 200
record Account : Type 0 where
record Counter : Type 0 where
run (suc k) = (tick (run k).0, keeps (run k).0 (run k).1)
run : ℕ → (c : Counter) × (0 ≤ c.at)
run zero = (record { at = 0 }, zero-le)
same (suc n) = suc-le-suc (same n)
same : (n : ℕ) → n ≤ n
same zero = zero-le
shut : (n : ℕ) × (n ≤ 1)
shut = (one, below_one)
sign (suc n) = 1
sign zero = 0
step g (suc n) = sign (g (n + 1))
step g zero = 0
steps (suc-le-suc h) = suc (steps h)
steps zero-le = zero
tagged = (5, given Secret secret)
Tagged = ℕ × (0 ≤ 0)
the_long_way (suc n) = the_long_way n
the_long_way zero = zero-le
through : ℕ
through = depth (bound 3)
tick : Counter → Counter
tick c = record { at = c.at + 1 }
twice (suc k) = ((twice k).0 + (twice k).0, at_least_zero ((twice k).0 + (twice k).0))
twice (suc n) = n * 2 + 2
twice : ℕ → (n : ℕ) × (0 ≤ n)
twice zero = (1, zero-le)
twice zero = 0
unfoldable pub from Inner use handed
unfoldable pub handed : ℕ
unfoldable pub passed : ℕ
unfolded : ℕ × (p : 1 ≤ 1) × Path ℕ (steps p) 1
unfolded = (0, on_a_line.0, on_a_line.1)
unfolding Bounded
unfolding handed
unfolding more
unfolding one
unfolding open_same same
unfolding passed
unfolding product
unfolding Tagged
unfolding Tagged
unfolding Tagged
use std::path::PathBuf;
use std::process::{Command, Output};
waits : ℕ → ℕ
waits n = elim (bound n) as (λ _ _ _. ℕ) [ zero-le ↦ 0 | suc-le-suc h ↦ 1 ]
with_a_secret = given Secret secret
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
◌≡◌ a b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]
