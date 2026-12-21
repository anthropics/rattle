






























                        "{entry}"
                        "{owner} does not show {entry}"
                        hash.len() == 64 && hash.bytes().all(|b| b.is_ascii_hexdigit()),
                        list(&of(&lines, owner)["shows"]).contains(&as_shown),
                    "{}.{}",
                    && l.contains("unchanged since it was last checked")
                    );
                    );
                    .as_object()
                    .expect("an object")
                    .keys()
                    .map(String::as_str))
                    a["name"].as_str().expect("a name")
                    as_shown.as_object_mut().expect("an object").remove("owner");
                    assert!(
                    assert!(
                    entry.get("hash").is_some_and(|h| !h.is_null()),
                    entry["owner"].as_str(),
                    held += 1;
                    l["module"].as_str().expect("a name"),
                    let mut as_shown = entry.clone();
                    shown,
                "{said}"
                "{said}"
                "{word}: the object has no `{key}`"
                && said.lines().count() == 1,
                &line["written_by_this_build"],
                &own["written_by_this_build"]
                )
                ) {
                .and_then(Value::as_array_mut)
                .as_str()
                .collect();
                .collect::<Vec<_>>()
                .collect::<Vec<_>>()
                .expect("a header line")
                .expect("a list")
                .expect("a word");
                .expect("all of them")
                .expect("words")
                .filter(|k| *k != "owner")
                .find(|(kind, _)| *kind == word)
                .flatten()
                .get_mut(key)
                .into(),
                .into_iter()
                .into_iter()
                .iter()
                .len()
                .map(|n| (n["span"]["bytes"].clone(), n["message"].clone()))
                .map(|s| s["bytes"].clone())
                .next()
                .parsed_reads(&bytes)
                .split(|&b| b == b' ')
                .starts_with(says),
                .strip_prefix(b"--@ ")
                .unwrap_or_else(|| panic!("LINE_KEYS has no `{word}`"));
                // (a read with an owner and a hash: the owner's file shows the same)
                assert!(words.contains(&kind), "{entry}");
                assert_eq!(entry.get("owner").is_some(), !shown, "{entry}");
                assert_eq!(keys, entry_keys(kind, shown), "{entry}");
                d["report"] = Value::Null;
                format!(
                if let (Some(owner), false, true) = (
                if let Some(hash) = entry.get("hash").and_then(Value::as_str) {
                json!(common::num_before(said, " declaration(s) admitted")),
                json!(common::num_before(said, " kernel item(s)")),
                keys(v, out);
                l.trim_start_matches("./").starts_with(&file)
                let _ = std::fs::remove_file(p.0.join("cache").join(record));
                let keys: Vec<&str> = (entry
                let kind = entry["kind"].as_str().expect("a kind");
                line.get(*key).is_some(),
                line["declarations"],
                line["items"],
                met.insert((kind.to_string(), shown));
                None => continue,
                out.insert(k.clone());
                serde_json::from_str(line).unwrap_or_else(|e| panic!("no JSON ({e}): {line}"))
                Some(own) => format!("src/{own}.antt: "),
                }
                }
            "-j {jobs}"
            "-j {jobs}"
            "-j {jobs}"
            "a-header-s-byte",
            "a-line-that-antt-does-not-know",
            "a-read-s-byte",
            "a-shown-entry-s-byte",
            "an-item-s-byte",
            "another-format",
            "antt",
            "cut-short",
            "damaged: the file no longer matches its digest line".into(),
            "damaged: the file no longer matches its digest line".into(),
            "damaged: the file no longer matches its digest line".into(),
            "damaged: the header announces a body of".into(),
            "damaged: the list of what the module shows is not the one under its content hash"
            "empty",
            "file",
            "format",
            "kernel",
            "kernel_parts",
            "kind",
            "no entry of the kind {kind:?}: {met:?}"
            "no-checked-file",
            "not an antt checked artifact".into(),
            "not an antt checked artifact".into(),
            "source",
            "src-{}.bid-{}",
            "the page does not list `{word}`"
            "the page does not name `{key}`"
            "the page's table has no row | `--@ {kind}` | `{key}`"
            "unknown header key novel".into(),
            "why",
            "written_by_this_build"
            "{m}"
            "{m}"
            "{name}"
            "{path}"
            "{path}: {}",
            "{said}"
            &["answer", "kind", "name"]
            &nat["axioms"],
            &nat["holes"],
            &nat["imports"],
            &nat["notes"]
            &other["kernel_parts"]["bid"]
            &other["written_by_this_build"],
            (
            ("Axiom", AN_AXIOM),
            ("Covers", COVERS),
            ("Holed", HOLED),
            ("Nat", NAT),
            ("Noted", NOTED),
            ("R", RECORD),
            ("Top", TOP),
            ("Unused", UNUSED),
            ("Uses", USES_NAT),
            ("Wrong", WRONG),
            (&json!(path), &Value::Null),
            (&json!(true), &json!(false))
            (&lines[0]["file"], &lines[0]["format"]),
            (list(notes).iter())
            (many.code, &many.stdout, &many.stderr),
            (one.code, &one.stdout, &one.stderr),
            (said.code, said.stderr.as_str()),
            (Some(0), ""),
            ),
            );
            );
            );
            *interface = Value::Null;
            .args(&args)
            .args(args)
            .as_str()
            .as_str()
            .as_str()
            .collect()
            .collect();
            .collect();
            .collect::<Vec<_>>(),
            .collect::<Vec<_>>(),
            .current_dir(&p.0)
            .current_dir(&self.0)
            .env("ANTT_CACHE_DIR", self.0.join("cache"))
            .expect("a folder")
            .expect("a header")
            .expect("an object");
            .expect("antt runs");
            .expect("antt runs");
            .expect("the line");
            .expect("words")
            .expect("words")
            .filter(|d| !list(&d["notes"]).is_empty())
            .filter(|l| !l.is_empty())
            .find(|l| l.starts_with(start.as_bytes()))
            .iter()
            .iter()
            .iter()
            .iter()
            .join(format!("antt-print-json-{tag}-{}", std::process::id()));
            .json(&bytes)
            .map(|d| (d["name"].clone(), told(&d["notes"])))
            .map(|d| (d["name"].clone(), told(&d["notes"])))
            .map(|d| list(&d["goals"]).len())
            .map(|i| &i["module"])
            .map(|line| {
            .map(|w| (&w["module"], &w["by"]))
            .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
            .output()
            .spawn()
            .split(|&b| b == b'\n')
            .starts_with("cache/deep/aaa"),
            .starts_with("cannot list this folder: "),
            .starts_with("this pattern binds a variable spelled like a constructor"),
            .stderr(std::process::Stdio::piped())
            .stdout(out)
            .sum();
            _ => {}
            assert!(
            assert_eq!(
            assert_eq!(
            b"pub data T : Type 0 where\n".to_vec(),
            bytes(list(&line["unused_use"]).iter().collect()),
            bytes(list(&m["unused_use"]).iter().collect()),
            bytes[..bytes.len() - 3].to_vec(),
            code: out.status.code(),
            common::write(dir.join(format!("src/{file}.antt")), text).expect("a file");
            counted += 1;
            edited(&bytes, "--@ module ", "--@ novel x\n--@ module "),
            files.iter().map(|f| json!(f)).collect::<Vec<_>>(),
            flipped(bytes.len() - 1),
            flipped(first.len() + 12),
            flipped(section("header") + 1),
            flipped(section("header") + section("items") + section("shows") - 1),
            for d in line
            for entry in list(&line[key]) {
            format!("antt: forged/{name}.oantt: {why}\n"),
            format!("format {}, this build reads {FORMAT}", FORMAT - 1),
            given,
            header
            header.parsed_shows(&bytes).expect("a list").len()
            if !records_stay {
            json!(FORMAT - 1),
            json!({"declarations": list(&line["holes"]).len(), "goals": goals}),
            kinds_met.insert(word.to_string());
            let (_, key) = LINE_KEYS
            let file = match name.strip_prefix("l.") {
            let name = line["module"].as_str().expect("a name");
            let o = o.as_object_mut().expect("an object");
            let said = check.stderr.lines().find(|l| {
            let said = said.unwrap_or_else(|| panic!("no line of {name}:\n{}", check.stderr));
            let word = std::str::from_utf8(word).expect("a word");
            let word = written
            line["kernel_parts"]["bid"].as_str().expect("bid")
            line["kernel_parts"]["src"].as_str().expect("src"),
            lines[0]
            lines[0]["refused"]
            list(&l["axioms"]).iter().map(|a| {
            list(&line["reads"]).len(),
            list(&line["shows"]).len(),
            list(&noted[0]["notes"]).len()
            list(noted).len(),
            m["holes"],
            met.contains(&(kind.0.to_string(), kind.1)),
            noted[0]["name"].as_str(),
            o.retain(|k, _| !["antt", "file", "written_by_this_build"].contains(&k.as_str()));
            older,
            out.status.code(),
            place(UNUSED, ", zero", "zero")
            place(UNUSED, "use ℕ,", "ℕ"),
            said.starts_with("antt: the print could not be written to standard output: ")
            said.stderr,
            Scope | Iface | Body | ConShared | NameTaken | ModuleNamed | Standing | Brought
            section.contains(&format!("`{key}`")),
            section.contains(&format!("`{word}`")),
            section.contains(&format!("| `--@ {kind}` | `{key}`")),
            spans
            std::fs::read(p.0.join(line["file"].as_str().expect("a file"))).expect("a file");
            std::fs::read(p.0.join(line["file"].as_str().expect("a file"))).expect("a file");
            std::fs::read(p.0.join(line["file"].as_str().expect("a file"))).expect("a file");
            stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
            stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
            String::from_utf8_lossy(&out.stderr).into_owned(),
            this.clone(),
            this.clone(),
            this.clone(),
            this.clone(),
            this.clone(),
            this.clone(),
            Value::Array(a) => a.iter().for_each(|v| keys(v, out)),
            Value::Null,
            Value::Null,
            Value::Object(o) => o.iter().for_each(|(k, v)| {
            Vec::new(),
            {
            | HeaderBrings | Named | RestsOn | Instances | BeginsAPath | Entails => {}
            }
            }
            }
            })
            })
            }),
            });
            };
        "", ".Axiom", ".Covers", ".Holed", ".Nat", ".Noted", ".R", ".Top", ".Unused", ".Uses",
        ".Wrong",
        "/../../docs/tooling.md"
        "another-build",
        "{holed}"
        "{noted}"
        "{noted}"
        "{refused}"
        "{}",
        "{}",
        "{}",
        &bytes[first.len()..],
        &edited(&bytes, &format!(".bid-{bid}"), ".bid-0123456789abcdef"),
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
        ("bare", "this folder holds no .oantt file"),
        ("body", true),
        ("con-shared", _) => &["constructor", "hash", "kind", "sort"],
        ("con-shared", true),
        ("interface", true),
        ("name-taken" | "module-named" | "header-brings" | "begins-a-path", _) => {
        ("named", _) => &["hash", "kind", "spelling", "view"],
        ("named", false),
        ("named", true),
        ("nowhere.oantt", "cannot read it: "),
        ("rests-on", false),
        ("rests-on", true),
        ("scope", false),
        ("scope", true),
        ("standing", false) => &["kind", "names"],
        ("standing", true) => &["kind", "names", "place"],
        ("standing", true),
        (&json!("cache/l.Nat.oantt"), &json!("l.Nat"))
        (&json!("module"), &json!("l"), &json!(1))
        (&json!([]), &json!([]), &json!([]), &json!([]))
        (&json!(false), &json!("0123456789abcdef"))
        (&line["shows"], &line["reads"], &line["items_sha256"])
        (&lines[11]["file"], &lines[11]["module"]),
        (&nat["kind"], &nat["library"], &nat["declarations"]),
        (&other["shows"], &other["reads"], &other["items_sha256"]),
        (holed[0]["name"].as_str(), list(holed).len()),
        (said, lines[0].clone())
        (said.code, &refused["kind"], &refused["format"]),
        (said.code, said.stderr.as_str()),
        (self.stdout.lines())
        (Some("h"), 1),
        (Some("p"), 1, 1),
        (Some(0), ""),
        (Some(2), &json!("record-pack"), &Value::Null),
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
        );
        );
        );
        .antt(&["print", "--json", "cache", PACK, "nowhere.oantt"])
        .args(["-c", nest])
        .chain(antt_elab::report::NoteKind::ALL.iter().map(|k| k.key()))
        .collect();
        .collect();
        .collect();
        .collect();
        .collect();
        .current_dir(&p.0)
        .expect("the mark");
        .expect("the section");
        .filter(|l| l.get("refused").is_some())
        .filter(|l| l.get("refused").is_some())
        .find(|l| l["file"] == "cache/l.Wrong.oantt")
        .flat_map(|l| {
        .iter()
        .iter()
        .iter()
        .iter()
        .iter()
        .lines();
        .map(|k| if k % 3 == 0 { &nat[..] } else { &uses[..] })
        .map(|k| k.word())
        .map(|l| &l["file"])
        .map(|l| l["file"].as_str().expect("a file"))
        .map_or(section, |(section, _)| section);
        .split_once("**`antt print --json")
        .split_once("\n## ")
        .status())
        // (`Wrong` is refused, and gets a mark in place of a file)
        // (handed on as the file has them: their inside is no promise)
        // (the digest does not cover the list of what is shown: the content hash does)
        // (the pipe's reading end, if there is one, is closed at once)
        [
        [&json!("l.Nat")]
        [(&json!("l.Nat"), &json!("name"))]
        [json!(p.file("Nat")), json!("bare"), json!(p.file("Uses"))]
        ]
        ] {
        ])
        _ => &["hash", "kind", "name"],
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(why.contains(&says), "{name}: {why}");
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
        assert_eq!((said.code, lines.len()), (Some(2), 1), "{path}");
        assert_eq!(by_the_run, by_the_file, "{m}");
        assert_eq!(code, Some(2), "{said}");
        assert_eq!(counted, 9, "{}", check.stderr);
        assert_eq!(filled.code, Some(1), "{}", filled.stderr);
        assert_eq!(keys, ["file", "format", "refused"], "{name}");
        assert_eq!(line, own);
        assert_eq!(line["antt"]["kernel_build"], json!(stamp), "{line}");
        assert_eq!(line["format"], json!(FORMAT), "{line}");
        assert_eq!(line["kernel_parts"]["format"], json!(FORMAT), "{line}");
        assert_eq!(line["written_by_this_build"], json!(true), "{line}");
        assert_eq!(lines.len(), 1, "{name}: {}", said.stdout);
        assert_eq!(lines[0]["file"], json!(file), "{name}");
        assert_eq!(m["origin"], json!("loaded from the cache"), "{m}");
        assert_eq!(refused["format"], format, "{name}");
        assert_eq!(said.code, Some(2), "{name}");
        BeginsAPath,
        Body,
        Brought,
        bytes
        bytes.len()
        bytes[at] ^= 1;
        common::write(dir.join("antt-project.json"), project).expect("a file");
        ConShared,
        drop(child.stdout.take());
        Entails,
        env!("CARGO_MANIFEST_DIR"),
        files,
        for (file, text) in [
        for (key, shown) in [("shows", true), ("reads", false)] {
        for key in ["holes", "axioms"] {
        for line in lines.iter().filter(|l| l["kind"] == "module") {
        for o in [&mut line, &mut own] {
        for record in ["judged", "judged-with-holes"] {
        for written in bytes[..header.body_start]
        format!("--@ antt-checked {}\n", FORMAT - 1).as_bytes(),
        format!("cache/l.{name}.oantt")
        HeaderBrings,
        holed[0]["goals"],
        if let Some(interface) = line.get_mut("interface") {
        Iface,
        Instances,
        json!("variable-like-a-constructor")
        json!([
        json!([{"kind": "CoveredName", "span": place(COVERS, "use R", "R"), "spelling": "R", "module": "l.R", "names": ["f"]}])
        json!([{"name": "a", "kind": "definition", "span": place(AN_AXIOM, "pub a :", "a"), "report": axiom_as_written}])
        json!([{"name": null, "span": place(HOLED, "= ?", "?")}])
        json!(antt_elab::artifact::sha256(NAT.as_bytes()))
        keys(line, &mut met);
        keys,
        let (bytes, start) = (p.bytes(name), format!("--@ {line} "));
        let (code, said) = run(full.into());
        let (said, refused) = p.forged(name, &forged);
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&self.0);
        let by_the_file: Vec<_> = list(&line["notes"])
        let by_the_run: Vec<_> = (list(&m["declaration_reports"]).iter())
        let bytes =
        let bytes =
        let bytes =
        let bytes = |spans: Vec<&Value>| {
        let check = p.antt(&["check", "--allow-holes", "-j", "1", "."]);
        let dir = option_env!("CARGO_TARGET_TMPDIR")
        let file = format!("forged/{name}.oantt");
        let filled = p.antt(&["check", "--allow-holes", "-j", "1", "."]);
        let found = lines
        let given: Vec<Value> = said.lines().iter().map(|l| l["file"].clone()).collect();
        let goals: usize = list(&line["holes"])
        let header = Header::parse(&bytes).expect("a header");
        let header = Header::parse(&bytes).expect("a header");
        let keys: Vec<&String> = refused.as_object().expect("an object").keys().collect();
        let line = of(&lines, m["name"].as_str().expect("a name"));
        let lines = said.lines();
        let lines = said.lines();
        let many = at(jobs);
        let mut bytes = bytes.clone();
        let mut child = Command::new(common::antt_program())
        let mut counted = 0;
        let mut lines = bytes.split(|&b| b == b'\n');
        let mut own = Header::parse(&bytes)
        let out = child.wait_with_output().expect("antt ends");
        let out = Command::new(common::antt_program())
        let p = Project(dir);
        let project = r#"{"name": "l", "axioms": ["l.Axiom.a"]}"#;
        let said = p.antt(&["print", "--json", path]);
        let said = p.antt(&[&["print", "--json", "-j", jobs][..], &files[..]].concat());
        let said = self.antt(&["print", "--json", &file]);
        let stamp = format!(
        let told = |notes: &Value| {
        let why = refused["refused"].as_str().expect("words");
        list(&uses["imports"])
        list(&uses["walked"])
        loaded += 1;
        match kind {
        match v {
        ModuleNamed,
        Named,
        NameTaken,
        nat["source"],
        noted[0]["notes"][0]["kind"],
        noted[0]["notes"][0]["message"]
        noted[0]["notes"][0]["span"],
        of(&lines, "l.Axiom")["axioms"],
        of(&lines, "l.Covers")["header_warnings"],
        of(&lines, "l.Unused")["unused_use"],
        p
        place(NOTED, "suc zero ↦", "zero")
        refused[0]["file"]
        refused[0]["refused"]
        RestsOn,
        Said {
        said.stderr
        said.stderr
        said.stdout
        Scope,
        section("header") + section("items") + section("shows") + section("reads"),
        serde_json::from_slice(&found[start.len()..]).expect("JSON")
        Standing,
        std::fs::create_dir_all(dir.join("src")).expect("a directory");
        std::fs::create_dir_all(self.0.join("forged")).expect("a folder");
        std::fs::read(self.0.join(self.file(name))).expect("a cached file")
        std::fs::write(self.0.join(&file), bytes).expect("a file");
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
        })
        };
        };
    "abbrev wrong : Type 0\nwrong = Type 0\n\nprobed : Type 1\nprobed = {! Type 0 !}\n";
    #[track_caller]
    (lines.iter().find(|l| l["module"] == module)).unwrap_or_else(|| panic!("no line of {module}"))
    ))
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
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
    .expect("python3 runs");
    .expect("the page");
    .map(|m| format!("cache/l{m}.oantt"))
    .to_vec();
    // (A check of the folder: each module that it takes from the cache has a line with the two numbers. Twice: first each module stands as judged, and the numbers are those of its line in the
    // (a place is a range of the module's own text)
    // (beside what is read of it, each report of the holes line and the axioms line is given as the file has it)
    // (each step goes down by a short relative name, which the system takes at any depth)
    // (in the folder the pack is passed over; named itself it is refused for what it is)
    // (PREMISE. Not met in these files: part, over-parts, unowned, stands, written, passes, handles: no text here draws them)
    // (PREMISE: the kinds whose names and hashes are taken apart were met, and reads were held to what is shown)
    // (PREMISE: there is a record pack to pass over, whose name ends as theirs do)
    // (the last number is more than a machine word holds when it is multiplied)
    // (what is refused before any file is read keeps its place too)
    // record; then the records are gone, and each is taken from its file.)
    // the mark
    // the modules
    // what cannot be read at all, and a folder that holds none
    /// The cached file of the module `l.NAME`, as antt is given it.
    /// The lines of standard output, each an object.
    /// Writes `bytes` as `forged/NAME.oantt`, and gives what `antt print --json` says of that file alone.
    ]
    ]
    ] {
    ] {
    ] {
    ];
    all
    args.extend(std::iter::repeat_n(&nat[..], 3000));
    assert!(
    assert!(
    assert!(
    assert!(!mark["why"].as_str().expect("why").is_empty());
    assert!(axiom_as_written.is_object());
    assert!(held > 10, "{held}");
    assert!(kinds_met.len() >= 27, "{kinds_met:?}");
    assert!(made.success());
    assert!(met.len() > 60, "{met:?}");
    assert!(p.0.join(PACK).is_file() && PACK.ends_with(".oantt"));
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
    assert_eq!((one.code, lines.len()), (Some(2), 13), "{}", one.stdout);
    assert_eq!((said.code, lines.len()), (Some(2), 12), "{}", said.stderr);
    assert_eq!((said.code, said.stderr.as_str()), (Some(0), ""));
    assert_eq!(axioms, ["l.Axiom.a"]);
    assert_eq!(files, expected);
    assert_eq!(holed[0]["report"], as_written("Holed", "holes")[0]);
    assert_eq!(lines[12]["kind"], json!("record-pack"), "{}", lines[12]);
    assert_eq!(loaded, 6, "{report}");
    assert_eq!(mark["kind"], json!("source-only"));
    assert_eq!(of(&lines, "l.Nat"), &whole[0]);
    assert_eq!(of(&lines, "l.Nat")["header_warnings"], json!([]));
    assert_eq!(refused, [&json!("cache/l.Noted.oantt"), &json!(PACK)]);
    assert_eq!(refused.len(), 1, "{}", said.stderr);
    assert_eq!(report["axioms_reached"], json!(axioms));
    assert_eq!(run(std::process::Stdio::piped()), (Some(0), String::new()));
    assert_eq!(uses["imports_written"], json!(["l.Nat"]));
    code: Option<i32>,
    damaged[last] ^= 1;
    expected.sort();
    fn antt(&self, args: &[&str]) -> Said {
    fn bytes(&self, name: &str) -> Vec<u8> {
    fn drop(&mut self) {
    fn file(&self, name: &str) -> String {
    fn forged(&self, name: &str, bytes: &[u8]) -> (Said, Value) {
    fn keys(v: &Value, out: &mut std::collections::BTreeSet<String>) {
    fn lines(&self) -> Vec<Value> {
    fn new(tag: &str) -> Project {
    for (kind, key) in LINE_KEYS {
    for (name, forged, format, says) in [
    for (path, says) in [
    for jobs in ["1", "2", "5", "576460752303423488"] {
    for jobs in ["2", "7", "64"] {
    for key in met {
    for kind in &all {
    for kind in [
    for line in &lines {
    for line in &mut lines {
    for line in lines.iter().filter(|l| l.get("refused").is_none()) {
    for line in lines.iter().filter(|l| l["kind"] == "module") {
    for m in list(&report["modules"]) {
    for mut line in lines {
    for records_stay in [true, false] {
    for word in read_kinds()
    if let Ok(full) = std::fs::OpenOptions::new().write(true).open("/dev/full") {
    json!({"bytes": [at, at + word.len()]})
    let (_, section) = page
    let (mut met, mut held) = (std::collections::BTreeSet::new(), 0);
    let (nat, uses) = (p.file("Nat"), p.file("Uses"));
    let (said, other) = p.forged(
    let (said, refused) = p.forged("a-record-pack", &pack);
    let all = vec![
    let as_written = |name: &str, line: &str| -> Value {
    let at = (bytes.windows(from.len())).position(|w| w == from.as_bytes());
    let at = at.unwrap_or_else(|| panic!("the file has no {from:?}"));
    let at = text.find(around).expect("it stands there") + around.find(word).expect("the word");
    let at = |jobs: &str| p.antt(&["print", "--json", "-j", jobs, "cache", &p.file("Nat"), PACK]);
    let axiom_as_written = as_written("Axiom", "axioms")[0].clone();
    let axioms: Vec<String> = (lines.iter().filter(|l| l["kind"] == "module"))
    let bid = line["kernel_parts"]["bid"].as_str().expect("bid");
    let bytes = p.bytes("Uses");
    let bytes = p.bytes("Uses");
    let edited = [&bytes[..at], to.as_bytes(), &bytes[at + from.len()..]].concat();
    let files: Vec<&str> = (0..200)
    let files: Vec<&str> = lines
    let files: Vec<Value> = said.lines().iter().map(|l| l["file"].clone()).collect();
    let first = format!("--@ antt-checked {FORMAT}\n");
    let flipped = |at: usize| {
    let holed = &of(&lines, "l.Holed")["holes"];
    let keys: Vec<&String> = mark.as_object().expect("an object").keys().collect();
    let last = damaged.len() - 1;
    let line = &p.antt(&["print", "--json", &p.file("Uses")]).lines()[0];
    let line = &p.antt(&["print", "--json", &p.file("Uses")]).lines()[0];
    let lines = one.lines();
    let lines = p.antt(&["print", "--json", "cache"]).lines();
    let lines = p.antt(&["print", "--json", "cache"]).lines();
    let lines = p.antt(&["print", "--json", "cache"]).lines();
    let lines = said.lines();
    let lines = said.lines();
    let made = (Command::new(common::python3())
    let mark = lines
    let mut args = vec!["print", "--json", "-j", "2"];
    let mut damaged = p.bytes("Noted");
    let mut expected: Vec<String> = [
    let mut kinds_met = std::collections::BTreeSet::new();
    let mut lines = p
    let mut loaded = 0;
    let mut met = std::collections::BTreeSet::new();
    let nat = of(&lines, "l.Nat");
    let nat = p.file("Nat");
    let nest = "import os\nos.chdir('cache'); os.mkdir('deep'); os.chdir('deep')\nfor _ in range(25):\n    os.mkdir('a' * 200); os.chdir('a' * 200)\n";
    let noted = &of(&lines, "l.Noted")["notes"];
    let older = [
    let one = at("1");
    let p = Project::new("build");
    let p = Project::new("deep");
    let p = Project::new("folder");
    let p = Project::new("goes-on");
    let p = Project::new("gone");
    let p = Project::new("host");
    let p = Project::new("lists");
    let p = Project::new("loader");
    let p = Project::new("many");
    let p = Project::new("page");
    let p = Project::new("refused");
    let pack = std::fs::read(p.0.join(PACK)).expect("a record pack");
    let page = std::fs::read_to_string(concat!(
    let refused: Vec<&Value> = lines
    let refused: Vec<&Value> = lines
    let report = p.antt(&["report", "--allow-holes", "src/Top.antt"]);
    let report: Value = serde_json::from_str(&report.stdout).expect("JSON");
    let run = |out: std::process::Stdio| {
    let said = p.antt(&["print", "--json", "cache"]);
    let said = p.antt(&["print", "--json", "cache"]);
    let said = p.antt(&["print", "--json", &p.file("Nat"), "bare", &p.file("Uses")]);
    let section = section
    let section = |name: &str| line["sections"][name].as_u64().expect("a number") as usize;
    let this = json!(FORMAT);
    let uses = of(&lines, "l.Uses");
    let whole = p.antt(&["print", "--json", &p.file("Nat")]).lines();
    let words: Vec<&str> = read_kinds().iter().map(|k| k.word()).collect();
    match (kind, shown) {
    resealed(&edited).expect("a file with a body")
    std::fs::create_dir_all(p.0.join("bare")).expect("a folder");
    std::fs::create_dir_all(p.0.join("bare")).expect("a folder");
    std::fs::write(p.0.join(p.file("Noted")), damaged).expect("a file");
    stderr: String,
    stdout: String,
    use antt_elab::records::ReadKind::*;
    v.as_array().unwrap_or_else(|| panic!("no list: {v}"))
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
#[track_caller]
#[track_caller]
#[track_caller]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `antt print --json`: modules' checked files as JSON, one line for each (docs/tooling.md, "A checked file as JSON"). The lines are held
//! others are still given.
//! to the page that names the keys. And a file of another format, a damaged one and what is no checked file are refused, each in its own line, while the
//! to what is EXPECTED of the texts, to what a run that LOADS the files says of them, to `artifact::Header::json`, which is the same object for a host, and
/// (neither leaf is used)
/// (the header gives `R` both to the record and to its module, and the record's member `f` covers the module's `f`: a warning on the header)
/// (with a probe, for which a module has no checked file, not even in part)
/// `from` replaced by `to` in the header of `bytes`, and the file sealed again, as whoever can write the cache directory can.
/// `zero` is imported as `z0` alone, so the nested `zero` binds a variable: a warning, which the file keeps as a note.
/// A folder below the one that was named, which cannot be listed, costs what lies in it and no other file: it has a refused line at its place. (It is nested so deep that its
/// A folder gives a line for each checked file in it, by path, and none for a record pack. Each says of its module what the texts lead one to expect.
/// A project in a folder of its own, removed on drop, with a cache that a check has filled.
/// A reader that goes away has what it wanted: no panic and no failure. Where standard output cannot be written for another reason, that is said in one
/// A record pack that the check leaves in the cache, in a folder of their own.
/// another build than the antt that wrote the files, and reads them all the same: it says so, and nothing else differs.
/// Each refusal: nothing of the file is given but what tells the reasons apart, the words are on standard error too, and the status is 2.
/// Every kind of read, by a match that stops compiling when one comes.
/// imports them all, the numbers of declarations and of kernel items by `antt check` of the folder.
/// It refuses by the format's number and by damage alone. A file that another build of this format wrote is read.
/// line, with exit status 2.
/// More files than are worked at a time, at each number of threads: each has its line. (So many are named by naming one file again and again.)
/// names every key that an object has, at any depth but inside `interface`, and lists the closed words.
/// Nothing of a header is left out: each kind of line in a file that antt wrote has its row in `LINE_KEYS`, and the row's key is in the object. The page has the table,
/// One damaged file does not cost the others: each file has its line, in the order given, whatever `-j` is.
/// owner's file shows.
/// path is longer than the system takes. The tests run as root on some machines, for whom no folder is closed.)
/// The keys of an entry of `shows` or `reads`, by its kind (`owner` apart, which every read has).
/// The line is `Header::json`'s object, with which antt printed it and the file's name: so a host that links antt-elab gives the same. This test's own process is
/// The place of `word` in `around`, which stands in `text`.
/// The two lists: each entry has its kind's keys, they are as many as the file states, and an entry that a reader's file holds against its owner is the entry that the
/// What a run that takes the files says of their modules is what the lines say: the notes, the unused leaves, the holes and the axioms by `antt report` of a file that
const AN_AXIOM: &str = "from l.Nat use ℕ\n\naxiom pub a : ℕ\n";
const COVERS: &str = "use l.R\nfrom l.R use R\n\npub t : R → R.U\nt = R.f\n";
const HOLED: &str = "from l.Nat use ℕ\n\nabbrev pub h : ℕ\nh = ?\n";
const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n";
const NOTED: &str = "from l.Nat use ℕ, suc\nfrom l.Nat use zero as z0\n\nabbrev pub p : ℕ → ℕ\np = elim [ z0 ↦ z0 | suc zero ↦ z0 ]\n";
const PACK: &str = "cache/records/l.Uses.decls.oantt";
const RECORD: &str = "pub data U : Type 0 where\n  u : U\n\npub record R : Type 0 where\n  pub f : U\n\npub f : Type 1\nf = Type 0\n";
const TOP: &str = "from l.Uses use z\nfrom l.Noted use p\nfrom l.Holed use h\nfrom l.Axiom use a\nfrom l.Unused use t\nfrom l.Nat use ℕ\n\nabbrev pub top : ℕ\ntop = p z\n";
const UNUSED: &str = "from l.Nat use ℕ, zero\n\nabbrev pub t : Type 1\nt = Type 0\n";
const USES_NAT: &str = "from l.Nat use ℕ, zero\n\nabbrev pub z : ℕ\nz = zero\n";
const WRONG: &str =
fn a_file_of_another_build_is_read() {
fn a_folder_gives_a_line_for_each_checked_file() {
fn a_host_gets_the_same_object_from_the_public_method() {
fn a_reader_that_goes_away_is_no_failure() {
fn a_subfolder_that_cannot_be_listed_costs_no_other_file() {
fn edited(bytes: &[u8], from: &str, to: &str) -> Vec<u8> {
fn entry_keys(kind: &str, shown: bool) -> &'static [&'static str] {
fn every_file_has_its_line_however_many_there_are() {
fn list(v: &Value) -> &Vec<Value> {
fn of<'l>(lines: &'l [Value], module: &str) -> &'l Value {
fn place(text: &str, around: &str, word: &str) -> Value {
fn read_kinds() -> Vec<antt_elab::records::ReadKind> {
fn the_files_the_table_and_the_page_agree() {
fn the_lines_say_what_a_run_that_loads_the_files_says() {
fn the_run_goes_on_past_a_refused_file() {
fn what_is_refused_and_how_it_is_told() {
fn what_is_shown_and_what_was_read() {
impl Drop for Project {
impl Project {
impl Said {
mod common;
struct Project(std::path::PathBuf);
struct Said {
use antt_elab::artifact::{FORMAT, Header, LINE_KEYS, resealed};
use serde_json::{Value, json};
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
