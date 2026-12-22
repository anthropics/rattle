












































                        .expect("a folder");
                    "{key}: {shown}"
                    "{shown}"
                    doc["sums"][key],
                    json!(common::num_before(counts, needle)),
                    json!(reached.len()),
                    l["name"].as_str().expect("a name"),
                    l["not_checked"].clone(),
                    let path = self.0.join(&file[1..]);
                    library["sums"]["dependencies"]["modules"],
                    std::fs::create_dir_all(path.parent().expect("in the folder"))
                    std::fs::write(path, text).expect("a file")
                "came",
                "checked_file",
                "counts",
                "elaboration": steps(&|s| &s["largest_task"]["elaboration"]).into_iter().max().unwrap_or(0),
                "file",
                "kernel": steps(&|s| &s["largest_task"]["kernel"]).into_iter().max().unwrap_or(0),
                "kernel_items",
                "leads_to",
                "library",
                "opened",
                "steps",
                "{file}"
                "{file}: {led}"
                (
                ("+odd/Folder.antt/", ""),
                ("l", Value::Null),
                ("last", json!("not-reached")),
                ("last/A.antt", NAT),
                ("odd", json!("not-listed")),
                ("odd/A.antt", NAT),
                ("src/A.antt", LAYOUT_ERROR),
                ("src/A.antt", NAT),
                ("src/B.antt", USES_A),
                ("src/C.antt", NAT),
                )
                );
                );
                .chain(reached.iter().map(|m| (m, false)))
                .collect()
                .iter()
                .iter()
                .map(|d| of(&d["steps"]).as_u64().expect("a number"))
                .map(|m| (m, true))
                assert!(names.contains(&m.as_str().expect("a name")), "{m}: {shown}");
                assert_eq!(
                assert_eq!(
                assert_eq!(*of == library["name"], is_own, "{m}: {shown}");
                assert_eq!(library["sums"]["modules"], json!(own.len()), "{shown}");
                continue;
                d["kind"] != "none" && statuses.contains(&d["status"].as_str().expect("a status"))
                global["kernel"]["con"] = 7.into();
                let of = &module(&doc, m.as_str().expect("a name"))["library"];
                line.admitted,
                line.deps,
                line.deps_loaded
                line.loaded,
                line.modules,
                line.rejected,
                list(&library["own_modules"]),
                list(&library["reached_modules"]),
                list(&own["modules"]).iter().any(|i| i["name"] == *led),
                None => {
                note.remove("kind");
                Some(folder) => std::fs::create_dir_all(self.0.join(folder)).expect("a folder"),
                std::fs::remove_file(file.path()).expect("removed");
                sums["admitted"],
                sums["dependencies"]["loaded"]
                sums["dependencies"]["modules"],
                sums["modules"],
                sums["modules_loaded"],
                sums["not_admitted"],
                without(&more, &as_a_files_report_tells(told)),
                without(&more, import),
                }
            "\nabbrev g{d} : ℕ → ℕ → ℕ\ng{d} zero y{d} = y{d}\ng{d} (suc n{d}) z{d} = z{d}\n"
            "admitted": count(&["admitted"]),
            "admitted_by_signature": decls.iter().filter(|d| d["status"] == "has-holes" && d["assumed"] == true).count(),
            "app/Guest.antt",
            "app/Line.antt",
            "app/Main.antt",
            "app/Stops.antt",
            "axioms": count(&["axiom"]),
            "base/A.antt",
            "elaboration": steps(&|s| &s["elaboration"]).iter().sum::<u64>(),
            "errors_outside": decls.iter().filter(|d| d["kind"] == "none").count(),
            "from base.A use syntax ⟦◌⟧\n\nx : Type 1\nx = ⟦ y ⟧\n",
            "from base.A use ℕ, h\n\nabbrev pub x : ℕ\nx = h\n",
            "from l.A use ℕ, suc\nfrom l.A use zero as z0\n\nabbrev pub p : ℕ → ℕ\np = elim [ z0 ↦ z0 | suc zero ↦ z0 ]\n",
            "from l.A use ℕ, wrong\n\nabbrev pub x : ℕ\nx = wrong\n",
            "from l.A use ℕ, zero, suc\n\nabbrev pub one : ℕ\none = suc zero\n",
            "from l.A use ℕ, zero\n\nabbrev pub z : ℕ\nz = zero\n",
            "from l.A use ℕ\n\nabbrev pub b : Type 0\nb = ℕ\n",
            "from l.A use ℕ\nfrom l.X use a\nfrom l.H use h\n\nabbrev pub x : ℕ\nx = a\n\nabbrev pub y : ℕ\ny = h\n",
            "from l.G use p\nfrom l.H use 𝔹\nfrom l.A use ℕ, zero\n\nabbrev pub r : ℕ\nr = p zero\n\nabbrev pub b : Type 0\nb = 𝔹\n",
            "generated": steps(&|s| &s["generated"]).iter().sum::<u64>(),
            "kernel": steps(&|s| &s["kernel"]).iter().sum::<u64>(),
            "largest_task": {
            "mod Line (A : Type 0) where\n\nabbrev B : Type 0\nB = A\n",
            "pub data ℕ : Type 0 where\n  zero : ℕ\n\nabbrev pub h : ℕ\nh = ?\n",
            "pub data ℕ : Type 0 where\n  zero : ℕ\n\nabbrev pub wrong : ℕ\nwrong = Type 0\n",
            "pub data 𝔹 : Type 0 where\n  tt : 𝔹\n  ff : 𝔹\n\nabbrev idle : Type 1\nidle = Type 0\n\npub 𝔹-isSet : IsSet 𝔹\nunfolding idle\n𝔹-isSet = hlevel\n",
            "rejected": count(&["rejected", "skipped"]),
            "src/A.antt",
            "src/B.antt",
            "src/B.antt",
            "src/F.antt",
            "src/G.antt",
            "src/H.antt",
            "src/I.antt",
            "src/Top.antt",
            "src/Z.antt",
            "undetermined": count(&["unsolved"]),
            "use base.Nowhere\n\nabbrev T : Type 1\nT = Type 0\n",
            "with_holes": count(&["has-holes"]),
            "{dir}"
            "{dir}: {}",
            "{file}"
            "{file}"
            "{forms}"
            "{said}"
            "{shown}"
            "{sums}"
            &sums["installed_declarations"],
            &sums["installed_in_modules"]
            &sums["modules_with_errors"],
            &sums["modules_with_only_internal_errors"]
            (" declaration(s) admitted", "admitted"),
            (" module(s)", "modules"),
            (" not,", "not_admitted"),
            ("l.A", "accepted", true),
            ("l.H", "accepted:with-holes", false),
            ("l.X", "accepted:with-axioms", false),
            (&forms["verdict"], &forms["came"]),
            (&json!("accepted"), &json!(came)),
            (&json!(0), &json!(2)),
            (&line["module"], &line["items"], &line["declarations"]),
            (&m["kernel_items"], &m["opened"]),
            (&m["name"], &m["kernel_items"], &m["counts"]["admitted"]),
            (&sums["modules_with_errors"], &sums["modules_at_a_limit"]),
            (&Value::Null, &json!(true)),
            (check.code, &check.stderr),
            (report.code, &report.stderr),
            (report.code, report.stdout.as_str()),
            (Some(2), ""),
            );
            );
            );
            .all(|m| !apart.contains(&m["name"].as_str().expect("a name"))),
            .args(["report", "--no-cache", "."])
            .args(args)
            .as_array()
            .as_str()
            .as_str()
            .as_str()
            .as_str()
            .as_u64()
            .as_u64()
            .collect()
            .collect();
            .collect();
            .collect();
            .collect::<serde_json::Map<_, _>>()
            .current_dir(&p.0)
            .current_dir(&self.0)
            .ends_with("Orphan.antt"),
            .env("ANTT_CACHE_DIR", self.0.join("cache"))
            .expect("a file")
            .expect("antt runs");
            .expect("antt runs");
            .expect("its end");
            .expect("the cache")
            .expect("why")
            .filter(|(k, _)| !keys.contains(&k.as_str()))
            .filter_map(|m| m["kernel_items"].as_u64())
            .find(|l| l.contains(" checked together: "));
            .flatten()
            .into(),
            .is_empty(),
            .is_some_and(|n| n > 0),
            .is_some_and(|n| n > 0),
            .is_some_and(|why| !why.is_empty()),
            .is_some_and(|why| !why.is_empty()),
            .iter()
            .iter()
            .iter()
            .join(format!("antt-report-project-{tag}-{}", std::process::id()));
            .lines()
            .map(Vec::len),
            .map(|(k, v)| (k.clone(), without(keys, v)))
            .map(|l| l.as_str().expect("a name"))
            .map(|l| {
            .map(|m| m["counts"][key].as_u64().expect("a number"))
            .map(|m| m["module"].as_str().expect("a name").to_string())
            .map(|m| m["name"].as_str().expect("a name"))
            .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
            .output()
            .output()
            .position(|&b| b == b'\n')
            .rev()
            .stderr
            .stdout(full)
            .sum()
            .sum()
            .unwrap_or_else(|e| panic!("no JSON ({e}):\n{}\n{}", self.stdout, self.stderr))
            // (counted apart: `modules_at_a_limit_among_dependencies`, below)
            // (every declaration of the library that was asked for is admitted)
            // (its two modules at the limit are counted apart: `modules_at_a_limit`, below)
            ]),
            ]);
            ]);
            ],
            ],
            ];
            args: &["--no-cache", "-j", "1", "--allow-holes", "."],
            args: &["--no-cache", "-j", "1", "--step-limit", "1", "."],
            args: &["--no-cache", "-j", "1", "--step-limit", "1", "app"],
            args: &["--no-cache", "-j", "1", "app"],
            args: PLAIN,
            args: PLAIN,
            args: PLAIN,
            args: PLAIN,
            args: PLAIN,
            args: PLAIN,
            args: PLAIN,
            args: PLAIN,
            args: PLAIN,
            args: PLAIN,
            assert!(
            assert!(m.get("accepted").is_none(), "{path}: {m}");
            assert_eq!(
            assert_eq!(doc["sums"][key], json!(n), "{key}: {shown}");
            assert_eq!(m["elaborated_this_run"], true, "{path}: {m}");
            assert_eq!(m["kernel_checked"], kernel_checked, "{path}: {m}");
            assert_eq!(m["verdict"], verdict, "{path}: {m}");
            assert_eq!(said, given, "{name}: {shown}");
            assert_eq!(sums.is_null(), !library["not_checked"].is_null(), "{shown}");
            code: out.status.code(),
            common::write(path, text).expect("a file");
            decls
            decls.iter().filter(is_one).count()
            files.iter().partition(|(file, _)| file.starts_with('+'));
            files: &[
            files: &[
            files: &[("base/A.antt", NAT), ("app/Main.antt", "use base.A\n")],
            files: &[("base/A.antt", NAT), ("app/Main.antt", USES_BASE)],
            files: &[("base/A.antt", WRONG), ("app/Main.antt", USES_BASE)],
            files: &[("src/A.antt", NAT), ("+src/Orphan.antt", NAT)],
            files: &[("src/A.antt", NAT), ("none/readme.txt", "nothing here")],
            files: &[("src/A.antt", NAT), ("src/B.antt", AN_AXIOM)],
            files: &[("src/A.antt", NAT), ("src/B.antt", HOLED)],
            files: &[("src/A.antt", NAT), ("src/B.antt", HOLED)],
            files: &[("src/A.antt", NAT), ("src/B.antt", USES_A)],
            files: &[("src/A.antt", NAT), ("src/B.antt", USES_A)],
            files: &[("src/A.antt", NAT), ("src/B.antt", WRONG)],
            files: &[("src/A.antt", NAT)],
            for (m, is_own) in own
            for m in own.iter().chain(reached) {
            if !library["sums"].is_null() {
            if !THE_EIGHT.contains(&note["kind"].as_str().expect("every note has its kind")) {
            if file.path().is_file() {
            if global["name"] == "zero" {
            if let Some((_, counts)) = last.and_then(|l| l.split_once(" checked together: ")) {
            if sums.is_null() {
            imports += 1;
            json!({"module": "l.A", "items": loaded}),
            json!({"module": "l.B", "items": 1})
            last.is_none(),
            leads_to.join(" "),
            let (name, sums) = (library["name"].as_str().expect("a name"), &library["sums"]);
            let (own, reached) = (
            let given = json!([
            let is_one = |d: &&Value| {
            let line = common::lib_summary(&check.stderr, name);
            let m = module(&doc, name);
            let more = [
            let note = note.as_object_mut().expect("a note");
            let path = self.0.join(file);
            let said = json!([
            let told = module(&doc, import["name"].as_str().expect("a name"));
            libraries: l(),
            libraries: l(),
            libraries: l(),
            libraries: l(),
            libraries: l(),
            libraries: l(),
            libraries: l(),
            libraries: l(),
            libraries: named(vec![
            libraries: named(vec![("app", Value::Null)]),
            libraries: named(vec![("app", Value::Null)]),
            libraries: named(vec![("base", Value::Null), ("app", Value::Null)]),
            libraries: named(vec![("l", Value::Null), ("none", json!("no-module"))]),
            libraries: named(vec![("l", Value::Null), ("none", json!("no-source-root"))]),
            m["name"].as_str().expect("a name").to_string(),
            match file[1..].strip_suffix('/') {
            note.remove("warning");
            p.antt(&["check", "--no-cache", dir]),
            p.antt(&["report", "--no-cache", dir]),
            p.antt(&with("check", case.args)),
            p.antt(&with("report", case.args)),
            project: APP_OVER_BASE,
            project: APP_OVER_BASE,
            project: APP_OVER_BASE,
            project: ONE_LIBRARY,
            project: ONE_LIBRARY,
            project: ONE_LIBRARY,
            project: ONE_LIBRARY,
            project: ONE_LIBRARY,
            project: ONE_LIBRARY,
            project: ONE_LIBRARY,
            project: r#"{"name": "l", "axioms": ["l.B.a"]}"#,
            project: THREE,
            project: WITH_AN_EMPTY_ONE,
            project: WITH_AN_EMPTY_ONE,
            report.stderr
            said.contains("antt: the report could not be written to standard output: "),
            serde_json::from_str(&p.antt(&["print", "--json", file]).stdout).expect("JSON");
            status: 0,
            status: 0,
            status: 0,
            status: 0,
            status: 1,
            status: 1,
            status: 1,
            status: 1,
            status: 1,
            status: 2,
            status: 2,
            status: 2,
            status: 3,
            status: 3,
            std::fs::create_dir_all(path.parent().expect("in the folder")).expect("a directory");
            stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
            stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
            sums: [1, 2, 0, 0, 0, 0, 0, 0, 0],
            sums: [1, 2, 1, 0, 0, 0, 0, 0, 0],
            sums: [1, 2, 1, 0, 0, 0, 0, 0, 1],
            sums: [1, 2, 1, 0, 0, 0, 0, 0, 1],
            sums: [1, 2, 1, 0, 0, 0, 0, 1, 0],
            sums: [1, 2, 1, 0, 0, 0, 1, 0, 0],
            sums: [1, 3, 0, 2, 0, 0, 0, 0, 0],
            sums: [1, 3, 1, 0, 0, 0, 0, 0, 0],
            sums: [1, 3, 1, 0, 0, 0, 0, 0, 0],
            sums: [1, 3, 1, 1, 1, 0, 0, 0, 0],
            sums: [1, 3, 1, 1, 1, 0, 0, 0, 0],
            sums: [1, 3, 2, 0, 0, 0, 0, 0, 0],
            sums: [1, 4, 1, 0, 2, 2, 0, 0, 0],
            sums: [2, 4, 2, 0, 0, 0, 0, 0, 0],
            tag == "a-library-that-cannot-be-listed",
            tag: "a-file-that-no-mod-line-names",
            tag: "a-hole-under-the-flag",
            tag: "a-hole-without-the-flag",
            tag: "a-layout-error",
            tag: "a-library-that-cannot-be-listed",
            tag: "a-library-with-no-module",
            tag: "a-limit-in-a-dependency",
            tag: "a-rejected-declaration",
            tag: "a-source-root-that-is-not-there",
            tag: "a-step-limit",
            tag: "an-axiom",
            tag: "an-error-in-a-dependency",
            tag: "in-order",
            tag: "two-libraries",
            verdict: "accepted",
            verdict: "accepted",
            verdict: "accepted:with-axioms",
            verdict: "accepted:with-holes",
            verdict: "no-module",
            verdict: "no-module",
            verdict: "no-module",
            verdict: "no-module",
            verdict: "rejected:user",
            verdict: "rejected:user",
            verdict: "rejected:user",
            verdict: "rejected:user",
            verdict: "step-limit",
            verdict: "step-limit",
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
            })
            },
            };
        !module(&edited, "l.B")["checked_file"]["why"]
        !no_modules[0]["why"].as_str().expect("why").is_empty(),
        "+app/App.antt",
        "+base/Far.antt",
        "+base/Lib.antt",
        "+base/Lib.antt",
        "+base/Lib.antt",
        "--arena-nodes",
        "--arena-nodes",
        "--memory-limit",
        "--no-cache",
        "--no-cache",
        "--process-memory",
        "--step-limit",
        "-j",
        ".",
        "1",
        "100000",
        "1GiB",
        "20GiB",
        "65536",
        "7",
        "abbrev wrong : Type 0\nwrong = nowhere l.A.zero\n",
        "accepted:with-axioms",
        "accepted:with-holes",
        "app": [],
        "app.Bytes": null,
        "app.Empty": [],
        "app.Forms": ["R", "r", "ev", "od", "◌⊕◌", "in", "S"],
        "app.Guest": null,
        "app.Line": ["B"],
        "app.Stops": ["T"],
        "app.Unread": null,
        "app.Wrong": ["wrong"],
        "base": [],
        "base.A": ["ℕ", "ℕ.zero", "ℕ.suc"],
        "from base use r\n\ncited : no-such-name\ncited = base.Far.far\n",
        "from base.Near use N, z\n\npub data F : Type 0 where\n  f : F\n\npub far : N\nfar = z\n",
        "from Prim.Native.Nat use ℕ, ◌+◌\n\nabbrev pub s : Id ℕ (2 + 3) 5\ns = refl\n",
        "no-module",
        "pub mod Far\npub mod Near\n\npub r : Type 1\nr = Type 0\n",
        "rejected:user",
        "report",
        "src/A.antt",
        "src/B.antt",
        "src/B.antt",
        "src/C.antt",
        "step-limit",
        "{b}"
        "{b}"
        "{cold}"
        "{cold}"
        "{doc}"
        "{doc}"
        "{doc}"
        "{doc}"
        "{doc}"
        "{doc}"
        "{doc}"
        "{doc}"
        "{doc}"
        "{doc}"
        "{doc}"
        "{doc}"
        "{edited}"
        "{edited}"
        "{edited}"
        "{edited}"
        "{edited}"
        "{idle}"
        "{limits}"
        "{limits}"
        "{limits}"
        "{limits}"
        "{line}"
        "{orphan}"
        "{orphan}"
        "{warm}"
        "{warm}"
        "{warm}"
        "{warm}"
        "{warm}"
        "{warm}"
        "{warm}"
        "{warm}"
        "{}",
        "{}",
        "{}",
        "{}",
        "{}",
        &bytes[..at],
        &bytes[end..],
        &FAR_AND_NEAR[0].1.replace("r = Type 0", "r =  Type 0"),
        &FAR_AND_NEAR[0].1.replace("r = Type 0", "r = Type  0"),
        &format!("{USES_A}\nabbrev pub w : ℕ\nw = zero\n"),
        &format!("{USES_A}\nabbrev pub w : ℕ\nw = zero\n"),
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
        ("app/Bytes.antt", ""),
        ("app/Empty.antt", ""),
        ("app/Forms.antt", forms),
        ("app/Main.antt", USES_BASE),
        ("app/Unread.antt", LAYOUT_ERROR),
        ("app/Wrong.antt", WRONG),
        ("base/A.antt", NAT),
        ("base/A.antt", NAT),
        ("base/B.antt", WRONG),
        ("src/A.antt", NAT),
        ("src/A.antt", NAT),
        ("src/A.antt", NAT),
        ("src/A.antt", NAT),
        ("src/A.antt", NAT),
        ("src/B.antt", "from l.A use ℕ, zero\n\nabbrev k : (X : Type 0) → ℕ → ℕ\nk X n = n\n\nabbrev pub t : ℕ\nt = k _ zero\n"),
        ("src/B.antt", USES_A),
        ("src/B.antt", USES_A),
        ("src/C.antt", HOLED),
        ("src/C.antt", NAT),
        ("src/D.antt", AN_AXIOM),
        ("src/E.antt", "from l.A use ℕ, zero\nfrom l.B use z\n\nabbrev pub ok : ℕ\nok = z\n\nabbrev bad : ℕ ℕ\nbad = Type 0\n\nabbrev after : ℕ\nafter = bad\n"),
        ("src/H.antt", HOLED),
        ("src/X.antt", AN_AXIOM),
        (&a["came"], &a["steps"]),
        (&a["checked_file"]["found"], &a["checked_file"]["wrote"]),
        (&a["origin"], &a["opened"]),
        (&b["came"], &b["leads_to"]),
        (&b["came"], &b["reused_declarations"]),
        (&broken, "."),
        (&counts["with_holes"], &counts["admitted_by_signature"]),
        (&doc["verdict"], &doc["sums"]["modules"]),
        (&json!("accepted"), &json!(2)),
        (&json!("elaborated"), &json!(["l.A"])),
        (&json!("loaded from the cache"), &json!(false)),
        (&json!("loaded"), &Value::Null),
        (&json!("partly-installed"), &json!(1)),
        (&json!("stands-as-judged"), &json!("nothing")),
        (&json!(1), &json!(1))
        (&json!(1), &json!(1)),
        (&json!(2), &json!(1)),
        (&json!(2), &json!(2)),
        (&json!(4), &json!(4)),
        (&json!(50_000_000), &json!(8u64 << 30)),
        (&limits["steps"], &limits["memory_bytes"]),
        (&p, "."),
        (&p, "antt-project.json"),
        (&p, "plain"),
        (&sums["modules_loaded"], &sums["modules_unopened"]),
        (&sums["modules_with_errors"], &sums["modules_only_waiting"]),
        (doc["modules"].as_array().expect("a list").iter())
        (doc["modules"].as_array().expect("a list").iter())
        (list(&doc["trust"]["on_trust_by_module"]).iter())
        (said.code, &doc["verdict"]),
        (said.code, &doc["verdict"]),
        (said.code, without(&BY_THE_JOBS, &said.doc()))
        (Some(3), &json!("out-of-memory")),
        (Some(3), &json!("rejected:elaborator-bug")),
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
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        *by_module,
        + bytes[at..]
        + start.len();
        .antt(&["report", "--no-cache", "antt-project.json"])
        .antt(&["report", flags[0], flags[1], "-j", "1", "."])
        .as_array()
        .as_array()
        .as_str()
        .collect();
        .collect();
        .collect();
        .collect();
        .doc();
        .doc();
        .expect("a file");
        .expect("a list");
        .expect("a list");
        .expect("the clause");
        .expect("the library's line");
        .expect("the line")
        .find(|l| l.contains(": library `app`: "))
        .find(|m| m["name"] == name)
        .flat_map(|d| list(&d["notes"]))
        .flat_map(|m| list(&m["declaration_reports"]))
        .iter()
        .iter()
        .iter()
        .lines()
        .map(|(m, l)| (m.to_string(), l.to_string()));
        .map(|m| &m["module"])
        .map(|m| &m["module"])
        .map(|m| m.as_str().expect("a name"))
        .map(|n| n["kind"].as_str().expect("every note has its kind"))
        .position(|w| w == start)
        .split_once("; native code enabled (nat: ")
        .stderr
        .unwrap_or_else(|| panic!("no module {name} in {doc}"))
        .windows(start.len())
        // (a dependency's module that only met a limit does not make the status 1)
        // (a folder that is named like a module: the listing refuses the source root)
        // (a note of a kind that a file's report does not name: an idle name on an `unfolding` line)
        // (a warning: `zero` is imported as `z0` alone, so the nested `zero` binds a variable)
        // (what it leads to is what its own report's run read)
        // (where a library cannot be listed the check's words end at it)
        // each module once, and each library's modules among them
        // what is expected
        // what the check says
        4,
        [
        [2, 1, 1],
        [sum("rejected"), sum("with_holes"), sum("axioms")],
        ] {
        ] {
        ],
        abbrev «in» : ℕ\n«in» = f\n\nruleset S = r\n";
        antt_elab::artifact::resealed(&forged).expect("a file with a body"),
        assert!(
        assert!(!report.stderr.is_empty(), "{dir}");
        assert!(drawn.contains(&verdict), "no project draws {verdict}");
        assert!(entries > 0 && entries < 1 << 20, "{table}: {entries}");
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(arena[table]["room"], limits["arena_nodes"], "{table}");
        assert_eq!(check.code, report.code, "{shown}");
        assert_eq!(doc["declared"], expected, "{came}");
        assert_eq!(doc["exit_status"], json!(case.status), "{shown}");
        assert_eq!(doc["trust"]["cached_with_natives"], json!(["l.A"]), "{doc}");
        assert_eq!(doc["verdict"], "accepted:with-holes", "{path}");
        assert_eq!(doc["verdict"], json!(case.verdict), "{shown}");
        assert_eq!(libraries, case.libraries, "{shown}");
        assert_eq!(m["counts"], expected, "{file}");
        assert_eq!(m["holes"], own["holes"], "{file}");
        assert_eq!(m["steps"], expected, "{file}");
        assert_eq!(once.len(), names.len(), "{shown}");
        assert_eq!(out.status.code(), Some(2), "{said}");
        assert_eq!(own["module"], m["name"], "{file}");
        assert_eq!(p.antt(&["check", "-j", "1", "."]).code, Some(0));
        assert_eq!(report.code, Some(case.status), "{shown}");
        assert_eq!(said.code, Some(0), "{path}: {}", said.stderr);
        assert_eq!(said.code, Some(status), "{}", said.stdout);
        assert_eq!(said.doc()["limits"], expected);
        b["checked_file"],
        Box::leak(all.into_boxed_slice())
        Case {
        Case {
        Case {
        Case {
        Case {
        Case {
        Case {
        Case {
        Case {
        Case {
        Case {
        Case {
        Case {
        Case {
        check.stderr
        check.stderr
        clause.ends_with("): it answered in none of the checks by which this session admitted an item of this library or of what it reaches"),
        cold["libraries"][0]["sums"]["modules_loaded"],
        common::lay_project(&dir, project);
        common::lib_summary(&check.stderr, "l").loaded,
        common::summary_num(&check.stderr, " item(s) (--no-cache checks everything)") as u64,
        dependency["libraries"][0]["sums"]["dependencies"]["not_admitted_in_full"],
        doc["cache_write_failure"]
        doc["libraries"][0]["sums"]["dependencies"]["with_holes"],
        doc["libraries"][0]["sums"]["modules_at_a_limit"],
        doc["libraries"][0]["sums"]["not_admitted"],
        doc["sums"]
        doc["sums"]
        doc["trust"]["native_extensions_by_the_project_file"],
        file["wrote_why"]
        files += 1;
        for (file, text) in loose {
        for (file, text) in named {
        for (key, n) in SUMS.iter().zip(case.sums) {
        for (name, verdict, kernel_checked) in [
        for (needle, key) in [
        for file in std::fs::read_dir(p.0.join("cache"))
        for global in interface["globals"].as_array_mut().expect("a list") {
        for import in own["modules"].as_array().expect("a list") {
        for led in &leads_to {
        for library in doc["libraries"].as_array().expect("a list") {
        for library in doc["libraries"].as_array().expect("a list") {
        for note in d["notes"].as_array_mut().expect("a list") {
        holed["libraries"][0]["sums"]["admitted_by_signature"],
        holed["libraries"][0]["sums"]["modules_with_holes"],
        idle["message"].is_string() && idle.get("warning").is_none(),
        interface.to_string().as_bytes(),
        items(&warm),
        json!("held"),
        json!("passed-over"),
        json!("stopped-before-any-declaration")
        json!(0),
        json!(1)
        json!(1)
        json!(1)
        json!(1)
        json!(1)
        json!(1),
        json!(1),
        json!(1),
        json!(1),
        json!(32 * 50_000_000u64),
        json!(["nat"]),
        json!({"declarations": 1, "goals": 1})
        json!({"found": "not-found", "read_at": null, "wrote": "a-checked-file", "file_written": true, "in_part": false, "over_a_file_in_part": false}),
        json!({"found": "not-found", "read_at": null, "wrote": "nothing", "file_written": false, "in_part": false, "over_a_file_in_part": false}),
        leads_to.sort();
        led_to.push((
        let (check, report) = (
        let (check, report) = (
        let (loose, named): (Vec<_>, Vec<_>) =
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&self.0);
        let _ = std::fs::remove_dir_all(p.0.join("cache"));
        let case = cases().into_iter().find(|c| c.tag == tag).expect("a case");
        let count = |statuses: &[&str]| {
        let decls = own["declarations"].as_array().expect("a list");
        let dir = option_env!("CARGO_TARGET_TMPDIR")
        let doc = p.antt(&["report", "--declared", "."]).doc();
        let doc = p.antt(&["report", "src/B.antt"]).doc();
        let doc = report.doc();
        let doc = said.doc();
        let entries = arena[table]["entries"].as_u64().expect("a number");
        let expected = json!({
        let expected = json!({
        let expected = json!({"steps": 7, "parts_of_very_large_terms": 224, "memory_bytes": 1u64 << 30, "arena_nodes": 100000, "process_memory_bytes": 20u64 << 30});
        let file = m["checked_file"]["read_at"].as_str().expect("a file");
        let file = m["file"].as_str().expect("a file");
        let forms = module(&doc, "app.Forms");
        let last = check
        let libraries: Vec<(&str, Value)> = (doc["libraries"].as_array().expect("a list").iter())
        let line: Value =
        let mut leads_to: Vec<&str> = list(&m["leads_to"])
        let mut once = names.clone();
        let names: Vec<&str> = (doc["modules"].as_array().expect("a list").iter())
        let out = Command::new(common::antt_program())
        let out = Command::new(common::antt_program())
        let own = p.antt(&["report", flags[0], flags[1], file]).doc();
        let p = Project::new(&format!("else-{tag}"), case.project);
        let p = Project::new(tag, case.project);
        let said = p.antt(&["report", "--no-cache", "--allow-holes", path]);
        let said = p.antt(&["report", "--no-cache", "-j", jobs, "."]);
        let said = p.antt(&[&["report"][..], &given[..], &["."][..]].concat());
        let said = String::from_utf8_lossy(&out.stderr);
        let shown = format!("{tag}:\n{}\n{}", check.stderr, report.stdout);
        let steps = |of: &dyn Fn(&Value) -> &Value| -> Vec<u64> {
        let tag = case.tag;
        let text = format!("from l.A use s\n{cycle}");
        limits["arena_nodes"].as_u64().is_some_and(|n| n > 0),
        limits["parts_of_very_large_terms"],
        limits["process_memory_bytes"]
        list(&doc["modules"])
        mod _ (n : ℕ) where\n  infixl 6 ◌⊕◌\n  abbrev pub ◌⊕◌ : ℕ → ℕ → ℕ\n  a ⊕ b = h\n    where\n      h : ℕ\n      h = n\n\n\
        module(&cold, "l.A")["checked_file"],
        module(&dependency, "base.A")["counts"]["rejected"],
        module(&doc, "l.B")["counts"]["undetermined"],
        module(&edited, "l.B")["checked_file"]["found"],
        module(&holed, "l.B")["holes"],
        module(&of("a-layout-error"), "l.A")["came"],
        module(&warm, "l.B")["checked_file"]["found"],
        module(&warm, "l.B")["checked_file"]["reads_asked"]
        mutual\n  ev : ℕ → ℕ\n  ev zero = zero\n  ev (suc n) = od n\n\n  od : ℕ → ℕ\n  od zero = zero\n  od (suc n) = ev n\n\n\
        no_modules[0]["file"]
        of("a-limit-in-a-dependency")["sums"]["modules_at_a_limit_among_dependencies"],
        once.dedup();
        once.sort();
        p.antt(&["check", "--no-cache", "-j", "1", "."]),
        p.antt(&["check", "-j", "1", "."]),
        p.antt(&["report", "-j", "1", "."]),
        p.antt(&["report", "-j", "1", "."]).doc(),
        p.antt(&["report", "-j", "2", "nowhere"]),
        p.antt(&["report", "-j", jobs, "."]).doc()
        p.antt(&["report", "nowhere"]),
        p.antt(&with("report", case.args)).doc()
        p.write(&[("src/B.antt", &text), ("src/C.antt", "use l.B\n")]);
        p.write(case.files);
        p.write(case.files);
        path,
        Project(dir)
        Said {
        serde_json::from_str(&self.stdout)
        Some(5),
        std::fs::create_dir_all(&dir).expect("a directory");
        sums["admitted"], cold["libraries"][0]["sums"]["admitted"],
        text += &format!(
        v => v.clone(),
        Value::Array(a) => a.iter().map(|v| without(keys, v)).collect(),
        Value::Object(o) => (o.iter())
        warm["trust"]["elaboration_from_cache"]
        with.code == Some(2) && with.stderr.contains("nowhere") && !with.stderr.contains("-j"),
        with.stderr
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
        });
        });
        },
        },
        },
        },
        },
        },
        },
        },
        },
        },
        },
        },
        },
        },
        };
        };
    "admitted",
    "files_that_are_no_modules",
    "implicit-binders",
    "internal",
    "label",
    "large-solution",
    "libraries",
    "libraries_unchecked",
    "modules",
    "modules_stopped_early",
    "modules_with_errors",
    "modules_with_errors_among_dependencies",
    "not_admitted",
    "probe-not-judged",
    "variable-like-a-constructor",
    "waited-for",
    "waiting-term",
    #[track_caller]
    (
    (
    (
    ("+app/Lib.antt", "pub mod App\n"),
    ("+base/Near.antt", "pub data N : Type 0 where\n  z : N\n"),
    (doc["modules"].as_array().expect("a list").iter())
    (expected.as_object_mut().expect("a map")).retain(|name, _| name.starts_with("app"));
    )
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
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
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
    )]);
    )]);
    )]);
    .concat();
    .expect("written");
    // (a module that met a limit is counted apart from those with errors, for the run and for its library)
    // (all of the module that was loaded, and the one item of the declaration that was installed)
    // (and how full the arena is: four tables; the nodes' room is the limit's, and so is each run table's)
    // (and with none given, as `antt check DIR` takes it)
    // (asked for one library: the other's modules are only reached)
    // (its unchanged declaration is installed from its record, the new one is elaborated)
    // (nothing has moved since it was judged, so it is not even visited)
    // (nothing of `base.Near` was needed)
    // (PREMISE: a note of a kind that a file's report does not name was among what was compared)
    // (PREMISE: items did come in on trust, all of them `base.Far`'s, and `base` is reported and was elaborated)
    // (PREMISE: the comparison had something to compare, of each kind)
    // (PREMISE: the table draws these verdicts. `rejected:elaborator-bug` and `out-of-memory` have tests of their own below, and [`ROADS_NOT_TAKEN`] names two more.)
    // (PREMISE: the texts are in order)
    // (the cache in the same state for the second command: the first has written `base`'s file anew)
    // (the clause on native code is the line's last, and ends where ", and the items admitted on trust had no check in it" stood)
    // (the data type is loaded when the module is opened; `far` only if it is asked for)
    // (the file that it names says the same of itself)
    // (the run's limits are said whether or not they are the defaults)
    // (the signature is refused, so the path in the body, for which `base.Far` was opened, is never read)
    // (unchanged: every module is left unopened)
    // (with the record of what was judged gone every module is visited, and its file is judged by its reads)
    // a file's report says so of its imports, also where they go round in a cycle and the file is checked a second time
    // a module that is refused gets a checked file in part
    // an edit above: what it needs is opened, and its items come in on trust, each told with its module
    // module's names differ.)
    // one that can have no such file gets a mark in place of a file, and why is said. (Behind the name that the scope check refuses stands a whole path, so antt's two readings of the
    /// each library's name and its `not_checked`
    /// modules_with_errors_among_dependencies, files_that_are_no_modules, libraries_unchecked
    /// that, so no `mod` line names it; one that ends in `/` is a folder.
    /// the document's `sums`: libraries, modules, admitted, not_admitted; then modules_with_errors, modules_stopped_early,
    /// Writes `files`. These tests' kit then lays each library's root, with a `mod` line for each file. A path that begins with `+` is written after
    ]
    ]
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
    ]);
    ]);
    ];
    apart.sort();
    args: &'a [&'a str],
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
    assert!(!c["wrote_why"].as_str().expect("why").is_empty(), "{c}");
    assert!(!check.stdout.contains("warning"), "{}", check.stdout);
    assert!(a["checked_file"].get("reads_asked").is_none(), "{warm}");
    assert!(in_order.get("axioms").is_none(), "{in_order}");
    assert!(in_order["trust"].get("limits").is_none(), "{in_order}");
    assert!(items(&warm) > 0, "{warm}");
    assert!(loaded.as_u64().is_some_and(|n| n > 0), "{edited}");
    assert!(matches!(said.code, Some(1 | 3)), "{}", said.stderr);
    assert!(p.antt(&["report", "."]).doc().get("declared").is_none());
    assert!(ROADS_NOT_TAKEN.iter().all(|v| !drawn.contains(v)));
    assert!(sum("admitted") >= 8, "{doc}");
    assert!(why.contains("`Folder.antt` is a folder"), "{why}");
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
    assert_eq!((files, imports), (10, 10), "{doc}");
    assert_eq!((with.code, &with.stderr), (without.code, &without.stderr));
    assert_eq!(*loaded, sums["kernel_items_on_trust"], "{edited}");
    assert_eq!(a["counts"]["admitted"], json!(1), "{warm}");
    assert_eq!(apart, ["base.Far", "base.Near"], "{doc}");
    assert_eq!(arena.len(), 4, "{arena:?}");
    assert_eq!(axiom["axioms"], json!(["l.B.a"]));
    assert_eq!(axiom["trust"]["clean"], json!(false));
    assert_eq!(c["wrote"], json!("a-checked-file-in-part"), "{c}");
    assert_eq!(c["wrote"], json!("a-source-only-mark"), "{c}");
    assert_eq!(c["wrote_why"], Value::Null, "{c}");
    assert_eq!(check.code, Some(0));
    assert_eq!(check.code, Some(0), "{}", check.stderr);
    assert_eq!(cold["trust"]["clean"], json!(true), "{cold}");
    assert_eq!(dependency["only"], json!("app"));
    assert_eq!(doc["declared"], expected);
    assert_eq!(doc["started_over"], json!(true), "{doc}");
    assert_eq!(doc["trust"]["cached_with_natives"], json!(["l.A"]), "{doc}");
    assert_eq!(doc["trust"]["native_warnings"], json!([]), "{doc}");
    assert_eq!(file["wrote"], json!("could-not-write"), "{doc}");
    assert_eq!(fresh["trust"]["clean"], true, "{fresh}");
    assert_eq!(in_order["cache_write_failure"], Value::Null);
    assert_eq!(in_order["caught"], json!([]));
    assert_eq!(in_order["started_over"], json!(false));
    assert_eq!(in_order["trust"]["clean"], json!(true));
    assert_eq!(in_order["trust"]["on_trust_by_module"], json!([]));
    assert_eq!(json!(items(&warm)), sums["kernel_items_unopened"], "{warm}");
    assert_eq!(kinds, ["variable-like-a-constructor", "unfolds-nothing"]);
    assert_eq!(led_to, expected);
    assert_eq!(limited["limits"]["steps"], json!(1));
    assert_eq!(limited["trust"]["limits"]["steps"], json!(1));
    assert_eq!(module(&axiom, "l.B")["counts"]["axioms"], json!(1));
    assert_eq!(module(&dependency, "base.A")["library"], json!("base"));
    assert_eq!(module(&doc, "base")["came"], json!("elaborated"), "{doc}");
    assert_eq!(module(&edited, "l.A")["opened"], json!(true), "{edited}");
    assert_eq!(no_modules.len(), 1, "{orphan}");
    assert_eq!(odd["only"], Value::Null);
    assert_eq!(on_trust(&one), ["l.A", "l.B", "l.Z"], "{one}");
    assert_eq!(on_trust, [&json!("base.Far")], "{doc}");
    assert_eq!(on_trust, [&json!("base.Far")], "{doc}");
    assert_eq!(one, (said.code, without(&BY_THE_JOBS, &said.doc())));
    assert_eq!(one, at("3"));
    assert_eq!(one.0, Some(1));
    assert_eq!(p.antt(&["check", "-j", "1", "."]).code, Some(0));
    assert_eq!(p.antt(&["check", "-j", "1", "."]).code, Some(0));
    assert_eq!(p.antt(&["check", "-j", "1", "."]).code, Some(1));
    assert_eq!(p.antt(&["check", "-j", "1", "."]).code, Some(1));
    assert_eq!(said.code, Some(0), "{doc}");
    assert_eq!(said.code, Some(0), "{doc}");
    assert_eq!(said.code, Some(0), "{doc}");
    assert_eq!(said.code, Some(1), "{doc}");
    assert_eq!(said.code, Some(1), "{doc}");
    assert_eq!(said.code, Some(1), "{doc}");
    assert_eq!(said.doc()["declared"].get("l.S"), Some(&Value::Null));
    assert_eq!(warm["started_over"], json!(false), "{warm}");
    assert_eq!(warm["trust"]["clean"], json!(false), "{warm}");
    assert_eq!(warning["warning"], json!(true), "{warning}");
    assert_eq!(without(&but, &one), without(&but, &four));
    change(&mut interface);
    code: Option<i32>,
    const PLAIN: &[&str] = &["--no-cache", "-j", "1", "."];
    const THREE: &str = r#"{"name": "last", "src": "last", "mounts": {"l": "src", "odd": "odd"}}"#;
    const WITH_AN_EMPTY_ONE: &str = r#"{"name": "none", "src": "none", "mounts": {"l": "src"}}"#;
    entry
    files: &'a [(&'a str, &'a str)],
    fn antt(&self, args: &[&str]) -> Said {
    fn doc(&self) -> Value {
    fn drop(&mut self) {
    fn new(tag: &str, project: &str) -> Project {
    fn write(&self, files: &[(&str, &str)]) {
    for (p, dir) in [
    for (p, status) in [(&p, 3), (&bare, 2)] {
    for came in ["elaborated", "loaded"] {
    for case in cases() {
    for cycle in ["", "use l.C\n"] {
    for d in 0..2_000 {
    for d in entry["declaration_reports"].as_array_mut().expect("a list") {
    for m in doc["modules"].as_array().expect("a list") {
    for m in list(&warm["modules"]) {
    for path in ["src/Top.antt", "."] {
    for sums in [&limited["sums"], &limited["libraries"][0]["sums"]] {
    for table in ["nodes", "args", "fields", "level_args"] {
    for verdict in [
    forge_the_interface(file, &|interface| {
    if let Ok(full) = std::fs::OpenOptions::new().write(true).open("/dev/full") {
    led_to.retain(|(module, _)| ["l.A", "l.B", "l.E"].contains(&module.as_str()));
    led_to.sort();
    let (_, clause) = line
    let (check, said) = (
    let (check, warm) = (
    let (mut files, mut imports, mut led_to) = (0, 0, Vec::new());
    let (one, four) = (at("1"), at("4"));
    let (open, close) = ("(".repeat(1_000_000), ")".repeat(1_000_000));
    let (with, without) = (
    let a = module(&warm, "l.A");
    let arena = in_order["arena"].as_object().expect("an object");
    let at = bytes
    let at = |jobs: &str| {
    let at = |jobs: &str| {
    let axiom = of("an-axiom");
    let b = module(&edited, "l.B");
    let b = module(&in_order, "l.B");
    let bare = Project::new("no-source-root", ONE_LIBRARY);
    let broken = Project::new("broken", "{");
    let but = ["seconds", "arena"];
    let by_module = edited["trust"]["on_trust_by_module"]
    let bytes = std::fs::read(path).expect("a checked file");
    let c = &module(&refused, "l.C")["checked_file"];
    let c = &module(&refused, "l.C")["checked_file"];
    let check = p.antt(&["check", "-j", "1", "."]);
    let check = p.antt(&["check", "-j", "1", "app"]);
    let cold = p.antt(&["report", "-j", "1", "."]).doc();
    let counts = &module(&holed, "l.B")["counts"];
    let deep = format!("from l.A {open}x{close} use B use \t\n");
    let dependency = of("an-error-in-a-dependency");
    let doc = named
    let doc = p
    let doc = p.antt(&["report", "--declared", "app"]).doc();
    let doc = p.antt(&["report", "-j", "1", "app"]).doc();
    let doc = said.doc();
    let doc = said.doc();
    let doc = said.doc();
    let doc = said.doc();
    let doc = said.doc();
    let doc = said.doc();
    let doc = said.doc();
    let doc = said.doc();
    let drawn: Vec<&str> = cases().iter().map(|c| c.verdict).collect();
    let edited = p.antt(&["report", "-j", "1", "."]).doc();
    let end = at
    let expected = [("l.A", ""), ("l.B", "l.A"), ("l.E", "l.A l.B")]
    let file = &module(&doc, "l.A")["checked_file"];
    let file = module(&warm, "l.A")["checked_file"]["read_at"]
    let flags = ["--no-cache", "--allow-holes"];
    let forged = [
    let forms = "from base.A use ℕ, zero, suc\n\nrecord R : Type 0 where\n  f : ℕ\n\nabbrev r : R\nr = record { f = zero }\n\nopen r use f\n\n\
    let fresh = p.antt(&["report", "--no-cache", "-j", "4", "."]).doc();
    let given = [
    let holed = of("a-hole-under-the-flag");
    let idle = &noted.expect("a report")["notes"][0];
    let in_order = of("in-order");
    let items = |doc: &Value| -> u64 {
    let kinds: Vec<&str> = (list(&doc["modules"]).iter())
    let l = || -> &'static [(&'static str, Value)] { Box::leak(Box::new([("l", Value::Null)])) };
    let limited = of("a-step-limit");
    let limits = &in_order["limits"];
    let line = check
    let loaded = &module(&edited, "l.A")["kernel_items"];
    let mut apart: Vec<&str> = list(&doc["trust"]["opened_for_nothing"])
    let mut entry = entry.clone();
    let mut expected = json!({
    let mut interface: Value = serde_json::from_slice(&bytes[at..end]).expect("JSON");
    let mut text = NAT.to_string();
    let named = Project::new("named", ONE_LIBRARY);
    let named = |all: Vec<(&'static str, Value)>| -> &'static [(&'static str, Value)] {
    let no_modules = orphan["libraries"][0]["files_that_are_no_modules"]
    let noted = list(&module(&doc, "l.H")["declaration_reports"]).last();
    let odd = of("a-library-that-cannot-be-listed");
    let of = |tag: &str| {
    let on_trust = |doc: &Value| -> Vec<String> {
    let on_trust: Vec<&Value> = list(&doc["trust"]["on_trust_by_module"])
    let on_trust: Vec<&Value> = list(&doc["trust"]["on_trust_by_module"])
    let one = at("1");
    let orphan = of("a-file-that-no-mod-line-names");
    let p = Project::new("arena", ONE_LIBRARY);
    let p = Project::new("by-its-verdict", OVER_AN_AXIOM);
    let p = Project::new("by-module", OVER_AN_AXIOM);
    let p = Project::new("declared", APP_OVER_BASE);
    let p = Project::new("deep", ONE_LIBRARY);
    let p = Project::new("dep-holes", APP_OVER_BASE);
    let p = Project::new("for-nothing", APP_OVER_BASE);
    let p = Project::new("jobs", APP_OVER_BASE);
    let p = Project::new("ledger", ONE_LIBRARY);
    let p = Project::new("natives", r#"{"native-extensions": ["nat"], "name": "l"}"#);
    let p = Project::new("noted", &with_an_extension);
    let p = Project::new("nothing", r#"{"mounts": {}}"#);
    let p = Project::new("numbers", ONE_LIBRARY);
    let p = Project::new("said", ONE_LIBRARY);
    let p = Project::new("started-over", ONE_LIBRARY);
    let p = Project::new("undetermined", ONE_LIBRARY);
    let p = Project::new("unwritable", ONE_LIBRARY);
    let p = Project::new("waits", ONE_LIBRARY);
    let p = Project::new("warm", ONE_LIBRARY);
    let refused = p.antt(&["report", "-j", "1", "."]).doc();
    let refused = p.antt(&["report", "-j", "1", "."]).doc();
    let said = p.antt(&[
    let said = p.antt(&["report", "--declared", "."]);
    let said = p.antt(&["report", "--no-cache", "-j", "1", "--allow-holes", "app"]);
    let said = p.antt(&["report", "--no-cache", "-j", "1", "."]);
    let said = p.antt(&["report", "--no-cache", "-j", "1", "."]);
    let said = p.antt(&["report", "--no-cache", "."]);
    let said = p.antt(&["report", "-j", "1", "."]);
    let said = p.antt(&["report", "-j", "1", "."]);
    let said = p.antt(&["report", "-j", "1", "app"]);
    let start = b"\n--@ interface ";
    let sum = |key: &str| -> u64 {
    let sums = &doc["libraries"][0]["sums"];
    let sums = &doc["libraries"][0]["sums"];
    let sums = &edited["libraries"][0]["sums"];
    let sums = &warm["libraries"][0]["sums"];
    let warm = p.antt(&["report", "-j", "1", "."]).doc();
    let warm = p.antt(&["report", "-j", "1", "."]).doc();
    let warning = &module(&doc, "l.G")["declaration_reports"][0]["notes"][0];
    let why = odd["libraries"][1]["why"].as_str().expect("why");
    let with_an_extension = APP_OVER_BASE.replacen('{', r#"{"native-extensions": ["nat"], "#, 1);
    libraries: &'a [(&'a str, Value)],
    match v {
    named.write(&[("src/A.antt", NAT)]);
    p.write(&[
    p.write(&[
    p.write(&[
    p.write(&[
    p.write(&[
    p.write(&[
    p.write(&[
    p.write(&[
    p.write(&[
    p.write(&[(
    p.write(&[(
    p.write(&[(
    p.write(&[(
    p.write(&[(
    p.write(&[(
    p.write(&[("src/A.antt", NAT), ("src/B.antt", USES_A)]);
    p.write(&[("src/A.antt", NAT), ("src/B.antt", USES_A)]);
    p.write(&[("src/A.antt", NAT), ("src/S.antt", &deep)]);
    p.write(&[("src/A.antt", NAT)]);
    p.write(&[("src/A.antt", NAT)]);
    p.write(&[("src/C.antt", WRONG)]);
    p.write(&[("src/Fine.antt", &text)]);
    p.write(&FAR_AND_NEAR);
    p.write(&FAR_AND_NEAR);
    project: &'a str,
    status: i32,
    std::fs::create_dir_all(p.0.join("plain")).expect("a folder");
    std::fs::remove_file(p.0.join("cache").join("judged")).expect("the record");
    std::fs::write(
    std::fs::write(p.0.join("app/Bytes.antt"), [0xff]).expect("a file");
    std::fs::write(p.0.join("cache"), "a file where the folder should be").expect("a file");
    std::iter::once(cmd).chain(args.iter().copied()).collect()
    stderr: String,
    stdout: String,
    sums: [u64; 9],
    tag: &'a str,
    v.as_array().unwrap_or_else(|| panic!("no list: {v}"))
    vec![
    verdict: &'a str,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[track_caller]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `antt report DIR`: a project's check as one JSON document (docs/tooling.md, "A project's check as JSON"). It is held here to what
//! each road on which the exit status is set and that a text can take ([`ROADS_NOT_TAKEN`] names the others).
//! is EXPECTED of each project, to what `antt check DIR` says of the same project in words, and module by module to `antt report FILE`. The projects take
/// (Each library has one module more than is written: its root, which these tests' kit lays.)
/// (items at column 5, and then a line at column 3)
/// [`ONE_LIBRARY`], which accepts [`AN_AXIOM`] in the modules where the tests put it.
/// `base`, the root above it, elaborated afresh after an edit: the cut took them for `base`'s, and the clause was said. By the module that was noted as each item
/// `out-of-memory` go through, which are drawn (`cli_out_of_room.rs` and `cli_memory_limit.rs` draw the two for `antt check`).
/// `v` without the keys `keys`, at any depth.
/// A cache that cannot be written: the verdict stands, and the document says that nothing was saved, of the run and of each module.
/// A checked file that was left unopened, and cannot be loaded when an edit above it wants it: the check starts over, and ends in an internal error of antt's, which
/// A declaration with an implicit argument that nothing determines is not admitted, and is in the sum of those.
/// A header with a syntax error that is nested deeper than the stack can follow costs the module its verdict, not the run its document.
/// A module none of whose declarations has an error of its own: it waits on another module's.
/// A project in a folder of its own, removed on drop.
/// A project, the arguments behind `check` or `report`, and what is to come of them.
/// A term arena that is too small for a text: `out-of-memory`, status 3.
/// An entry of a project's report, with its notes as a file's report has them: no `warning`, and a `kind` for ten kinds alone.
/// and which library was asked for.
/// be named, as for `antt check`.
/// cache in play: it says that this run's kernel checked and admitted ALL the module's declarations, and an axiom or a hole that stands in is not admitted.
/// came in it is not.
/// Each project gives the status, the verdict and the sums that are expected of it; and the document's numbers are those of `antt check DIR`'s lines.
/// FILE that takes no `-j`. A report that cannot be written is called a report.
/// file's.)
/// How an entry of `modules` tells a module with an axiom, and under `--allow-holes` one with a hole, in a file's report and in a project's.
/// in it.
/// is no fault of the user's texts: status 3.
/// it, with more keys. (How a file is named hangs on how antt was called; a file's report names a library only where it is another than the
/// Module by module: a module's `counts` are its own report's declarations counted by status, and its entry is the entry that a file which imports it has for
/// module's name. Here the only items on trust are those of `base.Far`, which was opened for nothing and is no reported module, and `app` reaches
/// Modules that the run opened and then did not need: they have no entry and no part in the verdict, and are told apart, since items of theirs may be in the kernel's tables.
/// no check in it" if some item of its modules came in on trust. Whose an item is was guessed by cutting its name at dots: the longest beginning that is a reported
/// Numbers that the other tests know only to be there: how many reads a held file was asked, and the limits as they were given, also in a run that finds no module and so
/// opens no session.
/// Over a cache that a check has filled: what came from it is told, module by module and in sum, and as `antt check DIR` tells it.
/// The document does not hang on `-j`, but for the seconds and for how full the arena is.
/// The holes of a dependency's module, on which the library that was asked for rests.
/// The interface line of the checked file `path` changed by `change`, and the file sealed again, as whoever can write the cache directory can.
/// The kinds of note that `antt report FILE` names.
/// THE ONE CLAUSE OF `antt check DIR` THAT MOVES. With an extension enabled, a library's line says ", and the items admitted on trust had
/// The verdicts that no project here draws. `out-of-stack` and `memory-limit` go through the one arm of `lib.rs`'s `tally` that `step-limit` and
/// Two small things that a run says. Of a path that is not there and does not end in `.antt`, `antt report -j N` says what `antt report` says, and speaks of no
/// What a module's text declares is listed however the module came, and whatever became of it.
/// What a run of antt said.
/// What the cases above do not pin: the words of a library that could not be listed, the files that are no modules, the axioms, the holes, the limits,
/// Where no check can begin there is no document: why is said on standard error, in `antt check DIR`'s words and with its status. The project file itself can
/// Where the cache has the modules' records and their checked files are gone, the unchanged declarations are installed on trust, on whichever thread.
/// Whether the module passed is its `verdict`, and no key `accepted` stands beside that and says false. `kernel_checked` is false with no
/// With an extension enabled: which modules came from the cache and name an extension's module themselves, who enabled it, and that the session warns of nothing
];
];
];
const AN_AXIOM: &str = "from l.A use ℕ\n\naxiom pub a : ℕ\n";
const APP_OVER_BASE: &str = r#"{"name": "app", "src": "app", "mounts": {"base": "base"}}"#;
const BY_THE_JOBS: [&str; 2] = ["seconds", "arena"];
const FAR_AND_NEAR: [(&str, &str); 5] = [
const HOLED: &str = "from l.A use ℕ\n\nabbrev pub h : ℕ\nh = ?\n";
const LAYOUT_ERROR: &str = "pub data ℕ : Type 0 where\n    zero : ℕ\n  suc : ℕ → ℕ\n";
const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n";
const ONE_LIBRARY: &str = r#"{"name": "l"}"#;
const OVER_AN_AXIOM: &str = r#"{"name": "l", "axioms": ["l.D.a", "l.X.a"]}"#;
const ROADS_NOT_TAKEN: [&str; 2] = ["out-of-stack", "memory-limit"];
const SUMS: [&str; 9] = [
const THE_EIGHT: [&str; 8] = [
const USES_A: &str = "from l.A use ℕ, zero\n\nabbrev pub z : ℕ\nz = zero\n";
const USES_BASE: &str = "use base.A\n\nabbrev pub x : Type 1\nx = Type 0\n";
const WRONG: &str = "abbrev wrong : Type 0\nwrong = Type 0\n";
fn a_cache_that_cannot_be_written_is_told() {
fn a_file_that_cannot_be_loaded_when_it_is_wanted() {
fn a_header_too_deep_to_read_leaves_a_document() {
fn a_module_that_only_waits_is_counted_so() {
fn a_module_with_an_axiom_or_a_hole_is_told_by_its_verdict() {
fn an_arena_that_fills_is_out_of_memory() {
fn an_undetermined_implicit_is_not_admitted() {
fn as_a_files_report_tells(entry: &Value) -> Value {
fn cases() -> Vec<Case<'static>> {
fn each_module_is_told_as_its_own_report_and_its_importers_tell_it() {
fn forge_the_interface(path: &str, change: &dyn Fn(&mut Value)) {
fn list(v: &Value) -> &Vec<Value> {
fn module<'d>(doc: &'d Value, name: &str) -> &'d Value {
fn the_clause_on_items_on_trust_goes_by_the_module_that_was_noted() {
fn the_document_is_the_same_for_every_number_of_jobs() {
fn the_document_says_what_is_expected_and_what_the_check_says() {
fn the_holes_of_a_dependency_are_counted() {
fn the_reads_that_were_asked_and_the_limits_that_were_given() {
fn what_a_text_declares_is_listed_with_a_cache_and_without() {
fn what_a_walk_took_from_records_is_on_trust() {
fn what_came_from_the_cache_is_told() {
fn what_came_from_the_cache_with_native_code_is_told() {
fn what_else_the_document_says() {
fn what_is_said_of_a_path_that_is_not_there_and_of_a_full_disk() {
fn what_was_opened_for_nothing_is_told_apart() {
fn where_nothing_is_checked_there_is_no_document() {
fn with<'a>(cmd: &'a str, args: &[&'a str]) -> Vec<&'a str> {
fn without(keys: &[&str], v: &Value) -> Value {
impl Drop for Project {
impl Project {
impl Said {
mod common;
struct Case<'a> {
struct Project(std::path::PathBuf);
struct Said {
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
}
}
}
}
}
}
}
}
}
}
}
}
