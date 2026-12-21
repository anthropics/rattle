// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `antt print --json`: modules' checked files as JSON, one line for each (docs/tooling.md, "A checked file as JSON"). The lines are held
//! to what is EXPECTED of the texts, to what a run that LOADS the files says of them, to `artifact::Header::json`, which is the same object for a host, and
//! to the page that names the keys. And a file of another format, a damaged one and what is no checked file are refused, each in its own line, while the
//! others are still given.

mod common;

use antt_elab::artifact::{FORMAT, Header, LINE_KEYS, resealed};
use serde_json::{Value, json};
use std::process::Command;

const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n";
const USES_NAT: &str = "from l.Nat use ℕ, zero\n\nabbrev pub z : ℕ\nz = zero\n";
/// `zero` is imported as `z0` alone, so the nested `zero` binds a variable: a warning, which the file keeps as a note.
const NOTED: &str = "from l.Nat use ℕ, suc\nfrom l.Nat use zero as z0\n\nabbrev pub p : ℕ → ℕ\np = elim [ z0 ↦ z0 | suc zero ↦ z0 ]\n";
const HOLED: &str = "from l.Nat use ℕ\n\nabbrev pub h : ℕ\nh = ?\n";
const AN_AXIOM: &str = "from l.Nat use ℕ\n\naxiom pub a : ℕ\n";
/// (neither leaf is used)
const UNUSED: &str = "from l.Nat use ℕ, zero\n\nabbrev pub t : Type 1\nt = Type 0\n";
/// (with a probe, for which a module has no checked file, not even in part)
const WRONG: &str =
    "abbrev wrong : Type 0\nwrong = Type 0\n\nprobed : Type 1\nprobed = {! Type 0 !}\n";
const RECORD: &str = "pub data U : Type 0 where\n  u : U\n\npub record R : Type 0 where\n  pub f : U\n\npub f : Type 1\nf = Type 0\n";
/// (the header gives `R` both to the record and to its module, and the record's member `f` covers the module's `f`: a warning on the header)
const COVERS: &str = "use l.R\nfrom l.R use R\n\npub t : R → R.U\nt = R.f\n";
const TOP: &str = "from l.Uses use z\nfrom l.Noted use p\nfrom l.Holed use h\nfrom l.Axiom use a\nfrom l.Unused use t\nfrom l.Nat use ℕ\n\nabbrev pub top : ℕ\ntop = p z\n";

/// A record pack that the check leaves in the cache, in a folder of their own.
const PACK: &str = "cache/records/l.Uses.decls.oantt";

/// A project in a folder of its own, removed on drop, with a cache that a check has filled.
struct Project(std::path::PathBuf);

struct Said {
    code: Option<i32>,
    stdout: String,
    stderr: String,
}

impl Said {
    /// The lines of standard output, each an object.
    #[track_caller]
    fn lines(&self) -> Vec<Value> {
        (self.stdout.lines())
            .map(|line| {
                serde_json::from_str(line).unwrap_or_else(|e| panic!("no JSON ({e}): {line}"))
            })
            .collect()
    }
}

impl Project {
    fn new(tag: &str) -> Project {
        let dir = option_env!("CARGO_TARGET_TMPDIR")
            .map_or_else(std::env::temp_dir, std::path::PathBuf::from)
            .join(format!("antt-print-json-{tag}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("src")).expect("a directory");
        let project = r#"{"name": "l", "axioms": ["l.Axiom.a"]}"#;
        common::write(dir.join("antt-project.json"), project).expect("a file");
        for (file, text) in [
            ("Nat", NAT),
            ("Uses", USES_NAT),
            ("Noted", NOTED),
            ("Holed", HOLED),
            ("Axiom", AN_AXIOM),
            ("Unused", UNUSED),
            ("Wrong", WRONG),
            ("R", RECORD),
            ("Covers", COVERS),
            ("Top", TOP),
        ] {
            common::write(dir.join(format!("src/{file}.antt")), text).expect("a file");
        }
        let p = Project(dir);
        let filled = p.antt(&["check", "--allow-holes", "-j", "1", "."]);
        // (`Wrong` is refused, and gets a mark in place of a file)
        assert_eq!(filled.code, Some(1), "{}", filled.stderr);
        p
    }

    fn antt(&self, args: &[&str]) -> Said {
        let out = Command::new(common::antt_program())
            .env("ANTT_CACHE_DIR", self.0.join("cache"))
            .current_dir(&self.0)
            .args(args)
            .output()
            .expect("antt runs");
        Said {
            code: out.status.code(),
            stdout: String::from_utf8_lossy(&out.stdout).into_owned(),
            stderr: String::from_utf8_lossy(&out.stderr).into_owned(),
        }
    }

    /// The cached file of the module `l.NAME`, as antt is given it.
    fn file(&self, name: &str) -> String {
        format!("cache/l.{name}.oantt")
    }

    fn bytes(&self, name: &str) -> Vec<u8> {
        std::fs::read(self.0.join(self.file(name))).expect("a cached file")
    }

    /// Writes `bytes` as `forged/NAME.oantt`, and gives what `antt print --json` says of that file alone.
    fn forged(&self, name: &str, bytes: &[u8]) -> (Said, Value) {
        std::fs::create_dir_all(self.0.join("forged")).expect("a folder");
        let file = format!("forged/{name}.oantt");
        std::fs::write(self.0.join(&file), bytes).expect("a file");
        let said = self.antt(&["print", "--json", &file]);
        let lines = said.lines();
        assert_eq!(lines.len(), 1, "{name}: {}", said.stdout);
        assert_eq!(lines[0]["file"], json!(file), "{name}");
        (said, lines[0].clone())
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

#[track_caller]
fn of<'l>(lines: &'l [Value], module: &str) -> &'l Value {
    (lines.iter().find(|l| l["module"] == module)).unwrap_or_else(|| panic!("no line of {module}"))
}

fn list(v: &Value) -> &Vec<Value> {
    v.as_array().unwrap_or_else(|| panic!("no list: {v}"))
}

/// The place of `word` in `around`, which stands in `text`.
#[track_caller]
fn place(text: &str, around: &str, word: &str) -> Value {
    let at = text.find(around).expect("it stands there") + around.find(word).expect("the word");
    json!({"bytes": [at, at + word.len()]})
}

/// `from` replaced by `to` in the header of `bytes`, and the file sealed again, as whoever can write the cache directory can.
#[track_caller]
fn edited(bytes: &[u8], from: &str, to: &str) -> Vec<u8> {
    let at = (bytes.windows(from.len())).position(|w| w == from.as_bytes());
    let at = at.unwrap_or_else(|| panic!("the file has no {from:?}"));
    let edited = [&bytes[..at], to.as_bytes(), &bytes[at + from.len()..]].concat();
    resealed(&edited).expect("a file with a body")
}

/// A folder gives a line for each checked file in it, by path, and none for a record pack. Each says of its module what the texts lead one to expect.
#[test]
fn a_folder_gives_a_line_for_each_checked_file() {
    let p = Project::new("folder");
    let said = p.antt(&["print", "--json", "cache"]);
    assert_eq!(
        (said.code, said.stderr.as_str()),
        (Some(0), ""),
        "{}",
        said.stdout
    );
    let lines = said.lines();
    let files: Vec<&str> = lines
        .iter()
        .map(|l| l["file"].as_str().expect("a file"))
        .collect();
    let mut expected: Vec<String> = [
        "", ".Axiom", ".Covers", ".Holed", ".Nat", ".Noted", ".R", ".Top", ".Unused", ".Uses",
        ".Wrong",
    ]
    .map(|m| format!("cache/l{m}.oantt"))
    .to_vec();
    expected.sort();
    assert_eq!(files, expected);
    // (PREMISE: there is a record pack to pass over, whose name ends as theirs do)
    assert!(p.0.join(PACK).is_file() && PACK.ends_with(".oantt"));
    for line in &lines {
        assert_eq!(line["format"], json!(FORMAT), "{line}");
        assert_eq!(line["written_by_this_build"], json!(true), "{line}");
        assert_eq!(line["kernel_parts"]["format"], json!(FORMAT), "{line}");
        let stamp = format!(
            "src-{}.bid-{}",
            line["kernel_parts"]["src"].as_str().expect("src"),
            line["kernel_parts"]["bid"].as_str().expect("bid")
        );
        assert_eq!(line["antt"]["kernel_build"], json!(stamp), "{line}");
    }
    // the mark
    let mark = lines
        .iter()
        .find(|l| l["file"] == "cache/l.Wrong.oantt")
        .expect("the mark");
    let keys: Vec<&String> = mark.as_object().expect("an object").keys().collect();
    assert_eq!(
        keys,
        [
            "antt",
            "file",
            "format",
            "kernel",
            "kernel_parts",
            "kind",
            "source",
            "why",
            "written_by_this_build"
        ]
    );
    assert_eq!(mark["kind"], json!("source-only"));
    assert!(!mark["why"].as_str().expect("why").is_empty());
    // the modules
    let nat = of(&lines, "l.Nat");
    assert_eq!(
        (&nat["kind"], &nat["library"], &nat["declarations"]),
        (&json!("module"), &json!("l"), &json!(1))
    );
    assert_eq!(
        nat["source"],
        json!(antt_elab::artifact::sha256(NAT.as_bytes()))
    );
    assert_eq!(
        (
            &nat["imports"],
            &nat["holes"],
            &nat["axioms"],
            &nat["notes"]
        ),
        (&json!([]), &json!([]), &json!([]), &json!([]))
    );
    let uses = of(&lines, "l.Uses");
    assert_eq!(
        list(&uses["imports"])
            .iter()
            .map(|i| &i["module"])
            .collect::<Vec<_>>(),
        [&json!("l.Nat")]
    );
    assert_eq!(uses["imports_written"], json!(["l.Nat"]));
    assert_eq!(
        list(&uses["walked"])
            .iter()
            .map(|w| (&w["module"], &w["by"]))
            .collect::<Vec<_>>(),
        [(&json!("l.Nat"), &json!("name"))]
    );
    // (beside what is read of it, each report of the holes line and the axioms line is given as the file has it)
    let as_written = |name: &str, line: &str| -> Value {
        let (bytes, start) = (p.bytes(name), format!("--@ {line} "));
        let mut lines = bytes.split(|&b| b == b'\n');
        let found = lines
            .find(|l| l.starts_with(start.as_bytes()))
            .expect("the line");
        serde_json::from_slice(&found[start.len()..]).expect("JSON")
    };
    let axiom_as_written = as_written("Axiom", "axioms")[0].clone();
    assert!(axiom_as_written.is_object());
    // (a place is a range of the module's own text)
    assert_eq!(
        of(&lines, "l.Axiom")["axioms"],
        json!([{"name": "a", "kind": "definition", "span": place(AN_AXIOM, "pub a :", "a"), "report": axiom_as_written}])
    );
    let holed = &of(&lines, "l.Holed")["holes"];
    assert_eq!(
        (holed[0]["name"].as_str(), list(holed).len()),
        (Some("h"), 1),
        "{holed}"
    );
    assert_eq!(
        holed[0]["goals"],
        json!([{"name": null, "span": place(HOLED, "= ?", "?")}])
    );
    assert_eq!(holed[0]["report"], as_written("Holed", "holes")[0]);
    assert_eq!(
        of(&lines, "l.Unused")["unused_use"],
        json!([
            place(UNUSED, "use ℕ,", "ℕ"),
            place(UNUSED, ", zero", "zero")
        ])
    );
    assert_eq!(
        of(&lines, "l.Covers")["header_warnings"],
        json!([{"kind": "CoveredName", "span": place(COVERS, "use R", "R"), "spelling": "R", "module": "l.R", "names": ["f"]}])
    );
    assert_eq!(of(&lines, "l.Nat")["header_warnings"], json!([]));
    let noted = &of(&lines, "l.Noted")["notes"];
    assert_eq!(
        (
            noted[0]["name"].as_str(),
            list(noted).len(),
            list(&noted[0]["notes"]).len()
        ),
        (Some("p"), 1, 1),
        "{noted}"
    );
    assert_eq!(
        noted[0]["notes"][0]["kind"],
        json!("variable-like-a-constructor")
    );
    assert_eq!(
        noted[0]["notes"][0]["span"],
        place(NOTED, "suc zero ↦", "zero")
    );
    assert!(
        noted[0]["notes"][0]["message"]
            .as_str()
            .expect("words")
            .starts_with("this pattern binds a variable spelled like a constructor"),
        "{noted}"
    );
}

/// What a run that takes the files says of their modules is what the lines say: the notes, the unused leaves, the holes and the axioms by `antt report` of a file that
/// imports them all, the numbers of declarations and of kernel items by `antt check` of the folder.
#[test]
fn the_lines_say_what_a_run_that_loads_the_files_says() {
    let p = Project::new("loader");
    let lines = p.antt(&["print", "--json", "cache"]).lines();
    let report = p.antt(&["report", "--allow-holes", "src/Top.antt"]);
    let report: Value = serde_json::from_str(&report.stdout).expect("JSON");
    let mut loaded = 0;
    for m in list(&report["modules"]) {
        let line = of(&lines, m["name"].as_str().expect("a name"));
        assert_eq!(m["origin"], json!("loaded from the cache"), "{m}");
        loaded += 1;
        let bytes = |spans: Vec<&Value>| {
            spans
                .into_iter()
                .map(|s| s["bytes"].clone())
                .collect::<Vec<_>>()
        };
        assert_eq!(
            bytes(list(&m["unused_use"]).iter().collect()),
            bytes(list(&line["unused_use"]).iter().collect()),
            "{m}"
        );
        let goals: usize = list(&line["holes"])
            .iter()
            .map(|d| list(&d["goals"]).len())
            .sum();
        assert_eq!(
            m["holes"],
            json!({"declarations": list(&line["holes"]).len(), "goals": goals}),
            "{m}"
        );
        let told = |notes: &Value| {
            (list(notes).iter())
                .map(|n| (n["span"]["bytes"].clone(), n["message"].clone()))
                .collect::<Vec<_>>()
        };
        let by_the_run: Vec<_> = (list(&m["declaration_reports"]).iter())
            .filter(|d| !list(&d["notes"]).is_empty())
            .map(|d| (d["name"].clone(), told(&d["notes"])))
            .collect();
        let by_the_file: Vec<_> = list(&line["notes"])
            .iter()
            .map(|d| (d["name"].clone(), told(&d["notes"])))
            .collect();
        assert_eq!(by_the_run, by_the_file, "{m}");
    }
    assert_eq!(loaded, 6, "{report}");
    let axioms: Vec<String> = (lines.iter().filter(|l| l["kind"] == "module"))
        .flat_map(|l| {
            list(&l["axioms"]).iter().map(|a| {
                format!(
                    "{}.{}",
                    l["module"].as_str().expect("a name"),
                    a["name"].as_str().expect("a name")
                )
            })
        })
        .collect();
    assert_eq!(report["axioms_reached"], json!(axioms));
    assert_eq!(axioms, ["l.Axiom.a"]);
    // (A check of the folder: each module that it takes from the cache has a line with the two numbers. Twice: first each module stands as judged, and the numbers are those of its line in the
    // record; then the records are gone, and each is taken from its file.)
    for records_stay in [true, false] {
        for record in ["judged", "judged-with-holes"] {
            if !records_stay {
                let _ = std::fs::remove_file(p.0.join("cache").join(record));
            }
        }
        let check = p.antt(&["check", "--allow-holes", "-j", "1", "."]);
        let mut counted = 0;
        for line in lines.iter().filter(|l| l["kind"] == "module") {
            let name = line["module"].as_str().expect("a name");
            let file = match name.strip_prefix("l.") {
                Some(own) => format!("src/{own}.antt: "),
                None => continue,
            };
            let said = check.stderr.lines().find(|l| {
                l.trim_start_matches("./").starts_with(&file)
                    && l.contains("unchanged since it was last checked")
            });
            let said = said.unwrap_or_else(|| panic!("no line of {name}:\n{}", check.stderr));
            assert_eq!(
                json!(common::num_before(said, " declaration(s) admitted")),
                line["declarations"],
                "{said}"
            );
            assert_eq!(
                json!(common::num_before(said, " kernel item(s)")),
                line["items"],
                "{said}"
            );
            counted += 1;
        }
        assert_eq!(counted, 9, "{}", check.stderr);
    }
}

/// The line is `Header::json`'s object, with which antt printed it and the file's name: so a host that links antt-elab gives the same. This test's own process is
/// another build than the antt that wrote the files, and reads them all the same: it says so, and nothing else differs.
#[test]
fn a_host_gets_the_same_object_from_the_public_method() {
    let p = Project::new("host");
    let lines = p.antt(&["print", "--json", "cache"]).lines();
    for mut line in lines {
        let bytes =
            std::fs::read(p.0.join(line["file"].as_str().expect("a file"))).expect("a file");
        let mut own = Header::parse(&bytes)
            .expect("a header")
            .json(&bytes)
            .expect("an object");
        assert_eq!(
            (
                &line["written_by_this_build"],
                &own["written_by_this_build"]
            ),
            (&json!(true), &json!(false))
        );
        for o in [&mut line, &mut own] {
            let o = o.as_object_mut().expect("an object");
            o.retain(|k, _| !["antt", "file", "written_by_this_build"].contains(&k.as_str()));
        }
        assert_eq!(line, own);
    }
}

/// Every kind of read, by a match that stops compiling when one comes.
fn read_kinds() -> Vec<antt_elab::records::ReadKind> {
    use antt_elab::records::ReadKind::*;
    let all = vec![
        Scope,
        Iface,
        Body,
        ConShared,
        NameTaken,
        ModuleNamed,
        Standing,
        Brought,
        HeaderBrings,
        Named,
        RestsOn,
        Instances,
        BeginsAPath,
        Entails,
    ];
    for kind in &all {
        match kind {
            Scope | Iface | Body | ConShared | NameTaken | ModuleNamed | Standing | Brought
            | HeaderBrings | Named | RestsOn | Instances | BeginsAPath | Entails => {}
        }
    }
    all
}

/// The keys of an entry of `shows` or `reads`, by its kind (`owner` apart, which every read has).
fn entry_keys(kind: &str, shown: bool) -> &'static [&'static str] {
    match (kind, shown) {
        ("named", _) => &["hash", "kind", "spelling", "view"],
        ("con-shared", _) => &["constructor", "hash", "kind", "sort"],
        ("standing", true) => &["kind", "names", "place"],
        ("standing", false) => &["kind", "names"],
        ("name-taken" | "module-named" | "header-brings" | "begins-a-path", _) => {
            &["answer", "kind", "name"]
        }
        _ => &["hash", "kind", "name"],
    }
}
