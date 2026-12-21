






















                    (derived.iter().position(|d| d["data"] == n)).expect("its entry")
                    (exports.iter().position(|e| e["spelling"] == n)).expect("exported")
                    .and_then(|l| l.split("; nothing from the cache").next())
                    .expect("the field");
                    .expect("Unit");
                    .next()
                    .position(|g| g["name"] == "Pair.fst")
                    .position(|g| g["name"] == "Unit")
                    .to_string()
                    .unwrap_or(l)
                    derived[a]["noConfusion"].clone(),
                    derived[b]["noConfusion"].clone(),
                    field.into();
                    serde_json::Value::Null;
                (derived.iter_mut().find(|d| d["data"] == "t.A.Bool")).expect("its entry")["noConfusionFn"] =
                (exports.iter_mut().find(|e| e["spelling"] == "fst")).expect("exported")["global"] =
                );
                .expect("a line")
                .iter()
                .position(|&b| b == b'\n')
                derived[a]["noConfusion"] = db;
                derived[b]["noConfusion"] = da;
                exports[a]["global"] = gb;
                exports[b]["global"] = ga;
                j["globals"].as_array_mut().expect("globals").push(again);
                l.split("; from the cache")
                let (a, b) = (at(exports, "not"), at(exports, "idb"));
                let (a, b) = (of(derived, "t.A.Bool"), of(derived, "t.A.Unit"));
                let (da, db) = (
                let (ga, gb) = (exports[a]["global"].clone(), exports[b]["global"].clone());
                let again = row(j, "true").clone();
                let at = |exports: &[serde_json::Value], n: &str| {
                let derived = j["derived"].as_array_mut().expect("derived");
                let derived = j["derived"].as_array_mut().expect("derived");
                let exports = j["exports"].as_array_mut().expect("exports");
                let exports = j["exports"].as_array_mut().expect("exports");
                let field = (j["globals"].as_array().expect("globals").iter())
                let of = |derived: &[serde_json::Value], n: &str| {
                let unit = (j["globals"].as_array().expect("globals").iter())
                p => files.push(p),
                p if p.is_dir() => todo.push(p),
                row(j, "false")["kind"]["con"] = unit.into();
                row(j, "idb")["name"] = "not".into();
                row(j, "idb")["scope_name"] = "not".into();
                row(j, "not")["name"] = "tmp".into();
                row(j, "not")["scope_name"] = "idb".into();
                row(j, "Pair.fst")["kernel"]["fieldfn"] = "t.A.Pair.snd".into();
                row(j, "Pair.fst")["kind"]["index"] = 1.into();
                row(j, "Pair.snd")["kernel"]["fieldfn"] = "t.A.Pair.fst".into();
                row(j, "Pair.snd")["kind"]["index"] = 0.into();
                row(j, "tmp")["name"] = "idb".into();
                };
                };
            "`Bool` and `Unit` exchange a derived definition",
            "`Empty` is the kernel's `Unit`",
            "`false` is a constructor of `Unit`'s row",
            "`false` is the kernel's `true`",
            "`not` is a sort",
            "`not` is the kernel's `idb`",
            "a constructor the kernel does not hold",
            "a second row for `true`",
            "antt-test-forged-interface-{tag}-{}",
            "constructor 7 of `Bool`",
            "entered in scope under another name",
            "field 9 of `Pair`",
            "from t.A.B use Bool, true, false, R\nfrom t.A use g\n\nabbrev pub w : R → Bool\nw r = r.f false refl refl\n",
            "from t.A.B use Bool\n\nabbrev pub g : Type 1\ng = Type 0\n",
            "is of one kind and the kernel item it stands for of another",
            "is of the field `Pair.fst`",
            "not the type the kernel's constructor belongs to",
            "one of `Bool`'s three is left out",
            "pub data Bool : Type 0 where\n  true false : Bool\n\npub record R : Type 0 where\n  pub f : {a : Bool} → (b : Bool) → Id Bool a a → Id Bool b true → Bool\n",
            "some are given and some are not",
            "src/A.antt",
            "src/A/B.antt",
            "src/C.antt",
            "stands for the kernel's definition",
            "that an earlier row stands for",
            "the derived definition `t.A.",
            "the export `",
            "the export `fst` is of the field",
            "the exports `not` and `idb` exchange rows",
            "the fields exchange indices",
            "the fields exchange projections",
            "the kernel's constructor `t.A.true`, not `t.A.false`",
            "the kernel's definition `t.A.idb`, not `t.A.not`",
            "the kernel's projection `t.A.Pair.snd`, not `t.A.Pair.fst`",
            "the kernel's sort `t.A.Unit`, not `t.A.Empty`",
            "the rows `not` and `idb` exchange names whole",
            "the rows `not` and `idb` exchange the names they answer to",
            "which is not the field of that name",
            "which is not the field of that name",
            "{what}: {said}"
            "{what}: {said}"
            "{}{}",
            &[&["check"], args, &["src/C.antt"]].concat(),
            &cache,
            &project,
            + 1;
            + bytes[pos..]
            .any(|l| l.contains("0 declaration(s) admitted, 4 rejected")),
            .chain(String::from_utf8_lossy(&o.stderr).lines())
            .collect()
            .filter(|l| l.contains("claim") || l.contains("declaration(s) admitted"))
            .iter()
            .map(|l| {
            // (without the summary's words on where the imports came from)
            antt(&project, &cache, &["check", "."]).status.code(),
            assert_ne!(iface, before, "the forgery changed nothing");
            break;
            change(&mut iface);
            common::unique()
            continue;
            head += &format!("--@ interface {iface}\n");
            let before = iface.clone();
            let mut iface: serde_json::Value = serde_json::from_str(json).expect("JSON");
            let name = p.file_name().unwrap().to_string_lossy().into_owned();
            match e.path() {
            name.starts_with(&format!("t.{module}.")) || name.starts_with(&format!("{module}."))
            o.status.code(),
            row(j, "Bool")["kernel"]["sort"] = 3.into()
            row(j, "Empty")["kernel"]["data"] = "t.A.Unit".into();
            row(j, "false")["kernel"]["con"] = 0.into();
            row(j, "not")["kernel"]["def"] = "t.A.idb".into();
            row(j, "Pair")["kernel"]["record"] = "t.A.Bool".into()
            said,
            said.contains("0 declaration(s) admitted, 1 rejected"),
            said.contains("failed to load part-way (interface: ") && said.contains(refusal),
            said.contains("src/B.antt: 0 declaration(s) admitted, 0 rejected"),
            Some(1)
            String::from_utf8_lossy(&met.stderr)
            String::from_utf8_lossy(&met.stdout),
            |j| row(j, "Empty")["kernel"]["data"] = "t.A.Unit".into(),
            |j| row(j, "false")["kernel"]["con"] = 0.into(),
            |j| row(j, "false")["kernel"]["con"] = 7.into(),
            |j| row(j, "not")["kernel"]["def"] = "t.A.idb".into(),
            |j| row(j, "not")["kind"] = "sort".into(),
            |j| row(j, "Pair.snd")["kind"]["index"] = 9.into(),
            |j| {
            |j| {
            |j| {
            |j| {
            |j| {
            |j| {
            |j| {
            |j| {
            |j| {
            |j| {
            }
            })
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
        "{:?}",
        "{}",
        &["check", "--no-cache", "src/B.antt"],
        &fresh("none"),
        &project,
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
        ("`Pair` is the kernel's `Bool`", "no record", |j| {
        ("antt-project.json", r#"{ "name": "t" }"#),
        ("sort 3 of `Bool`", "a sort the kernel does not hold", |j| {
        ("the audit's", "stands for the kernel's", |j| {
        (from_source.0, from_source.1),
        (Some(1), true),
        (String::from_utf8_lossy(&o.stdout).lines())
        )
        ))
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
        .args(args)
        .current_dir(project)
        .env("ANTT_CACHE_DIR", cache)
        .env_remove("ANTT_CACHE_DEBUG")
        .expect("antt runs")
        .expect("cached");
        .find(|g| g["name"] == name)
        .find(|p| p.ends_with("t.A.B.oantt"))
        .find(|p| p.file_name().is_some_and(|n| n == "t.A.oantt"))
        .find_map(|l| l.strip_prefix("--@ interface "));
        .join(format!(
        .lines()
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .output()
        .unwrap_or_else(|| panic!("no artifact of A under {}", dir.display()))
        .unwrap_or_else(|| panic!("no row {name}"))
        // (a panic in an importer's clause compiler)
        // (B, whose import is in error, is not checked at all)
        // a constructor number the declaration has not (once a panic)
        // a directory check fills the cache: A is cached, B rejected
        // and the next, the file retired, is the check from source again
        // honest and warm, B is what it is from source
        // scope checker also knows as `fst`: claim4
        // the audit's three at once, then one by one
        // the export `fst`, the module's own definition, pointed at the field `Pair.fst`, which the
        // the run that meets the forged file judges nothing of B, says the file is at fault, and ends "could not tell" (exit status 3)
        // the same exchanges made one step nearer the importer
        about_claims(&from_source)
        about_claims(&from_source)
        assert!(
        assert!(
        assert_eq!(
        assert_eq!(about_claims(&next), about_claims(&from_source), "{what}");
        assert_eq!(about_claims(&warm), about_claims(&from_source), "{what}");
        assert_eq!(met.status.code(), Some(3), "{what}: {said}");
        common::remove_file(file).expect("removed");
        common::write(project.join(file), text).expect("written");
        f["kind"]["field"] = rows.len().into();
        files.filter(move |p| {
        for e in std::fs::read_dir(&d).expect("a directory").flatten() {
        forge(&artifact_of_a(&cache), &change);
        from_source.2
        head += line;
        if let Some(json) = line.strip_prefix("--@ interface ") {
        if line.starts_with("--@ body ") {
        let _ = std::fs::remove_dir_all(&cache);
        let cache = fresh("cache");
        let end = pos
        let files = files_under(&cache).into_iter();
        let line = std::str::from_utf8(&bytes[pos..end]).expect("text");
        let met = antt(&project, &cache, &["check", "src/B.antt"]);
        let mut f = f.clone();
        let next = antt(&project, &cache, &["check", "src/B.antt"]);
        let o = antt(
        let rows = j["globals"].as_array_mut().expect("globals");
        let said = [o.stdout, o.stderr].map(|s| String::from_utf8_lossy(&s).into_owned());
        let said = format!(
        let said = said.concat();
        let warm = antt(&project, &cache, &["check", "src/B.antt"]);
        pos = end;
        r[key] = to.into();
        rows.extend([r.clone(), f]);
        }
        }
        }
        })
        }),
        }),
        }),
    (files_under(dir).into_iter())
    (iface["globals"].as_array_mut().expect("globals").iter_mut())
    (r["span"], f["span"]) = (serde_json::json!([0, 1]), serde_json::json!([0, 1]));
    );
    );
    );
    // (a file whose load was refused is replaced by a marker that keeps the reason)
    // what a check with no cache says of B: the lines about its four claims
    // what is forged, a word of the refusal it must meet, and the forgery
    ] {
    ];
    antt(&project, &cache, &["check", "."]);
    assert!(
    assert!(marker.contains("a row describes `t.A.B.R`"), "{marker}");
    assert_eq!(
    assert_eq!((met.0, met.1), (Some(1), true), "{}", met.2);
    assert_eq!(from_source.status.code(), Some(1));
    Command::new(common::antt_program())
    common::write(path, out).expect("written");
    common::write(project.join("antt-project.json"), r#"{ "name": "t" }"#).expect("written");
    common::write(project.join("src/A.antt"), A).expect("written");
    common::write(project.join("src/B.antt"), B).expect("written");
    f["determined"] = serde_json::json!([null, null, "args", null, null]);
    f["name"] = "B.R.f".into();
    f["telescope"] = serde_json::json!([null, null, "b", null, null]);
    files
    for (file, text) in [
    for (key, to) in [("name", "B.R"), ("scope_name", "B.R")] {
    for (what, refusal, change) in forgeries {
    for file in of("A.B").chain(of("C")) {
    forge(&artifact_of_a(&cache), &|j| {
    let (mut head, mut pos) = (String::new(), 0);
    let (mut r, mut f) = (row(&mut theirs, "R").take(), row(&mut theirs, "R.f").take());
    let (mut todo, mut files) = (vec![dir.to_path_buf()], Vec::new());
    let (project, cache) = (fresh("foreign-project"), fresh("foreign-cache"));
    let _ = std::fs::remove_dir_all(&cache);
    let _ = std::fs::remove_dir_all(&project);
    let _ = std::fs::remove_dir_all(&project);
    let about_claims = |o: &Output| -> Vec<String> {
    let bytes = std::fs::read(path).expect("the artifact");
    let check_c = |args: &[&str]| {
    let checked = of("A.B")
    let checked = String::from_utf8_lossy(&std::fs::read(checked).expect("read")).into_owned();
    let forgeries: [Forgery; 19] = [
    let from_source = antt(
    let from_source = check_c(&["--no-cache"]);
    let line = checked
    let marker = std::fs::read(artifact_of_a(&cache)).expect("a marker");
    let marker = String::from_utf8_lossy(&marker);
    let met = check_c(&[]);
    let mut out = head.into_bytes();
    let mut theirs: serde_json::Value = serde_json::from_str(line.expect("a line")).expect("JSON");
    let of = |module: &'static str| {
    let out = antt_elab::artifact::resealed(&out).expect("a body line");
    let project = fresh("project");
    option_env!("CARGO_TARGET_TMPDIR")
    out.extend_from_slice(&bytes[pos..]);
    std::fs::create_dir_all(project.join("src")).expect("mkdir");
    std::fs::create_dir_all(project.join("src/A")).expect("mkdir");
    type Forgery = (&'static str, &'static str, fn(&mut serde_json::Value));
    while bytes[pos..].starts_with(b"--@ ") {
    while let Some(d) = todo.pop() {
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
  pub fst : Bool
  pub snd : Bool
  true false : Bool
  tt : Unit
";
";
#[test]
#[test]
-- (a field takes no name in the module's block: this is another `fst`)
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A cached module's INTERFACE line is bytes: it says which kernel item each of the module's names
//! honest, so that the kernel's re-check of them passes, and
//! is held to the item the kernel knows by the row's own name.
//! line that nothing held would have an honest importer, elaborated afresh under plain `antt check`, admitted for
//! stands for, and an importer's text is read through it. With the module's kernel items left
//! statements that are false as written. So every row
//! the file's digest made again, a forged
/// `f` with another argument implicit; `A.B` itself is elaborated. Read by those rows, `w` would be
/// A cached module's file may hold rows only for the module's own items. Here the file of `A` also
/// A's artifact under `dir`.
/// again, as whoever can write the cache directory can.
/// Each of these is false, or ill typed, as written: a check from source rejects all four.
/// has rows for the record type `R` of `A.B`, whose kernel names begin `A.` too, and for its field
/// The artifact at `path` with its interface object changed by `change` and its digest line made
/// well typed.
abbrev pub claim1 : Id Bool true false
abbrev pub claim2 : Empty
abbrev pub claim3 : (b : Bool) → Id Bool (not b) b
abbrev pub claim4 : (p : Pair) → Id Bool (fst p) p.fst
abbrev pub fst : Pair → Bool
abbrev pub idb : Bool → Bool
abbrev pub not : Bool → Bool
claim1 = refl
claim2 = tt
claim3 b = refl
claim4 p = refl
const A: &str = "pub data Empty : Type 0 where
const B: &str = "from t.A use Empty, Unit, tt, Bool, true, false, not, idb, Pair, fst
fn a_cached_module_with_rows_for_another_module_s_items_is_not_loaded() {
fn a_forged_interface_does_not_change_what_an_importers_names_mean() {
fn antt(project: &Path, cache: &Path, args: &[&str]) -> Output {
fn artifact_of_a(dir: &Path) -> PathBuf {
fn files_under(dir: &Path) -> Vec<PathBuf> {
fn forge(path: &Path, change: &dyn Fn(&mut serde_json::Value)) {
fn fresh(tag: &str) -> PathBuf {
fn row<'a>(iface: &'a mut serde_json::Value, name: &str) -> &'a mut serde_json::Value {
fst p = p.snd
idb b = b
mod common;
not false = true
not true = false
pub data Bool : Type 0 where
pub data Unit : Type 0 where
pub record Pair : Type 0 where
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
}
}
}
}
}
}
}
}
