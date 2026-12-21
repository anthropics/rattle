// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `antt info`'s fillings, and `antt tokens`, through the built binary (docs/tooling.md, "What antt filled in"): the two
//! ways to ask, the text and the JSON, `--step-limit`, and the exit statuses. What is printed for
//! which blank is unit-tested in `antt_elab` (`tests/fillings.rs`), and that what is printed is
//! right is held over the libraries by `fillings_oracle.rs`; this pins the command line's wiring.

mod common;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

/// A directory of this test's own under cargo's target tmp dir, created.
fn fresh(tag: &str) -> PathBuf {
    let dir = option_env!("CARGO_TARGET_TMPDIR")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!(
            "antt-test-info-fillings-{tag}-{}",
            std::process::id()
        ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("a directory of the test's own");
    common::scratch_project(&dir);
    dir
}

fn antt(dir: &Path, args: &[&str]) -> Output {
    Command::new(common::antt_program())
        .env("ANTT_CACHE_DIR", dir.join("cache"))
        .current_dir(dir)
        .args(args)
        .output()
        .expect("antt runs")
}

fn said(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).into_owned()
}

const TEXT: &str = "\
pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev pub idf : {A : Type 0} → A → A
idf x = x

abbrev t : ℕ
t = idf {A = _} (idf zero)
";

/// `TEXT` with every blank written.
const WRITTEN: &str = "\
pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev pub idf : {A : Type 0} → A → A
idf x = x

abbrev t : ℕ
t = idf {A = ℕ} (idf {A = ℕ} zero)
";

fn changed(text: &str, fillings: &serde_json::Value) -> String {
    let (mut out, mut from) = (Vec::new(), 0);
    for c in fillings["edits"].as_array().expect("edits") {
        let n = |k: &str| c[k].as_u64().expect("a number") as usize;
        out.extend_from_slice(&text.as_bytes()[from..n("offset")]);
        out.extend_from_slice(c["insert"].as_str().expect("a text").as_bytes());
        from = n("offset") + n("delete");
    }
    out.extend_from_slice(&text.as_bytes()[from..]);
    String::from_utf8(out).expect("changes fall between characters")
}

#[test]
fn asked_of_a_file_it_gives_every_blank_and_the_changes_that_write_them() {
    let dir = fresh("file");
    common::write(dir.join("T.antt"), TEXT).expect("written");
    let out = antt(&dir, &["info", "--json", "T.antt"]);
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    let j: serde_json::Value = serde_json::from_str(&said(&out)).expect("one JSON object");
    assert_eq!(j["file"], "T.antt");
    let f = &j["fillings"];
    assert_eq!(f["stopped"], serde_json::Value::Null);
    let blanks = f["blanks"].as_array().expect("blanks");
    let kinds: Vec<&str> = blanks.iter().filter_map(|b| b["kind"].as_str()).collect();
    assert_eq!(kinds, ["underscore", "implicit"], "{f}");
    assert!(blanks.iter().all(|b| b["text"] == "ℕ"), "{f}");
    assert_eq!(
        (&blanks[1]["head"], &blanks[1]["argument"]),
        (&"idf".into(), &"A".into())
    );
    assert_eq!(
        blanks[0]["ask_at"],
        serde_json::json!({"line": 9, "column": 14})
    );
    assert_eq!(changed(TEXT, f), WRITTEN);
    // the text: one line for each blank, and the edits
    let text = said(&antt(&dir, &["info", "T.antt"]));
    assert!(
        text.contains("T.antt:9:14: `_` is `ℕ`\n")
            && text.contains("T.antt:9:18: {A} of `idf` is `ℕ`\n")
            && text.contains("make ALL these edits")
            && text.contains("  T.antt:9:14: replace `_` by `ℕ`\n")
            && text.contains("  T.antt:9:21: insert ` {A = ℕ}`\n"),
        "{text}"
    );
    std::fs::remove_dir_all(&dir).ok();
}

/// What `U` imports beside `TEXT`.
const COLORS: &str = "\
pub data Col : Type 0 where
  red : Col

pub data Is : Col → Type 0 where
  is : (c : Col) → Is c

abbrev pub Red : Type 0
Red = Is red

abbrev pub r : Red
r = is red

abbrev pub same : {c : Col} → Is c → Is c
same x = x

infixl 20 -◌

pub -◌ : Col → Col
-◌ c = c

abbrev pub Neg : Type 0
Neg = Is (- red)

abbrev pub n : Neg
n = is (- red)
";

/// `antt info --json U.antt`'s fillings, where `U` holds `text` and stands beside `T` (`TEXT`) and `Cols` (`COLORS`).
fn fillings_beside(dir: &Path, text: &str) -> serde_json::Value {
    common::write(dir.join("T.antt"), TEXT).expect("written");
    common::write(dir.join("Cols.antt"), COLORS).expect("written");
    common::write(dir.join("U.antt"), text).expect("written");
    let out = antt(dir, &["info", "--json", "U.antt"]);
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    let j: serde_json::Value = serde_json::from_str(&said(&out)).expect("one JSON object");
    j["fillings"].clone()
}

/// A solution can name what the file does not bring in: here `red`, where `U` brings other names of `Cols`. The texts then
/// write its whole path.
/// (Both texts are refused at `red` in one elaboration. That moves the name on by one way of writing it, not by two.)
#[test]
fn a_name_that_the_file_does_not_bring_in_is_written_whole() {
    let dir = fresh("whole");
    let u = "\
from scratch.Cols use Red, r, same
from scratch.T use ℕ, zero, idf

abbrev pub a : ℕ
a = idf zero

abbrev pub b : Red
b = same r

abbrev pub b' : Red
b' = same r
";
    let f = fillings_beside(&dir, u);
    let blanks = f["blanks"].as_array().expect("blanks");
    let texts: Vec<&str> = blanks.iter().filter_map(|b| b["text"].as_str()).collect();
    assert_eq!(texts, ["ℕ", "scratch.Cols.red", "scratch.Cols.red"], "{f}");
    let written = "\
from scratch.Cols use Red, r, same
from scratch.T use ℕ, zero, idf

abbrev pub a : ℕ
a = idf {A = ℕ} zero

abbrev pub b : Red
b = same {c = scratch.Cols.red} r

abbrev pub b' : Red
b' = same {c = scratch.Cols.red} r
";
    assert_eq!(changed(u, &f), written);
    common::write(dir.join("U.antt"), written).expect("written");
    let out = antt(&dir, &["check", "U.antt"]);
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    std::fs::remove_dir_all(&dir).ok();
}

/// A name of a module that the file reaches only through another is written whole: `U` imports `W`, which imports `Cols`.
#[test]
fn a_name_of_a_module_that_the_file_does_not_import_is_written_whole() {
    let dir = fresh("whole-new-module");
    let w = "\
from scratch.Cols use Col, Is, Red, r

abbrev pub Red' : Type 0
Red' = Red

abbrev pub w : Red'
w = r

abbrev pub same' : {c : Col} → Is c → Is c
same' x = x
";
    common::write(dir.join("W.antt"), w).expect("written");
    let u = "from scratch.W use Red', w, same'\n\nabbrev pub b : Red'\nb = same' w\n";
    let f = fillings_beside(&dir, u);
    let written = "from scratch.W use Red', w, same'\n\nabbrev pub b : Red'\nb = same' {c = scratch.Cols.red} w\n";
    assert_eq!(changed(u, &f), written, "{f}");
    common::write(dir.join("U.antt"), written).expect("written");
    let out = antt(&dir, &["check", "U.antt"]);
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    std::fs::remove_dir_all(&dir).ok();
}

/// An instance is written whole: a `use` line would offer it to the look-up in `q`, which has a hole and so is compared by its status alone.
#[test]
fn an_instance_is_written_whole() {
    let dir = fresh("whole-instance");
    let w = "\
from scratch.T use ℕ, zero

pub record C : Type 0 where
  pub v : ℕ

pub data Of (c : C) : Type 0 where
  of : Of c

instance pub far : C
far = record { v = zero }

pub a : Of far
a = of

pub un : {c : C} → Of c → ℕ
un x = zero

pub found : ⦃c : C⦄ → Type 0
found = ℕ
";
    common::write(dir.join("W.antt"), w).expect("written");
    let u = |c: &str| {
        format!(
            "from scratch.T use ℕ, zero\nfrom scratch.W use C, a, un, found\n\ninstance near : C\nnear = record {{ v = zero }}\n\nt : ℕ\nt = un{c} a\n\nq : found\nq = ?\n"
        )
    };
    let f = fillings_beside(&dir, &u(""));
    assert_eq!(changed(&u(""), &f), u(" {c = scratch.W.far}"), "{f}");
    std::fs::remove_dir_all(&dir).ok();
}

/// Where the file's own scope covers the library's name, the path stands behind `package.`, or it would be read in that scope: under a declaration, under a
/// name that a line brings, and under a child. The changed text checks.
#[test]
fn under_a_cover_the_path_begins_at_the_libraries() {
    let dir = fresh("whole-under-a-cover");
    for (what, header, below) in [
        (
            "a declaration",
            "",
            "\nabbrev scratch : Type 1\nscratch = Type 0\n",
        ),
        (
            "a name that a line brings",
            "use package.scratch.T as scratch\n",
            "",
        ),
        ("a child", "mod scratch\n", ""),
    ] {
        // (last, since whoever writes a file here gives each file a `mod` line)
        if what == "a child" {
            std::fs::create_dir_all(dir.join("U")).expect("a folder");
            common::write(dir.join("U/scratch.antt"), "").expect("written");
        }
        let text = |c: &str| {
            format!(
                "{header}from package.scratch.Cols use Red, r, same\n\nabbrev pub b : Red\nb = same{c} r\n{below}"
            )
        };
        let u = text("");
        let f = fillings_beside(&dir, &u);
        let written = text(" {c = package.scratch.Cols.red}");
        assert_eq!(changed(&u, &f), written, "{what}: {f}");
        common::write(dir.join("U.antt"), written).expect("written");
        let out = antt(&dir, &["check", "U.antt"]);
        assert_eq!(out.status.code(), Some(0), "{what}: {out:?}");
    }
    std::fs::remove_dir_all(&dir).ok();
}

/// A file whose header has a glob gets its fillings, alone and in a group, and through a row that denotes a module. A name that the glob brings is written bare, and the
/// changed text checks. (The editor's table has two rows that begin where the glob's path begins: the module's part of the path, and the whole token.)
#[test]
fn a_file_with_a_glob_gets_its_fillings() {
    let dir = fresh("glob");
    std::fs::create_dir_all(dir.join("U")).expect("a folder");
    common::write(dir.join("U/Kid.antt"), COLORS).expect("written");
    common::write(dir.join("U/Way.antt"), "pub use scratch.U.Kid as K\n").expect("written");
    for glob in [
        "from scratch.U.Kid use *",
        "from scratch.U use Kid.*",
        "from scratch.U.Way.K use *",
    ] {
        let u = format!("pub mod Kid\nmod Way\n{glob}\n\nabbrev pub b : Red\nb = same r\n");
        let f = fillings_beside(&dir, &u);
        let written =
            format!("pub mod Kid\nmod Way\n{glob}\n\nabbrev pub b : Red\nb = same {{c = red}} r\n");
        assert_eq!(changed(&u, &f), written, "{glob}: {f}");
        common::write(dir.join("U.antt"), written).expect("written");
        let out = antt(&dir, &["check", "U.antt"]);
        assert_eq!(out.status.code(), Some(0), "{glob}: {out:?}");
    }
    std::fs::remove_dir_all(&dir).ok();
}

/// A name that the module under a qualifier passes on is written behind that qualifier, and no line is added: `U` has `use scratch.W`, and `W` says
/// `pub from scratch.Cols use red`.
#[test]
fn a_name_that_a_qualifiers_module_passes_on_is_written_behind_the_qualifier() {
    let dir = fresh("behind-a-passer");
    let w = "\
from scratch.Cols use Col, Is, Red, r
pub from scratch.Cols use red

abbrev pub Red' : Type 0
Red' = Red

abbrev pub w : Red'
w = r

abbrev pub same' : {c : Col} → Is c → Is c
same' x = x
";
    common::write(dir.join("W.antt"), w).expect("written");
    let u =
        "use scratch.W\nfrom scratch.W use Red', w, same'\n\nabbrev pub b : Red'\nb = same' w\n";
    let f = fillings_beside(&dir, u);
    let written = "use scratch.W\nfrom scratch.W use Red', w, same'\n\nabbrev pub b : Red'\nb = same' {c = W.red} w\n";
    assert_eq!(changed(u, &f), written, "{f}");
    common::write(dir.join("U.antt"), written).expect("written");
    let out = antt(&dir, &["check", "U.antt"]);
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    std::fs::remove_dir_all(&dir).ok();
}

/// The header gives no spelling for a constructor whose spelling another constructor of its module shares: it is written behind its data type. So is a
/// constructor whose type alone the header brings, and no `use` line is added. The declared name is tried first: a
/// constructor that the header brings, and whose name a later module of the session declares too, stays bare. And a field's function,
/// whose declared name holds a dot, is written behind its module's qualifier.
#[test]
fn a_constructor_is_written_behind_its_data_type_where_it_has_no_way_of_its_own() {
    let dir = fresh("behind-its-type");
    let twin = "\
pub data Col : Type 0 where
  red : Col

pub data Hue : Type 0 where
  red : Hue

pub data Is : Col → Type 0 where
  is : (c : Col) → Is c

abbrev pub r : Is Col.red
r = is Col.red

abbrev pub same : {c : Col} → Is c → Is c
same x = x
";
    common::write(dir.join("Twin.antt"), twin).expect("written");
    let later = "from scratch.Cols use Col\n\npub data Hue : Type 0 where\n  red : Hue\n";
    common::write(dir.join("Later.antt"), later).expect("written");
    let rec = "\
pub data Col : Type 0 where
  red : Col

pub record R : Type 0 where
  pub f : Col

pub data By : (R → Col) → Type 0 where
  by : (g : R → Col) → By g

abbrev pub m : By R.f
m = by R.f

abbrev pub same : {g : R → Col} → By g → By g
same x = x
";
    common::write(dir.join("Rec.antt"), rec).expect("written");
    let nat = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev pub r : {a : ℕ} → Path ℕ a a\nr {a = a} = λ i. a\n";
    common::write(dir.join("N.antt"), nat).expect("written");
    for (u, written) in [
        (
            "use scratch.Twin as Q\n\nabbrev pub b : Q.Is Q.Col.red\nb = Q.same Q.r\n",
            "use scratch.Twin as Q\n\nabbrev pub b : Q.Is Q.Col.red\nb = Q.same {c = Q.Col.red} Q.r\n",
        ),
        (
            "from scratch.Twin use Col, Is, r, same\n\nabbrev pub b : Is Col.red\nb = same r\n",
            "from scratch.Twin use Col, Is, r, same\n\nabbrev pub b : Is Col.red\nb = same {c = Col.red} r\n",
        ),
        // (a spelling that nothing shares: `Cols` has one `red`, which a variable of the file's is spelled like, so that no line can bring it)
        (
            "from scratch.Cols use Col, Red, r, same\n\nabbrev pub keep : Col → Col\nkeep red = red\n\nabbrev pub b : Red\nb = same r\n",
            "from scratch.Cols use Col, Red, r, same\n\nabbrev pub keep : Col → Col\nkeep red = red\n\nabbrev pub b : Red\nb = same {c = Col.red} r\n",
        ),
        // (brought bare, and declared again by a module that comes later in the session)
        (
            "from scratch.Cols use Col, Red, red, r, same\nfrom scratch.Later use Hue\n\nabbrev pub b : Red\nb = same r\n",
            "from scratch.Cols use Col, Red, red, r, same\nfrom scratch.Later use Hue\n\nabbrev pub b : Red\nb = same {c = red} r\n",
        ),
        // (two texts are refused at one name, and the first refusal has the second text written anew)
        (
            "from scratch.N use ℕ, r\n\nx : Path ℕ 2 2\nx = r\n\ny : Path ℕ 1 1\ny = r\n",
            "from scratch.N use ℕ, r\n\nx : Path ℕ 2 2\nx = r {a = ℕ.suc (ℕ.suc ℕ.zero)}\n\ny : Path ℕ 1 1\ny = r {a = ℕ.suc ℕ.zero}\n",
        ),
        // (a field's function)
        (
            "use scratch.Rec as Q\n\nabbrev pub b : Q.By Q.R.f\nb = Q.same Q.m\n",
            "use scratch.Rec as Q\n\nabbrev pub b : Q.By Q.R.f\nb = Q.same {g = Q.R.f} Q.m\n",
        ),
    ] {
        let f = fillings_beside(&dir, u);
        assert_eq!(changed(u, &f), written, "{f}");
        common::write(dir.join("U.antt"), written).expect("written");
        let out = antt(&dir, &["check", "U.antt"]);
        assert_eq!(out.status.code(), Some(0), "{out:?}");
    }
    std::fs::remove_dir_all(&dir).ok();
}

/// An operator's name is written whole.
#[test]
fn an_operator_is_written_whole() {
    let dir = fresh("whole-dash");
    let u = "from scratch.Cols use Neg, n, same\n\nabbrev pub b : Neg\nb = same n\n";
    let f = fillings_beside(&dir, u);
    let written = changed(u, &f);
    assert!(written.contains("scratch.Cols.-◌ "), "{f}");
    common::write(dir.join("U.antt"), &written).expect("written");
    let out = antt(&dir, &["check", "U.antt"]);
    assert_eq!(out.status.code(), Some(0), "{written}\n{out:?}");
    std::fs::remove_dir_all(&dir).ok();
}

/// Where the file has a `red` of its own, a declaration or a variable, the constructor is written whole, and the header stays.
#[test]
fn a_name_that_the_file_has_for_something_else_is_written_whole() {
    let dir = fresh("whole-taken");
    for own in ["red : ℕ\nred = zero\n", "keep : ℕ → ℕ\nkeep red = red\n"] {
        let u = |c: &str| {
            format!(
                "from scratch.T use ℕ, zero\nfrom scratch.Cols use Red, r, same\n\nabbrev pub b : Red\nb = same{c} r\n\n{own}"
            )
        };
        let f = fillings_beside(&dir, &u(""));
        assert_eq!(changed(&u(""), &f), u(" {c = scratch.Cols.red}"), "{f}");
    }
    std::fs::remove_dir_all(&dir).ok();
}

/// A blank goes by the signature of the function that the text calls, whatever another module declares under that name.
#[test]
fn a_blank_goes_by_the_function_that_is_called() {
    let dir = fresh("namesake");
    let w = "from scratch.T use ℕ\n\npub idf : ℕ → ℕ\nidf n = n\n\npub it : ℕ\nit = ℕ.zero\n";
    common::write(dir.join("W.antt"), w).expect("written");
    for lines in [["T use ℕ, idf", "W use it"], ["W use it", "T use ℕ, idf"]] {
        let u = |a: &str| {
            let [one, other] = lines;
            format!("from scratch.{one}\nfrom scratch.{other}\n\nb : ℕ\nb = idf{a} it\n")
        };
        let f = fillings_beside(&dir, &u(""));
        assert_eq!(changed(&u(""), &f), u(" {A = ℕ}"), "{f}");
    }
    std::fs::remove_dir_all(&dir).ok();
}

/// What a `use` line gives a name is not written again, in a blank's text or before its place.
#[test]
fn a_name_that_passes_terms_is_written_without_them() {
    let dir = fresh("applied");
    let w = "mod W {A : Type 0} (a : A) where\n\npub data D : Type 0 where\n  d : D\n\npub k : {B : Type 0} → B → A\nk b = a\n";
    common::write(dir.join("W.antt"), w).expect("written");
    let u = |[a, b, c, e]: [&str; 4]| {
        format!(
            "from scratch.T use ℕ, zero, suc, idf\nfrom scratch.W{a} zero use D, k\nuse scratch.W{a} (suc zero) as S\n\n\
             f : D → S.D → ℕ\nf x y = k{b} (idf{b} x)\n\ng : S.D → ℕ\ng y = S.k{c} y\n\n\
             h : (n : ℕ) → scratch.W.D{a} n → ℕ\nh n y = k{e} y\n"
        )
    };
    let f = fillings_beside(&dir, &u([""; 4]));
    let [of_b, of_c, of_e] = ["D", "S.D", "scratch.W.D n"].map(|it| format!(" {{B = {it}}}"));
    let written = u([" {A = ℕ}", &of_b, &of_c, &of_e]).replace("idf {B", "idf {A");
    assert_eq!(changed(&u([""; 4]), &f), written, "{f}");
    std::fs::remove_dir_all(&dir).ok();
}

/// Holds `answer`, one of `antt tokens` or of `antt info --json`, to the readers that stand beside its writers in `antt_lsp::info`: each word of a
/// closed set is read as a value, and the keys of each site, and of each entry of `files`, as what it lies in. Adds to `read` how many were read: kinds,
/// bounds, severities, sites in a file, and sites in a compiled-in text. (No host is here to build a module.)
fn reads_back(answer: &serde_json::Value, read: &mut [usize; 5]) {
    use antt_lsp::info::{Home, cut_named, kind_named, severity_named};
    let list = |v: &serde_json::Value| v.as_array().cloned().unwrap_or_default();
    let mut home = |site: &serde_json::Value, file: &serde_json::Value| {
        let (within, file) = (site["in"].as_str(), file.as_str());
        let (within, file) = (within.expect("a word"), file.expect("a string"));
        match Home::read(within, file, site["name"].as_str()) {
            Some(Home::File(_)) => read[3] += 1,
            Some(Home::Prelude(_)) => read[4] += 1,
            Some(Home::Built(_)) | None => panic!("{site} beside {file}"),
        }
    };
    let rows = match answer.get("tokens") {
        Some(rows) => list(rows),
        None => vec![answer.clone()],
    };
    let (mut kinds, mut cuts) = (0, 0);
    for row in &rows {
        if let Some(kind) = row["token"]["kind"].as_str() {
            assert!(kind_named(kind).is_some(), "{row}");
            kinds += 1;
        }
        for site in list(&row["definitions"]).iter().chain(row.get("made_from")) {
            home(site, &site["file"]);
        }
        for brought in list(&row["brings"]).iter().chain(&list(&row["joins"])) {
            let kind = brought["kind"].as_str().expect("a word");
            assert!(kind_named(kind).is_some(), "{row}");
            kinds += 1;
            assert!(brought["unfoldable"].is_boolean(), "{row}");
            for site in list(&brought["definitions"]) {
                home(&site, &site["file"]);
            }
        }
        for text in ["declared", "instantiated"] {
            if let Some(by) = row["hover"]["cut"][text].as_str() {
                assert!(cut_named(by).is_some(), "{row}");
                cuts += 1;
            }
        }
    }
    let (files, files_in) = (list(&answer["files"]), list(&answer["files_in"]));
    assert_eq!(files.len(), files_in.len(), "{answer}");
    for (file, within) in files.iter().zip(&files_in) {
        home(within, file);
    }
    read[0] += kinds;
    read[1] += cuts;
    for d in list(&answer["diagnostics"]) {
        let severity = d["severity"].as_str().expect("a word");
        assert!(severity_named(severity).is_some(), "{d}");
        read[2] += 1;
    }
}

/// The row of a glob, `from a.b use *`, has one more key, `brings`, in `antt tokens` and in `antt info --json` alike: what the glob brings into the file, which the text
/// does not show. The answer is the same with no cache, into an empty cache and over a full one. A glob that brings nothing has the empty list, one that is
/// refused has no such key, and no other row has it. The text form has a line for each name.
#[test]
fn a_globs_row_says_what_the_glob_brings() {
    let dir = fresh("globs");
    std::fs::create_dir_all(dir.join("src/F")).expect("a directory");
    // (the headers are written by hand)
    let write = |file: &str, text: &str| std::fs::write(dir.join(file), text).expect("written");
    let project = r#"{ "name": "p" }"#;
    write("antt-project.json", project);
    write("src/Lib.antt", "pub mod F\npub mod Other\n");
    write("src/Other.antt", "pub o : Type 1\no = Type 0\n");
    let f = "mod K\nmod Idle\npub from p.F.K use *\nfrom p.F.Idle use *\n";
    write("src/F.antt", f);
    // (it passes on a name of a third file)
    let k = "pub from p.Other use o\n\npub data C : Type 0 where\n  c : C\n\npub k : C\nk = c\n\nhidden : C\nhidden = c\n";
    write("src/F/K.antt", k);
    write("src/F/Idle.antt", "hidden : Type 1\nhidden = Type 0\n");
    let mut read = [0; 5];
    let mut json = |args: &[&str]| -> serde_json::Value {
        let out = antt(&dir, args);
        assert_eq!(out.status.code(), Some(0), "{out:?}");
        let answer = serde_json::from_str(&said(&out)).expect("one JSON object");
        reads_back(&answer, &mut read);
        answer
    };
    let whole = json(&["tokens", "--no-cache", "src/F.antt"]);
    assert_eq!(whole["diagnostics"], serde_json::json!([]), "{whole}");
    assert_eq!(whole["version"], 3);
    for filled in ["into an empty cache", "over a full one"] {
        assert_eq!(json(&["tokens", "src/F.antt"]), whole, "{filled}");
    }
    let rows = whole["tokens"].as_array().expect("tokens");
    let globs: Vec<&serde_json::Value> = (rows.iter())
        .filter(|row| row.get("brings").is_some())
        .collect();
    let [of_k, of_idle] = globs[..] else {
        panic!("two rows: {globs:?}")
    };
    assert_eq!(
        (&of_k["token"]["text"], &of_k["token"]["kind"]),
        (&"p.F.K".into(), &"module".into())
    );
    // (the token itself leads to the module's file)
    let file = &of_k["definitions"][0]["file"];
    assert!(
        file.as_str().is_some_and(|f| f.ends_with("/src/F/K.antt")),
        "{of_k}"
    );
    let file = file.as_str().expect("a path");
    let other = file.replace("/src/F/K.antt", "/src/Other.antt");
    let site = |file: &str, line: u32, column: u32, end: u32| serde_json::json!([{"file": file, "in": "file", "line": line, "column": column, "end_column": end}]);
    assert_eq!(
        of_k["brings"],
        serde_json::json!([
            {"name": "C", "kind": "data-type", "definitions": site(file, 3, 10, 11), "unfoldable": false},
            {"name": "c", "kind": "constructor", "definitions": site(file, 4, 3, 4), "unfoldable": false},
            {"name": "k", "kind": "definition", "definitions": site(file, 6, 5, 6), "unfoldable": false},
            {"name": "o", "kind": "definition", "definitions": site(&other, 1, 5, 6), "unfoldable": false},
        ])
    );
    assert_eq!(of_idle["token"]["text"], "p.F.Idle");
    assert_eq!(of_idle["brings"], serde_json::json!([]));
    // (neither joins a leaf)
    for row in [of_k, of_idle] {
        assert_eq!(row["joins"], serde_json::json!([]), "{row}");
    }
    // asked at the one position
    for (position, row) in [("src/F.antt:3:10", of_k), ("src/F.antt:4:6", of_idle)] {
        let asked = json(&["info", "--json", position]);
        assert_eq!(asked["brings"], row["brings"], "{position}");
    }
    assert_eq!(
        json(&["info", "--json", "src/F.antt:1:5"]).get("brings"),
        None
    );
    let text = said(&antt(&dir, &["info", "src/F.antt:3:10"]));
    let shown = format!(
        "src/F.antt:3:10: module `p.F.K`\n  defined at:  {file}:1:1\n  brings:      data-type `C`, defined at {file}:3:10\n  \
         brings:      constructor `c`, defined at {file}:4:3\n  brings:      definition `k`, defined at {file}:6:5\n  \
         brings:      definition `o`, defined at {other}:1:5\n"
    );
    assert!(text.starts_with(&shown), "{text}");
    let text = said(&antt(&dir, &["info", "src/F.antt:4:6"]));
    assert!(text.contains("\n  brings:      nothing\n"), "{text}");
    // a glob that is refused lacks the key, and the globs that were read before it keep it
    write("src/F.antt", &format!("{f}from p.Other use *\n"));
    let refused = json(&["tokens", "src/F.antt"]);
    assert_eq!(refused["diagnostics"][0]["severity"], "error", "{refused}");
    let with_the_key: Vec<&serde_json::Value> =
        (refused["tokens"].as_array().expect("tokens").iter())
            .filter(|row| row.get("brings").is_some())
            .map(|row| &row["token"]["text"])
            .collect();
    assert_eq!(with_the_key, ["p.F.K", "p.F.Idle"]);
    std::fs::remove_dir_all(&dir).ok();
}

/// On a glob's row each entry of `brings` says whether the glob passes on the right to unfold the name, which the line's own `unfoldable` does not tell. A second key,
/// `joins`, lists the names of the file's leaves whose rows the glob's marks join, which are not among what it brings. Both are the same in `antt tokens` and in
/// `antt info --json`, with no cache, into an empty cache and over a full one. The text form says which names are passed on unfoldable, and has a line for each name that is joined.
#[test]
fn a_globs_row_says_what_comes_unfoldable_and_what_the_glob_joins() {
    let dir = fresh("glob-marks");
    std::fs::create_dir_all(dir.join("src/Top")).expect("a directory");
    // (the headers are written by hand)
    let write = |file: &str, text: &str| std::fs::write(dir.join(file), text).expect("written");
    let project = r#"{ "name": "p" }"#;
    write("antt-project.json", project);
    write("src/Lib.antt", "pub mod Top\npub mod Src\n");
    write("src/Src.antt", "unfoldable pub u : Type 1\nu = Type 0\n");
    write("src/Top/Sh.antt", "pub from p.Src use u\n");
    let inner = "pub kept : Type 1\nkept = Type 0\n\nunfoldable pub routed : Type 1\nrouted = Type 0\n\nunfoldable pub free : Type 1\nfree = Type 0\n";
    write("src/Top/Inner.antt", inner);
    let top = "mod Sh\nmod Inner\nunfoldable pub from p.Top.Sh use *\nfrom p.Top.Inner use kept\npub from p.Top.Inner use routed\nunfoldable pub from p.Top.Inner use *\n";
    write("src/Top.antt", top);
    let mut read = [0; 5];
    let mut json = |args: &[&str]| -> serde_json::Value {
        let out = antt(&dir, args);
        assert_eq!(out.status.code(), Some(0), "{out:?}");
        let answer = serde_json::from_str(&said(&out)).expect("one JSON object");
        reads_back(&answer, &mut read);
        answer
    };
    let whole = json(&["tokens", "--no-cache", "src/Top.antt"]);
    assert_eq!(whole["diagnostics"], serde_json::json!([]), "{whole}");
    assert_eq!(whole["version"], 3);
    for filled in ["into an empty cache", "over a full one"] {
        assert_eq!(json(&["tokens", "src/Top.antt"]), whole, "{filled}");
    }
    let rows = whole["tokens"].as_array().expect("tokens");
    let globs: Vec<&serde_json::Value> = (rows.iter())
        .filter(|row| row.get("joins").is_some())
        .collect();
    let [of_sh, of_inner] = globs[..] else {
        panic!("two rows: {globs:?}")
    };
    let file = |name: &str| {
        let top = of_sh["definitions"][0]["file"].as_str().expect("a path");
        top.replace("/src/Top/Sh.antt", name)
    };
    let (src, inner) = (file("/src/Src.antt"), file("/src/Top/Inner.antt"));
