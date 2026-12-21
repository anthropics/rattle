// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A cached module's INTERFACE line is bytes: it says which kernel item each of the module's names
//! stands for, and an importer's text is read through it. With the module's kernel items left
//! honest, so that the kernel's re-check of them passes, and
//! the file's digest made again, a forged
//! line that nothing held would have an honest importer, elaborated afresh under plain `antt check`, admitted for
//! statements that are false as written. So every row
//! is held to the item the kernel knows by the row's own name.

mod common;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const A: &str = "pub data Empty : Type 0 where

pub data Unit : Type 0 where
  tt : Unit

pub data Bool : Type 0 where
  true false : Bool

abbrev pub not : Bool → Bool
not true = false
not false = true

abbrev pub idb : Bool → Bool
idb b = b

pub record Pair : Type 0 where
  pub fst : Bool
  pub snd : Bool

-- (a field takes no name in the module's block: this is another `fst`)
abbrev pub fst : Pair → Bool
fst p = p.snd
";

/// Each of these is false, or ill typed, as written: a check from source rejects all four.
const B: &str = "from t.A use Empty, Unit, tt, Bool, true, false, not, idb, Pair, fst

abbrev pub claim1 : Id Bool true false
claim1 = refl

abbrev pub claim2 : Empty
claim2 = tt

abbrev pub claim3 : (b : Bool) → Id Bool (not b) b
claim3 b = refl

abbrev pub claim4 : (p : Pair) → Id Bool (fst p) p.fst
claim4 p = refl
";

fn fresh(tag: &str) -> PathBuf {
    option_env!("CARGO_TARGET_TMPDIR")
        .map_or_else(std::env::temp_dir, PathBuf::from)
        .join(format!(
            "antt-test-forged-interface-{tag}-{}",
            common::unique()
        ))
}

fn antt(project: &Path, cache: &Path, args: &[&str]) -> Output {
    Command::new(common::antt_program())
        .current_dir(project)
        .env("ANTT_CACHE_DIR", cache)
        .env_remove("ANTT_CACHE_DEBUG")
        .args(args)
        .output()
        .expect("antt runs")
}

/// A's artifact under `dir`.
fn artifact_of_a(dir: &Path) -> PathBuf {
    (files_under(dir).into_iter())
        .find(|p| p.file_name().is_some_and(|n| n == "t.A.oantt"))
        .unwrap_or_else(|| panic!("no artifact of A under {}", dir.display()))
}

fn files_under(dir: &Path) -> Vec<PathBuf> {
    let (mut todo, mut files) = (vec![dir.to_path_buf()], Vec::new());
    while let Some(d) = todo.pop() {
        for e in std::fs::read_dir(&d).expect("a directory").flatten() {
            match e.path() {
                p if p.is_dir() => todo.push(p),
                p => files.push(p),
            }
        }
    }
    files
}

/// The artifact at `path` with its interface object changed by `change` and its digest line made
/// again, as whoever can write the cache directory can.
fn forge(path: &Path, change: &dyn Fn(&mut serde_json::Value)) {
    let bytes = std::fs::read(path).expect("the artifact");
    let (mut head, mut pos) = (String::new(), 0);
    while bytes[pos..].starts_with(b"--@ ") {
        let end = pos
            + bytes[pos..]
                .iter()
                .position(|&b| b == b'\n')
                .expect("a line")
            + 1;
        let line = std::str::from_utf8(&bytes[pos..end]).expect("text");
        pos = end;
        if let Some(json) = line.strip_prefix("--@ interface ") {
            let mut iface: serde_json::Value = serde_json::from_str(json).expect("JSON");
            let before = iface.clone();
            change(&mut iface);
            assert_ne!(iface, before, "the forgery changed nothing");
            head += &format!("--@ interface {iface}\n");
            continue;
        }
        head += line;
        if line.starts_with("--@ body ") {
            break;
        }
    }
    let mut out = head.into_bytes();
    out.extend_from_slice(&bytes[pos..]);
    let out = antt_elab::artifact::resealed(&out).expect("a body line");
    common::write(path, out).expect("written");
}

fn row<'a>(iface: &'a mut serde_json::Value, name: &str) -> &'a mut serde_json::Value {
    (iface["globals"].as_array_mut().expect("globals").iter_mut())
        .find(|g| g["name"] == name)
        .unwrap_or_else(|| panic!("no row {name}"))
}

#[test]
fn a_forged_interface_does_not_change_what_an_importers_names_mean() {
    // what is forged, a word of the refusal it must meet, and the forgery
    type Forgery = (&'static str, &'static str, fn(&mut serde_json::Value));
    let forgeries: [Forgery; 19] = [
        // the audit's three at once, then one by one
        ("the audit's", "stands for the kernel's", |j| {
            row(j, "false")["kernel"]["con"] = 0.into();
            row(j, "Empty")["kernel"]["data"] = "t.A.Unit".into();
            row(j, "not")["kernel"]["def"] = "t.A.idb".into();
        }),
        (
            "`false` is the kernel's `true`",
            "the kernel's constructor `t.A.true`, not `t.A.false`",
            |j| row(j, "false")["kernel"]["con"] = 0.into(),
        ),
        (
            "`Empty` is the kernel's `Unit`",
            "the kernel's sort `t.A.Unit`, not `t.A.Empty`",
            |j| row(j, "Empty")["kernel"]["data"] = "t.A.Unit".into(),
        ),
        (
            "`not` is the kernel's `idb`",
            "the kernel's definition `t.A.idb`, not `t.A.not`",
            |j| row(j, "not")["kernel"]["def"] = "t.A.idb".into(),
        ),
        // a constructor number the declaration has not (once a panic)
        (
            "constructor 7 of `Bool`",
            "a constructor the kernel does not hold",
            |j| row(j, "false")["kernel"]["con"] = 7.into(),
        ),
        // the same exchanges made one step nearer the importer
        (
            "the rows `not` and `idb` exchange the names they answer to",
            "entered in scope under another name",
            |j| {
                row(j, "not")["scope_name"] = "idb".into();
                row(j, "idb")["scope_name"] = "not".into();
            },
        ),
        (
            "the rows `not` and `idb` exchange names whole",
            "stands for the kernel's definition",
            |j| {
                row(j, "not")["name"] = "tmp".into();
                row(j, "idb")["name"] = "not".into();
                row(j, "tmp")["name"] = "idb".into();
            },
        ),
        (
            "the exports `not` and `idb` exchange rows",
            "the export `",
            |j| {
                let exports = j["exports"].as_array_mut().expect("exports");
                let at = |exports: &[serde_json::Value], n: &str| {
                    (exports.iter().position(|e| e["spelling"] == n)).expect("exported")
                };
                let (a, b) = (at(exports, "not"), at(exports, "idb"));
                let (ga, gb) = (exports[a]["global"].clone(), exports[b]["global"].clone());
                exports[a]["global"] = gb;
                exports[b]["global"] = ga;
            },
        ),
        (
            "`false` is a constructor of `Unit`'s row",
            "not the type the kernel's constructor belongs to",
            |j| {
                let unit = (j["globals"].as_array().expect("globals").iter())
                    .position(|g| g["name"] == "Unit")
                    .expect("Unit");
                row(j, "false")["kind"]["con"] = unit.into();
            },
        ),
        // the export `fst`, the module's own definition, pointed at the field `Pair.fst`, which the
        // scope checker also knows as `fst`: claim4
        (
            "the export `fst` is of the field",
            "is of the field `Pair.fst`",
            |j| {
                let field = (j["globals"].as_array().expect("globals").iter())
                    .position(|g| g["name"] == "Pair.fst")
                    .expect("the field");
                let exports = j["exports"].as_array_mut().expect("exports");
                (exports.iter_mut().find(|e| e["spelling"] == "fst")).expect("exported")["global"] =
                    field.into();
            },
        ),
        ("sort 3 of `Bool`", "a sort the kernel does not hold", |j| {
            row(j, "Bool")["kernel"]["sort"] = 3.into()
