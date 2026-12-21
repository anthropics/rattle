// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `fixtures/matches`: small projects that hold the compiler of matches to its rules (`docs/elaborator/matches`). In most of them a function as an
//! author writes it (`src.antt`) stands beside the term that the rules give for it (`hand.antt`). That term was NOT made by the compiler that it
//! checks: it was written by hand from the rules, or by another program of the rules (`meta.json`'s `term_by`).
//! `agree.antt` says that the two convert, by `refl` at open arguments. The kernel compares stuck eliminators whole, motives and methods
//! too, so another order of binders or another side of an equation shows. The other folders hold texts that the rules refuse, each with the
//! code of its refusal, and beside many of them the remedy that the rules name. `fixtures/matches/README.md` says what a folder holds.
//!
//! There is no list of folders that may fail: one that fails stays red until the compiler or the folder is mended.

mod common;

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;

use serde_json::Value;

fn folder() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/matches")
}

/// The modules that a folder can hold. `Lib.antt` names those that are there.
const MODULES: [&str; 6] = ["Prelude", "src", "hand", "stated", "agree", "law"];

/// What antt says of one module: a word, and for a module that is refused the kind and the code of the first refusal in it.
#[derive(Debug, Clone, PartialEq)]
struct Said {
    word: &'static str,
    kind: Option<String>,
    code: Option<String>,
}

/// [`Said`] of an entry of `modules` in the document of `antt report DIR` (docs/tooling.md). The words:
/// - `admitted`: every declaration, and there is one. `empty`: there is none.
/// - `with holes`: accepted under `--allow-holes`, with a hole standing.
/// - `refused`. `not reached`: refused only because it rests on what another module does not give.
/// - `could not tell`: a limit was met. `stopped`: the file was not read to its end, so that the counts say nothing.
fn said(module: &Value) -> Said {
    let firsts: Vec<&Value> = (module["declaration_reports"]
        .as_array()
        .into_iter()
        .flatten())
    .filter_map(|d| d["errors"].get(0))
    .collect();
    let text = |v: &Value| v.as_str().map(str::to_string);
    let (kind, code) = match firsts.first() {
        Some(e) => (text(&e["kind"]), text(&e["matter"]["code"])),
        // (a declaration that is withheld for what it leaves undetermined has no error: the pseudo-kind of fixture_gate.rs)
        None if module["counts"]["undetermined"] != 0 => (Some("Unsolved".to_string()), None),
        None => (None, None),
    };
    let waits = !firsts.is_empty() && firsts.iter().all(|e| e["kind"] == "DependsOnUnadmitted");
    let word = if !module["stopped"].is_null() {
        "stopped"
    } else {
        match module["verdict"].as_str().unwrap_or("") {
            "accepted" if module["counts"]["admitted"] == 0 => "empty",
            "accepted" => "admitted",
            "accepted:with-holes" => "with holes",
            // (a module that only waits on another's limit has that limit's word as its verdict)
            _ if waits => "not reached",
            "rejected:user" => "refused",
            "out-of-memory" | "out-of-stack" | "memory-limit" | "step-limit" => "could not tell",
            _ => "something else",
        }
    };
    Said { word, kind, code }
}

/// What each module of a folder must be, by its `meta.json`'s `verdict`. A module that is not named here is not asked about.
fn wanted(verdict: &str) -> Result<Vec<(&'static str, &'static str)>, String> {
    let of_src = match verdict {
        "admitted" => ["admitted", "admitted", "admitted"],
        "admitted with holes" => ["with holes", "not reached", "not reached"],
        "refused" => ["refused", "not reached", "not reached"],
        "could not tell" => ["could not tell", "not reached", "not reached"],
        // (what `src` rests on is itself not admitted)
        "skipped" => ["not reached", "not reached", "not reached"],
        other => return Err(format!("meta.json: `{other}` is no verdict")),
    };
    let mut all = vec![("hand", "admitted"), ("law", "admitted")];
    if verdict != "skipped" {
        all.push(("Prelude", "admitted"));
    }
    all.extend(["src", "stated", "agree"].into_iter().zip(of_src));
    Ok(all)
}

/// antt run on one folder, held to its `meta.json`.
fn judge(dir: &Path) -> Result<(), String> {
    let meta =
        std::fs::read_to_string(dir.join("meta.json")).map_err(|e| format!("meta.json: {e}"))?;
    let meta: Value = serde_json::from_str(&meta).map_err(|e| format!("meta.json: {e}"))?;
    let verdict = meta["verdict"]
        .as_str()
        .ok_or("meta.json has no `verdict`")?;
    let more = (meta["run_with"].as_array().into_iter().flatten()).filter_map(Value::as_str);
    let out = Command::new(common::antt_program())
        // (A task's own limit is to come before the process's, so that every folder ends with a document: the task's account sees under half
        // of what the process holds on a match's account, `antt_matches::sem::Sem::holds`.)
        .args(["report", "--no-cache", "--process-memory", "4GiB"])
        .args(["--memory-limit", "1GiB"])
