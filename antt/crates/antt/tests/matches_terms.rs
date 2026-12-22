










                            judge(d).err().map(|why| format!("{name}: {why}"))
                            let name = d.file_name().expect("a name").to_string_lossy();
                        .collect::<Vec<String>>()
                        .filter_map(|d| {
                        })
                    (dirs.iter().skip(w).step_by(workers))
                "src is refused as {:?}, {:?}; the rules' refusal is {kind:?}, {code:?}",
                "{module}: {} ({:?}, {:?}); wanted: {word}",
                let dirs = &dirs;
                s.kind, s.code
                s.spawn(move || {
                s.word, s.kind, s.code
                })
            "accepted" => "admitted",
            "accepted" if module["counts"]["admitted"] == 0 => "empty",
            "accepted:with-holes" => "with holes",
            "meta.json: `term_by` is `{by}`, and hand.antt says otherwise"
            "no document, exit status {:?}: {e}: {err}",
            "out-of-memory" | "out-of-stack" | "memory-limit" | "step-limit" => "could not tell",
            "rejected:user" => "refused",
            )),
            ));
            .all(|m| !dir.join(format!("{m}.antt")).is_file());
            .collect()
            .collect();
            .flat_map(|h| h.join().expect("a worker"))
            .iter()
            .map(|w| {
            // (a folder whose function needs no declaration of its own has an empty Prelude)
            // (a module that only waits on another's limit has that limit's word as its verdict)
            _ => "something else",
            _ if waits => "not reached",
            continue;
            None => wrong.push(format!("{module}: antt says nothing of it; wanted: {word}")),
            out.status.code()
            Some(_) => {}
            Some(s) if module == "Prelude" && s.word == "empty" => {}
            Some(s) if s.word != word => wrong.push(format!(
            text(&meta["refusal"]["code"]),
            text(&meta["refusal"]["kind"]),
            wrong.push("meta.json: a refused text's `refusal` has its `kind`".to_string());
            wrong.push(format!(
            })
        "admitted with holes" => ["with holes", "not reached", "not reached"],
        "admitted" => ["admitted", "admitted", "admitted"],
        "could not tell" => ["could not tell", "not reached", "not reached"],
        "fixtures/matches: {} of {} folders:\n{}",
        "refused" => ["refused", "not reached", "not reached"],
        "skipped" => ["not reached", "not reached", "not reached"],
        "stopped"
        && let Some(s) = says.get("src").filter(|s| s.word == "refused")
        (handles.into_iter())
        )
        ));
        );
        .arg(dir)
        .args(["--memory-limit", "1GiB"])
        .args(["report", "--no-cache", "--process-memory", "4GiB"])
        .args(more)
        .as_array()
        .as_str()
        .collect();
        .collect();
        .expect("antt runs");
        .filter(|p| p.join("antt-project.json").is_file())
        .filter_map(|m| Some((m["name"].as_str()?.rsplit('.').next()?, said(m))))
        .flatten())
        .into_iter()
        .map(|e| e.expect("an entry").path())
        .ok_or("meta.json has no `verdict`")?;
        .output()
        // (a declaration that is withheld for what it leaves undetermined has no error: the pseudo-kind of fixture_gate.rs)
        // (A task's own limit is to come before the process's, so that every folder ends with a document: the task's account sees under half
        // (what `src` rests on is itself not admitted)
        // of what the process holds on a match's account, `antt_matches::sem::Sem::holds`.)
        all.push(("Prelude", "admitted"));
        assert!(!stray, "{}: none of the modules is there", dir.display());
        dirs.len(),
        Err(wrong.join("; "))
        format!(
        if !dir.join(format!("{module}.antt")).is_file() {
        if kind.is_none() {
        let (kind, code) = (
        let err = String::from_utf8_lossy(&out.stderr);
        let handles: Vec<_> = (0..workers)
        let stray = MODULES
        let text = |v: &Value| v.as_str().map(str::to_string);
        match module["verdict"].as_str().unwrap_or("") {
        match says.get(module) {
        None => (None, None),
        None if module["counts"]["undetermined"] != 0 => (Some("Unsolved".to_string()), None),
        Ok(())
        other => return Err(format!("meta.json: `{other}` is no verdict")),
        Some(e) => (text(&e["kind"]), text(&e["matter"]["code"])),
        std::fs::read_to_string(dir.join("meta.json")).map_err(|e| format!("meta.json: {e}"))?;
        wrong.is_empty(),
        wrong.join("\n")
        wrong.len(),
        wrong.push(format!(
        wrong.push(format!("meta.json: `term_by` is `{by}`"));
        }
        }
        }
        }
        } else if (&s.kind, &s.code) != (&kind, &code) {
    );
    .collect();
    .filter_map(|d| d["errors"].get(0))
    // who wrote the term is what the folder is worth
    all.extend(["src", "stated", "agree"].into_iter().zip(of_src));
    assert!(
    assert!(dirs.len() >= 400, "only {} folders were found", dirs.len());
    code: Option<String>,
    dirs.sort();
    for (module, word) in wanted(verdict)? {
    for dir in &dirs {
    if !["a hand", "a program", "one model call", "none"].contains(&by) {
    if verdict != "skipped" {
    if verdict == "refused"
    if wrong.is_empty() {
    kind: Option<String>,
    let (kind, code) = match firsts.first() {
    let by = meta["term_by"].as_str().unwrap_or("");
    let doc: Value = serde_json::from_slice(&out.stdout).map_err(|e| {
    let firsts: Vec<&Value> = (module["declaration_reports"]
    let meta =
    let meta: Value = serde_json::from_str(&meta).map_err(|e| format!("meta.json: {e}"))?;
    let more = (meta["run_with"].as_array().into_iter().flatten()).filter_map(Value::as_str);
    let mut all = vec![("hand", "admitted"), ("law", "admitted")];
    let mut dirs: Vec<PathBuf> = (std::fs::read_dir(folder()).expect("fixtures/matches"))
    let mut wrong = Vec::new();
    let of_src = match verdict {
    let out = Command::new(common::antt_program())
    let says: BTreeMap<&str, Said> = (doc["modules"].as_array().into_iter().flatten())
    let text = |v: &Value| v.as_str().map(str::to_string);
    let verdict = meta["verdict"]
    let waits = !firsts.is_empty() && firsts.iter().all(|e| e["kind"] == "DependsOnUnadmitted");
    let word = if !module["stopped"].is_null() {
    let workers = 8;
    let wrong: Vec<String> = std::thread::scope(|s| {
    Ok(all)
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/matches")
    Said { word, kind, code }
    word: &'static str,
    {
    }
    }
    }
    }
    }
    }
    } else if (by == "none") == dir.join("hand.antt").is_file() {
    } else {
    } else {
    });
    })?;
    };
    };
    };
 {
#[derive(Debug, Clone, PartialEq)]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! `agree.antt` says that the two convert, by `refl` at open arguments. The kernel compares stuck eliminators whole, motives and methods
//! `fixtures/matches`: small projects that hold the compiler of matches to its rules (`docs/elaborator/matches`). In most of them a function as an
//! author writes it (`src.antt`) stands beside the term that the rules give for it (`hand.antt`). That term was NOT made by the compiler that it
//! checks: it was written by hand from the rules, or by another program of the rules (`meta.json`'s `term_by`).
//! code of its refusal, and beside many of them the remedy that the rules name. `fixtures/matches/README.md` says what a folder holds.
//! There is no list of folders that may fail: one that fails stays red until the compiler or the folder is mended.
//! too, so another order of binders or another side of an equation shows. The other folders hold texts that the rules refuse, each with the
/// - `admitted`: every declaration, and there is one. `empty`: there is none.
/// - `could not tell`: a limit was met. `stopped`: the file was not read to its end, so that the counts say nothing.
/// - `refused`. `not reached`: refused only because it rests on what another module does not give.
/// - `with holes`: accepted under `--allow-holes`, with a hole standing.
/// [`Said`] of an entry of `modules` in the document of `antt report DIR` (docs/tooling.md). The words:
/// antt run on one folder, held to its `meta.json`.
/// The modules that a folder can hold. `Lib.antt` names those that are there.
/// What antt says of one module: a word, and for a module that is refused the kind and the code of the first refusal in it.
/// What each module of a folder must be, by its `meta.json`'s `verdict`. A module that is not named here is not asked about.
const MODULES: [&str; 6] = ["Prelude", "src", "hand", "stated", "agree", "law"];
fn each_folder_is_judged_as_the_rules_say_and_the_compilers_term_converts_with_the_one_written_by_hand()
fn folder() -> PathBuf {
fn judge(dir: &Path) -> Result<(), String> {
fn said(module: &Value) -> Said {
fn wanted(verdict: &str) -> Result<Vec<(&'static str, &'static str)>, String> {
mod common;
struct Said {
use serde_json::Value;
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::process::Command;
}
}
}
}
}
}
