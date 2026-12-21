










                            wrong.push(format!("{twin}: antt says `{says}`; listed: {listed:?}"));
                        if says != "accept" && Some(says.as_str()) != listed {
                        let listed = refused.get(twin).map(String::as_str);
                        let says = verdict(&scratch(&format!("twin-{w}")), &text);
                        let text = std::fs::read_to_string(out.join(twin)).expect("a twin");
                        }
                    "{}: {name}: antt says `{says}`; its line says `{verdict_wanted}`",
                    file.display()
                    for twin in twins.iter().skip(w).step_by(workers) {
                    let mut wrong = Vec::new();
                    wrong
                    }
                " panic"
                ""
                "{name}: antt says `{says}`; right is `{right}`; trunk said `{trunk}`"
                ));
                .file_name()
                .into_owned()
                .to_string_lossy()
                let (twins, refused, out) = (&twins, &refused, &out);
                s.spawn(move || {
                wrong.push(format!(
                })
            ));
            .arg(&file)
            .args(&args)
            .args(more)
            .collect()
            .collect();
            .collect();
            .expect("antt runs");
            .filter_map(|l| l.split_once(".antt:")?.1.splitn(3, ':').nth(2))
            .filter_map(|rest| rest.split_whitespace().next())
            .flat_map(|h| h.join().expect("a worker"))
            .map(|kind| format!("reject {}", kind.trim_end_matches(':')))
            .map(|r| (r[0].clone(), r[1].clone()))
            .map(|w| {
            .next()
            .output()
            .unwrap_or_else(|| format!("reject, and no kind was read in: {said}")),
            e.expect("an entry")
            format!("accept{}{panic}", if holes { "-with-holes" } else { "" })
            if says != verdict_wanted {
            let (line, text) = entry.split_once('\n').expect("a text after its line");
            let (name, verdict_wanted) = line.split_once('\t').expect("a name, a tab, a verdict");
            let panic = if said.contains("panicked at") {
            let says = verdict(&scratch("nets"), text);
            panic!("a row of TABLE.tsv has three fields: {row:?}")
            texts += 1;
            wrong.push(format!(
            }
            } else {
            })
            };
        "only {texts} texts were read: has the nets' form moved?"
        "TABLE.tsv has a row for each text of fixtures/calls, and for nothing else"
        "the tool made {} twins: has the fixtures' form moved?",
        "{}",
        (handles.into_iter())
        (out.status.code(), said.concat())
        (rows(&antt_root().join("fixtures/calls/TWINS-REFUSED.tsv")).into_iter())
        .arg(&out)
        .arg(antt_root().join("fixtures/surface/accept"))
        .arg(antt_root().join("tools/call-twins/twins.py"))
        .collect()
        .collect();
        .collect();
        .collect();
        .collect();
        .env("MODES", "U")
        .expect("python3 runs");
        .filter(|l| !l.starts_with('#') && !l.trim().is_empty())
        .filter(|n| n.ends_with(".antt"))
        .filter_map(|l| Some(l.split_once(".antt: axiom: ")?.1))
        .map(|e| e.expect("an entry").path())
        .map(|e| {
        .map(|l| l.split('\t').map(str::to_string).collect())
        .map(|r| r[0].clone())
        .output()
        // (`FILE:LINE:COLUMN: KIND: …`, or `… unsolved ?0 …`)
        _ => "fault".to_string(),
        args.push("--allow-holes");
        false => antt(&["--allow-axioms", &axioms.join(",")]),
        for entry in all.split("\n@@@@ ").skip(1) {
        if says != *right && says != *trunk {
        let [name, right, trunk] = &row[..] else {
        let all = std::fs::read_to_string(file).expect("a net");
        let handles: Vec<_> = (0..workers)
        let out = Command::new(common::antt_program())
        let said = [out.stdout, out.stderr].map(|s| String::from_utf8_lossy(&s).into_owned());
        let says = verdict(&scratch("table"), &text);
        let text = std::fs::read_to_string(folder.join(format!("{name}.antt"))).expect("a text");
        listed, there,
        made.status.success(),
        Some(0) => {
        Some(1) => (said.lines())
        String::from_utf8_lossy(&made.stderr)
        texts >= 108,
        true => first.clone(),
        twins.len()
        twins.len() >= 300,
        }
        }
        }
        })
        };
    (code, said, holes)
    (text.lines())
    );
    );
    );
    );
    assert!(
    assert!(
    assert!(
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
    assert_eq!(
    common::scratch_project(dir);
    common::write(&file, text).expect("written");
    files.sort();
    for file in &files {
    for row in &table {
    if holes {
    let (code, said) = match axioms.is_empty() {
    let (code, said, holes) = run(dir, text);
    let (mut texts, mut wrong) = (0, Vec::new());
    let _ = std::fs::remove_dir_all(&out);
    let _ = std::fs::remove_dir_all(&out);
    let _ = std::fs::remove_dir_all(dir);
    let _ = std::fs::remove_dir_all(dir);
    let antt = |more: &[&str]| {
    let axioms: Vec<&str> = (first.1.lines())
    let code = (text.lines()).filter(|l| !l.trim_start().starts_with("--"));
    let file = dir.join("Text.antt");
    let first = antt(&[]);
    let folder = antt_root().join("fixtures/calls");
    let folder = antt_root().join("fixtures/calls/nets");
    let holes = code.clone().any(|l| l.contains('?') || l.contains("{!"));
    let listed: BTreeSet<String> = table.iter().map(|r| format!("{}.antt", r[0])).collect();
    let made = Command::new(common::python3())
    let mut args = vec!["check", "--no-cache"];
    let mut files: Vec<PathBuf> = (std::fs::read_dir(&folder).expect("the folder"))
    let mut wrong = Vec::new();
    let out = scratch("twins");
    let refused: BTreeMap<String, String> =
    let table = rows(&folder.join("TABLE.tsv"));
    let text = std::fs::read_to_string(file).unwrap_or_else(|e| panic!("{}: {e}", file.display()));
    let there: BTreeSet<String> = (std::fs::read_dir(&folder).expect("the folder"))
    let twins: Vec<String> = (rows(&out.join("MANIFEST.tsv")).into_iter())
    let workers = 8;
    let wrong: Vec<String> = std::thread::scope(|s| {
    match code {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
    std::env::temp_dir().join(format!("antt-calls-{tag}-{}", std::process::id()))
    std::fs::create_dir_all(dir).expect("a folder");
    }
    }
    }
    }
    });
    };
    };
#![cfg(target_os = "linux")] // (the tool bounds its own memory by a call that Linux has)
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! `fixtures/calls`: texts at the spot where a recursive call is matched to its induction hypothesis (
//! a blank of a recursive call has its value at the call, so the fixtures as written do not open one. The twins do.
//! antt said in a recorded run. The two differ where antt was at fault, so these are no fixtures of the accept and reject
//! gates. What is held here: antt says the one or the other, so that nothing gets worse unseen and a cure needs no edit.
//! matches §11.8). `fixtures/calls/README.md` says where they come from. `TABLE.tsv` gives for each what a right antt says and what
//! The second test runs the nets of `fixtures/calls/nets`. The third makes a twin of every accept fixture that has a recursive call (`tools/call-twins/twins.py`, mode U):
/// `fixtures/calls/nets`: many small texts to a file, each written against one kind of call. A line `@@@@ NAME<tab>VERDICT` begins a text; a line that begins
/// `fixtures/calls/TWINS-REFUSED.tsv` lists with the kind of their refusal: fixtures of what is carried, above all. None ends in a fault or a panic.
/// antt run on `text`, alone in a project of its own under `dir`, with its axioms accepted: its exit status, all that it printed, and whether the text has a hole.
/// Every accept fixture with a recursive call in a one-line clause, with an `unfold … in` at the head of each such clause, so that nothing
/// is carried from the reading of the clause as written. Such a twin is a right text. antt admits it, but for those that
/// other); and ` panic` after it where antt admitted the text and a panic was printed on the way.
/// The rows of a table whose lines are fields parted by tabs; a line that begins with `#` is a comment.
/// What antt says of `text` ([`run`]): `accept`, `accept-with-holes`, `reject KIND` (the first refusal's), or `fault` (exit status 3, or any
/// with `#` before the first of them is a comment. antt says of each what its line says.
fn antt_root() -> PathBuf {
fn each_text_is_judged_as_a_right_antt_would_or_as_trunk_did() {
fn rows(file: &Path) -> Vec<Vec<String>> {
fn run(dir: &Path, text: &str) -> (Option<i32>, String, bool) {
fn scratch(tag: &str) -> PathBuf {
fn the_accept_fixtures_are_admitted_where_nothing_is_carried() {
fn the_nets_are_judged_as_their_lines_say() {
fn verdict(dir: &Path, text: &str) -> String {
mod common;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};
use std::process::Command;
}
}
}
}
}
}
}
}
