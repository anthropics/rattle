


                        "advice": e.advice(),
                        "advice_may_not_bear": e.message.advice_may_not_bear(),
                        "at": e.span.holds_in(text).then(|| e.span.text(text)),
                        "code": matter.map(|m| m.code()),
                        "finding": e.message.finding(),
                        "kind": format!("{:?}", e.kind),
                        "matter": as_reported.get("matter"),
                        "of_a_match": matter.is_some_and(|m| m.of_a_match().is_some()),
                        "words": e.words(),
                        serde_json::json!(at.holds_in(text).then(|| at.text(text)))
                    // (as the report has it: a term is its number among the report's `terms`; a place is told here by the text that it covers)
                    crate::report::matter_json(&mut as_reported, &e.message, &|at| {
                    let matter = e.message.matter();
                    let mut as_reported = serde_json::json!({});
                    serde_json::json!({
                    })
                    });
                .collect();
                .map(|e| {
                continue;
                })
            .collect();
            .expect("a name")
            .file_name()
            .filter(|l| !l.starts_with("use ") && !l.starts_with("from "))
            .into_owned();
            .lines()
            .map(|l| format!("{l}\n"))
            .to_string_lossy()
            Box::leak(format!("{}\n{src}", read("Prelude.antt")).into_boxed_str());
            check_file_with(text, CheckOptions::on(stack))
            continue;
            if d.errors.is_empty() {
            let errors: Vec<serde_json::Value> = (d.errors.iter())
            told.push(serde_json::json!({ "name": d.name, "status": format!("{:?}", d.status), "errors": errors }));
            }
        .collect();
        .filter(|p| p.is_dir())
        .map(|e| e.expect("an entry").path())
        // one text: the second file's `use` lines name the first, which is no module here
        for d in &checked.decls {
        if !only.is_empty() && !only.split(',').any(|part| name.contains(part)) {
        let checked = antt_terms::with_large_stack(move |stack| {
        let mut told = Vec::new();
        let name = folder
        let read = |file: &str| std::fs::read_to_string(folder.join(file)).unwrap_or_default();
        let src: String = read("src.antt")
        let text: &'static str =
        lines.push('\n');
        lines.push_str(&serde_json::json!({ "fixture": name, "told": told }).to_string());
        return;
        std::env::var("ANTT_MATCHES_FX"),
        std::env::var("ANTT_MATCHES_OUT"),
        }
        }
        });
    ) else {
    folders.sort();
    for folder in folders {
    let (Ok(fx), Ok(out)) = (
    let mut folders: Vec<_> = (std::fs::read_dir(&fx).expect("the fixtures"))
    let mut lines = String::new();
    let only = std::env::var("ANTT_MATCHES_ONLY").unwrap_or_default();
    std::fs::write(out, lines).expect("the table");
    }
    };
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `ANTT_MATCHES_FX` names the folder of fixtures (harness/terms/fx) and the process runs under `ANTT_MATCHES=new`. For each fixture it checks Prelude.antt and src.antt as ONE text and
//! matter. Whoever runs it holds those to each fixture's meta.json.
//! The refusals of the compiler of matches as data, over the harness's texts (the matches specification, 18.8, test 2). A RUNNER, not yet a pinned test: it does nothing unless
//! writes, to the file that `ANTT_MATCHES_OUT` names, one line of JSON: the fixture, and for each declaration that is not admitted its name, status, and each error's kind, code, words and
fn the_harnesss_texts_with_what_each_refusal_holds() {
use crate::session::{CheckOptions, check_file_with};
}
