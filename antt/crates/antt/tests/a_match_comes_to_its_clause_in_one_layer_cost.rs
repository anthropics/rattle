



                "`{name}` took {elaboration} elaboration steps and {kernel} kernel steps (bound {most} for each): a comparison probably ran `big`"
                .unwrap_or_else(|| panic!("no declaration {name}"));
                elaboration <= *most && kernel <= *most,
            );
            .canonicalize()
            .expect("the fixture beside crates/");
            .join("../../fixtures/surface/accept/clauses/AMatchComesToItsClauseInOneLayer.antt")
            assert!(
            assert_eq!(d.status, antt_elab::session::Status::Admitted, "{d:?}");
            eprintln!("`{name}`: {elaboration} elaboration steps, {kernel} kernel steps");
            let (elaboration, kernel) = (d.steps.elaboration, d.steps.kernel);
            let d = (checked.decls.iter().find(|d| d.name == *name))
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        for (name, most) in AT_MOST {
        let checked = antt_elab::session::check_path(&path, &src, opts);
        let opts = antt_elab::session::CheckOptions::on(stack);
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        let src = std::fs::read_to_string(&path).expect("readable");
        }
    ("cases-below", 20_000),
    ("cases-fin", 30_000),
    ("cases-refl", 5_000),
    ("cases-three", 20_000),
    ("cases-vec", 10_000),
    ("clause-below", 600),
    ("clause-fin", 600),
    ("clause-refl", 600),
    ("clause-three", 600),
    antt_terms::with_large_stack(|stack| {
    });
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `J`, `J'`, `Y.ap_c` and `Y.no_confusion` out as eliminators (`written_out`). Called by name they stay folded, and
//! conversion unfolds the other side first: each declaration below then runs `big`, which takes some 130,000 steps.
//! Cost guard: a function that matches through index equations comes to its clause's right side in one layer of unfolding. The compiler of matches writes its calls of
/// Each declaration, with the most steps that its elaboration may take, and its kernel tasks likewise.
];
const AT_MOST: &[(&str, u64)] = &[
fn a_match_comes_to_its_clause_without_running_the_right_side() {
use std::path::Path;
}
