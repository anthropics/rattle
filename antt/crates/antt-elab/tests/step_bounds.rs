



                    d.name.clone(),
                    d.status.is_rejected(),
                    d.steps.elaboration,
                    d.steps.kernel,
                    why,
                 boundary or tube comparison no longer meets `cap₁ …` by head"
                 premise under i = 1 is no longer decided at the cap's declared face"
                "the elaboration of `{name}` took {elab_steps} steps (bound {ELAB_BOUND}): the elaborator's \
                "the kernel's check of `{name}` took {kernel_steps} steps (bound {BOUND}): the tube-against-cap \
                (
                )
                elab_steps < ELAB_BOUND,
                kernel_steps < BOUND,
                let why = format!("{:?} {:?}", d.status, d.errors);
            );
            );
            .collect()
            .decls
            .iter()
            .map(|d| {
            assert!(
            assert!(
            const ELAB_BOUND: u64 = 200_000;
            let elab_steps = *elab_steps;
            let kernel_steps = *kernel_steps;
            seen += 1;
            })
        "the fixture's two bounded declarations were checked"
        .and_then(|p| p.parent())
        .expect("crates/antt-elab has a grandparent")
        .parent()
        .to_path_buf()
        // `underFace`'s tube check a few hundred. `underFaceLet` is not bounded here: its cap is
        // by head: `cap₁`'s own boundary check 53 k steps (3.18 M before the inlining),
        // elaborator's tube comparison still unfolds there (3.1 M) — the conversion seeing
        // faces, each tube against the cap; docs/elaborator/s4 §4.4/§4.8 as built), on values with
        // solved metavariables and levels inlined so that the two spellings of `cap₁ {ℓ} …` meet
        // The ELABORATOR makes the same comparisons (the λ's body against its
        // the let-bound `c`, whose VALUE was built before the level was solved, and the
        // through solved levels inside glued spines (the conversion line's regime E) is its cure.
        assert!(!rejected, "{name} was not admitted: {why}");
        checked
        if name == "underFace" || name == "cap₁" {
        if name == "underFace" || name == "underFaceLet" {
        let checked = check_path(&path, &src, CheckOptions::under(limits));
        let limits = antt_terms::store::Limits::on(stack);
        seen, 2,
        }
        }
    );
    // (the declarations' names, whether each ended rejected and why, and its kernel steps —
    // crates/antt-elab → the workspace root two levels up
    // read off on the checking thread: the session itself does not leave it)
    assert_eq!(
    const BOUND: u64 = 50_000;
    for (name, rejected, why, kernel_steps, elab_steps) in &decls {
    let decls: Vec<(String, bool, String, u64, u64)> = antt_terms::with_large_stack(move |stack| {
    let mut seen = 0;
    let path = workspace_root().join("fixtures/surface/accept/cubical/HcomCapUnderFace.antt");
    let src = std::fs::read_to_string(&path).expect("the fixture is in the tree");
    std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
    }
    });
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! (`fixtures/README.md`: a fixture pins expected behavior; here the expected behavior is a
//! alike.
//! and two below the cost of the route it rules out, so it trips on a regression of mechanism,
//! cost class). Each bound sits two orders of magnitude above the cost measured when it was set
//! not on noise — kernel steps are the same on every machine and run
//! Step bounds: programs whose kernel check must stay CHEAP, not merely succeed
/// (fixtures/surface/accept/cubical/HcomCapUnderFace.antt says why): decided by meeting the
/// `hcom`'s tube-against-cap premise under a face the cap's own type declares
/// declared face on both sides, ≈1.5e3 kernel steps, not by normalizing the equivalence inside a
/// docs/kernel/extension-types.md §5).
/// V type under the hypothesis, 2.28e6 (docs/kernel/cubical.md "Agreement premises";
fn hcom_cap_under_a_declared_face_is_cheap() {
fn workspace_root() -> std::path::PathBuf {
use antt_elab::session::{CheckOptions, check_path};
}
}
