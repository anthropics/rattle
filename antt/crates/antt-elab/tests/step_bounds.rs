// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Step bounds: programs whose kernel check must stay CHEAP, not merely succeed
//! (`fixtures/README.md`: a fixture pins expected behavior; here the expected behavior is a
//! cost class). Each bound sits two orders of magnitude above the cost measured when it was set
//! and two below the cost of the route it rules out, so it trips on a regression of mechanism,
//! not on noise — kernel steps are the same on every machine and run
//! alike.

use antt_elab::session::{CheckOptions, check_path};

fn workspace_root() -> std::path::PathBuf {
    // crates/antt-elab → the workspace root two levels up
    std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .expect("crates/antt-elab has a grandparent")
        .to_path_buf()
}

/// `hcom`'s tube-against-cap premise under a face the cap's own type declares
/// (fixtures/surface/accept/cubical/HcomCapUnderFace.antt says why): decided by meeting the
/// declared face on both sides, ≈1.5e3 kernel steps, not by normalizing the equivalence inside a
/// V type under the hypothesis, 2.28e6 (docs/kernel/cubical.md "Agreement premises";
/// docs/kernel/extension-types.md §5).
#[test]
fn hcom_cap_under_a_declared_face_is_cheap() {
    const BOUND: u64 = 50_000;
    let path = workspace_root().join("fixtures/surface/accept/cubical/HcomCapUnderFace.antt");
    let src = std::fs::read_to_string(&path).expect("the fixture is in the tree");
    // (the declarations' names, whether each ended rejected and why, and its kernel steps —
    // read off on the checking thread: the session itself does not leave it)
    let decls: Vec<(String, bool, String, u64, u64)> = antt_terms::with_large_stack(move |stack| {
        let limits = antt_terms::store::Limits::on(stack);
        let checked = check_path(&path, &src, CheckOptions::under(limits));
        checked
            .decls
            .iter()
            .map(|d| {
                let why = format!("{:?} {:?}", d.status, d.errors);
                (
                    d.name.clone(),
