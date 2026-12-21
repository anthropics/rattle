// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: inverting two derivations of an indexed relation through a constructor with a
//! DEPENDENT field (`ask : (s : S) → (T s → G S T) → G S T`) — matches §7.9 solves the index equations
//! through `Prim.tr`, and the case's body then applies a lemma with implicits, each of which
//! closes over the re-bound hypotheses and the goal. Without simplification
//! (clauses/lower/simp.rs; matches §7.2) those types
//! carry the unifier's residue — `R S T f (tr … refl k t) n`, projections out of the telescope's
//! record packing — and `inv` costs about a third more to elaborate and seven tenths more to
//! check. The counts are deterministic; the bounds are the measured figures with a fifth of
//! headroom, so a change that puts the residue back trips them and one that shifts a few
//! thousand steps does not. Re-measure and restate when the clause compiler's terms change on
//! purpose.

use std::path::Path;

#[test]
fn inversion_through_a_dependent_field_does_not_close_over_transport_residue() {
    antt_terms::with_large_stack(|stack| {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../fixtures/surface/accept/clauses/InversionThroughDependentField.antt")
            .canonicalize()
            .expect("the fixture beside crates/");
        let src = std::fs::read_to_string(&path).expect("readable");
