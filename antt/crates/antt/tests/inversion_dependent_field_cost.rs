


            "`inv` took {} elaboration steps (bound 112,000; 93,656 when set): the re-bound entries' \
            "`inv`'s kernel check, with the clause check's own task, took {} steps (bound 46,000; 38,165 when set): the body's implicit \
            .canonicalize()
            .decls
            .expect("the fixture beside crates/");
            .find(|d| d.name == "inv")
            .iter()
            .join("../../fixtures/surface/accept/clauses/InversionThroughDependentField.antt")
            .unwrap_or_else(|| panic!("no declaration inv: {:?}", checked.decls));
            inv.steps.elaboration
            inv.steps.elaboration <= 112_000,
            inv.steps.kernel
            inv.steps.kernel <= 46_000,
         arguments probably carry matches §7's transport residue again",
         types probably carry matches §7's transport residue again",
        );
        );
        // measured when set: 93,656 elaboration / 20,004 kernel steps (124,816 / 34,188 without the pass); the kernel's bound also holds
        // the clause check's own tasks
        assert!(
        assert!(
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        assert_eq!(inv.status, antt_elab::session::Status::Admitted, "{inv:?}");
        let checked = antt_elab::session::check_path(&path, &src, opts);
        let inv = checked
        let opts = antt_elab::session::CheckOptions::on(stack);
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        let src = std::fs::read_to_string(&path).expect("readable");
    antt_terms::with_large_stack(|stack| {
    });
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! (clauses/lower/simp.rs; matches §7.2) those types
//! carry the unifier's residue — `R S T f (tr … refl k t) n`, projections out of the telescope's
//! check. The counts are deterministic; the bounds are the measured figures with a fifth of
//! closes over the re-bound hypotheses and the goal. Without simplification
//! Cost guard: inverting two derivations of an indexed relation through a constructor with a
//! DEPENDENT field (`ask : (s : S) → (T s → G S T) → G S T`) — matches §7.9 solves the index equations
//! headroom, so a change that puts the residue back trips them and one that shifts a few
//! purpose.
//! record packing — and `inv` costs about a third more to elaborate and seven tenths more to
//! thousand steps does not. Re-measure and restate when the clause compiler's terms change on
//! through `Prim.tr`, and the case's body then applies a lemma with implicits, each of which
fn inversion_through_a_dependent_field_does_not_close_over_transport_residue() {
use std::path::Path;
}
