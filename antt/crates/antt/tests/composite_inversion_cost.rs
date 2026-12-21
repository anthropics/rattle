// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: transporting along an n-fold composite of univalence lines inverted as ONE path
//! (`sym (ua e ∙ ua e ∙ … ∙ ua e)`) grows about linearly in n. It guards against ≈×5.6 kernel steps
//! per factor, which is the cost if `coe` at a formal composite builds Õ's true tube as a
//! line under a fresh binder and instantiates it afterward, so the postponed coercions inside
//! are forced one dimension up — where no face of the inner composite holds and its whole
//! construction runs, whose own tubes do the same one dimension further up
//! (as built). Written over the surface library (Bool.Negation's `not_equiv`, a
//! real equivalence: with an abstract one the backward map is neutral and nothing beneath it is
//! forced, so the cascade does not show), checked as a module of lib/ in memory. Steps are the
//! kernel's deterministic count, so the bound is exact in kind: five factors may cost at most four
//! times two factors (linear ≈ 2×; the cascade ≈ 175×). It depends on lib's `sym`/`◌∙◌`
//! being compositions at the universe and on `not_equiv` being concrete; if either changes, the
//! two-versus-one assertion is the only tripwire left and the test should be rebuilt on whatever
//! then exercises nested composites of type lines.

use std::path::Path;

fn steps_of(checked: &antt_elab::session::Checked, name: &str) -> u64 {
    let d = checked
        .decls
        .iter()
        .find(|d| d.name == name)
        .unwrap_or_else(|| panic!("no declaration {name}: {:?}", checked.decls));
    assert_eq!(d.status, antt_elab::session::Status::Admitted, "{d:?}");
    d.steps.kernel
}

#[test]
fn inverting_an_n_fold_composite_of_ua_lines_is_linear() {
    antt_terms::with_large_stack(|stack| {
        // notⁿ backward from true: even n → true, odd n → false
        let word = |n: usize| vec!["ua not_equiv"; n].join(" ∙ ");
