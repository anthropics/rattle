








             become cheap, it is good news: rewrite what lib/README.md (a caution to authors) and lib/src/Sip/Binary.antt say \
             itself: its bound on lib's law means something only while the plain criterion is far dearer. If that has \
             lib/README.md"
             of its price, and delete this test or set its bounds anew"
             raw_monoid_univalent made by the plain criterion (sns→univalent) again? See the caution to authors in \
             steps to check, and the same of Binary's hand-carried +ᶠ_comm {by_hand}: twice as much or more. Is \
             to compute through, and Binary's hand-carried law {by_hand}: no more than four times. This checks the test \
            "commutativity at 1 + 2 carried along the plain criterion's path (sns→univalent) costs {plain} kernel steps \
            "that lib's carried commutativity (Bin-laws.comm, lib/src/Sip/Binary.antt) is refl at 1 + 2 costs {carried} kernel \
            .unwrap_or_else(|e| panic!("lib's project file: {e}"));
            assert_eq!(d.status, admitted, "{}: {:?}", d.name, d.errors);
            carried < 2 * by_hand,
            let admitted = antt_elab::session::Status::Admitted;
            plain > 4 * by_hand,
            steps_of(&checked, "by-hand"),
            steps_of(&checked, "by-the-plain-criterion"),
            steps_of(&checked, "carried"),
        );
        );
        );
        .decls
        .find(|d| d.name == name)
        .iter()
        .unwrap_or_else(|| panic!("no declaration {name}: {:?}", checked.decls));
        // `Binary`'s hand-carried one, and the law carried along the plain criterion's path
        // a check on the test: the bound above tells the two roads apart only while this holds
        // a module of lib/ that exists only in memory: its imports resolve against lib's project
        // commutativity at 1 + 2 is `refl`, by computation, on three roads: lib's carried law,
        // in file order, so that what fails first is the cause and not what was skipped for it
        assert!(
        assert!(
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        for d in &checked.decls {
        let (carried, by_hand, plain) = (
        let checked = antt_elab::session::check_with(src, "std.CarriedLawCost", &mut lib, opts);
        let mut lib = antt_elab::session::ProjectModules::new(project, 0);
        let opts = antt_elab::session::CheckOptions::on(stack);
        let project = antt_elab::project::Project::read(&project)
        let project = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib/antt-project.json");
        let src = "\
        }
      fun = λ h i. record { ε = h.0 i; ◌·◌ = λ x y. h.1 x y i };
      inv = λ p. (λ i. (p i).ε, λ x y i. (p i).◌·◌ x y);
      linv = λ h. refl;
      rinv = λ p. refl;
    (λ X s t. iso_to_equiv record {
    antt_terms::with_large_stack(|stack| {
    assert_eq!(d.status, antt_elab::session::Status::Admitted, "{d:?}");
    d.steps.kernel
    let d = checked
    sns→univalent RawMonoidStr RawMonoidEquiv
    })
    });
";
#[test]
-- the hypothesis is copied from lib's raw_monoid_univalent
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! (`raw_monoid_over`, made a `UnivalentStr` by `sns→univalent_by`). The plain criterion,
//! `lib/src/Sip/Binary.antt` carries the laws of a commutative monoid from the unary numbers to binary
//! `sns→univalent`, asks for no map. It makes one by equivalence induction and `ua-id_equiv`, and
//! about what `Binary`'s hand-carried law costs.
//! and both bounds are ratios, so they do not move with the kernel's step counts at large.
//! Cost guard: to COMPUTE through a law that lib's structure identity principle has carried costs
//! criterion's path too. This checks what that costs. Steps are the kernel's deterministic count,
//! lib's own `comm_1_2` checks THAT the carried law computes, and it would along the plain
//! numerals (`Bin-laws`), along a path whose map from homomorphisms to paths is written outright
//! twenty-six at 0 + 0 (`lib/README.md`, "A caution to authors").
//! whatever is computed through the path pays for both: some fourteen times the steps at 1 + 2, some
by-hand = refl
by-the-plain-criterion = refl
carried = refl
fn computing_through_a_carried_law_costs_about_what_the_hand_carried_law_costs() {
fn steps_of(checked: &antt_elab::session::Checked, name: &str) -> u64 {
from std.Binary use +ᵇ_comm, +ᶠ≡+ᵇ, double-+, from_ℕᵇ-even, from_ℕᵇ-odd, from_ℕᵇ-to_ℕᵇ, to_ℕᵇ-+ᶠ, to_ℕᵇ-from_ℕᵇ, to_ℕᵇ-sucᵇ
from std.Binary use b0, b1, b2, +ᶠ_comm, ℕ≅Bin
from std.Equiv use Fiber-path, equiv_eq
from std.Equiv use iso_to_equiv
from std.Path use conn_and, path_retract_refl, transport_refl
from std.Path use ◌≡◌, refl, subst
from std.Sip use raw_monoid_over, raw_monoid_univalent, sns→univalent_by
from std.Sip use UnivalentStr, sip, sns→univalent, RawMonoidStr, RawMonoidEquiv, CommMonoidLaws
from std.Sip.Binary use ℕ_raw_monoid, bin_raw_monoid, ℕ_laws, Bin-laws, from_ℕᵇ-+, ℕ_raw_monoid≡bin_raw_monoid
from std.Univalence use contr_singl_equiv, equiv_j, path_to_equiv_refl, path_to_equiv-ua, ua-glue_op₂, ua-id_equiv, ua-path_to_equiv_refl, ua-β
plain =
plain-laws = subst CommMonoidLaws (sip plain ℕ_raw_monoid bin_raw_monoid (iso_to_equiv ℕ≅Bin, (refl, from_ℕᵇ-+))) ℕ_laws
pub by-hand : +ᶠ_comm (b1 b0) (b2 b0) ≡ refl
pub by-the-plain-criterion : plain-laws.comm (b1 b0) (b2 b0) ≡ refl
pub carried : Bin-laws.comm (b1 b0) (b2 b0) ≡ refl
pub plain : UnivalentStr {0, 0, 0} RawMonoidStr RawMonoidEquiv
pub plain-laws : CommMonoidLaws bin_raw_monoid
unfolding +ᵇ_comm +ᶠ_comm +ᶠ≡+ᵇ double-+ from_ℕᵇ-even from_ℕᵇ-odd from_ℕᵇ-to_ℕᵇ to_ℕᵇ-+ᶠ to_ℕᵇ-from_ℕᵇ to_ℕᵇ-sucᵇ Fiber-path
unfolding double-+ from_ℕᵇ-even from_ℕᵇ-odd from_ℕᵇ-to_ℕᵇ to_ℕᵇ-+ᶠ to_ℕᵇ-from_ℕᵇ to_ℕᵇ-sucᵇ Bin-laws from_ℕᵇ-+ raw_monoid_over raw_monoid_univalent sip sns→univalent_by ℕ_laws ℕ_raw_monoid≡bin_raw_monoid ua-glue_op₂
unfolding double-+ from_ℕᵇ-even from_ℕᵇ-odd from_ℕᵇ-to_ℕᵇ to_ℕᵇ-+ᶠ to_ℕᵇ-from_ℕᵇ to_ℕᵇ-sucᵇ plain plain-laws Fiber-path equiv_eq conn_and path_retract_refl transport_refl from_ℕᵇ-+ sip sns→univalent ℕ_laws contr_singl_equiv equiv_j path_to_equiv_refl path_to_equiv-ua ua-id_equiv ua-path_to_equiv_refl ua-β
unfolding RawMonoidEquiv
unfolding RawMonoidEquiv ℕ_raw_monoid
use std::path::Path;
}
}
