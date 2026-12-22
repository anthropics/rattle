



             abbrev pub t1 : transport (sym ({})) true ≡ false\nunfolding transport\nt1 = refl\n\n\
             abbrev pub t2 : transport (sym ({})) true ≡ true\nunfolding transport\nt2 = refl\n\n\
             abbrev pub t5 : transport (sym ({})) true ≡ false\nunfolding transport\nt5 = refl\n",
             coe at a formal composite is forcing its postponed tube coercions a dimension up again"
            "five factors inverted as one path cost {s5} kernel steps to check, two cost {s2}: more than 4× — \
            "from std.Path use ◌≡◌, refl, sym, transport, ◌∙◌\nfrom std.Bool use true, false\nfrom std.Bool.Negation use not_equiv\nfrom std.Univalence use ua\n\n\
            "two factors ({s2}) should cost more than one ({s1})"
            .unwrap_or_else(|e| panic!("lib's project file: {e}"));
            s2 > s1,
            s5 < 4 * s2,
            steps_of(&checked, "t1"),
            steps_of(&checked, "t2"),
            steps_of(&checked, "t5"),
            word(1),
            word(2),
            word(5)
        );
        );
        );
        );
        .decls
        .find(|d| d.name == name)
        .iter()
        .unwrap_or_else(|| panic!("no declaration {name}: {:?}", checked.decls));
        // a module of lib/ that exists only in memory: its imports resolve against lib's project
        // notⁿ backward from true: even n → true, odd n → false
        assert!(
        assert!(
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        let (s1, s2, s5) = (
        let checked = antt_elab::session::check_with(&src, name, &mut lib, opts);
        let mut lib = antt_elab::session::ProjectModules::new(project, 0);
        let name = "std.CompositeInversionCost";
        let opts = antt_elab::session::CheckOptions::on(stack);
        let project = antt_elab::project::Project::read(&project)
        let project = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lib/antt-project.json");
        let src = format!(
        let word = |n: usize| vec!["ua not_equiv"; n].join(" ∙ ");
    antt_terms::with_large_stack(|stack| {
    assert_eq!(d.status, antt_elab::session::Status::Admitted, "{d:?}");
    d.steps.kernel
    let d = checked
    });
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! (`sym (ua e ∙ ua e ∙ … ∙ ua e)`) grows about linearly in n. It guards against ≈×5.6 kernel steps
//! (as built). Written over the surface library (Bool.Negation's `not_equiv`, a
//! are forced one dimension up — where no face of the inner composite holds and its whole
//! being compositions at the universe and on `not_equiv` being concrete; if either changes, the
//! construction runs, whose own tubes do the same one dimension further up
//! Cost guard: transporting along an n-fold composite of univalence lines inverted as ONE path
//! forced, so the cascade does not show), checked as a module of lib/ in memory. Steps are the
//! kernel's deterministic count, so the bound is exact in kind: five factors may cost at most four
//! line under a fresh binder and instantiates it afterward, so the postponed coercions inside
//! per factor, which is the cost if `coe` at a formal composite builds Õ's true tube as a
//! real equivalence: with an abstract one the backward map is neutral and nothing beneath it is
//! then exercises nested composites of type lines.
//! times two factors (linear ≈ 2×; the cascade ≈ 175×). It depends on lib's `sym`/`◌∙◌`
//! two-versus-one assertion is the only tripwire left and the test should be rebuilt on whatever
fn inverting_an_n_fold_composite_of_ua_lines_is_linear() {
fn steps_of(checked: &antt_elab::session::Checked, name: &str) -> u64 {
use std::path::Path;
}
}
