






                   data 𝟙 : Type 0 where\n  tt : 𝟙\n\n"
                &format!("{indent}abbrev {x}{k} : Type 0\n{indent}{x}{k} = {below} → {below}\n\n");
            .canonicalize()
            .expect("same");
            .expect("the fixture beside crates/");
            .find(|d| d.name == "same")
            .find(|d| d.name == name)
            .join(format!("../../fixtures/surface/accept/{fixture}.antt"))
            .unwrap_or_else(|| panic!("no declaration {name}: {:?}", checked.decls));
            let below = format!("{x}{}", k - 1);
            src +=
        "`f` took {e} elaboration and {k} kernel steps (bounds 6,300 and 8,900; 5,809 and 8,234 when set; the kernel once met the limit of 10,000,000)"
        "`same` took {e} elaboration and {k} kernel steps (bounds 310 and 2,800; 278 and 2,544 when set; 194 and 2,332 under eight parameters; once the limit from nine on)"
        "`same` took {e} elaboration and {k} kernel steps (bounds 500 and 550; 449 and 492 when set; the elaboration once met the limit of 10,000,000)"
        (d.steps.elaboration, d.steps.kernel)
        (d.steps.elaboration, d.steps.kernel)
        .to_string();
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        assert_eq!(d.status, antt_elab::session::Status::Admitted, "{d:?}");
        assert_eq!(d.status, antt_elab::session::Status::Admitted, "{d:?}");
        e <= 310 && k <= 2_800,
        e <= 500 && k <= 550,
        e <= 6_300 && k <= 8_900,
        for x in ["a", "b"] {
        let checked = antt_elab::session::check_file(&src, stack);
        let checked = antt_elab::session::check_path(&path, &src, opts);
        let d = (checked.decls.iter())
        let d = (checked.decls.iter())
        let names: Vec<String> = (1..=parameters).map(|i| format!("p{i}")).collect();
        let opts = antt_elab::session::CheckOptions::on(stack);
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        let src = std::fs::read_to_string(&path).expect("readable");
        src += &format!("mod _ ({} : 𝟙) where\n", names.join(" "));
        src += &format!("{indent}abbrev {x}1 : Type 0\n{indent}{x}1 = 𝟙\n\n");
        }
    );
    );
    );
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(
    assert!(
    for k in 2..=30 {
    for x in ["a", "b"] {
    if parameters > 0 {
    let (e, k) = steps_of("clauses/AChainOfThirtyInferredImplicitsInAClause", "f");
    let (e, k) = steps_of_two_chains(0);
    let (e, k) = steps_of_two_chains(12);
    let indent = if parameters == 0 { "" } else { "  " };
    let mut src = "data Id (A : Type 1) (a : A) : A → Type 1 where\n  refl : Id A a a\n\n\
    src += &format!("{indent}same : Id (Type 0) a30 b30\n{indent}same = refl\n");
    }
    }
    }
    })
    })
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Cost guard for a chain: two chains that are equal and not one, `a(k+1) = a(k) → a(k)` and `b`
//! likewise, are compared in steps that grow with their length. With the typing context in the key of conversion's record they doubled
//! with each link: the codomains stand under a binder that the domains do not stand under.
/// again only if the evaluator's memory of calls made each of them one row, so this holds only while that memory keeps calls of
/// is made here and is no fixture: the reference checker reads every accepted surface fixture, remembers no comparison, and would meet
/// The chain in a clause, its implicit arguments inferred: thirty links.
/// The elaboration and the kernel steps of `name`, admitted, in the fixture `accept/{fixture}.antt`.
/// The elaboration and the kernel steps of `same`, admitted, with the two chains under `parameters` module parameters.
/// The kernel's half, with no clause and no blank: `a(k+1) = a(k) → a(k)`, `b` likewise, and `refl : Id a30 b30`. Thirty links. The text
/// The same under twelve module parameters, so that each link is a call of twelve arguments. Conversion's record finds a pair of calls
/// the thirty links in 2³⁰ contexts. It gives its own verdict on the shape at sixteen (`accept/core/TwoEqualChainsOfSixteenArrows`).
/// twelve arguments.
fn a_chain_of_inferred_implicits_in_a_clause_is_checked_in_steps_that_grow_with_it() {
fn steps_of(fixture: &'static str, name: &'static str) -> (u64, u64) {
fn steps_of_two_chains(parameters: usize) -> (u64, u64) {
fn two_equal_chains_of_arrows_are_found_equal_in_steps_that_grow_with_them() {
fn two_equal_chains_of_arrows_under_twelve_module_parameters_are_found_equal_in_few_steps() {
use std::path::Path;
}
}
}
}
}
