







                    || said.starts_with("`𝕀`, `𝔽` and `[φ]` are not types"),
                "p : {sort} = {body} is refused for another reason: {said}"
                said.starts_with("this is a pretype, not a term")
            "{long} steps at a chain of 24 links, {short} at 8: the type is walked unfolded again"
            ("(i : 𝕀) → Type 0", "λ i. (j : 𝕀) → N"),
            ("(i : 𝕀) → Type 0", "λ i. N [ i = 0 ↦ z ]"),
            ("Type 0 → Type 0", "λ A. (i : 𝕀) → A"),
            ("Type 0", "((i : 𝕀) → N) → N"),
            ("Type 0", "(i : 𝕀) → (N [ i = 0 ↦ z ])"),
            ("Type 0", "(i : 𝕀) → N"),
            ("Type 0", "(φ : 𝔽) → [ φ ] → N"),
            ("Type 0", "(φ : 𝔽) → N"),
            ("Type 0", "𝔽"),
            ("Type 0", "𝕀"),
            ("Type 1", "(i : 𝕀) → Type 0"),
            );
            // (a definition's own TYPE may be a pretype; what it returns is a term all the same)
            assert!(
            assert_ne!(p.status, Status::Admitted, "p : {sort} = {body}");
            let checked = check_file_with(&src, CheckOptions::on(stack));
            let found = checked.decls.iter().find(|d| d.name == "p");
            let p = found.unwrap_or_else(|| panic!("no report of p = {body}"));
            let said = p.errors.first().map(|e| e.message.finding());
            let said = said.unwrap_or_default();
            let src = format!("{NAT}abbrev p : {sort}\np = {body}\n");
            long < 2 * short,
        );
        ] {
        assert!(
        for (sort, body) in [
        let (short, long) = (at(8), at(24));
        let at = |n: usize| steps_of(&checked(&over_the_chain(n, &g), stack), "g");
        let g = format!("{NAT}g : (f : aN) → N → N\ng f z = z\ng f (s n) = n\n");
        src += &format!("abbrev a{} : Type 0\na{} = a{k} → a{k}\n\n", k + 1, k + 1);
        }
    antt_terms::with_large_stack(|stack| {
    antt_terms::with_large_stack(|stack| {
    assert!(amiss.is_none(), "{amiss:?}");
    assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
    checked
    d.steps.elaboration + d.steps.kernel + d.steps.generated
    for k in 1..n {
    let amiss = (checked.decls.iter()).find(|d| d.status != Status::Admitted);
    let checked = check_file_with(src, CheckOptions::on(stack));
    let d = found.unwrap_or_else(|| panic!("no declaration {name}"));
    let found = checked.decls.iter().find(|d| d.name == name);
    let mut src = "record U : Type 0 where\n\nabbrev a1 : Type 0\na1 = U\n\n".to_string();
    src + &rest.replace("aN", &format!("a{n}"))
    }
    });
    });
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! (matches §15). If that question unfolds the type, it walks it as a tree: 65,886 elaboration steps at
//! Cost guard: a function by clauses does not pay for the SIZE, unfolded, of the types that stand in its context.
//! deterministic count.
//! N = 16 and 1,048,934 at N = 20 for a function of two clauses with one such variable beside the argument that it splits. Steps are antt's
//! split the clause compiler asks of every other variable of the context whether its type is a pretype
//! With `a1 = U` and `a(k+1) = a(k) → a(k)` the type `aN` is N definitions long as written and 2ᴺ nodes wide unfolded. At each
/// `a1` to `aN`, then `rest`.
/// All the steps of the declaration `name`: the elaborator's, the kernel's, and those of what was generated for it.
/// refused, and for that reason.
/// What that rests on: a definition's body is a term, and no pretype is one. Each of these is
const NAT: &str = "data N : Type 0 where\n  z : N\n  s : N → N\n\n";
fn a_split_beside_a_variable_of_a_long_chains_type_does_not_walk_the_type() {
fn checked(src: &str, stack: antt_terms::StackBudget) -> Checked {
fn no_definition_denotes_a_pretype() {
fn over_the_chain(n: usize, rest: &str) -> String {
fn steps_of(checked: &Checked, name: &str) -> u64 {
use antt_elab::session::{CheckOptions, Checked, Status, check_file_with};
}
}
}
}
}
