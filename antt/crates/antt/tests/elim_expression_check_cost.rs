// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: the check of an `elim` expression that is not flat (docs/elaborator/s6-what-the-kernel-is-asked.md) reads each case's body again and closes it over its context. A nest
//! of such expressions, a chain of `let`s around one, and its cases' bodies must cost in proportion to their length. Most tests double a family's size and ask that the steps no more than treble.

const PRELUDE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data P (A : Type 0) : Type 0 where
  mk : ℕ → A → P A
op : ℕ → ℕ → ℕ
op a b = a
";

/// The steps of `f`, admitted, in `PRELUDE` followed by `text`: the elaboration's and the kernel's.
fn steps_of_f(text: String) -> u64 {
    antt_terms::with_large_stack(move |stack| {
        let src = format!("{PRELUDE}{text}");
        let opts = antt_elab::session::CheckOptions::on(stack);
        let checked = antt_elab::session::check_file_with(&src, opts);
        let f = (checked.decls.iter())
            .find(|d| d.name == "f")
            .unwrap_or_else(|| panic!("no declaration f: {:?}", checked.decls));
        assert_eq!(
            f.status,
            antt_elab::session::Status::Admitted,
            "{f:?}\n{src}"
        );
        f.steps.elaboration + f.steps.kernel
    })
}

/// `family` at `n` and at `2 n`.
fn doubles(what: &str, n: usize, family: impl Fn(usize) -> String) {
    let (small, large) = (steps_of_f(family(n)), steps_of_f(family(2 * n)));
    assert!(
        large <= 3 * small,
        "{what}: {small} steps at {n}, {large} at {}: more than three times as many",
        2 * n
    );
}

#[test]
fn a_nest_of_expressions() {
    doubles("a nest of expressions", 40, |n| {
        let names: String = (0..n).map(|i| format!(" x{i}")).collect();
        let nest: String = (0..n)
            .map(|i| format!("elim x{i} [ mk a{i} (mk b{i} c{i}) ↦ "))
            .collect();
        let (ty, end) = ("P (P ℕ) → ".repeat(n), " ]".repeat(n));
        format!("f : {ty}ℕ\nf{names} = {nest}a0{end}\n")
    });
}
