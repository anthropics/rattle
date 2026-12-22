








            "data T : Type 0 where\n  t0 t1 t2 t3 : T\nf : ℕ → {ty}ℕ\nf a{names} = {nest}a{end}\n"
            "f : ℕ → ({dims} : 𝕀) → {assumed}ℕ\nf x{dims} = {under}elim x [ zero ↦ zero | suc zero ↦ zero | suc (suc m) ↦ m ]{end}\n"
            "{f:?}\n{src}"
            .collect();
            .collect();
            .collect();
            .find(|d| d.name == "f")
            .map(|i| format!("elim x{i} [ mk a{i} (mk b{i} c{i}) ↦ "))
            .map(|i| format!("elim x{i} [ mk k t0 ↦ k | _ ↦ op a ("))
            .map(|i| format!("let a{i} : ℕ = op a{p} a{p} in ", p = i - 1))
            .unwrap_or_else(|| panic!("no declaration f: {:?}", checked.decls));
            antt_elab::session::Status::Admitted,
            each(&|i| format!("[ i{i} = 0 ] → ")),
            each(&|i| format!("[ i{i} = 0 ↦ ")),
            f.status,
        "{what}: {small} steps at {n}, {large} at {}: more than three times as many",
        ))
        ))
        );
        );
        2 * n
        assert_eq!(
        f.steps.elaboration + f.steps.kernel
        format!("data T : Type 0 where\n{cons}f : T → ℕ\nf x = elim x [ {cases} ]\n")
        format!("f : {ty}ℕ\nf{names} = {nest}a0{end}\n")
        format!("f : ℕ → P (P ℕ) → ℕ\nf a0 x = {lets}elim x [ mk a (mk b c) ↦ op a{n} c ]\n")
        large <= 3 * small,
        let (assumed, under) = (
        let (dims, end) = (each(&|i| format!(" i{i}")), " ]".repeat(n));
        let (ty, end) = ("P (P ℕ) → ".repeat(n), " ]".repeat(n));
        let (ty, end) = ("P T → ".repeat(n), ") ]".repeat(n));
        let body = format!("{}a{}", "op a (".repeat(40), ")".repeat(40));
        let cases = cases.join(" | ");
        let cases: Vec<String> = (0..n).map(|i| format!("c{i} (mk a b) ↦ {body}")).collect();
        let checked = antt_elab::session::check_file_with(&src, opts);
        let cons: String = (0..n).map(|i| format!("  c{i} : P ℕ → T\n")).collect();
        let each = |of: &dyn Fn(usize) -> String| (0..n).map(of).collect::<String>();
        let f = (checked.decls.iter())
        let lets: String = (1..=n)
        let names: String = (0..n).map(|i| format!(" x{i}")).collect();
        let names: String = (0..n).map(|i| format!(" x{i}")).collect();
        let nest: String = (0..n)
        let nest: String = (0..n)
        let opts = antt_elab::session::CheckOptions::on(stack);
        let src = format!("{PRELUDE}{text}");
        steps_of_f(format!(
        steps_of_f(format!(
    );
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(large <= 110 * small, "{small} steps at 2, {large} at 6");
    assert!(large <= 4 * small, "{small} steps at 60, {large} at 120");
    doubles("a chain of lets", 10, |n| {
    doubles("a nest of expressions", 40, |n| {
    doubles("many cases", 40, |n| {
    let (small, large) = (steps_of_f(family(n)), steps_of_f(family(2 * n)));
    let [small, large] = [2, 6].map(|n| {
    let [small, large] = [60, 120].map(|n| {
    })
    });
    });
    });
    });
    });
  mk : ℕ → A → P A
  suc : ℕ → ℕ
  zero : ℕ
";
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Cost guard: the check of an `elim` expression that is not flat (docs/elaborator/s6-what-the-kernel-is-asked.md) reads each case's body again and closes it over its context. A nest
//! of such expressions, a chain of `let`s around one, and its cases' bodies must cost in proportion to their length. Most tests double a family's size and ask that the steps no more than treble.
/// `family` at `n` and at `2 n`.
/// A catch-all has three copies here, so four levels more are 81 times the text. The bound fails if each level reads all that nests in it again.
/// A face is a substitution in the context, so each costs the length of that: the square, and no more.
/// The steps of `f`, admitted, in `PRELUDE` followed by `text`: the elaboration's and the kernel's.
const PRELUDE: &str = "\
data P (A : Type 0) : Type 0 where
data ℕ : Type 0 where
fn a_chain_of_lets_around_an_expression() {
fn a_nest_of_catch_alls() {
fn a_nest_of_expressions() {
fn doubles(what: &str, n: usize, family: impl Fn(usize) -> String) {
fn faces_around_an_expression() {
fn many_cases_with_long_bodies() {
fn steps_of_f(text: String) -> u64 {
op : ℕ → ℕ → ℕ
op a b = a
}
}
}
}
}
}
}
