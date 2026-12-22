











                "{whose}: {small} steps at 16 and {large} at 32, more than five times as many (recursive: {recursive}, in a module: {in_a_module})"
                large <= 5 * small,
            ("elaboration", small[0], large[0]),
            ("kernel", small[1], large[1]),
            );
            [16, 32].map(|n| steps_over_a_long_signature(n, recursive, in_a_module));
            assert!(
         abbrev same {{ℓ}} : {{A : Type ℓ}} → A → A\nsame a = a\n",
         abbrev size : (A : Type 0) → Tm A → ℕ\nsize A (leaf a) = zero\nsize A (op@ s t) = plus (wrapP (mkT (size A s))) (size A t)\n"
         data F ({types}: Type 0) : Type 0 where\n  c : F {types}\n\
         size f g d (op@ s t) = g (suc d) (size f g d s) (size f g d t)\n"
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\ndata M : Type 0 where\n{}\
        "mutual\n  data A : Type 0 where\n    a@ : A\n    c@ : B → A\n  data B : Type 0 where\n    b@ : B\n    d@ : A → B\n{size}"
        "{small} steps at 48 clauses and {large} at 96:\n{text}"
        "{TM}abbrev size : (A : Type 0) → Tm A → ℕ\nsize A (leaf a) = zero\nsize A (op@ l r) = suc (plus (size A l) (size A r))\n"
        "{TM}abbrev size : {{A : Type 0}} → Tm A → 𝕀 → ℕ\nsize (leaf a) i = zero\nsize (op@ s t) i = plus (size s i) (size t i)\n"
        "{TM}abbrev size : {{A B : Type 0}} → (A → B) → (ℕ → B → B → B) → ℕ → Tm A → B\nsize f g d (leaf a) = f a\n\
        "{TM}data Tok (n : ℕ) : Type 0 where\n  tok : Tok n\nabbrev wrapP : {{n : ℕ}} → Tok n → ℕ\nwrapP t = zero\nabbrev mkT : (n : ℕ) → Tok n\nmkT n = tok\n\
        "{two} steps on one sort of two, {one} on a sort that is alone"
        .flat_map(|line| (0..times(line)).map(move |k| line.replace('@', &k.to_string()) + "\n"));
        .lines()
        [f.steps.elaboration, f.steps.kernel]
        ] {
        abbrev mutual\n  size : T → ℕ\n  size tl = zero\n  size (t@ a b) = suc (plus (sizeF a) (size b))\n  \
        assert!(checked.accepted(), "{:?}", checked.decls);
        assert_eq!(f.status, antt_elab::session::Status::Admitted, "{f:?}");
        each(&|i| format!("  m{i} : M\n"))
        false => ("", "ℕ"),
        for (whose, small, large) in [
        let [small, large] =
        let checked = antt_elab::session::check_file(&src, stack);
        let checked = antt_elab::session::check_file(&src, stack);
        let f = (checked.decls.iter().find(|d| d.name == "f")).expect("a declaration f");
        let these = checked.decls.iter().filter(|d| members.contains(&&*d.name));
        sizeF : F → ℕ\n  sizeF fl = zero\n  sizeF (f@ a b) = suc (plus (size a) (sizeF b))\n";
        small > 0 && 2 * large <= 5 * small,
        src += "mod _ (B : Type 0) where\n";
        src += &each(&|i| format!("{head}(suc k) m{i} = same (f {types}{steps}k m{i})\n"));
        these.map(|d| d.steps.elaboration + d.steps.kernel).sum()
        true => ("  ", "B"),
        two <= 4 * one,
        }
    "data Tm (A : Type 0) : Type 0 where\n  leaf : A → Tm A\n  op@ : Tm A → Tm A → Tm A\n";
    );
    );
    );
    );
    );
    );
    );
    );
    antt_terms::with_large_stack(move |stack| {
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(
    for (recursive, in_a_module) in [(false, false), (false, true), (true, false), (true, true)] {
    grows_with_its_clauses(&text, &["size"]);
    grows_with_its_clauses(&text, &["size"]);
    grows_with_its_clauses(&text, &["size"]);
    grows_with_its_clauses(&text, &["size"]);
    grows_with_its_clauses(&two, &["size"]);
    grows_with_its_clauses(text, &["size", "sizeF"]);
    if in_a_module {
    if recursive {
    let (indent, result) = match in_a_module {
    let (types, steps) = (each(&|i| format!("A{i} ")), each(&|i| format!("s{i} ")));
    let [small, large] = [48, 96].map(|n| steps_of(text, n, members));
    let [two, one] = [two, one].map(|text| steps_of(&text, 40, &["size"]));
    let binders = each(&|i| format!("(s{i} : F {types}→ {result}) → "));
    let each = |f: &dyn Fn(usize) -> String| (0..n).map(f).collect::<String>();
    let first = if recursive { "zero" } else { "k" };
    let head = format!("{indent}f {types}{steps}");
    let lines = text
    let mut src = format!(
    let one = format!("data A : Type 0 where\n  a@ : A\n  c@ : A → A\n{size}");
    let size = "abbrev size : A → ℕ\nsize x =\n    elim x [\n      | a@ ↦ zero\n      | c@ y ↦ zero\n    ]\n";
    let src = format!("{NAT}{}", lines.collect::<String>());
    let text = "mutual\n  data T : Type 0 where\n    tl : T\n    t@ : F → T → T\n  data F : Type 0 where\n    fl : F\n    f@ : T → F → F\n\
    let text = format!(
    let text = format!(
    let text = format!(
    let text = format!(
    let times = |line: &str| if line.contains('@') { n } else { 1 };
    let two = format!(
    src += &each(&|i| format!("{head}{first} m{i} = same (s{i} c)\n"));
    src += &format!("{indent}f : ({types}: Type 0) → {binders}ℕ → M → {result}\n");
    }
    }
    }
    })
    })
    };
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Cost guard: the check that every written clause holds (docs/elaborator/s6-what-the-kernel-is-asked.md) does not compare all the cases of the function
//! once for each recursive call, which is the square of the number of clauses. Each text stands for the accepted fixture of clauses that its test names.
/// A function of `n` clauses (twice as many if `recursive`) whose signature has `n` arguments with types of size `n`: its steps, elaboration and kernel.
/// FlatElimOnAWideMutualSignature: a flat `elim` on one sort of a `mutual` signature is the eliminator, placed directly (matches §12, 1), as on a type of one sort.
/// InferredIndexSolvedByARecursiveCall
/// LeadingArgumentInferredUnderADimension
/// MutualBlockSharesItsCases: the members name one definition for each motive and case.
/// ParametrizedFunctionSharesItsEliminator
/// PolymorphicFunctionSharesItsEliminatorAtInferredArguments
/// The steps of `members`, elaboration and kernel together, where each line of `text` that has `@` is written `n` times.
/// The text grows with the square of `n`. If each clause paid for the signature, the steps would grow with the cube.
/// Twice the clauses take at most two and a half times the steps.
const NAT: &str = "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\nabbrev plus : ℕ → ℕ → ℕ\nplus zero m = m\nplus (suc n) m = suc (plus n m)\n";
const TM: &str =
fn a_call_of_a_sibling_meets_the_blocks_cases_by_name() {
fn a_clause_does_not_pay_for_the_types_of_the_leading_arguments() {
fn a_flat_elim_on_a_sort_of_a_mutual_signature_is_placed_directly() {
fn a_parametrized_functions_clauses_are_checked_without_comparing_every_case_for_each_call() {
fn grows_with_its_clauses(text: &str, members: &'static [&'static str]) {
fn nor_with_a_call_in_the_solution_of_a_blank() {
fn nor_with_a_leading_argument_inferred_under_a_dimension() {
fn nor_with_arguments_left_to_inference() {
fn steps_of(text: &str, n: usize, members: &'static [&'static str]) -> u64 {
fn steps_over_a_long_signature(n: usize, recursive: bool, in_a_module: bool) -> [u64; 2] {
}
}
}
}
}
}
}
}
}
}
