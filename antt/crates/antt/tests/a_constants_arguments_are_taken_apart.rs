




                "compared part by part, the two types first differ where one has `{expected}` (expected) and the other has `{found}` (found); as printed, "
                ..CheckOptions::on(stack)
                ..CheckOptions::on(stack)
                natives: natives.expect("nat is offered"),
                natives: natives.expect("nat is offered"),
             test : ((q : ℕ → ℕ) (a : ℕ) → H (q a) q a) → (f : ℕ → ℕ) (x y : ℕ) → H (f x) f {last}\n{line}test lemma f x y = lemma _ _\n"
             test : (P : {arrows}Type 0) (g : ℕ → ℕ) (a b c : ℕ) → P {long} ({found}) → P {long} ({expected})\ntest P g a b c p = p\n"
            "from Prim.Native.Nat use ℕ, ◌+◌\n\nshut : ℕ → ℕ\nshut n = n\n\n\
            "from Prim.Native.Nat use ℕ, ◌+◌\n\n{head}\n\n\
            );
            ..CheckOptions::on(stack)
            allow_holes: true,
            assert!(said.starts_with(&leads), "{said:.300}");
            assert_eq!(test.status, status, "{text}{:?}", test.errors);
            let (said, [expected, found]) = (test.errors[0].words(), pair);
            let c = check_file_with(&text, options);
            let c = check_file_with(&text, options);
            let leads = format!(
            let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL).select("nat");
            let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL).select("nat");
            let options = CheckOptions {
            let options = CheckOptions {
            let test = c.decls.iter().find(|x| x.name == "test").expect("test");
            let test = c.decls.iter().find(|x| x.name == "test").expect("test");
            };
            };
         test : (P : ℕ → Type 0) (x y : ℕ) → P (first x x) → ℕ\ntest P x y p = let q : P (first ? y) = p in zero\n";
        "axiom H : ℕ → (ℕ → ℕ) → ℕ → Type 0",
        "H : ℕ → (ℕ → ℕ) → ℕ → Type 0\nH n q a = ℕ",
        ("3 + shut a", "4 + a", ["4 + a", "3 + shut a"]),
        ("a + b + c", "a + b + c + 0", ["a + b + c + 0", "a + b + c"]),
        ("a + b + c", "a + c + c", ["c", "b"]),
        ("a + b", "a + b + 0", ["a + b + 0", "a + b"]),
        ("a + b", "b + a", ["b + a", "a + b"]),
        ("g (a + b) + a", "g (a + b + 0) + c", ["a + b + 0", "a + b"]),
        ("g a + a", "g b + c", ["b", "a"]),
        (&*too_long[0], &*too_long[1], ["b", "a"]),
        (axiom, "x", "", Status::Admitted),
        (axiom, "y", "", Status::Rejected),
        (shut, "x", "", Status::Admitted),
        (shut, "x", "unfolding H\n", Status::Unsolved),
        (shut, "y", "", Status::Rejected),
        (sum, "x", "", Status::Unsolved),
        );
        );
        // (it waits for nothing: 3 is not 4)
        antt_terms::with_large_stack(move |stack| {
        antt_terms::with_large_stack(move |stack| {
        assert_eq!(test.status, Status::HasHoles, "{:?}", test.errors);
        let c = check_file_with(text, options);
        let options = CheckOptions {
        let test = c.decls.iter().find(|x| x.name == "test").expect("test");
        let text = format!(
        let text = format!(
        });
        });
        };
    );
    ] {
    ] {
    antt_terms::with_large_stack(move |stack| {
    for (found, expected, pair) in [
    for (head, last, line, status) in [
    let (axiom, shut) = (
    let arrows = "ℕ → ".repeat(301);
    let long = Vec::from_iter((0..300).map(|k| format!("(g {k})"))).join(" ");
    let many = Vec::from_iter((0..90).map(|k| format!("g {k}"))).join(" + ");
    let sum = "axiom E : ℕ → Type 0\n\nabbrev H : ℕ → (ℕ → ℕ) → ℕ → Type 0\nH n q a = E (n + a)";
    let text = "data ℕ : Type 0 where\n  zero : ℕ\n\nabbrev first : ℕ → ℕ → ℕ\nfirst a b = ?\n\n\
    let too_long = [format!("{many} + a + b"), format!("{many} + b + c")];
    }
    }
    });
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A comparison that must wait is taken apart under an axiom or a shut definition, as under a variable.
/// `first` has a hole, so it does not compute yet. `first x x` and `first ? y` may be equal once both are filled, and the sketch keeps its goal.
/// Beside long types a refusal leads with the pair at which the comparison parts. Two calls of a native operation that differ in more than one argument are that pair, if it can be shown whole.
/// under a native operation.
/// Under an axiom or a shut definition the later places solve `q` and `a`, or show a mismatch. Not where the definition is open, and not
fn a_constants_arguments_are_taken_apart() {
fn a_definition_with_holes_is_no_constant() {
fn a_refusal_tells_two_sums_whole_where_no_one_argument_is_the_difference() {
use antt_elab::session::{CheckOptions, Status, check_file_with};
}
}
}
