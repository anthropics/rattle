// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A body holds each instance of a chain once, though as a tree it doubles with each link. `antt nf` goes by the graph.

/// The normal form of `name`, under a chain of so many instances with two premises each.
fn normal_form(links: usize, name: &'static str) -> String {
    antt_terms::with_large_stack(move |stack| {
        let n = format!("{}z{}", "(s ".repeat(links), ")".repeat(links));
        let text = format!(
            "data N : Type 0 where\n  z : N\n  s : N → N\n
record F {{ℓ}} (n : N) (A : Type ℓ) : Type ℓ where\n  tag : N\n
instance f {{ℓ}} : {{n : N}} {{A : Type ℓ}} ⦃a : F (s n) A⦄ ⦃b : F n A⦄ → F (s (s n)) A\nf = record {{ tag = z }}\n
want {{ℓ}} : (n : N) (A : Type ℓ) ⦃f : F n A⦄ → N\nwant n A = z\n
shut {{ℓ}} : (A : Type ℓ) ⦃a : F z A⦄ ⦃b : F (s z) A⦄ → N\nshut A = want {n} A\n
abbrev readable : (A : Type 0) ⦃a : F z A⦄ ⦃b : F (s z) A⦄ → N\nreadable A = let g : N → N = λ x. want {n} A in g z\n
caller : (a : F z N) (b : F (s z) N) (c : F z (Type 0)) (d : F (s z) (Type 0)) → N × N
caller a b c d = (shut N ⦃a = a⦄ ⦃b = b⦄, shut (Type 0) ⦃a = c⦄ ⦃b = d⦄)\n"
        );
        let checked = antt_elab::session::check_file(&text, stack);
        assert!(checked.accepted(), "{text}");
        checked.normal_form(name).expect("a normal form")
    })
}

#[test]
fn a_chain_of_instances_is_evaluated_by_its_links() {
    for name in ["shut", "readable", "caller"] {
        assert_eq!(normal_form(30, name), normal_form(2, name), "{name}");
    }
}

/// The types of the definition, of an axiom, of a data type and of a record double with each call.
#[test]
fn types_are_evaluated_by_their_graphs() {
    antt_terms::with_large_stack(|stack| {
        let long = format!("F {}zero{}", "(dup ".repeat(40), ")".repeat(40));
        let text = format!(
            "data N : Type 0 where\n  zero : N\n
data P (A B : Type 0) : Type 0 where\n  pair : A → B → P A B\n
abbrev dup : {{A : Type 0}} → A → P A A\ndup x = pair x x\n
F : {{A : Type 0}} → A → Type 0\nF x = N\n
own : {long} → N\nown x = zero\n
shut : ({long} → N) → {long} → N\nshut g x = g x\n
data J : {long} → Type 0 where\n  j : (y : {long}) → J y\n
by_cases : (y : {long}) → J y → N\nby_cases y (j _) = zero\n
record R : Type 0 where\n  r : {long}\n
same : R → R\nsame x = x\n"
        );
        let checked = antt_elab::session::check_file(&text, stack);
        assert!(checked.accepted(), "{text}");
        for name in ["own", "shut", "by_cases", "same"] {
            let kept = checked.normal_form_keeping_proofs(name, (1 << 12, false));
            assert!(kept.is_ok(), "{name}");
        }
    })
}

/// What the value shares is written at each use, and each costs a step.
#[test]
fn the_step_limit_bounds_what_is_written() {
    antt_terms::with_large_stack(|stack| {
        use antt_elab::session::{CheckOptions, check_file_with};
        let full = |n| format!("full {}z{}", "(s ".repeat(n), ")".repeat(n));
        let text = format!(
            "data N : Type 0 where\n  z : N\n  s : N → N\n
data T : Type 0 where\n  leaf : T\n  node : T → T → T\n
full : N → T\nfull z = leaf\nfull (s n) = let t = full n in node t t\n
small : T\nsmall = {}\n\nlarge : T\nlarge = {}\n",
            full(14),
            full(17)
        );
        let mut options = CheckOptions::on(stack);
        options.limits = options.limits.with_max_steps(200_000);
        let checked = check_file_with(&text, options);
        assert!(checked.accepted(), "{text}");
        assert!(checked.normal_form("small").is_ok());
        let met = checked.normal_form("large").map_err(|e| e.limit);
        assert_eq!(met, Err(Some(antt_terms::store::Resource::Steps)));
    })
}

/// A text is written once, and so is its end behind what is stuck.
#[test]
fn a_long_text_is_not_written_at_each_link() {
    antt_terms::with_large_stack(|stack| {
        use antt_elab::session::{CheckOptions, check_file_with};
        let text = "from Prim.Native.Nat use ℕ, zero, suc\nfrom Prim.Native.Char use Char\nfrom Prim.Native.String use String, ◌∷◌\n
text : ℕ → ℕ → String\ntext zero x = \"\"\ntext (suc n) x = \"a\" ∷ text n x\n
closed : ℕ → String\nclosed _ = text 32768 0\n\nopen_ : ℕ → String\nopen_ x = text 32768 x\n
behind : Char → String\nbehind c = \"b\" ∷ c ∷ text 32768 0\n
beside : ℕ → String × Path ℕ 0 0\nbeside x = (text 32768 x, λ i. 0)\n
mixed : ℕ → Char → String\nmixed zero c = \"\"\nmixed (suc n) c = \"a\" ∷ c ∷ mixed n c\n
cut : Char → String\ncut c = mixed 32768 c\n";
        let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL);
        let mut options = CheckOptions::on(stack);
        options.natives = natives.select("nat,char,string").expect("offered");
        options.limits = options.limits.with_max_bytes(1 << 27);
        let checked = check_file_with(text, options);
        assert!(checked.accepted());
        let long = format!("\"{}\"", "a".repeat(32768));
        for (name, front) in [
            ("closed", "λ x. "),
            ("open_", "λ x. "),
            ("behind", "λ c. \"b\" ∷ c ∷ "),
        ] {
            let it = checked.normal_form(name).expect("a normal form");
            assert!(it == format!("{front}{long}"), "{name}");
        }
        let kept = |name, most| checked.normal_form_keeping_proofs(name, (most, false));
        let beside = kept("beside", 1 << 20).expect("a normal form").0;
        assert!(beside == format!("λ x. ({long}, λ i. 0)"));
        assert!(kept("cut", 1 << 10).expect("a beginning").0.len() < 1 << 12);
    })
}

/// A proof that no limit would serve stays as it is written, wherever it stands in data.
#[test]
fn a_dear_proof_is_not_computed() {
    antt_terms::with_large_stack(|stack| {
        use antt_elab::session::{CheckOptions, check_file_with};
        let many = format!("{}(s z){}", "(twice ".repeat(60), ")".repeat(60));
        let text = format!(
            "data N : Type 0 where\n  z : N\n  s : N → N\n
twice : N → N\ntwice z = z\ntwice (s n) = s (s (twice n))\n
many : N\nmany = {many}\n
same : N → Path N z z\nsame z = λ i. z\nsame (s n) = same n\n
all : N → (k : N) → Path N k k\nall z = λ k i. k\nall (s n) = all n\n
data D : Type 0 where\n  d : N → Path N z z → D\n
axiom ax : Path N z z → N\n
path : N × Path N z z\npath = (z, same many)\n
function : N × ((k : N) → Path N k k)\nfunction = (z, all many)\n
field : D\nfield = d z (same many)\n
argument : N\nargument = ax (same many)\n
bound : (Path N z z → N) → N\nbound f = f (same many)\n"
