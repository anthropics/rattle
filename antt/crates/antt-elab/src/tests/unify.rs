// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Unification seen through texts (spec §5). The rules one by one are in antt's `tests/unifier_rules.rs`.

use super::growth::grows_less_than;
use crate::session::Status;

const WAITS: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

abbrev pred : ℕ → ℕ
pred zero = zero
pred (suc n) = n

data At (n : ℕ) : Type 0 where
  at : At n

both : ℕ → ℕ → ℕ
both a b = a

";

/// What a declaration leaves open is told in time that goes by how much it is: blanks that nothing decides, and terms that wait for one blank, with another solved or not.
#[test]
fn what_is_left_open_is_told_by_its_number() {
    grows_less_than(6, [1000, 4000], Status::Unsolved, |n| {
        format!(
            "{WAITS}t : ℕ\nt = {}zero{}\n",
            "both _ (".repeat(n),
            ")".repeat(n)
        )
    });
    for solved in ["", "let k : ℕ = _ in let e : At k = a in "] {
        grows_less_than(6, [1000, 4000], Status::Unsolved, |n| {
            let waits = "both (f a) (".repeat(n);
            format!(
                "{WAITS}t : At zero → ℕ\nt a = let m : ℕ = _ in let f : At (pred m) → ℕ = λ x. zero in {solved}{waits}zero{}\n",
                ")".repeat(n)
            )
        });
    }
}

/// A comparison that waits holds no copy of the faces and binders under which it was made: the memory that 400 of them add does not go by the number of faces, and their steps grow about as it does.
#[test]
fn a_comparison_that_waits_shares_its_context() {
    let cost = |faces: usize, waits: usize| {
        let each = |f: &dyn Fn(usize) -> String| String::from_iter((0..faces).map(f));
        let text = format!(
            "{WAITS}t : At zero → ℕ\nt a = let m : ℕ = _ in let f : At (pred m) → ℕ = λ x. zero in \
             let g : {}{}ℕ = λ {}. {}zero{} in let e : At m = a in zero\n",
            each(&|k| format!("(i{k} : 𝕀) → ")),
            each(&|k| format!("[ i{k} = 0 ] → ")),
            each(&|k| format!("i{k} ")),
            "both (f a) (".repeat(waits),
            ")".repeat(waits)
        );
        let it = super::growth::cost(text, Status::Admitted);
        [it.steps[0], it.bytes[0]]
    };
    let [few, many] = [100, 400].map(|faces| {
        let (with, without) = (cost(faces, 400), cost(faces, 0));
        [with[0] - without[0], with[1] - without[1]]
    });
    assert!(
        // (tables are weighed from time to time, some 2 MB; a copy of 400 faces for each took 9 MB)
        many[0] < 6 * few[0] && many[1] < few[1] + 4_000_000,
        "steps and bytes: {few:?} under 100 faces, {many:?} under 400"
    );
}

const CHURCH: &str = "\
abbrev Nat : Type 3
Nat = (N : Type 2) → (N → N) → N → N

abbrev n2 : Nat
n2 = λ N s z. s (s z)

abbrev n5 : Nat
n5 = λ N s z. s (s (s (s (s z))))

abbrev mul : Nat → Nat → Nat
mul a b = λ N s z. a N (b N s) z

abbrev n10 : Nat
n10 = mul n2 n5

abbrev n10b : Nat
n10b = mul n5 n2

abbrev n13 : Nat
n13 = λ N s z. s (s (s (n10 N s z)))

abbrev n26 : Nat
n26 = mul n2 n13

abbrev n26b : Nat
n26b = mul n13 n2

abbrev Tree : Type 2
Tree = (T : Type 1) → (T → T → T) → T → T

abbrev leaf : Tree
leaf = λ T n l. l

abbrev node : Tree → Tree → Tree
node t1 t2 = λ T n l. n (t1 T n l) (t2 T n l)

abbrev fullTree : Nat → Tree
fullTree n = n Tree (λ t. node t t) leaf

abbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → Path {ℓ} A a a
refl {a = a} = λ i. a

abbrev cong : {x y : Nat} (f : Nat → Tree) → Path {3} Nat x y → Path {2} Tree (f x) (f y)
cong f p = λ i. f (p i)
";

/// `cong fullTree refl` against `fullTree n ≡ fullTree n'`
/// for two spellings n, n' of one Church numeral — smalltt's conv_eval `TreeConv` shape, where
/// unfolding `fullTree` costs 2ⁿ. The only equation determining cong's implicit endpoint is
/// `fullTree ?x ≡ fullTree n26`; reading `?x := n26` off it would be first-order approximation
/// under a definition head (§5.3's table: refused — `fullTree` need not be injective), so the
/// declaration ends UNSOLVED — and quickly: the comparison unfolds to weak head normal form only
/// and then waits on ?x's non-pattern spine. With the endpoints written the program is admitted,
/// and `fullTree`'s body is never looked through: two applications of one definition compare
/// spine-first, and `refl`'s obligation is `n26 ≡ n26b` on the numerals alone.
#[test]
fn cong_under_a_definition_head_is_not_approximated() {
    use crate::session::check_file;
    let src = format!(
        "{CHURCH}
abbrev bad : Path {{2}} Tree (fullTree n26) (fullTree n26b)
bad = cong fullTree refl

abbrev good : Path {{2}} Tree (fullTree n26) (fullTree n26b)
good = cong {{x = n26}} {{y = n26b}} fullTree refl
"
    );
    antt_terms::with_large_stack(move |_| {
        let started = super::OnCpu::start();
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let elapsed = started.elapsed();
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        let get = |n: &str| c.decls.iter().find(|d| d.name == n).expect("declared");
        for d in &c.decls {
            if d.name != "bad" {
                assert_eq!(d.status, Status::Admitted, "{d:?}");
            }
        }
        assert_eq!(get("bad").status, Status::Unsolved, "{:?}", get("bad"));
        // 2²⁶ node comparisons would take minutes; the whole file takes well under a second
        assert!(
            elapsed < std::time::Duration::from_secs(20),
            "[needs a calm machine] the file took {elapsed:?}: something normalized a full tree"
        );
        // `good`'s verdict rests on no look-through of fullTree (nor of node/leaf)
        let good = c.globals.lookup(&super::own("good")).expect("admitted");
        let def = c.globals.def(good).expect("a definition");
        let bodies: Vec<&str> = (def.trace.reads.iter())
            .filter(|r| r.kind == antt_terms::trace::ReadKind::Body)
            .map(|r| &**c.globals.items().name_of(r.item()).expect("held"))
            .collect();
        let none_of = ["fullTree", "node", "leaf"].map(super::own);
        assert!(
