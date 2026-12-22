























































                ")".repeat(n)
                "{WAITS}t : At zero → ℕ\nt a = let m : ℕ = _ in let f : At (pred m) → ℕ = λ x. zero in {solved}{waits}zero{}\n",
                assert_eq!(d.status, Status::Admitted, "{d:?}");
             let g : {}{}ℕ = λ {}. {}zero{} in let e : At m = a in zero\n",
            !bodies.iter().any(|b| none_of.iter().any(|n| n == b)),
            ")".repeat(n)
            ")".repeat(waits)
            "[needs a calm machine] the file took {elapsed:?}: something normalized a full tree"
            "both (f a) (".repeat(waits),
            "both _ (".repeat(n),
            "looked through: {bodies:?}"
            "{WAITS}t : At zero → ℕ\nt a = let m : ℕ = _ in let f : At (pred m) → ℕ = λ x. zero in \
            "{WAITS}t : ℕ\nt = {}zero{}\n",
            )
            .collect();
            .filter(|r| r.kind == antt_terms::trace::ReadKind::Body)
            .map(|r| &**c.globals.items().name_of(r.item()).expect("held"))
            assert_eq!(d.status, Status::Admitted, "{d:?}");
            assert_eq!(d.status, Status::Admitted, "{d:?}");
            assert_eq!(d.status, Status::Admitted, "{d:?}");
            assert_eq!(d.status, Status::Admitted, "{d:?}");
            each(&|k| format!("(i{k} : 𝕀) → ")),
            each(&|k| format!("[ i{k} = 0 ] → ")),
            each(&|k| format!("i{k} ")),
            elapsed < std::time::Duration::from_secs(20),
            format!(
            if d.name != "bad" {
            let waits = "both (f a) (".repeat(n);
            }
        "steps and bytes: {few:?} under 100 faces, {many:?} under 400"
        "{CHURCH}
        )
        );
        );
        );
        // (tables are weighed from time to time, some 2 MB; a copy of 400 faces for each took 9 MB)
        // 2²⁶ node comparisons would take minutes; the whole file takes well under a second
        // `good`'s verdict rests on no look-through of fullTree (nor of node/leaf)
        [it.steps[0], it.bytes[0]]
        [with[0] - without[0], with[1] - without[1]]
        assert!(
        assert!(
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        assert_eq!(get("bad").status, Status::Unsolved, "{:?}", get("bad"));
        for d in &c.decls {
        for d in &c.decls {
        for d in &c.decls {
        for d in &c.decls {
        for d in &c.decls {
        format!(
        grows_less_than(6, [1000, 4000], Status::Unsolved, |n| {
        let (with, without) = (cost(faces, 400), cost(faces, 0));
        let bodies: Vec<&str> = (def.trace.reads.iter())
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let c = check_file(src, antt_terms::StackBudget::UNLIMITED);
        let c = check_file(src, antt_terms::StackBudget::UNLIMITED);
        let c = check_file(src, antt_terms::StackBudget::UNLIMITED);
        let c = check_file(src, antt_terms::StackBudget::UNLIMITED);
        let def = c.globals.def(good).expect("a definition");
        let each = |f: &dyn Fn(usize) -> String| String::from_iter((0..faces).map(f));
        let elapsed = started.elapsed();
        let get = |n: &str| c.decls.iter().find(|d| d.name == n).expect("declared");
        let good = c.globals.lookup(&super::own("good")).expect("admitted");
        let it = super::growth::cost(text, Status::Admitted);
        let none_of = ["fullTree", "node", "leaf"].map(super::own);
        let started = super::OnCpu::start();
        let text = format!(
        many[0] < 6 * few[0] && many[1] < few[1] + 4_000_000,
        }
        }
        }
        }
        }
        });
    );
    );
    // (`funext`'s {B : A → Type ℓ'} is the library's case: met as `B x` only, ℓ' owed through it;
    // `app1`'s family is declared through a DEFINITION, `Pred ℕ = ℕ → Type ℓ` — the level and
    // the binder's type are read off the type's value, so it owes its universe the same)
    antt_terms::with_large_stack(move |_| {
    antt_terms::with_large_stack(move |_| {
    antt_terms::with_large_stack(move |_| {
    antt_terms::with_large_stack(move |_| {
    antt_terms::with_large_stack(move |_| {
    assert!(
    for solved in ["", "let k : ℕ = _ in let e : At k = a in "] {
    grows_less_than(6, [1000, 4000], Status::Unsolved, |n| {
    let [few, many] = [100, 400].map(|faces| {
    let cost = |faces: usize, waits: usize| {
    let src = "\
    let src = "\
    let src = "\
    let src = "\
    let src = format!(
    use crate::session::check_file;
    use crate::session::check_file;
    use crate::session::check_file;
    use crate::session::check_file;
    use crate::session::check_file;
    }
    });
    });
    });
    });
    });
    });
    });
    };
  at : At n
  isZero : IsZero zero
  isZero : IsZero zero
  isZero : IsZero zero
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  suc : ℕ → ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
  zero : ℕ
"
";
";
";
";
";
";
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Unification seen through texts (spec §5). The rules one by one are in antt's `tests/unifier_rules.rs`.
/// (ι for the projection of the record literal ?p became, then β for the application of the λ
/// `cong fullTree refl` against `fullTree n ≡ fullTree n'`
/// `fullTree ?x ≡ fullTree n26`; reading `?x := n26` off it would be first-order approximation
/// `g _`, which an unannotated `let` writes into the term, holds that shape. (And a nested
/// A comparison that waits holds no copy of the faces and binders under which it was made: the memory that 400 of them add does not go by the number of faces, and their steps grow about as it does.
/// A split field of FUNCTION type met under a further application — `((?p …).0) y` — zonks to a
/// A type FAMILY implicit met only applied — `{B : ℕ → Type ℓ}` through `B n` — is solved through
/// and `fullTree`'s body is never looked through: two applications of one definition compare
/// and then waits on ?x's non-pattern spine. With the endpoints written the program is admitted,
/// application, to `⟨i⟩ q i`) zonks to `(⟨i⟩ q i) @ i` unless the zonk β-reduces it — the kernel
/// declaration ends UNSOLVED — and quickly: the comparison unfolds to weak head normal form only
/// does not infer an applied abstraction.
/// elaborator wrote into the term before the metavariable was solved (by η through that very
/// for two spellings n, n' of one Church numeral — smalltt's conv_eval `TreeConv` shape, where
/// implicit spelling of this shape — its follow-up.)
/// its application (`?B x̄ n := fam n`), and its universe obligation is recorded at that depth
/// its field was solved by); the kernel infers neither redex. Here the synthesized type of
/// record met two projections deep splits twice at a use.)
/// record, met as `((p y).0 z).0` etc. (two splits). (The declaration check still refuses the
/// solution at exactly the telescope's arity owed its universe, and `app0 g` ended "unsolved ℓ"
/// spine-first, and `refl`'s obligation is `n26 ≡ n26b` on the numerals alone.
/// Surface: an explicit `_` for a FUNCTION into a record, met only as `(f y).0` and `(f y).1`
/// The same for an EXTENSION application: a path-typed metavariable met under `@ i` in a type the
/// too, so the level `ℓ` is inferred whether the family was met whole or applied (before, only a
/// under a definition head (§5.3's table: refused — `fullTree` need not be injective), so the
/// under binders, is inferred; so is one into a record whose field is again a function into a
/// unfolding `fullTree` costs 2ⁿ. The only equation determining cong's implicit endpoint is
/// What a declaration leaves open is told in time that goes by how much it is: blanks that nothing decides, and terms that wait for one blank, with another solved or not.
/// where `app0 (λ n. …)` did not).
/// β-redex unless the zonk replays the frames beyond the metavariable's own arguments in order
abbrev bad : Path {{2}} Tree (fullTree n26) (fullTree n26b)
abbrev cong : {x y : Nat} (f : Nat → Tree) → Path {3} Nat x y → Path {2} Tree (f x) (f y)
abbrev fullTree : Nat → Tree
abbrev g : (p : (ℕ → ℕ) × ℕ) → ((y : ℕ) → IsZero (p.0 y)) → IsZero p.1 → ℕ
abbrev good : Path {{2}} Tree (fullTree n26) (fullTree n26b)
abbrev h : (p : Path ℕ zero zero) → ((i : 𝕀) → IsZero (p i)) → ℕ
abbrev leaf : Tree
abbrev mul : Nat → Nat → Nat
abbrev n10 : Nat
abbrev n10b : Nat
abbrev n13 : Nat
abbrev n2 : Nat
abbrev n26 : Nat
abbrev n26b : Nat
abbrev n5 : Nat
abbrev Nat : Type 3
abbrev nestE : (p : (ℕ × ℕ) × ℕ) → IsZero p.0.0 → IsZero p.0.1 → IsZero p.1 → ℕ
abbrev node : Tree → Tree → Tree
abbrev Path : (A : Type 0) → A → A → Type 0
abbrev Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ
abbrev pred : ℕ → ℕ
abbrev pub app0 {ℓ} : {B : ℕ → Type ℓ} → ((n : ℕ) → B n) → B zero
abbrev pub app1 {ℓ} : {P : Pred {ℓ} ℕ} → ((n : ℕ) → P n) → P zero
abbrev pub fam : ℕ → Type 0
abbrev pub funext {ℓ ℓ'} : {A : Type ℓ} {B : A → Type ℓ'} (f g : (x : A) → B x) → ((x : A) → Path (B x) (f x) (g x)) → Path ((x : A) → B x) f g
abbrev pub g : (n : ℕ) → fam n
abbrev pub g : (p : ℕ → ℕ × ℕ) → ((y : ℕ) → IsZero (p y).0) → ((y : ℕ) → IsZero (p y).1) → ℕ
abbrev pub h : (p : ℕ → (ℕ → ℕ × ℕ) × ℕ) → ((y z : ℕ) → IsZero ((p y).0 z).0) → ((y z : ℕ) → IsZero ((p y).0 z).1) → ((y : ℕ) → IsZero (p y).1) → ℕ
abbrev pub Path {ℓ} : (A : Type ℓ) → A → A → Type ℓ
abbrev pub Pred {ℓ} : Type 0 → Type (ℓ + 1)
abbrev pub same : Path ((n : ℕ) → fam n) g g
abbrev pub use2 : ℕ
abbrev pub use2 : ℕ
abbrev pub useD : fam zero
abbrev pub «use» : fam zero
abbrev pub «use» : ℕ
abbrev refl {ℓ} : {A : Type ℓ} {a : A} → Path {ℓ} A a a
abbrev Tree : Type 2
abbrev use2 : (f0 : ℕ → ℕ) → ((y : ℕ) → IsZero (f0 y)) → ℕ
abbrev useN : ℕ
abbrev useP : (q : Path ℕ zero zero) (z : (i : 𝕀) → IsZero (q i)) → ℕ
app0 f = f zero
app1 f = f zero
bad = cong fullTree refl
both : ℕ → ℕ → ℕ
both a b = a
cong f p = λ i. f (p i)
const CHURCH: &str = "\
const WAITS: &str = "\
data At (n : ℕ) : Type 0 where
data IsZero : ℕ → Type 0 where
data IsZero : ℕ → Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
data ℕ : Type 0 where
fam n = ℕ
fn a_comparison_that_waits_shares_its_context() {
fn a_function_into_records_met_applied_and_projected_is_inferred() {
fn a_path_metavariable_under_an_application_zonks_to_no_redex() {
fn a_split_function_field_under_an_application_zonks_to_no_redex() {
fn an_applied_type_family_owes_its_universe() {
fn cong_under_a_definition_head_is_not_approximated() {
fn what_is_left_open_is_told_by_its_number() {
fullTree n = n Tree (λ t. node t t) leaf
funext f g h = λ i x. h x i
g n = suc n
g p h k = zero
g p h w = zero
good = cong {{x = n26}} {{y = n26b}} fullTree refl
h p a b c = zero
h p k = zero
leaf = λ T n l. l
mul a b = λ N s z. a N (b N s) z
n10 = mul n2 n5
n10b = mul n5 n2
n13 = λ N s z. s (s (s (n10 N s z)))
n2 = λ N s z. s (s z)
n26 = mul n2 n13
n26b = mul n13 n2
n5 = λ N s z. s (s (s (s (s z))))
Nat = (N : Type 2) → (N → N) → N → N
nestE p a b c = zero
node t1 t2 = λ T n l. n (t1 T n l) (t2 T n l)
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
pred (suc n) = n
Pred A = A → Type ℓ
pred zero = zero
pub data IsZero : ℕ → Type 0 where
pub data ℕ : Type 0 where
pub data ℕ : Type 0 where
refl {a = a} = λ i. a
same = funext g g (λ x i. g x)
Tree = (T : Type 1) → (T → T → T) → T → T
use crate::session::Status;
use super::growth::grows_less_than;
use2 = app0 (λ n. suc n)
use2 = h _ (λ y z. isZero) (λ y z. isZero) (λ y. isZero)
use2 f0 q = let r = g _ in r (λ y. q y) isZero
useD = app1 g
useN = nestE _ isZero isZero isZero
useP q z = let r = h _ in r z
}
}
}
}
}
}
}
«use» = app0 g
«use» = g _ (λ y. isZero) (λ y. isZero)
