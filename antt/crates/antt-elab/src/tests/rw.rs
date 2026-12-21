// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The `rw` / `rw⁻¹` forms (spec §4.13) end to end, one written path at a time: occurrences that only computation or η can show are found,
//! a call that computes nothing is left as it stands, closed subterms are not unfolded, and what the rule refuses is refused with the kinds it names.
//! Lists, blanks, givens and `rw L at h` are tested elsewhere.

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{CheckOptions, Checked, Status, check_file, check_file_with};

fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    let src = src.to_string();
    antt_terms::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
}

fn with_info<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    let src = src.to_string();
    antt_terms::with_large_stack(move |_| {
        let opts = CheckOptions {
            record_info: true,
            ..CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
        };
        f(&check_file_with(&src, opts))
    })
}

/// (status, first error kind, first error message) of declaration `n`.
fn verdict(c: &Checked, n: &str) -> (Status, Option<EK>, String) {
    let d = c.decls.iter().find(|d| d.name == n).unwrap_or_else(|| {
        panic!(
            "no report for {n}: {:?}",
            c.decls.iter().map(|d| &d.name).collect::<Vec<_>>()
        )
    });
    (
        d.status,
        d.errors.first().map(|e| e.kind.clone()),
        d.errors
            .first()
            .map(|e| e.words().into_owned())
            .unwrap_or_default(),
    )
}

fn admitted(c: &Checked, n: &str) {
    let (s, k, m) = verdict(c, n);
    assert_eq!(s, Status::Admitted, "{n}: {k:?} {m}");
}

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ _. a

abbrev sym {ℓ} : {A : Type ℓ} {a b : A} → a ≡ b → b ≡ a
sym {a = a} p = λ i. hcom 0 1 a [ i = 0 ↦ j. p j | i = 1 ↦ _. a ]

abbrev ap {ℓ ℓ'} : {A : Type ℓ} {B : Type ℓ'} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
ap f p = λ i. f (p i)

abbrev subst {ℓ ℓ'} : {A : Type ℓ} (P : A → Type ℓ') {x y : A} → x ≡ y → P x → P y
subst P p u = coe 0 1 (i. P (p i)) u

abbrev +-zero : (n : ℕ) → n + zero ≡ n
+-zero zero = refl
+-zero (suc n) = ap suc (+-zero n)

abbrev +-suc : (n k : ℕ) → n + suc k ≡ suc (n + k)
+-suc zero k = refl
+-suc (suc n) k = ap suc (+-suc n k)
";

/// The design note's §1 example: in the step case of `+-comm` the displayed goal
/// `suc k + n ≡ n + suc k` does not contain `k + n`; what it computes to, `suc ⟨k + n⟩ ≡ ⟨n + suc k⟩`,
/// does, under `suc` (an occurrence only ι and δ expose). `rw (+-comm k n)` rewrites it and the
/// remaining goal `suc (n + k) ≡ n + suc k` is `sym (+-suc n k)`. The whole is admitted by the kernel,
/// and `+-comm 2 1` computes to a numeral's path.
#[test]
fn the_induction_step_of_plus_comm_rewrites_under_suc_after_unfolding_plus() {
    let src = format!(
        "{PRE}
abbrev +-comm : (m n : ℕ) → m + n ≡ n + m
+-comm zero n = sym (+-zero n)
+-comm (suc k) n = rw (+-comm k n) (sym (+-suc n k))
"
    );
    with(&src, |c| admitted(c, "+-comm"));
}

/// `rw⁻¹` rewrites the RIGHT endpoint: the goal `suc (n + k) ≡ n + suc k` with
/// `+-suc n k : n + suc k ≡ suc (n + k)` has `n + suc k` rewritten to `suc (n + k)`, and what is left,
/// `suc (n + k) ≡ suc (n + k)`, is `refl`.
#[test]
fn rw_inverse_abstracts_the_right_endpoint() {
    let src = format!(
        "{PRE}
abbrev lemma : (n k : ℕ) → suc (n + k) ≡ n + suc k
lemma n k = rw⁻¹ (+-suc n k) refl
"
    );
    with(&src, |c| admitted(c, "lemma"));
}

/// An occurrence visible only after δ: `double n` is `n + n` by definition, so `rw (e : n + n ≡ k)` on the
/// goal `double n ≡ k` finds it.
#[test]
fn an_occurrence_hidden_behind_a_definition_is_found() {
    let src = format!(
        "{PRE}
abbrev double : ℕ → ℕ
double n = n + n

abbrev viaDelta : (n k : ℕ) → n + n ≡ k → double n ≡ k
viaDelta n k e = rw e refl
"
    );
    with(&src, |c| admitted(c, "viaDelta"));
}

/// A spine PREFIX is a position: `g n` inside `g n m` (the kernel's application is binary), at the
/// function type `ℕ → ℕ`.
#[test]
fn a_spine_prefix_is_an_occurrence() {
    let src = format!(
        "{PRE}
abbrev pre : (g : ℕ → ℕ → ℕ) (h : ℕ → ℕ) (n m : ℕ) → g n ≡ h → h m ≡ zero → g n m ≡ zero
pre g h n m e q = rw e q
"
    );
    with(&src, |c| admitted(c, "pre"));
}

/// η for Σ: the goal `R p` with `p : ℕ × ℕ` has `p.0` as a position of its η-long normal form
/// `R (p.0 , p.1)`, so `rw (e : p.0 ≡ m)` rewrites it; the motive is `λ x. R (x , p.1)`.
#[test]
fn eta_for_sigma_makes_a_projection_a_position() {
    let src = format!(
        "{PRE}
abbrev etaS : (R : ℕ × ℕ → Type 0) (p : ℕ × ℕ) (m : ℕ) → p.0 ≡ m → R (m , p.1) → R p
etaS R p m e r = rw e r
"
    );
    with(&src, |c| admitted(c, "etaS"));
}

/// Under a binder of the goal: occurrences below a Π are positions like any other (no congruence
/// lemma), and the motive binds the same variable.
#[test]
fn occurrences_under_a_binder_are_rewritten() {
    let src = format!("{PRE}
abbrev underPi : (f : ℕ → ℕ → ℕ) (n k m : ℕ) → k + n ≡ m → ((y : ℕ) → f m y ≡ y) → (y : ℕ) → f (k + n) y ≡ y
underPi f n k m e h = rw e h
");
    with(&src, |c| admitted(c, "underPi"));
}

/// An endpoint that is written with a variable and whose normal form mentions none: a tree whose branches are functions, and
/// whose 2¹⁴ leaves drop the variable that the branches pass down. The declaration is admitted in some 1,500 steps, far below 790,000.
#[test]
fn an_endpoint_that_shows_no_variable_is_not_read_again_under_a_face() {
    let src = format!(
        "{PRE}
data Tr : Type 0 where
  lf : Tr
  nd : (ℕ → Tr) → (ℕ → Tr) → Tr

abbrev build : ℕ → ℕ → Tr
build zero x = lf
build (suc d) x = nd (λ _. build d x) (λ _. build d x)

abbrev n14 : ℕ
n14 = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))

abbrev closed-tree : (f : Tr → ℕ) (n : ℕ) (u : Tr) (e : build n14 n ≡ u) → f (build n14 n) ≡ f u
closed-tree f n u e = rw e refl
"
    );
    with(&src, |c| {
        admitted(c, "closed-tree");
        let d = (c.decls.iter().find(|d| d.name == "closed-tree")).expect("reported");
        assert!(d.steps.elaboration < 50_000, "{}", d.steps.elaboration);
    });
}

/// Where a recursion over an indexed family is stuck and no call of it shows, each of these costs the kernel far less than `depth` itself.
/// A refusal and a hole still show the call.
#[test]
fn a_stuck_recursion_over_a_family_is_not_written_out() {
    let src = format!(
        "{PRE}
data Part : Type 0 where
  whole : Part
  several : ℕ → Part

data Tree : Part → Type 0 where
  node : (n : ℕ) → Tree (several n) → Tree whole
  nil : Tree (several zero)
  cons : {{n : ℕ}} → Tree whole → Tree (several n) → Tree (several (suc n))

abbrev depth : ℕ → Tree whole → ℕ → ℕ
depth j (node zero nil) k = j
depth j (node (suc zero) (cons t nil)) k = suc (depth j t k)
depth j (node (suc (suc n)) (cons t (cons u r))) k = depth j t k + depth j u k

abbrev both : Tree whole → Tree whole × ℕ
both t = (t, zero)

mod _ (P : ℕ → Type 0) (j k m : ℕ) (t u : Tree whole) where
  after-a-step : t ≡ u → P (suc (depth j u k)) → P (depth j (node (suc zero) (cons t nil)) k)
  after-a-step e h = rw e h

  through-a-field : t ≡ u → P (depth j u k) → P (depth j (both t).0 k)
  through-a-field e h = rw e h

  in-a-later-argument : k ≡ m → P (depth j t m) → P (depth j (both t).0 k)
  in-a-later-argument e h = rw e h

  refused : t ≡ u → P (depth j t k) → P (suc (depth j (both t).0 k))
  refused e h = rw e h

  a-hole : t ≡ u → P (depth j (both t).0 k)
  a-hole e = rw e ?
"
    );
    with(&src, |c| {
        let steps = |name: &str| {
            admitted(c, name);
            let d = c.decls.iter().find(|d| d.name == name).expect("reported");
            d.steps.kernel
        };
        for name in ["after-a-step", "through-a-field", "in-a-later-argument"] {
            assert!(steps(name) * 5 < steps("depth"), "{name}: {}", steps(name));
        }
        let said = verdict(c, "refused").2;
        assert!(
            said.contains("`P (suc (depth j u k))`") && !said.contains("elim"),
            "{said}"
        );
        let hole = c.decls.last().expect("reported");
        let goal = &hole.goals[0].goal.as_ref().expect("a goal").glued;
        assert_eq!(goal, "P (depth j u k)");
    });
}

/// The name under which `rw` writes its coercion is printed as the `coe`, in a short refusal and in one that passes the print's room.
#[test]
fn a_coercion_that_rw_wrote_is_printed_as_coe() {
    for cells in [1, 2_000] {
        let list = format!("{}nil{}", "(cons zero ".repeat(cells), ")".repeat(cells));
        let src = format!(
            "{PRE}
data L : Type 0 where
  nil : L
  cons : ℕ → L → L

dep : {{A : Type 0}} (x : A) (Q : A → Type 0) → Q x → ℕ
dep x Q q = zero

wrong : (F : ℕ → Type 0) (a b : ℕ) (Q : F a → Type 0) (e : a ≡ b) (h : L → F b) (w : F a) → Q w → ℕ
wrong F a b Q e h w z = dep {{A = F a}} (rw e (h {list})) Q z
"
        );
        with(&src, |c| {
            let said = verdict(c, "wrong").2;
            assert!(
                said.contains("coe 1 0") && !said.contains("coerced"),
                "{said}"
            );
        });
    }
}

/// A CLOSED subterm of the goal cannot hold an occurrence of `k + n` (whose normal form has free
/// variables) and is never unfolded: `big n22 zero` is a tree of 2²² constructors no two of whose
/// subtrees are one value, and the declaration is admitted within the default step limit,
/// which opening the tree would exceed many times over.
#[test]
fn a_closed_subterm_with_a_huge_normal_form_is_never_unfolded() {
    let src = format!("{PRE}
data T : Type 0 where
  leaf : ℕ → T
  node : T → T → T

abbrev big : ℕ → ℕ → T
big zero j = leaf j
big (suc n) j = node (big n j) (big n (suc j))

abbrev n22 : ℕ
n22 = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))))))))))

abbrev lazy : (f : ℕ → T → ℕ) (n k m : ℕ) → k + n ≡ m → f m (big n22 zero) ≡ zero → f (k + n) (big n22 zero) ≡ zero
lazy f n k m e h = rw e h
");
    with(&src, |c| admitted(c, "lazy"));
}

/// Where the endpoint that is looked for does not occur and the path's other endpoint does, the refusal says so, and how the entry is
/// written the other way. It says nothing of that where neither occurs. (In a rewriting of a math library, 23 of 63 such refusals
/// were of an equation that fitted the other way.)
#[test]
fn a_refusal_for_no_occurrence_names_the_other_direction_where_that_one_fits() {
    let src = format!(
        "{PRE}
f : ℕ → ℕ
f n = n

abbrev turn : (n m : ℕ) → n ≡ m → f m ≡ f m
turn n m e = rw (e) refl

abbrev back : (n m : ℕ) → n ≡ m → f n ≡ f n
back n m e = rw (← e) refl

abbrev inverse : (n m : ℕ) → n ≡ m → f n ≡ f n
inverse n m e = rw⁻¹ (e) refl

abbrev neither : (n k m : ℕ) → n ≡ m → f k ≡ f k
neither n k m e = rw (e) refl

abbrev lemma : (g h : ℕ → ℕ) (k : ℕ) → ((n : ℕ) → g n ≡ h n) → h k ≡ k
lemma g h k e = rw e refl

abbrev lemma_back : (g h : ℕ → ℕ) (k : ℕ) → ((n : ℕ) → g n ≡ h n) → g k ≡ k
lemma_back g h k e = rw (← e) refl

abbrev bare : (g : ℕ → ℕ) (k : ℕ) → ((n : ℕ) → g n ≡ n) → k ≡ k
bare g k e = rw e refl

abbrev short : (g : ℕ → ℕ → ℕ) (h : ℕ → ℕ) (k : ℕ) → ((n m : ℕ) → g n m ≡ h n) → h k ≡ k
short g h k e = rw e refl
"
    );
    with(&src, |c| {
        let said = |n: &str| {
            let (s, k, m) = verdict(c, n);
            assert_eq!(
                (s, k),
                (Status::Rejected, Some(EK::RewriteNoOccurrence)),
                "{n}: {m}"
            );
            m
        };
        let other = "The path's other endpoint does occur in the goal";
        assert!(
            said("turn").contains(&format!("{other}: `← e` in the list rewrites that one.")),
            "{}",
            said("turn")
        );
        assert!(
            said("back").contains(&format!(
                "{other}: `e` in the list, without the `←`, rewrites that one."
            )),
            "{}",
            said("back")
        );
        assert!(
            said("inverse").contains(&format!("{other}: `← e` in the list rewrites that one.")),
            "{}",
            said("inverse")
        );
        assert!(!said("neither").contains(other), "{}", said("neither"));
        for (n, entry) in [
            ("lemma", Some("`← e` in the list")),
            ("lemma_back", Some("`e` in the list, without")),
            ("bare", None),
            ("short", None),
        ] {
            let (said, other) = (said(n), "does fit the equation's other side: ");
            let told = said.split_once(other).map(|it| it.1);
            let right = told
                .zip(entry)
                .is_some_and(|(it, entry)| it.starts_with(entry));
            assert!(right || (told.is_none() && entry.is_none()), "{said}");
        }
    });
}

/// The note about the other endpoint serves one sentence, which nobody asked for: a limit met while looking for it leaves the refusal its kind and
/// its words. The goal holds a closed tree of 2²² constructors, no two of whose subtrees are alike (`mark` does not unfold, so each way down
/// the tree writes an index of its own). The endpoint that is looked for is a
/// variable, so the tree is not unfolded ([`a_closed_subterm_with_a_huge_normal_form_is_never_unfolded`]). The other endpoint is
/// closed, and looking for it would take more than a declaration's steps.
#[test]
fn a_limit_met_while_the_other_endpoint_is_looked_for_leaves_the_refusal() {
    let src = format!("{PRE}
data T : Type 0 where
  leaf : ℕ → T
  node : T → T → T

mark : ℕ → ℕ
mark j = j

abbrev big : ℕ → ℕ → T
big zero j = leaf j
big (suc n) j = node (big n (mark j)) (big n (suc (mark j)))

abbrev n22 : ℕ
n22 = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))))))))))

g : T → T → ℕ
g t c = zero

abbrev huge : (t u : T) → t ≡ leaf zero → g u (big n22 zero) ≡ g u (big n22 zero)
huge t u e = rw (e) refl
");
    with(&src, |c| {
        let (s, k, m) = verdict(c, "huge");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{m}"
        );
        assert!(
            m.contains("no occurrence of the path's left endpoint"),
            "{m}"
        );
        assert!(!m.contains("other endpoint"), "{m}");
    });
}

/// A limit met in between is told as a limit; and a low one does not hold back the look into the cases of an eliminator.
#[test]
fn a_low_limit_in_a_first_run_blames_no_right_text() {
    let src = format!(
        "{PRE}\nt : (m n : ℕ) → n + suc m ≡ suc (n + m)\nt m zero = λ _. suc m\nt m (suc n) = rw (t _ n)\n
abbrev add : ℕ → ℕ → ℕ\nadd n zero = n\nadd n (suc m) = suc (add n m)\n
u : (a b m : ℕ) → a ≡ b → add a (suc m) ≡ add b (suc m)\nu a b m p = rw p\n\nv : (a b m : ℕ) → a ≡ b → add a (suc m) ≡ add b (suc m)\nv a b m p = simp p\n
w : (a b m : ℕ) → a ≡ b → add a (suc m) ≡ add b (suc m)\nw a b m p = first_of (simp p, rw p)\n"
    );
    antt_terms::with_large_stack(move |_| {
        let limits = antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED);
        for steps in (700..2_500).step_by(50) {
            let c = check_file_with(&src, CheckOptions::under(limits.with_max_steps(steps)));
            for name in ["t", "u", "v"] {
                let (_, k, m) = verdict(&c, name);
                assert_ne!(k, Some(EK::RewriteNoOccurrence), "{steps}: {m}");
            }
            // (the last entry looks)
            assert!(steps < 2_000 || verdict(&c, "w").0 == Status::Admitted);
        }
    });
}

/// A host that wants no limit names the largest number, and may write it into the field.
#[test]
fn the_largest_limits_are_no_limit() {
    let src = format!(
        "{PRE}\nabbrev t : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k\nt f k = rw +-zero\n
abbrev u : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k\nu f k = simp +-zero\n"
    );
    antt_terms::with_large_stack(move |_| {
        let limits = antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED);
        for max_steps in [u64::MAX / 5 - 1, u64::MAX / 5 + 1, u64::MAX / 2, u64::MAX] {
            let limits = antt_terms::store::Limits {
                max_steps,
                ..limits
            };
            let c = check_file_with(&src, CheckOptions::under(limits));
            admitted(&c, "t");
            admitted(&c, "u");
        }
    });
}

/// A long type of an argument that nothing settles is shown computed, where that is much shorter.
#[test]
fn a_long_side_condition_is_shown_computed() {
    let long = "(first (first n n) n) ".repeat(12);
    let src = format!(
        "{PRE}
f : ℕ → ℕ
f n = n

data Pos : ℕ → Type 0 where
  pos : (n : ℕ) → Pos (suc n)

abbrev first : ℕ → ℕ → ℕ
first a b = a

abbrev pick : (a b c d e g h i j k l m : ℕ) → ℕ
pick a b c d e g h i j k l m = a

abbrev open-end : (n : ℕ) (l : (a : ℕ) → Pos (pick {long}) → f a ≡ a) → f n ≡ n
open-end n l = rw (l)
"
    );
    let (_, kind, said) = with(&src, |c| verdict(c, "open-end"));
    assert_eq!(kind, Some(EK::RewriteUndetermined));
    assert!(said.contains("of type `Pos n`"), "{said}");
}

/// An equation's SIDE CONDITION that neither the goal nor the list settles is looked for as `simp` looks for one:
/// among the hypotheses, one that is a function taken as a rule; or it is closed by reflexivity. It is an argument that the entry's text
/// LEAVES OFF and on which nothing else in the equation's type depends. A DATUM is never looked for: an argument that an endpoint
/// mentions, or the type of another open argument. Nor is a `_` that the author wrote. Where nothing is found the refusal says so.
#[test]
fn an_open_side_condition_is_looked_for_among_the_hypotheses() {
    let src = format!(
        "{PRE}
f : ℕ → ℕ
f n = n

data Pos : ℕ → Type 0 where
  pos : (n : ℕ) → Pos (suc n)

data Le : ℕ → ℕ → Type 0 where
  le : (m n : ℕ) → Le m n

abbrev by-a-hypothesis : (l : (a : ℕ) → Pos a → f a ≡ a) (n : ℕ) (h : Pos n) → f n ≡ n
by-a-hypothesis l n h = rw (l)

abbrev a-written-blank : (l : (a : ℕ) → Pos a → f a ≡ a) (n : ℕ) (h : Pos n) → f n ≡ n
a-written-blank l n h = rw (l n _)

abbrev by-a-rule : (l : (a : ℕ) → Pos a → f a ≡ a) (p : (x : ℕ) → Pos (suc x)) (n : ℕ) → f (suc n) ≡ suc n
by-a-rule l p n = rw (l)

abbrev by-reflexivity : (l : (a : ℕ) → a ≡ a → f a ≡ a) (n : ℕ) → f n ≡ n
by-reflexivity l n = rw (l)

abbrev right-to-left : (l : (a : ℕ) → Pos a → a ≡ f a) (n : ℕ) (h : Pos n) → f n ≡ n
right-to-left l n h = rw (← l)

abbrev by-the-inverse-form : (l : (a : ℕ) → Pos a → a ≡ f a) (n : ℕ) (h : Pos n) → f n ≡ n
by-the-inverse-form l n h = rw⁻¹ (l)

abbrev in-a-terms-type : (l : (a : ℕ) → Pos a → f a ≡ a) (Q : ℕ → Type 0) (n : ℕ) (h : Pos n) → Q (f n) → Q n
in-a-terms-type l Q n h t = rw (l) at t

abbrev nothing-proves-it : (l : (a : ℕ) → Pos a → f a ≡ a) (n : ℕ) (h : Pos (suc n)) → f n ≡ n
nothing-proves-it l n h = rw (l)

abbrev an-endpoints-datum : (l : (a b : ℕ) → f a ≡ b) (n : ℕ) → f n ≡ n
an-endpoints-datum l n = rw (l)

g2 : (Pos (suc zero) → ℕ) → ℕ
g2 F = zero

abbrev a-datum-behind-what-the-match-found : (l : (F : Pos (suc zero) → ℕ) (b : Pos (suc zero)) → g2 F ≡ F b) (h : Pos (suc zero) → ℕ) (p : Pos (suc zero)) → g2 h ≡ h p
a-datum-behind-what-the-match-found l h p = rw (l)

abbrev a-solution-that-drops-the-argument : (l : (F : Pos (suc zero) → ℕ) (b : Pos (suc zero)) → g2 F ≡ F b) (n : ℕ) (p : Pos (suc zero)) → g2 (λ x. n) ≡ n
a-solution-that-drops-the-argument l n p = rw (l)

abbrev a-datum-behind-an-open-blank : (l : (F : ℕ → ℕ) (b : ℕ) → f zero ≡ F b) (n : ℕ) → f zero ≡ zero
a-datum-behind-an-open-blank l n = rw (l (λ x. _)) refl

abbrev a-datum-behind-a-solution : (l : (a b : ℕ) → a ≡ f b → f zero ≡ f a) (n : ℕ) → f zero ≡ f (f n)
a-datum-behind-a-solution l n = rw (l, refl)

record Rr (p : ℕ × ℕ) : Type 0 where
  x : ℕ

abbrev a-datum-in-a-solved-arguments-type : (l : (b : ℕ) (c : Rr (b , zero)) → c.x ≡ zero) (n : ℕ × ℕ) (r : Rr n) (q : ℕ) → r.x ≡ zero
a-datum-in-a-solved-arguments-type l n r q = rw (l)

abbrev a-conditions-datum : (l : (a m : ℕ) → Le m a → f a ≡ a) (n k : ℕ) (h : Le k n) → f n ≡ n
a-conditions-datum l n k h = rw (l)

data List (A : Type 0) : Type 0 where
  nil : List A

data Dec (A : Type 0) : Type 0 where
  yes : A → Dec A

data Fin : ℕ → Type 0 where
  fz : (n : ℕ) → Fin (suc n)

abbrev plain-ℕ : (l : (a b : ℕ) → f a ≡ a) (n k : ℕ) → f n ≡ n
plain-ℕ l n k = rw (l)

abbrev plain-variable : (A : Type 0) (l : (a : ℕ) → A → f a ≡ a) (n : ℕ) (x : A) → f n ≡ n
plain-variable A l n x = rw (l)

abbrev plain-list : (A : Type 0) (l : (a : ℕ) → List A → f a ≡ a) (n : ℕ) (x : List A) → f n ≡ n
plain-list A l n x = rw (l)

gg : (A : Type 0) → A → A
gg A a = a

abbrev plain-at-a-type-that-was-found : (l : (A : Type 0) (a b : A) → gg A a ≡ a) (n k : ℕ) → gg ℕ n ≡ n
plain-at-a-type-that-was-found l n k = rw (l)

abbrev a-procedure-at-a-type-that-was-found : (l : (A : Type 0) (a : A) → ((x y : A) → Dec (x ≡ y)) → gg A a ≡ a) (n : ℕ) (dec : (x y : ℕ) → Dec (x ≡ y)) → gg ℕ n ≡ n
a-procedure-at-a-type-that-was-found l n dec = rw (l)

lem : {{A : Type 0}} (a : A) → ((x y : A) → Dec (x ≡ y)) → gg A a ≡ a
unfolding gg
lem a d = refl

abbrev a-declared-lemmas-procedure : (n : ℕ) (dec : (x y : ℕ) → Dec (x ≡ y)) (q : ℕ) → gg ℕ n ≡ n
a-declared-lemmas-procedure n dec q = rw (lem)

abbrev a-procedure : (l : (a : ℕ) → ((x y : ℕ) → Dec (x ≡ y)) → f a ≡ a) (n : ℕ) (dec : (x y : ℕ) → Dec (x ≡ y)) → f n ≡ n
a-procedure l n dec = rw (l)

abbrev a-procedure-listed : (l : (a : ℕ) → ((x y : ℕ) → Dec (x ≡ y)) → f a ≡ a) (n : ℕ) (dec : (x y : ℕ) → Dec (x ≡ y)) → f n ≡ n
a-procedure-listed l n dec = rw (l, dec)

abbrev a-procedure-written : (l : (a : ℕ) → ((x y : ℕ) → Dec (x ≡ y)) → f a ≡ a) (n : ℕ) (dec : (x y : ℕ) → Dec (x ≡ y)) → f n ≡ n
a-procedure-written l n dec = rw (l n dec)

abbrev plain-ℕ-listed : (l : (a b : ℕ) → f a ≡ a) (n k : ℕ) → f n ≡ n
plain-ℕ-listed l n k = rw (l, k)

abbrev indexed-data : (l : (a : ℕ) → Fin a → f a ≡ a) (n : ℕ) (i : Fin n) → f n ≡ n
indexed-data l n i = rw (l)
"
    );
    with(&src, |c| {
        admitted(c, "by-a-hypothesis");
        admitted(c, "by-a-rule");
        admitted(c, "by-reflexivity");
        // (whichever way the equation is taken, and in a term's type as in the goal)
        admitted(c, "right-to-left");
        admitted(c, "by-the-inverse-form");
        admitted(c, "in-a-terms-type");
        // (The other endpoint is `F b`, and `F` is `λ x. n`, which drops `b`: nothing depends on `b`, and the call is admitted.)
        admitted(c, "a-solution-that-drops-the-argument");
        let said = |n: &str| {
            let (s, k, m) = verdict(c, n);
            assert_eq!(
                (s, k),
                (Status::Rejected, Some(EK::RewriteUndetermined)),
                "{n}: {m}"
            );
            m
        };
        let sought = "no proof of it was found among the hypotheses and the list";
        assert!(
            said("nothing-proves-it").contains(&format!(
                "of type `Pos n`, and {sought}; write it, or list a term of that type"
            )),
            "{}",
            said("nothing-proves-it")
        );
        assert!(
            !said("an-endpoints-datum").contains(sought),
            "{}",
            said("an-endpoints-datum")
        );
        assert!(
            !said("a-conditions-datum").contains(sought),
            "{}",
            said("a-conditions-datum")
        );
        // (The other endpoint is `F b`, and `F` is found by the match. `b` is left off, and `p` has its type: only the rule that an
        // endpoint's datum is never looked for stands between `b` and `p`.)
        assert!(
            !said("a-datum-behind-what-the-match-found").contains(sought),
            "{}",
            said("a-datum-behind-what-the-match-found")
        );
        // (The other endpoint is `?w b`, and `?w` is a blank under the binder of a written argument, which the match does not settle.)
        assert!(
            !said("a-datum-behind-an-open-blank").contains(sought),
            "{}",
            said("a-datum-behind-an-open-blank")
        );
        // (`a` is solved by `f b`, from the listed `refl`, so the other endpoint `f a` mentions `b` only through that solution.)
        assert!(
            !said("a-datum-behind-a-solution").contains(sought),
            "{}",
            said("a-datum-behind-a-solution")
        );
        // (`c` is settled by the goal, and only its type mentions `b`. `Rr (b , zero)` and `Rr n` differ for every `b`,
        // and the refusal says that `r` is not of the type.)
        let (s, k, m) = verdict(c, "a-datum-in-a-solved-arguments-type");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{m}"
        );
        assert!(
            m.contains("but `r`, which stands there for argument 2 (`c`) of the 2")
                && !m.contains(sought),
            "{m}"
        );
        // What counts is who left the argument open, and not what its type is: an argument that is LEFT OFF, and on which nothing
        // depends, is looked for, plain data too, as by `simp`.
        for n in [
            "plain-ℕ",
            "plain-variable",
            "plain-list",
            "plain-at-a-type-that-was-found",
            "a-procedure-at-a-type-that-was-found",
            "a-declared-lemmas-procedure",
            "a-procedure",
            "indexed-data",
        ] {
            admitted(c, n);
        }
        // A `_` that the author WROTE comes by unification or not at all, though a hypothesis would prove it; and so does a blank
        // inside a written argument (`tests::rw_list`, `inctx`).
        assert!(
            !said("a-written-blank").contains(sought),
            "{}",
            said("a-written-blank")
        );
        // (what is looked for can be listed as well, a function too)
        admitted(c, "plain-ℕ-listed");
        admitted(c, "a-procedure-listed");
        admitted(c, "a-procedure-written");
    });
}

/// The entries of the list that are functions and end in no path are RULES for the search for a side condition, as in `simp`'s list:
/// a declared lemma's bare name, though it does not unfold here, and any other term. Such a term is a given too.
/// One that has proved nothing and filled nothing is refused.
#[test]
fn the_functions_in_the_list_are_rules_for_a_side_condition() {
    let src = format!(
        "{PRE}
f : ℕ → ℕ
f n = n

data Pos : ℕ → Type 0 where
  pos : (n : ℕ) → Pos (suc n)

data Big : ℕ → Type 0 where
  big : (n : ℕ) → Big n

data Huge : ℕ → Type 0 where
  huge : (n : ℕ) → Huge n

data Dec (A : Type 0) : Type 0 where
  yes : A → Dec A
  no : Dec A

pos-suc : (n : ℕ) → Pos (suc n)
pos-suc n = pos n

big-of-pos : (n : ℕ) → Pos n → Big n
big-of-pos n p = big n

huge-of-big : (n : ℕ) → Big n → Huge n
huge-of-big n b = huge n

mk-big : ℕ → (m : ℕ) → Big m
mk-big j m = big m

mk-dec : ℕ → (x y : ℕ) → Dec (x ≡ y)
mk-dec j x y = no

abbrev by-a-declared-lemma : (l : (a : ℕ) → Pos a → f a ≡ a) (n : ℕ) → f (suc n) ≡ suc n
by-a-declared-lemma l n = rw (l, pos-suc)

abbrev without-the-lemma : (l : (a : ℕ) → Pos a → f a ≡ a) (n : ℕ) → f (suc n) ≡ suc n
without-the-lemma l n = rw (l)

abbrev two-rules-deep : (l : (a : ℕ) → Big a → f a ≡ a) (n : ℕ) → f (suc n) ≡ suc n
two-rules-deep l n = rw (l, big-of-pos, pos-suc)

abbrev without-the-second-rule : (l : (a : ℕ) → Big a → f a ≡ a) (n : ℕ) → f (suc n) ≡ suc n
without-the-second-rule l n = rw (l, big-of-pos)

abbrev a-rule-and-a-hypothesis : (l : (a : ℕ) → Big a → f a ≡ a) (n : ℕ) (h : Pos n) → f n ≡ n
a-rule-and-a-hypothesis l n h = rw (l, big-of-pos)

abbrev without-the-rule : (l : (a : ℕ) → Big a → f a ≡ a) (n : ℕ) (h : Pos n) → f n ≡ n
without-the-rule l n h = rw (l)

abbrev a-rule-and-a-given : (l : (a : ℕ) → Huge a → f a ≡ a) (n : ℕ) → f n ≡ n
a-rule-and-a-given l n = rw (l, huge-of-big, mk-big zero n)

abbrev without-the-given : (l : (a : ℕ) → Huge a → f a ≡ a) (n : ℕ) → f n ≡ n
without-the-given l n = rw (l, huge-of-big)

abbrev a-listed-term : (l : (a : ℕ) → Big a → f a ≡ a) (n : ℕ) → f n ≡ n
a-listed-term l n = rw (l, mk-big zero)

abbrev without-the-term : (l : (a : ℕ) → Big a → f a ≡ a) (n : ℕ) → f n ≡ n
without-the-term l n = rw (l)

abbrev a-function-fills-an-argument : (l : (a : ℕ) → ((x y : ℕ) → Dec (x ≡ y)) → f a ≡ a) (n : ℕ) → f n ≡ n
a-function-fills-an-argument l n = rw (l, mk-dec zero)

abbrev without-the-function : (l : (a : ℕ) → ((x y : ℕ) → Dec (x ≡ y)) → f a ≡ a) (n : ℕ) → f n ≡ n
without-the-function l n = rw (l)

big-of-dec : (a : ℕ) → ((x y : ℕ) → Dec (x ≡ y)) → Big a
big-of-dec a d = big a

abbrev a-function-closes-a-premise : (l : (a : ℕ) → Big a → f a ≡ a) (n : ℕ) → f n ≡ n
a-function-closes-a-premise l n = rw (l, big-of-dec, mk-dec zero)

abbrev a-listed-hypothesis : (l : (a : ℕ) → Pos a → f a ≡ a) (p : (x : ℕ) → Pos (suc x)) (n : ℕ) → f (suc n) ≡ suc n
a-listed-hypothesis l p n = rw (l, p)

abbrev two-conditions-in-one-call : (l : (a : ℕ) → Pos a → Big a → f a ≡ a) (n : ℕ) → f (suc n) ≡ suc n
two-conditions-in-one-call l n = rw (l, pos-suc, big-of-pos)

g : ℕ → ℕ
g n = n

abbrev two-equations-in-one-call : (l : (a : ℕ) → Pos a → f a ≡ g a) (r : (a : ℕ) → Big a → g a ≡ a) (n : ℕ) → f (suc n) ≡ suc n
two-equations-in-one-call l r n = rw (l, r, pos-suc, big-of-pos)

abbrev right-to-left : (l : (a : ℕ) → Pos a → a ≡ f a) (n : ℕ) → f (suc n) ≡ suc n
right-to-left l n = rw (← l, pos-suc)

abbrev by-the-inverse-form : (l : (a : ℕ) → Pos a → a ≡ f a) (n : ℕ) → f (suc n) ≡ suc n
by-the-inverse-form l n = rw⁻¹ (l, pos-suc)

abbrev in-a-terms-type : (l : (a : ℕ) → Pos a → f a ≡ a) (Q : ℕ → Type 0) (n : ℕ) → Q (f (suc n)) → Q (suc n)
in-a-terms-type l Q n t = rw (l, pos-suc) at t

abbrev the-same-lemma-twice : (l : (a : ℕ) → Pos a → f a ≡ a) (n : ℕ) → f (suc n) ≡ suc n
the-same-lemma-twice l n = rw (l, pos-suc, pos-suc)

data Any {{ℓ}} (A : Type ℓ) : Type ℓ where
  any : Any A

any-of {{ℓ}} : (A : Type ℓ) → Any A
any-of A = any

abbrev a-lemma-with-a-level : (l : (a : ℕ) → Any ℕ → f a ≡ a) (n : ℕ) → f n ≡ n
a-lemma-with-a-level l n = rw (l, any-of)

abbrev idle-beside-a-search : (l : (a : ℕ) → Pos a → f a ≡ a) (n : ℕ) → f (suc n) ≡ suc n
idle-beside-a-search l n = rw (l, pos-suc, big-of-pos)

abbrev needless-beside-a-hypothesis : (l : (a : ℕ) → Pos a → f a ≡ a) (q : ℕ → (m : ℕ) → Pos m) (n : ℕ) → f n ≡ n
needless-beside-a-hypothesis l q n = rw (l, q zero)

abbrev refused-for-another-reason : (e : (a : ℕ) → f (f a) ≡ a) (n : ℕ) → g n ≡ n
refused-for-another-reason e n = rw (e, pos-suc)

abbrev an-idle-name : (e : (a : ℕ) → f a ≡ a) (n : ℕ) → f n ≡ n
an-idle-name e n = rw (e, pos-suc)

abbrev an-idle-term : (e : (a : ℕ) → f a ≡ a) (n : ℕ) → f n ≡ n
an-idle-term e n = rw (e, mk-big zero)
"
    );
    with(&src, |c| {
        // Each with its control: the same call without the entry is refused. What is listed is declared, and no hypothesis: the search
        // does not come by it unless it is listed.
        for (with_it, without) in [
            ("by-a-declared-lemma", "without-the-lemma"),
            ("two-rules-deep", "without-the-second-rule"),
            ("a-rule-and-a-hypothesis", "without-the-rule"),
            ("a-rule-and-a-given", "without-the-given"),
            ("a-listed-term", "without-the-term"),
            ("a-function-fills-an-argument", "without-the-function"),
        ] {
            admitted(c, with_it);
            let (s, k, m) = verdict(c, without);
            assert_eq!(
                (s, k),
                (Status::Rejected, Some(EK::RewriteUndetermined)),
                "{without}: {m}"
            );
        }
        // What has been of use is not refused: a function that closes a rule's premise as a given, and a listed hypothesis that the search
        // uses, though it comes to it as a hypothesis.
        admitted(c, "a-function-closes-a-premise");
        admitted(c, "a-listed-hypothesis");
        // (one set of rules serves every side condition of a call; whichever way an equation is taken; in a term's type; listed twice)
        for n in [
            "two-conditions-in-one-call",
            "two-equations-in-one-call",
            "right-to-left",
            "by-the-inverse-form",
            "in-a-terms-type",
            "the-same-lemma-twice",
            "a-lemma-with-a-level",
        ] {
            admitted(c, n);
        }
        // An entry that was of no use is told in a note.
        for (n, told) in [
            ("an-idle-name", "`pos-suc` does not unfold here"),
            // (idle though a search ran, and found its proof without it)
            ("idle-beside-a-search", "`big-of-pos` does not unfold here"),
            // (the hypothesis `q` is tried first, and `q zero` never)
            ("needless-beside-a-hypothesis", "no use of `q zero`"),
            ("an-idle-term", "no use of `mk-big zero`"),
        ] {
            admitted(c, n);
            let d = c.decls.iter().find(|d| d.name == n).expect("declared");
            assert!(
                matches!(&d.notes[..], [(_, note)] if note.contains(told)),
                "{n}: {:?}",
                d.notes
            );
        }
        // (another refusal comes first, and tells of the name that could not be opened)
        let (s, k, m) = verdict(c, "refused-for-another-reason");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{m}"
        );
        assert!(
            m.contains("Besides") && m.contains("pos-suc") && m.contains("does not unfold here"),
            "{m}"
        );
    });
}

/// A call whose goal is not yet determined is told of the commonest cause: it is a step of a chain beside another such call.
#[test]
fn a_goal_that_is_not_determined_is_told_of_one_call_with_a_list() {
    let src = format!(
        "{PRE}
f : ℕ → ℕ
f n = n

abbrev tr : {{a b c : ℕ}} → a ≡ b → b ≡ c → a ≡ c
tr {{a = a}} p q = λ i. hcom 0 1 (p i) [ i = 0 ↦ _. a | i = 1 ↦ j. q j ]

abbrev two : (n m k : ℕ) → n ≡ m → m ≡ k → f n ≡ f k
two n m k d e = tr (rw (d) refl) (rw (e) refl)

abbrev one : (n m k : ℕ) → n ≡ m → m ≡ k → f n ≡ f k
one n m k d e = rw (d, e) refl

abbrev two⁻¹ : (n m k : ℕ) → n ≡ m → m ≡ k → f n ≡ f k
two⁻¹ n m k d e = tr (rw⁻¹ (d) refl) (rw⁻¹ (e) refl)

abbrev one⁻¹ : (n m k : ℕ) → n ≡ m → m ≡ k → f n ≡ f k
one⁻¹ n m k d e = rw⁻¹ (e, d) refl
"
    );
    with(&src, |c| {
        let (s, k, m) = verdict(c, "two");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{m}"
        );
        assert!(
            m.contains("one call with both equations in its list, `rw (e₁, e₂) t`, needs none"),
            "{m}"
        );
        admitted(c, "one");
        let (s, k, m) = verdict(c, "two⁻¹");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{m}"
        );
        assert!(
            m.contains("in its list, `rw⁻¹ (e₁, e₂) t`, needs none"),
            "{m}"
        );
        admitted(c, "one⁻¹");
    });
}

/// No occurrence is an error of its own kind, showing the goal and what was looked inside.
#[test]
fn no_occurrence_is_refused_with_its_kind() {
    let src = format!(
        "{PRE}
abbrev none : (n k m : ℕ) → n ≡ m → k ≡ k
none n k m e = rw e refl
"
    );
    with(&src, |c| {
        let (s, k, m) = verdict(c, "none");
        assert_eq!(s, Status::Rejected);
        assert_eq!(k, Some(EK::RewriteNoOccurrence), "{m}");
        assert!(
            m.contains("no occurrence of the path's left endpoint"),
            "{m}"
        );
        assert!(m.contains("Looked for `n` in the goal"), "{m}");
        // (the goal it searched is given as data too: the report's `expected`, s7 §7.2)
        let e = &c.decls.iter().find(|d| d.name == "none").unwrap().errors[0];
        let goal = e.expected().expect("the goal");
        assert!(m.contains(&format!("in the goal `{goal}`")), "{m}");
        assert_eq!(e.actual(), None);
        // what to do stands before the endpoint and the goal, which can be long
        let (advice, shown) = (m.find("the family yourself"), m.find("Looked for"));
        assert!(advice.is_some() && advice < shown, "{m}");
        assert!(!m.contains("as printed shows"), "{m}");
    });
}

/// The search is on what the goal computes to. A term that the printed goal shows can have computed away, or be another term that is
/// written alike: the refusal says so.
#[test]
fn a_term_the_printed_goal_shows_can_have_computed_away() {
    let src = format!(
        "{PRE}
abbrev twin : ℕ → ℕ × ℕ
twin n = (n, n)

abbrev first : ℕ × ℕ → ℕ
first p = p.0

abbrev gone : (a : ℕ) (q : ℕ × ℕ) → twin a ≡ q → first (twin a) ≡ first (twin a)
gone a q e = rw e refl
"
    );
    with(&src, |c| {
        let (s, k, m) = verdict(c, "gone");
        assert_eq!(s, Status::Rejected);
        assert_eq!(k, Some(EK::RewriteNoOccurrence), "{m}");
        assert!(
            m.contains("The goal as printed shows that endpoint, but it is printed as written:"),
            "{m}"
        );
        assert!(m.contains("`subst (λ x. …) (sym e) t`"), "{m}");
    });
    // what the goal shows is another term, written alike: there `q` is a line and `0` a dimension, in the endpoint a function and a number
    let src = format!(
        "{PRE}
abbrev L : Type 0 → Type 0
L A = (i : 𝕀) → A [ ]

data W : (L ℕ → ℕ) → Type 0 where
  mkW : (g : L ℕ → ℕ) → W g

alike : (g : (ℕ → ℕ) → ℕ) (h : Prim.Path ((ℕ → ℕ) → ℕ) (λ q. q 0) g) → W (λ q. q 0)
alike g h = rw h (mkW _)
"
    );
    with(&src, |c| {
        let (_, k, m) = verdict(c, "alike");
        assert_eq!(k, Some(EK::RewriteNoOccurrence), "{m}");
        assert!(
            m.contains("Looked for `λ q. q 0` in the goal `W (λ q. q 0)`"),
            "{m}"
        );
        assert!(
            m.contains("or what the goal shows is another term that is written alike (a path at the dimension `0` is written as a function at the number `0` is)."),
            "{m}"
        );
    });
    // a part of a longer name is not the endpoint
    let src = format!(
        "{PRE}
abbrev part : (n nn m : ℕ) → n ≡ m → nn ≡ nn
part n nn m e = rw e refl
"
    );
    with(&src, |c| {
        let (_, k, m) = verdict(c, "part");
        assert_eq!(k, Some(EK::RewriteNoOccurrence), "{m}");
        assert!(!m.contains("as printed shows"), "{m}");
    });
}

/// In synthesis position (an unannotated `let`) the form has no goal: `CannotInfer`, asking for a type.
#[test]
fn without_an_expected_type_it_cannot_infer() {
    let src = format!(
        "{PRE}
abbrev noGoal : (n m : ℕ) → n ≡ m → m ≡ m
noGoal n m e = let q = rw e refl in q
"
    );
    with(&src, |c| {
        let (s, k, m) = verdict(c, "noGoal");
        assert_eq!(s, Status::Rejected);
        assert_eq!(k, Some(EK::CannotInfer), "{m}");
        assert!(
            m.contains("`rw` can only be checked against a known type"),
            "{m}"
        );
    });
}

/// An argument that neither the goal, nor the list, nor the context settles is refused: `cond`'s side shows `n` and not the
/// proof that it is `zero`. (With such a proof among the hypotheses it is admitted.)
#[test]
fn an_argument_that_nothing_settles_is_refused() {
    let src = format!(
        "{PRE}
abbrev cond : (n : ℕ) → n ≡ zero → n + n ≡ zero
cond n h = rw h refl

abbrev openEnd : (f : ℕ → ℕ) (k : ℕ) → f (k + k) ≡ f zero
openEnd f k = rw cond refl

abbrev aHypothesisSettlesIt : (f : ℕ → ℕ) (k : ℕ) → k ≡ zero → f (k + k) ≡ f zero
aHypothesisSettlesIt f k h = rw cond refl
"
    );
    with(&src, |c| {
        let (s, k, m) = verdict(c, "openEnd");
        assert_eq!(s, Status::Rejected);
        assert_eq!(k, Some(EK::RewriteUndetermined), "{m}");
        admitted(c, "aHypothesisSettlesIt");
    });
}

/// A `where`-bound lemma may be named without its arguments, like any other: the arguments that `rw` leaves off it are found in the goal, and
/// a side condition among them is looked for. (The refusal does not blame a `_` that nobody wrote.)
#[test]
fn a_where_bound_lemma_is_named_without_its_arguments() {
    let src = format!(
        "{PRE}
f : ℕ → ℕ
f n = n

data Pos : ℕ → Type 0 where
  pos : (n : ℕ) → Pos (suc n)

abbrev no-condition : (e : (a : ℕ) → f a ≡ a) (n : ℕ) → f n ≡ n
no-condition e n = rw (r) where
  r : (a : ℕ) → f a ≡ a
  r a = e a

abbrev a-condition : (e : (a : ℕ) → Pos a → f a ≡ a) (n : ℕ) (h : Pos n) → f n ≡ n
a-condition e n h = rw (r) where
  r : (a : ℕ) → Pos a → f a ≡ a
  r a p = e a p

abbrev one-argument-written : (e : (a : ℕ) → Pos a → f a ≡ a) (n : ℕ) (h : Pos n) → f n ≡ n
one-argument-written e n h = rw (r n) where
  r : (a : ℕ) → Pos a → f a ≡ a
  r a p = e a p

abbrev right-to-left : (e : (a : ℕ) → a ≡ f a) (n : ℕ) → f n ≡ n
right-to-left e n = rw (← r) where
  r : (a : ℕ) → a ≡ f a
  r a = e a

abbrev in-a-terms-type : (e : (a : ℕ) → f a ≡ a) (Q : ℕ → Type 0) (n : ℕ) → Q (f n) → Q n
in-a-terms-type e Q n t = rw (r) at t where
  r : (a : ℕ) → f a ≡ a
  r a = e a

abbrev by-cc : (e : (a : ℕ) → f a ≡ a) (n : ℕ) → f n ≡ n
by-cc e n = cc (r) where
  r : {{a : ℕ}} → f a ≡ a
  r {{a = a}} = e a

abbrev a-hole : (e : (a : ℕ) → Pos a → f a ≡ a) (n : ℕ) → f n ≡ n
a-hole e n = rw (r n ?) where
  r : (a : ℕ) → Pos a → f a ≡ a
  r a p = e a p

abbrev a-hole-in-a-hypothesis-argument : (e : (a : ℕ) → Pos a → f a ≡ a) (n : ℕ) → f n ≡ n
a-hole-in-a-hypothesis-argument e n = rw (e n ?)

c : ℕ
c = zero

abbrev only-the-far-end-mentions-it : (e : (a : ℕ) → c ≡ f a) (n : ℕ) → c ≡ f n
only-the-far-end-mentions-it e n = rw (r) refl where
  r : (a : ℕ) → c ≡ f a
  r a = e a

abbrev the-far-ends-argument-written : (e : (a : ℕ) → c ≡ f a) (n : ℕ) → c ≡ f n
the-far-ends-argument-written e n = rw (r n) refl where
  r : (a : ℕ) → c ≡ f a
  r a = e a

abbrev only-the-far-end-of-a-hypothesis-mentions-it : (e : (a : ℕ) → c ≡ f a) (n : ℕ) → c ≡ f n
only-the-far-end-of-a-hypothesis-mentions-it e n = rw (e) refl

abbrev no-hypothesis : (e : (a : ℕ) → Pos a → f a ≡ a) (n : ℕ) → f n ≡ n
no-hypothesis e n = rw (r) where
  r : (a : ℕ) → Pos a → f a ≡ a
  r a p = e a p
"
    );
    with(&src, |c| {
        admitted(c, "no-condition");
        admitted(c, "a-condition");
        admitted(c, "one-argument-written");
        admitted(c, "right-to-left");
        admitted(c, "in-a-terms-type");
        // (`cc` treats an entry's open arguments the same way)
        admitted(c, "by-cc");
        // (the way out of the second shape below: the argument is written)
        admitted(c, "the-far-ends-argument-written");
        // (the control: the refusal is the one that any lemma gets, and speaks of the argument and not of a `_`)
        let (s, k, m) = verdict(c, "no-hypothesis");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{m}"
        );
        assert!(
            m.contains("neither the goal nor the list settles argument 2 of the 2"),
            "{m}"
        );
        assert!(
            m.contains("no proof of it was found among the hypotheses and the list"),
            "{m}"
        );
        for n in ["a-hole", "a-hole-in-a-hypothesis-argument"] {
            assert_eq!(verdict(c, n).0, Status::HasHoles, "{n}");
        }
        // (an argument that only the far end mentions is refused, as it is for a lemma that is a hypothesis)
        for n in [
            "only-the-far-end-mentions-it",
            "only-the-far-end-of-a-hypothesis-mentions-it",
        ] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(
                (s, k),
                (Status::Rejected, Some(EK::RewriteUndetermined)),
                "{n}: {m}"
            );
            // (the refusal does not blame a `_`)
            assert!(
                m.contains("neither the goal nor the list settles"),
                "{n}: {m}"
            );
        }
    });
}

/// A premise that a `let` binds to a hole serves each tactic. Two notes are told, and one piece of advice is not.
#[test]
fn a_hole_serves_as_a_premise() {
    let mut src = format!(
        "{PRE}\nmod _ (P : ℕ → Type 0) (f g : ℕ → ℕ) (l : (a : ℕ) → P a → f a ≡ a) (e : (a : ℕ) → g a ≡ f a) (n : ℕ) where\n"
    );
    let calls = [
        "rw l",
        "rw l ?",
        "rw (l, h) ?",
        "simp l",
        "simp l ?",
        "simp (l, h) ?",
        "search l",
        "cc (l n h)",
    ];
    for (i, call) in calls.iter().enumerate() {
        src += &format!("  t{i} : f n ≡ n\n  t{i} = let h : P n = ? in {call}\n");
    }
    src += "  wants : g n ≡ n\n  wants = simp (e, l)\n  plain : n ≡ n\n  plain = simp e\n  data' : f n ≡ n\n  data' = let m : ℕ = ? in cc (e m)\n  own : f (g n) ≡ n → n ≡ zero\n  own p = rw p\n";
    with(&src, move |c| {
        for (i, call) in calls.iter().enumerate() {
            let (s, _, m) = verdict(c, &format!("t{i}"));
            assert_eq!(s, Status::HasHoles, "{call}: {m}");
        }
        let wants = c
            .decls
            .iter()
            .find(|d| d.name == "wants")
            .expect("declared");
        let told = |it: &(_, String)| it.1.contains("nothing supplied its argument of type `P n`");
        assert!(wants.notes.iter().any(told), "{:?}", wants.notes);
        let plain = c
            .decls
            .iter()
            .find(|d| d.name == "plain")
            .expect("declared");
        assert!(plain.notes.iter().any(|it| it.1.contains("`refl` proves")));
        assert!(!verdict(c, "own").2.contains("other endpoint"));
        let data = c
            .decls
            .iter()
            .find(|d| d.name == "data'")
            .expect("declared");
        assert!(data.notes.iter().any(|it| it.1.contains("bound to a hole")));
    });
}

/// A proof that holds a hole further in serves as a premise too. A call that needs the value still has it.
#[test]
fn a_proof_that_holds_a_hole_serves_as_a_premise() {
    let mut src = format!(
        "{PRE}\nmod _ (P : ℕ → Type 0) (f : ℕ → ℕ) (l : (a : ℕ) → P a → f a ≡ a) (mk : (a : ℕ) → a ≡ a → P a) (up : (a : ℕ) → P a → P (suc a)) (n : ℕ) where\n"
    );
    let sketches = [
        ("f n ≡ n", "let j : P n = mk n ? in simp l"),
        ("f n ≡ n", "let j : P n = mk n ? in simp (l, j) ?"),
        (
            "f n ≡ n",
            "let e : n ≡ n = ? in let j : P n = mk n e in simp l",
        ),
        ("f (suc n) ≡ suc n", "let j : P n = mk n ? in simp (l, up)"),
        ("f n ≡ n", "let j : P n × ℕ = (mk n ?, n) in simp (l, j.0)"),
        (
            "f (f n) ≡ n",
            "let j : (a : ℕ) → P a = λ a. mk a ? in simp (l, j)",
        ),
        ("n + zero ≡ n", "let m : ℕ × ℕ = (n, ?) in cc (+-zero m.0)"),
        (
            "f n ≡ n",
            "let j : P n × ℕ = (mk n ?, n) in simp (l, j.0) ?",
        ),
        (
            "f n ≡ n",
            "let j : P n × ℕ = (mk n ?, n) in let c : j.0 ≡ j.0 = refl in first_of (simp (l, j.0), cc (l n j.0))",
        ),
    ];
    for (i, (ty, body)) in sketches.iter().enumerate() {
        src += &format!("  t{i} : {ty}\n  t{i} = {body}\n");
    }
    with(&src, move |c| {
        for (i, (_, body)) in sketches.iter().enumerate() {
            let (s, _, m) = verdict(c, &format!("t{i}"));
            assert_eq!(s, Status::HasHoles, "{body}: {m}");
        }
    });
}

/// The refusal for a type or a goal that is not yet determined names the metavariable, whose
/// it is and the edit that decides it, and gives where it was introduced as the error's place; a
/// path whose line of types is itself undetermined is refused the same way, not as a varying line.
/// An ENDPOINT left open, by a blank or by an implicit argument, is no refusal: the goal settles it.
/// For an open goal the refusal also names the form with a term in hand, which goes through there.
#[test]
fn an_undetermined_refusal_names_the_edit_and_carries_the_place() {
    use crate::elab::error::Related;
    let src = format!(
        "{PRE}
abbrev zeroR : {{k : ℕ}} → k + zero ≡ k
zeroR {{k = k}} = +-zero k
abbrev dep : {{B : 𝕀 → Type 0}} (b : (i : 𝕀) → B i) → (i : 𝕀) → B i [ i = 0 ↦ b 0 | i = 1 ↦ b 1 ]
dep b = λ i. b i
abbrev aPlaceholder : (n : ℕ) → n + zero ≡ n
aPlaceholder n = rw (+-zero _) refl
abbrev anImplicit : (n : ℕ) → n + zero ≡ n
anImplicit n = rw zeroR refl
abbrev anOpenLine : (n : ℕ) → n ≡ n
anOpenLine n = rw (dep _) refl
data List (A : Type 0) : Type 0 where
  nil : List A
  cons : A → List A → List A
abbrev len0 : {{A : Type 0}} → List A → ℕ
len0 xs = zero
abbrev anOpenGoal : (n : ℕ) → ℕ
anOpenGoal n = len0 (rw (+-zero n) nil)
abbrev anOpenGoalTheOtherWay : (n : ℕ) → ℕ
anOpenGoalTheOtherWay n = len0 (rw⁻¹ (+-zero n) nil)
abbrev any : {{A : Type 0}} → A → ℕ
any x = zero
abbrev simpOnAnOpenGoal : (P : ℕ → Type 0) (n : ℕ) → P n → ℕ
simpOnAnOpenGoal P n h = any (simp +-zero h)
abbrev aTermInHand : (P : ℕ → Type 0) (n : ℕ) → P (n + zero) → ℕ
aTermInHand P n h = any (rw (+-zero n) at h)
abbrev aTermInHandBySimp : (P : ℕ → Type 0) (n : ℕ) → P (n + zero) → ℕ
aTermInHandBySimp P n h = any (simp +-zero at h)
"
    );
    let rows = [
        (
            "anOpenLine",
            "`rw`: the path's type is not yet determined — it mentions ?0 (the implicit argument {B} of `dep`). `rw` needs the path's type fully determined before it searches the goal; give that argument as `dep {B = …}`",
            "the implicit argument {B} of `dep`",
            "dep",
        ),
        (
            "anOpenGoal",
            "write the implicit argument {A} of `len0` at 50:16, which no tactic chooses; `rw`: the goal is not yet determined — it mentions ?0 (the implicit argument {A} of `len0`). `rw` needs the goal fully determined before it searches the goal (`rw L at h` needs no goal: it rewrites the type of a term `h` that you already have, each equation's left side to its right); give that argument as `len0 {A = …}`",
            "the implicit argument {A} of `len0`",
            "len0",
        ),
    ];
    let text = src.clone();
    with(&src, move |c| {
        admitted(c, "aPlaceholder");
        admitted(c, "anImplicit");
        admitted(c, "aTermInHand");
        admitted(c, "aTermInHandBySimp");
        // (`rw⁻¹` has no form with a term in hand, so it names `rw`'s)
        let (s, k, m) = verdict(c, "anOpenGoalTheOtherWay");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{m}"
        );
        assert!(
            m.contains("`rw⁻¹` needs the goal fully determined before it searches the goal (`rw L at h` needs no goal:"),
            "{m}"
        );
        let (s, k, m) = verdict(c, "simpOnAnOpenGoal");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{m}"
        );
        assert!(
            m.contains("`simp` needs the goal fully determined before it searches the goal (`simp L at h` needs no goal: it rewrites the type of a term `h` that you already have)"),
            "{m}"
        );
        for (n, begins, whose, written) in rows {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Rejected, "{n}: {m}");
            assert_eq!(k, Some(EK::RewriteUndetermined), "{n}: {m}");
            assert_eq!(super::renumbered(&m), begins, "{n}");
            let e = &c.decls.iter().find(|d| d.name == n).unwrap().errors[0];
            match e.related.as_slice() {
                [Related::Introduced { name, describe, at }] => {
                    assert!(m.contains(&format!("{name} ({describe})")), "{n}: {m}");
                    assert_eq!(describe.as_str(), whose, "{n}");
                    // (for an implicit argument: the application's text, which begins at its head)
                    assert!(
                        text[at.start as usize..at.end as usize].starts_with(written),
                        "{n}"
                    );
                }
                other => panic!("{n}: {other:?}"),
            }
        }
    });
}

/// The first argument must be a homogeneous path: a number is not.
#[test]
fn a_non_path_is_refused() {
    let src = format!(
        "{PRE}
abbrev notPath : (n : ℕ) → n ≡ n
notPath n = rw n refl
"
    );
    with(&src, |c| {
        let (s, k, m) = verdict(c, "notPath");
        assert_eq!(s, Status::Rejected);
        assert_eq!(k, Some(EK::RewriteNeedsPath), "{m}");
        // (the type it has instead is given as data too: the report's `actual`, s7 §7.2)
        let e = &c.decls.iter().find(|d| d.name == "notPath").unwrap().errors[0];
        assert_eq!(
            (e.expected().as_deref(), e.actual().as_deref()),
            (None, Some("ℕ")),
            "{m}"
        );
    });
}

/// Each of the three texts of `RewriteNeedsPath` that print the first argument's type says what
/// every metavariable in that type stands for (an implicit argument, a written `_` and a hole
/// among them) and lists where each was introduced in the error's `related`.
#[test]
fn a_refusal_of_the_first_argument_explains_the_metavariables_its_type_shows() {
    use crate::elab::error::Related;
    let src = format!(
        "{PRE}
data List (A : Type 0) : Type 0 where
  nil : List A
  cons : A → List A → List A
abbrev nilOf : {{A : Type 0}} → List A
nilOf = nil
abbrev sq : {{A : Type 0}} (a : A) → (i j : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ a ]
sq a = λ i j. a
abbrev half : {{A : Type 0}} (a : A) → (i : 𝕀) → A [ i = 0 ↦ a ]
half a = λ i. a
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
abbrev aData : (n : ℕ) → n ≡ n
aData n = rw nilOf refl
abbrev aSquare : (n : ℕ) → n ≡ n
aSquare n = rw (sq _) refl
abbrev aHole : (n : ℕ) → n ≡ n
aHole n = rw (nilOf {{A = List ?}}) refl
abbrev oneEndpoint : (n : ℕ) → n ≡ n
oneEndpoint n = rw (half _) refl
abbrev overALine : (F : S¹ → Type 0) (a : ℕ → F base) (q : (x : ℕ) → (i : 𝕀) → F (loop i) [ i = 0 ↦ a x | i = 1 ↦ a x ]) (n : ℕ) → n ≡ n
overALine F a q n = rw (q _) refl
abbrev aLine : (l : 𝕀 → ℕ) (n : ℕ) → n ≡ n
aLine l n = rw l refl
abbrev anId : (mk : (x : ℕ) → Id {{0}} ℕ x x) (n : ℕ) → n ≡ n
anId mk n = rw (mk _) refl
abbrev determined : (n : ℕ) → n ≡ n
determined n = rw (nilOf {{A = ℕ}}) refl
"
    );
    // ("L:C" of the first `needle` on the clause line of `decl`, columns counted in characters)
    let at = {
        let src = src.clone();
        move |decl: &str, needle: &str| {
            let (l, line) = (src.lines().enumerate())
                .find(|(_, line)| line.starts_with(&format!("{decl} ")) && line.contains(" = rw "))
                .unwrap_or_else(|| panic!("no clause of {decl}"));
            let byte = line
                .find(needle)
                .unwrap_or_else(|| panic!("{needle} in {line}"));
            format!("{}:{}", l + 1, line[..byte].chars().count() + 1)
        }
    };
    let rows: Vec<(&str, String, usize)> = vec![
        (
            "aData",
            format!(
                "; this has type `List (?0 n)`, a data type, not a path type — here `?0` is the implicit argument {{A}} of `nilOf` (introduced at {})",
                at("aData", "nilOf")
            ),
            1,
        ),
        (
            "aSquare",
            format!(
                ", and its type ends in a 2-dimensional cube: rewrite along one dimension at a time, with `coe`/`com` by hand; the type is `(i j : 𝕀) → ?0 n [ i = 0 ↦ ?1 n | i = 1 ↦ ?1 n ]` — here `?0` is the implicit argument {{A}} of `sq` (introduced at {}), `?1` is the `_` written at {}",
                at("aSquare", "sq"),
                at("aSquare", "_")
            ),
            2,
        ),
        (
            "aHole",
            format!(
                "; this has type `List (List (?0 n))`, a data type, not a path type — here `?0` is the hole at {}",
                at("aHole", "?")
            ),
            1,
        ),
        (
            "oneEndpoint",
            format!(
                ", whose boundary does not give both endpoints — here `?0` is the implicit argument {{A}} of `half` (introduced at {}), `?1` is the `_` written at {}",
                at("oneEndpoint", "half"),
                at("oneEndpoint", "_")
            ),
            2,
        ),
        (
            "overALine",
            format!(
                ": transport with `coe`/`com` and a line of types you write yourself; its type is `(i : 𝕀) → F (loop i) [ i = 0 ↦ a (?0 F a q n) | i = 1 ↦ a (?0 F a q n) ]` — here `?0` is the `_` written at {}",
                at("overALine", "_")
            ),
            1,
        ),
        (
            "anId",
            format!(
                ", and its type ends in the identity family `Prim.Id`, not in a cubical path: `rw` along `Id` is not supported, so go through its path form; the type is `Id ℕ (?0 mk n) (?0 mk n)` — here `?0` is the `_` written at {}",
                at("anId", "_")
            ),
            1,
        ),
        // (`𝕀 → ℕ` takes no term argument: it is not told to apply it)
        (
            "aLine",
            "; this has type `𝕀 → ℕ`, not a path type".to_string(),
            0,
        ),
        // (a type that shows no metavariable: no closing clause, and `related` is empty)
        (
            "determined",
            "; this has type `List ℕ`, a data type, not a path type".to_string(),
            0,
        ),
    ];
    with(&src, move |c| {
        for (n, ending, places) in &rows {
            let (s, k, m) = verdict(c, n);
            // (`aHole` is `Rejected`, not `HasHoles`: the refusal is an error, hole or no hole)
            assert_eq!(s, Status::Rejected, "{n}: {m}");
            assert_eq!(k, Some(EK::RewriteNeedsPath), "{n}: {m}");
            assert!(super::renumbered(&m).ends_with(ending.as_str()), "{n}: {m}");
            let e = &c.decls.iter().find(|d| d.name == *n).unwrap().errors[0];
            assert_eq!(e.related.len(), *places, "{n}: {:?}", e.related);
            assert!(
                (e.related.iter()).all(|r| matches!(r, Related::Introduced { .. })),
                "{n}: {:?}",
                e.related
            );
            // (the printed type is also the error's `actual`, s7 §7.2)
            assert!(
                e.actual().is_some_and(|t| m.contains(&format!("`{t}`"))),
                "{n}: {m}"
            );
        }
    });
}

/// Five steps beside a dear call cost about what one does.
#[test]
fn what_is_left_is_not_computed_again() {
    let big = format!("{}suc zero{}", "dbl (".repeat(10), ")".repeat(10));
    let more = format!(
        "abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\nabbrev big : ℕ\nbig = {big}\n\n\
         abbrev pick : ℕ → ℕ → ℕ → ℕ\npick zero x _ = x\npick (suc n) x y = pick n x y\n\naxiom P : ℕ → ℕ → Type 0\n"
    );
    // (the dear call names each variable, so that `rw` does not pass it by)
    let dear = "(pick big (f k) (a + b + c + d + e))";
    let stated = format!(
        "(f : ℕ → ℕ) (a b c d e k : ℕ) → a ≡ b → b ≡ c → c ≡ d → d ≡ e → e ≡ k → P {dear} k"
    );
    for tactic in ["rw", "simp"] {
        let src = format!(
            "{PRE}\n{more}
one : {stated} → P {dear} e\none f a b c d e k p q r u v h = {tactic} v h\n
five : {stated} → P {dear} a\nfive f a b c d e k p q r u v h = {tactic} (p, q, r, u, v) h\n
mod _ (g t : ℕ → ℕ) (n a b c d : ℕ) (is : (x : ℕ) → t x ≡ pick big (g x) (a + b + c)) (p : a ≡ b) (q : b ≡ c) (r : c ≡ d) (h : P (pick big (g n) n) d) where
  one_after_a_blank : P (t n) c\n  one_after_a_blank = {tactic} (is, r) h
  three_after_a_blank : P (t n) a\n  three_after_a_blank = {tactic} (is, p, q, r) h\n"
        );
        with(&src, move |c| {
            let steps = |name: &str| {
                admitted(c, name);
                let it = c.decls.iter().find(|d| d.name == name).expect("declared");
                it.steps.elaboration
            };
            for (few, more) in [
                ("one", "five"),
                ("one_after_a_blank", "three_after_a_blank"),
            ] {
                let (few, more) = (steps(few), steps(more));
                assert!(more < few + few / 3, "{tactic}: {few} and {more}");
            }
        });
    }
}

/// A part that lacks a variable of the endpoint is not computed. What a face or η turns into the endpoint is found all the same.
#[test]
fn a_part_that_lacks_a_variable_of_the_endpoint_is_passed_by() {
    let big = format!("{}suc zero{}", "dbl (".repeat(12), ")".repeat(12));
    let src = format!(
        "{PRE}\nabbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n
abbrev long : (ℕ → ℕ) → ℕ → ℕ\nlong m zero = zero\nlong m (suc n) = m (long m n)\n
record One : Type 0 where\n\naxiom g : One → ℕ\n\nrecord St (n : ℕ) : Type 0 where\n  run : ℕ → ℕ\n  ok : run n ≡ n\n
data Ls (A : Type 0) : Type 0 where\n  nil : Ls A\n\naxiom w : Ls ℕ → (ℕ → Ls ℕ) → ℕ\n
plus : ℕ → ℕ → ℕ\nplus a b = a + b\n\nabbrev T : ℕ → Type 0\nT zero = One\nT (suc _) = ℕ\n\naxiom G : (k : ℕ) → T k → ℕ\n\naxiom H : ℕ → (ℕ → ℕ) → ℕ\n
abbrev second : ℕ → ℕ → ℕ\nsecond zero x = zero\nsecond (suc n) x = x\n
data Qu (f : ℕ → ℕ) : Type 0 where\n  ι : ℕ → Qu f\n  gl : (a : ℕ) → (i : 𝕀) → Qu f [ i = 0 ↦ ι (f a) | i = 1 ↦ ι a ]\n
mod _ (P : ℕ → ℕ → Type 0) (m : ℕ → ℕ) (x y : ℕ) where
  shown : x ≡ y → m x ≡ long m (suc x) → m (long m (suc x)) ≡ y\n  shown e _ = rw e (rw e)
  first : suc x ≡ y → P (long m ({big})) y → P (long m ({big})) (suc x)\n  first e h = rw e h
  lemma : ((k : ℕ) → x + k ≡ k) → P (long m ({big})) y → P (long m ({big})) (x + y)\n  lemma e h = rw e h
  dropped : ((k : ℕ) → second k x ≡ k) → P y y → P y (second y x)\n  dropped e h = rw e h
  moved : (p : ℕ ≡ ℕ) → ((l : Ls ℕ) → w l (λ _. coe 0 1 (i. Ls (p i)) l) ≡ y) → P y y → P y (w nil (λ _. nil))\n  moved p e h = rw e h
  shut : ((k : ℕ) → plus x k ≡ k) → P (long m ({big})) y → P (long m ({big})) (plus x y)\n  shut e h = rw e h
  a_type : (f : (k : ℕ) → T k) (u : One) → ((k : ℕ) → H k (λ _. G k (f k)) ≡ y) → P y y → P y (H zero (λ _. G zero u))\n  a_type f u e h = rw e h
  inner : (p : x ≡ y) (Q : ((i : 𝕀) → [ i = 0 ] → ℕ) → Type 0) → x ≡ zero → Q (λ i. [ i = 0 ↦ zero ]) → Q (λ i. [ i = 0 ↦ p i ])\n  inner p Q e h = rw e h
  a_point : (z : Qu m) (Q : ((i : 𝕀) → [ i = 0 ] → Qu m) → Type 0) → ι (m x) ≡ z → Q (λ i. [ i = 0 ↦ z ]) → Q (λ i. [ i = 0 ↦ gl x i ])\n  a_point z Q e h = rw e h
  a_record : (s : St x) → suc x ≡ y → P (long s.run ({big})) y → P (long s.run ({big})) (suc x)\n  a_record s e h = rw e h
  a_prefix : (s : St x) (f : ℕ → ℕ) → plus x ≡ f → P (plus (long s.run ({big})) y) (f y) → P (plus (long s.run ({big})) y) (plus x y)\n  a_prefix s f e h = rw e h
  indexed : (s t : St x) (r : St x → St x) (Q : ℕ → St x → Type 0) → r s ≡ t → Q (long t.run ({big})) t → Q (long t.run ({big})) (r s)\n  indexed s t r Q e h = rw e h
  by_eta : (u v : One) → g u ≡ y → P x y → P x (g v)\n  by_eta u v e h = rw e h
  a_face : (p : x ≡ y) (i : 𝕀) (Q : ([ i = 0 ] → ℕ) → Type 0) → p i ≡ zero → Q ([ i = 0 ↦ zero ]) → Q ([ i = 0 ↦ x ])\n  a_face p i Q e h = rw e h
"
    );
    with(&src, |c| {
        for d in &c.decls[c.decls.len() - 13..] {
            admitted(c, &d.name);
            assert!(d.steps.elaboration < 3_000, "{}", d.steps.elaboration);
        }
        let said = verdict(c, "shown").2;
        assert!(
            said.contains("long m (suc y)") && !said.contains("elim y"),
            "{said}"
        );
    });
}

/// Each declaration of `text` whose name begins with `no_` is refused, and each other one is admitted.
fn refuses_those_named_so(text: &str) {
    with(&format!("{PRE}\n{text}"), |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            let refused = d.name.starts_with("no_") || d.name.starts_with("with_no_");
            assert_eq!(d.status != Status::Admitted, refused, "{}", d.name);
            assert_ne!(verdict(c, &d.name).1, Some(EK::Internal), "{}", d.name);
        }
    });
}

/// `simp` orders these clauses' variables, written or not, as it would if no clause called the function.
#[test]
fn a_recursive_call_does_not_move_simps_order() {
    refuses_those_named_so(
        "abbrev TypeOf : {X : Type 0} → X → Type 0\nTypeOf {X} x = X\n
data V : ℕ → Type 0 where\n  nil : V zero\n  cons : {j : ℕ} → V j → V (suc j)\n
data T : ℕ → Type 0 where\n  leaf : T zero\n  node : (l r : ℕ) → T l → T (r + l)\n
data S : ℕ → Type 0 where\n  end : S zero\n  more : (p : ℕ × ℕ) → S p.1 → S (suc p.0)\n
data H : Type 0 where\n  pt : H\n  up : H → H\n  loop : (r : H) (i : 𝕀) → H [ i = 0 ↦ r | i = 1 ↦ r ]\n
data E : ℕ → Type 0 where\n  at : (a : ℕ) (f : V a → ℕ) (x : V a) → E (f x)\n
mod _ (g : ℕ → ℕ → ℕ) (P : ℕ → Type 0) (cm : (x y : ℕ) → g x y ≡ g y x) (h : (n m : ℕ) → P (g m n)) where
  abbrev calls : ℕ → ℕ → Type 0
  calls n zero = ℕ
  calls n (suc zero) = calls (suc n) zero
  calls n (suc (suc m)) = TypeOf (simp cm at (h n m))
  sorted : (n m : ℕ) → calls n (suc (suc m)) → P (g n m)
  sorted n m it = it
  no_other_way : (n m : ℕ) → calls n (suc (suc m)) → P (g m n)
  no_other_way n m it = it
  forced : {n : ℕ} (k : ℕ) → V n → P (g n k) → P (g k n) × ℕ
  forced k nil p = (h zero k, zero)
  forced k (cons {j} v) p = (h (suc j) k, size (simp cm at (h j k)))
    where
      size : P (g j k) → ℕ
      size it = zero
  unwritten : {n : ℕ} (k : ℕ) → n ≡ n → ℕ → P (g n k) → P (g k n) × ℕ
  unwritten k e zero p = (simp cm p, zero)
  unwritten k e (suc m) p = (simp cm p, (unwritten {n = suc m} k refl m (h k (suc m))).1)
  by_a_call : {n : ℕ} (k : ℕ) → T n → ℕ
  by_a_call k leaf = k
  by_a_call k (node l r t) = size (simp cm at (h r k)) (simp cm at (h l r))
    where
      size : P (g r k) → P (g l r) → ℕ
      size p q = zero
  in_a_type : {n : ℕ} (k : ℕ) → E n → ℕ
  in_a_type k (at a f x) = let p : P (g a k) = simp cm at (h a k) in k
  crossed : (y k x : ℕ) → Id ℕ y x → ℕ
  crossed y k zero e = k
  crossed y k (suc b) Prim.refl = let p : P (g b k) = simp cm at (h b k) in crossed b k b Prim.refl
  taken_apart : {n : ℕ} (k : ℕ) → S n → ℕ
  taken_apart k end = k
  taken_apart k (more (a, b) t) = let p : P (g b k) = simp cm at (h b k) in taken_apart b t
  nested : {n : ℕ} (k : ℕ) → T n → ℕ
  nested k (node l r (node a b t)) = let p : P (g b r) = simp cm at (h b r) in nested r t
  nested k t = k
  past_a_cube : (k : ℕ) → H → (b c : ℕ) → ℕ
  past_a_cube k pt b c = zero
  past_a_cube k (up r) b c = past_a_cube (suc k) r b c
  past_a_cube k (loop r i) b zero = past_a_cube k r b zero
  past_a_cube k (loop r i) b (suc c) = let p : P (g c b) = simp cm at (h c b) in past_a_cube k r b (suc c)
  in_a_pair : (p : ℕ × ℕ) (k : ℕ) → V p.0 → ℕ
  in_a_pair p k nil = k
  in_a_pair p k (cons {j} v) = size (simp cm at (h j p.1)) (simp cm at (h p.1 k)) (in_a_pair (j, k) k v)
    where
      size : P (g j p.1) → P (g p.1 k) → ℕ → ℕ
      size p q n = n
",
    );
}

/// The function part of an application, and the path under a path application, are places of `simp`'s where the call would be refused without them.
#[test]
fn a_function_part_is_a_place_of_simps() {
    refuses_those_named_so(
        "pick : {A : Type 0} → ℕ → A → A → A
pick zero a b = a
pick (suc n) a b = b

pick_zero : {A : Type 0} (a b : A) → pick zero a b ≡ a
unfolding pick
pick_zero a b = refl

data Ty : Type 0 where
  ι : Ty
  fn : Ty → Ty → Ty

abbrev El : Ty → Type 0
El ι = ℕ
El (fn A B) = El A → El B

data Tm : Ty → Type 0 where
  app : {A B : Ty} → Tm (fn A B) → Tm A → Tm B
  lit : ℕ → Tm ι

abbrev ev : {A : Ty} → Tm A → ℕ → El A
ev (app t u) k = ev t k (ev u k)
ev (lit n) k = n

abbrev Which : Type 0 → Type 0 → ℕ → Type 0
Which A B zero = A
Which A B (suc _) = B

abbrev Fam : ℕ → ℕ → Type 0
Fam zero _ = ℕ
Fam (suc _) _ = Ty

abbrev cp : {A : Ty} → Tm A → Tm A
cp (app t u) = app (cp t) (cp u)
cp (lit n) = lit n

copied : {A : Ty} (t : Tm A) (k : ℕ) → ev (cp t) k ≡ ev t k
copied (app t u) k = simp (copied t, copied u)
copied (lit n) k = refl

mod _ (f g : ℕ → ℕ) (s t : ℕ → ℕ → ℕ) (x y : ℕ) (p q : x ≡ y) (P : ℕ → Type 0) (F G : ℕ → Type 0) where
  head : f ≡ g → f x ≡ g x
  head e = simp e
  part : ((a : ℕ) → s a ≡ t a) → s x y ≡ t x y
  part e = simp e
  under_a_binder : f ≡ g → (Q : (ℕ → ℕ) → Type 0) → Q g → Q (λ z. f z)
  under_a_binder e Q h = simp e h
  path : p ≡ q → (i : 𝕀) → P (q i) → P (p i)
  path e i h = simp e h
  family : F ≡ G → F x → G x
  family e h = simp e at h
  at_any_type : pick zero f g x ≡ f x
  at_any_type = simp pick_zero
  the_whole_first : f ≡ g → f x ≡ y → P y → P (f x)
  the_whole_first e w h = simp (e, w) h
  under_binders_first : (S : (ℕ → ℕ) → ℕ) → f ≡ g → ((c : ℕ) → S (λ n. s (f n) c) ≡ c) → S (λ n. s (f n) x) ≡ x
  under_binders_first S e w = simp (e, w) refl
  cases_first : (Q : ℕ → ℕ → Type 0) (n : ℕ) → f ≡ g → x ≡ y → Q (elim n [ zero ↦ y | suc _ ↦ y ]) (f n) → Q (elim n [ zero ↦ x | suc _ ↦ y ]) (f n)
  cases_first Q n e w h = simp (e, w) h
  once_at_a_whole : (R : (ℕ → ℕ) → Type 0) → f ≡ (λ n. g (f n)) → R (λ n. g (f n)) → R f
  once_at_a_whole R e h = simp e h
  in_its_own_result : (it : ℕ → ℕ → ℕ) → it zero ≡ g → ((n : ℕ) → it (suc n) ≡ (λ a. s a (f (it n a)))) → it (suc zero) ≡ (λ a. s a (f (g a)))
  in_its_own_result it z e = simp (z, e)
  comes_to_rest : (z : ℕ) → f ≡ g → x ≡ f y → y ≡ f z → f x ≡ g (g (g z))
  comes_to_rest z e u v = simp (e, u, v)
  expanded : f ≡ (λ n. f n) → x ≡ y → f x ≡ f y
  expanded e u = simp (e, u)
  closed_already : f ≡ (λ n. suc (f n)) → x ≡ y → f x ≡ f y
  closed_already e u = simp (e, u)
  a_part_is_left : f ≡ g → (Q : (ℕ → ℕ) → ℕ → Type 0) → Q g (f x) → Q f (f x)
  a_part_is_left e Q h = simp e h
  a_second_call : f ≡ g → (Q : (ℕ → ℕ) → ℕ → Type 0) → Q g (g x) → Q f (f x)
  a_second_call e Q h = simp e (simp e h)
  the_family_is_left : F ≡ G → F y → F x
  the_family_is_left e h = simp (e, p) h
  at_zero : (Q : ℕ → ℕ → Type 0) → f ≡ g → Q y (f zero) → Q (elim zero as (λ _. ℕ) [ zero ↦ x | suc _ ↦ y ]) (f zero)
  at_zero Q e h = simp (e, p) h
  beside_a_family : (A B C : Type 0) (c : ℕ) → ((n : ℕ) → (Which A B n → C) × (C → Which A B n)) → F ≡ G → C × Fam x y → elim c as (λ _. Type 0) [ zero ↦ A | suc _ ↦ B ] × Fam x y
  beside_a_family A B C c l e h = simp (l, e) h
  waits : f ≡ g → P (f y) → (n : ℕ) × (n ≡ y → P (f x)) × (n ≡ x)
  waits e h = (_, λ u. simp (e, u) h, refl)
",
    );
    // (an equation that fits its own result there is soon given up; where a second call would serve, a note says so)
    let src = format!(
        "{PRE}
mod _ (f : ℕ → ℕ) (s : ℕ → ℕ → ℕ) (x y : ℕ) (u : x ≡ y) (P : ℕ → Type 0) (h : P (f y)) where
  inside : f ≡ (λ n. suc (f n)) → P (f x)
  inside e = simp e h
  in_place : f ≡ (λ n. f (suc n)) → P (f x)
  in_place e = simp e h
  twice : f ≡ (λ n. s (f (suc n)) (f (f n))) → P (f x)
  twice e = simp e h
  between_types : (g : ℕ → ℕ) → f ≡ g → ((a : ℕ) → ((P y → P (s (g y) a)) → P y → P (s (g y) (suc a))) × ((P y → P (s (g y) (suc a))) → P y → P (s (g y) a))) → (P y → P (s (f y) y)) → P y → P (s (f y) x)
  between_types g e w k = simp (e, w) k
  one_call : (g : ℕ → ℕ) → f ≡ g → P (g y) → P (f x)
  one_call g e h = simp (e, u) h
  beside_a_loop : (Q : ℕ → ℕ → ℕ → Type 0) (n : ℕ) → f ≡ (λ n. suc (f n)) → Q (elim n [ zero ↦ y | suc _ ↦ y ]) (f n) y → Q (elim n [ zero ↦ x | suc _ ↦ y ]) (f n) x
  beside_a_loop Q n e h = simp (e, u) h
  not_closed : (g : ℕ → ℕ) → f ≡ g → f x ≡ s y y
  not_closed g e = simp (e, u)
"
    );
    with(&src, |c| {
        let given_up = ["inside", "in_place", "twice", "between_types"];
        let given_up = given_up.map(|n| (n, "because rewriting them"));
        let advised = ["one_call", "beside_a_loop"].map(|n| (n, "Call it again"));
        for (n, note) in given_up.into_iter().chain(advised) {
            let d = (c.decls.iter().find(|d| d.name == n)).expect("reported");
            assert_ne!(d.status, Status::Admitted, "{n}");
            assert!((d.notes.iter()).any(|(_, m)| m.contains(note)), "{n}");
            assert!(
                d.steps.elaboration < 400_000,
                "{n}: {}",
                d.steps.elaboration
            );
        }
        // (the goal that is shown is the one that a last argument would have to prove)
        let told = verdict(c, "not_closed").2;
        assert!(told.contains("`f y ≡"), "{told}");
    });
}

/// What `rw` or `cc` chooses decides nothing outside the call: the blank is to be written. What the call's text forces is solved.
#[test]
fn a_choice_decides_nothing_outside_the_call() {
    let text = "H : ℕ → ℕ\nH n = n\n\ndata P : ℕ → Type 0 where\n  mk : (n : ℕ) → P n\n
lp : (n : ℕ) → P n → H n ≡ n\nunfolding H\nlp n p = refl\n
ls : (n : ℕ) → P (suc n) → H n ≡ n\nunfolding H\nls n p = refl\n
lss : (a b : ℕ) → P (suc a) → a ≡ suc b → H b ≡ b\nunfolding H\nlss a b p e = refl\n
lu : (n : ℕ) → Unit {0} → H n ≡ n\nlu n u = lp n (mk n)\n
abbrev G : Type 0\nG = H 1 + H 2 ≡ H 1 + H 2\n
abbrev index : {n : ℕ} → (P n → G) → ℕ\nindex {n} g = n\n
told_given : ℕ\ntold_given = index (λ p. rw (lp, p))\n
told_tied : ℕ × G\ntold_tied = let x : ℕ = _ in let p : P x = mk x in (x, rw (ls _ p))\n
told_twice : ℕ × G\ntold_twice = let x : ℕ = _ in let p : P x = mk x in (x, rw (lss _ _ p refl))\n
told_cc : ℕ × G\ntold_cc = let x : ℕ = _ in let p : P x = mk x in (x, cc (ls _ p))\n
unit : G\nunit = let u : Unit {0} = _ in rw (lu, u)\n
forced : ℕ\nforced = index (λ p. rw (lp 2 p))\n";
    with(&format!("{PRE}\n{text}"), |c| {
        for d in &c.decls {
            let (status, _, said) = verdict(c, &d.name);
            assert_eq!(
                status.is_rejected(),
                d.name.starts_with("told_"),
                "{}: {said}",
                d.name
            );
            assert!(
                status.is_rejected() || status == Status::Admitted,
                "{}",
                d.name
            );
        }
    });
}

/// `p 0` computes to an end of `p`'s type, so a part that names `p` alone may hold the endpoint.
#[test]
fn a_part_that_holds_the_endpoint_through_a_type_is_entered() {
    refuses_those_named_so(
        "data Box (A : Type 0) : Type 0 where\n  box : A → Box A\n
mod _ (P : ℕ → Type 0) (g : ℕ → ℕ) (a b d : ℕ) (e : a ≡ b) (p : a ≡ d) where
  abbrev left : ℕ → ℕ\n  left n = p 0
  goal : (ℕ → P b) → (ℕ → P (p 0))\n  goal h = rw e h
  at : P a × (ℕ → P (p 0)) → P b × (ℕ → P b)\n  at h = rw e at h
  no_at : P a × (ℕ → P (p 0)) → P b × (ℕ → P a)\n  no_at h = rw e at h
  binder : (k : (a ≡ d → ℕ) → ℕ) → P a × P (k (λ q. g (q 0))) → P b × P (k (λ q. g b))\n  binder k h = rw e at h
  closed : (k : (a ≡ d → ℕ) → ℕ) → P a × P (k (λ q. q 0)) → P b × P (k (λ q. b))\n  closed k h = rw e at h
  boxed : (k : Box (Box (a ≡ d → ℕ)) → ℕ) → P a × P (k (box (box (λ q. q 0)))) → P b × P (k (box (box (λ q. b))))\n  boxed k h = rw e at h
  inner : g a ≡ b → P a × ((q : (z : ℕ) → g z ≡ z) → ℕ → P (q a 0)) → P a × (((z : ℕ) → g z ≡ z) → ℕ → P b)\n  inner e' h = rw e' at h
  lemma : ((z : ℕ) → g z ≡ z) → (q : g a ≡ d) → (ℕ → P (q 0)) → (ℕ → P a)\n  lemma l q h = rw l at h
  called : P a × (ℕ → P (left d)) → P b × (ℕ → P b)\n  called h = rw e at h
  forced : (ℕ → b ≡ d) → (let z : ℕ = p 0 in (ℕ → z ≡ p 1))\n  forced h = rw e h
  untyped : (M : ((i : 𝕀) → Type 0 [ i = 0 ↦ (a ≡ d) ]) → Type 0) (pf : (m y : ℕ) → Prim.IsContr (Prim.Fiber (a ≡ d) ℕ (λ q. g m) y))
    → P a × M (λ i. V i (a ≡ d) ℕ (λ q. g (q 0), pf a)) → P b × M (λ i. V i (a ≡ d) ℕ (λ q. g b, pf b))
  untyped M pf h = rw e at h
",
    );
}

/// Each binder's type names all the binders before it. The cost must not double with each binder.
#[test]
fn the_types_of_a_goals_binders_are_asked_about_once() {
    let (mut binders, mut ty, mut last) = (String::new(), "ℕ".to_string(), String::new());
    for n in 0..40 {
        binders += &format!("(y{n} : {ty}) → ");
        last = std::mem::take(&mut ty);
        ty = format!("E ({last}) y{n}");
    }
    refuses_those_named_so(&format!(
        "data E (A : Type 0) (a : A) : Type 0 where\n\nt : (P : ℕ → Type 0) (R : (A : Type 0) → ℕ → A → Type 0) (a b c : ℕ) (p : c ≡ c) → a ≡ b → P a × ({binders}(ℕ → R ({last}) (p 0) y39) × P a) → ℕ\nt P R a b c p e h = let r = rw e at h in zero\n"
    ));
}

/// In a type, an `abbrev` or an `unfoldable` body a call waits for its context, and is refused if nothing else decides it.
#[test]
fn where_its_term_is_read_a_call_waits_for_its_context() {
    refuses_those_named_so(
        "H : ℕ → ℕ\nH n = n\n\ndata P : ℕ → Type 0 where\n  mk : (n : ℕ) → P n\n
lp : (n : ℕ) → P n → H n ≡ n\nunfolding H\nlp n p = refl\n
abbrev G : Type 0\nG = H 1 + H 2 ≡ H 1 + H 2\n
abbrev index : {n : ℕ} → (P n → G) → ℕ\nindex {n} g = n\n
abbrev no_guess : ℕ\nno_guess = index (λ p. rw (lp, p))\n
unfoldable no_guess_either : ℕ\nno_guess_either = index (λ p. rw (lp, p))\n
no_statement : index (λ p. rw (lp, p)) ≡ 1 → ℕ\nno_statement e = zero\n
record no_field : Type 0 where\n  it : P (index (λ p. rw (lp, p)))\n
no_proof_either : ℕ\nno_proof_either = index (λ p. rw (lp, p))\n
abbrev written : ℕ\nwritten = index {n = 1} (λ p. rw (lp, p))\n
abbrev at : {B : Type 0} → (B → ℕ) → B → ℕ\nat f b = f b\n
abbrev under_a_let : ℕ → ℕ\nunder_a_let x = let k : _ → ℕ = λ y. assumption in k (suc x)\n
takes_y : under_a_let 0 ≡ 1\ntakes_y = refl\n
data T : ℕ → Type 0 where\n  t : (n : ℕ) → T n\n
abbrev ix : {n : ℕ} → T n → ℕ\nix {n} x = n\n
abbrev listed : (a b c : ℕ) → a ≡ b → b ≡ c → T a → ℕ\nlisted a b c p r x = at (λ z. ix (simp (p, z) at x)) r\n
uses_z : (a b c : ℕ) (p : a ≡ b) (r : b ≡ c) (x : T a) → listed a b c p r x ≡ c\nuses_z a b c p r x = refl\n
data Le (a b : ℕ) : Type 0 where\n  le : Le a b\n
tr : (a b c : ℕ) → Le a b → Le b c → Le a c\ntr a b c p q = le\n\nrf : (a : ℕ) → Le a a\nrf a = le\n
chain : {a b c : ℕ} → Le a b → Le b c → Le a c\nchain p q = le\n
abbrev open_goal : Le 1 2 → Le 2 5 → Le 5 6 → Le 1 6\nopen_goal h k j = chain (grw (tr, rf, h) k) j\n
data L : Type 0 where\n  nil : L\n  cons : L → L\n\nabbrev len : L → ℕ\nlen nil = zero\nlen (cons l) = suc (len l)\n
abbrev only : (l : L) → T (len l) → ℕ\nonly l v = zero\n\nrecord C (n : ℕ) : Type 0 where\n  v : ℕ\n
get : (n : ℕ) ⦃c : C n⦄ → ℕ\nget n ⦃c⦄ = c.v\n
no_inversion : (ys : L) → T (len ys) → ⦃c : (l : L) → C (len l)⦄ → ℕ\nno_inversion ys z = only _ z + get (len ys)\n
record Mon (A : Type 0) : Type 0 where\n  op : A → A → A\n\ninstance abbrev mon : Mon ℕ\nmon = record { op = λ a b. a + b }\n
abbrev twice : {A : Type 0} ⦃m : Mon A⦄ → A → A\ntwice ⦃m⦄ a = m.op a a\n
abbrev pf : (a b : ℕ) → a ≡ b → ℕ\npf a b e = a\n\nabbrev on : {A B : Type 0} → (A → B → ℕ) → B → A → ℕ\non f b a = f a b\n
abbrev two_look_ups : (a b : ℕ) → a ≡ b → ℕ\ntwo_look_ups a b e = at (λ x. let u = twice x in let w = twice u in w + pf a b assumption) a\n
abbrev and_a_blank : (a b : ℕ) → a ≡ b → ℕ\nand_a_blank a b e = on (λ y x. let u = twice x in u + pf a b assumption) a b\n
tr3 : {a b c : ℕ} → a ≡ b → b ≡ c → a ≡ c\ntr3 p q = rw p q\n
abbrev and_an_open_goal : (a b : ℕ) → a ≡ b → ((z : ℕ) → z + b ≡ b + z) → ℕ
and_an_open_goal a b e q = at (λ x. let u = twice x in pf (u + a) (b + u) (tr3 (rw e) (q u))) a\n
abbrev k3 : {l : L} → T (len l) → ℕ → (l ≡ l) → ℕ\nk3 x n y = n\n
mod _ (M : (ℕ → ℕ) → ℕ) (k q : ℕ → ℕ → ℕ) (e : (c : ℕ) → M (λ x. k c x) ≡ c) (a b : ℕ) (ys : L) (z : T (len ys)) (w : ys ≡ ys) (us : q (M (k b)) (M (λ x. k a x)) ≡ q b a → ℕ) where
  abbrev left_out : ℕ\n  left_out = let u : ℕ = unfold H in zero in k3 z (us (first_of (cc (e _), simp e))) w
  abbrev written_out : ℕ\n  written_out = let u : ℕ = unfold H in zero in k3 {l = ys} z (us (first_of (cc (e _), simp e))) w
  alike : left_out ≡ written_out\n  alike = refl
",
    );
}

/// A list's entry that is read once keeps what it owes, also in a call that `first_of` drops or does not make.
#[test]
fn an_entry_that_is_read_once_keeps_what_it_owes() {
    refuses_those_named_so(
        "it {ℓ} : {A : Type ℓ} → A → A\nit a = a\n
it_eq {ℓ} : (A : Type ℓ) (a : A) → it a ≡ a\nunfolding it\nit_eq A a = refl\n
abbrev kn : ℕ → ℕ → ℕ\nkn a b = a\n\ndata P : ℕ → Type 0 where\n  mk : (n : ℕ) → P n\n\nthe_p : P zero\nthe_p = mk zero\n
no_bound : it zero ≡ zero\nno_bound = simp (it_eq {_ ⊔ 1} ℕ _)\n
no_later : zero ≡ zero\nno_later = first_of (assumption, simp (it_eq {_ ⊔ 1} ℕ zero))\n
no_earlier : it zero ≡ zero\nno_earlier = first_of (cc (it_eq {_ ⊔ 1} ℕ (suc zero)), simp it_eq)\n
no_open : zero ≡ zero\nno_open = first_of (assumption, rw (it_eq {_ ⊔ 1} (ℕ → ℕ) (λ x. kn x _)))\n
over {ℓ} : ((X : Type ℓ) → zero ≡ zero) → Type ℓ → ℕ\nover g X = zero\n
no_older : ℕ\nno_older = over (λ X. first_of (assumption, simp (it_eq {_ ⊔ 1} X _))) ℕ\n
record M (A : Type 0) : Type 0 where\n  op : A → A\n\nopp : {A : Type 0} ⦃m : M A⦄ → A → A\nopp a = a\n
law : {A : Type 0} ⦃m : M A⦄ (a : A) → opp a ≡ a\nunfolding opp\nlaw a = refl\n
to_find : (n : ℕ) → it n ≡ n\nto_find n = first_of (rw (law ⦃m = _⦄ n), simp it_eq)\n
no_instance : (n : ℕ) → it n ≡ n\nno_instance n = first_of (rw (law n), simp it_eq)\n
dd : ((i : 𝕀) → [ 0 = 1 ] → ℕ) → ℕ\ndd f = zero\n
no_hole : (i : 𝕀) → [ i = 0 ] → zero ≡ zero\nno_hole = λ i. [ i = 0 ↦ first_of (assumption, simp (it_eq ℕ (kn (dd (λ j. ?)) _))) ]\n
no_hole_tried : (i : 𝕀) → [ i = 0 ] → it zero ≡ zero\nno_hole_tried = λ i. [ i = 0 ↦ first_of (cc (it_eq ℕ (suc (dd (λ j. ?)))), simp it_eq) ]\n
open_blank : zero ≡ zero\nopen_blank = first_of (assumption, rw (it_eq (ℕ → ℕ) (λ x. kn x _)))\n
idl {ℓ} : ℕ → ℕ\nidl n = n\n\nabbrev up {ℓ} : ℕ\nup = suc (idl {ℓ + 5} zero)\n\nbelow : {n : ℕ} → P (suc n) → ℕ\nbelow p = zero\n\nif_eq : (n : ℕ) → P zero → it n ≡ n\nif_eq n p = it_eq ℕ n\n
no_given : it zero ≡ zero\nno_given = rw (if_eq, let u : ℕ = below (mk (up {16777212})) in the_p)\n
given : it zero ≡ zero\ngiven = rw (if_eq, let u : ℕ = below (mk (up {16777211})) in the_p)\n
any : (n m : ℕ) → it n ≡ n\nany n m = it_eq ℕ n\n
no_folded : it zero ≡ zero\nno_folded = simp (any _ (h (below (mk (up {16777212})))))\n  where\n    h : ℕ → ℕ\n    h x = zero\n
folded : it zero ≡ zero\nfolded = simp (h _ zero)\n  where\n    h : (n m : ℕ) → it n ≡ n\n    h n m = any n m\n
no_ignored : ℕ\nno_ignored = unfold it in h the_p\n  where\n    h : ℕ → ℕ\n    h x = zero\n
no_result : P (suc zero) → P (suc zero)\nno_result = unfold it in h zero\n  where\n    h : ℕ → P zero → P zero\n    h x = λ p. p\n
ignored : (n : ℕ) → it n ≡ n\nignored n = unfold it in h n\n  where\n    h : ℕ → n ≡ n\n    h x = refl\n
data no_H : Type 0 where\n  pt : zero ≡ zero → no_H
  seg : (r : no_H) (i : 𝕀) → no_H [ i = 0 ↦ pt (first_of (assumption, simp (it {0} {A = P zero} (mk (suc zero))))) ]\n",
    );
}

/// A `pattern abbrev` is computed only when its body is known to have its type.
#[test]
fn a_pattern_is_not_computed_before_it_is_typed() {
    let text = "data B : Type 0 where\n  b0 : B\n\nabbrev b : B\nb = b0\n\npattern abbrev p : ℕ → ℕ\np n = b + n\n";
    with(&format!("{PRE}\n{text}"), |c| {
        assert_eq!(verdict(c, "p").1, Some(EK::TypeMismatch));
        assert!(c.decls.last().is_some_and(|d| d.notes.is_empty()));
    });
}

/// Two readings of a text do not mix what each has decided.
#[test]
fn a_text_that_is_read_again_goes_by_its_own_reading() {
    refuses_those_named_so(
        "data B : Type 0 where\n  b0 b1 b2 : B\n\nrecord W (n : B) : Type 0 where\n  val : B\n
abbrev mk : {n : B} → B → W n\nmk v = record { val = v }\n
data Q : {n : B} → W n → Type 0 where\n  q : {n : B} (w : W n) → Q w\n
two : (n : B) (w1 w2 : W n) → (Q w1 → Q w2 → B) → B\ntwo n w1 w2 f = f (q w1) (q w2)\n
no_group : (a c : B) → a ≡ c → B → B\nno_group a c p b2 = b2
no_group a c p x = let m : B = _ in two a (mk x) (mk b0) (λ (h1 h2 : Q {n = m} (rw p (mk g))). b0)\n  where\n    g : B\n    g = x\n
no_open_group : (a c : B) → a ≡ c → B → B\nno_open_group a c p b2 = b2
no_open_group a c p x = let m : B = _ in two a (mk x) (mk x) (λ (h1 h2 : Q {n = m} (rw p (mk g))). b0)\n  where\n    g : B\n    g = x\n
apart : (a c : B) → a ≡ c → B → B\napart a c p b2 = b2
apart a c p x = let m : B = _ in two a (mk x) (mk x) (λ (h1 : Q {n = m} (rw p (mk g))) (h2 : Q {n = m} (rw p (mk g))). b0)\n  where\n    g : B\n    g = x\n
data S : B → Type 0 where\n  s : (x : B) → S x\n
record Hidden : Type 0 where\n  f : B → {x : B} → S x → B\n
record Two : Type 0 where\n  f : B → B → B\n\nrecord Three : Type 0 where\n  f : B → B → B → B\n
abbrev G : Type 0 → B → Type 0\nG R b0 = Hidden\nG R b1 = R\nG R b2 = B\n
no_copy : (c : B) → G Three c\nno_copy b2 = b0\nno_copy c = record { f = let z = b0 in λ a b. a }\n
copy : (c : B) → G Two c\ncopy b2 = b0\ncopy c = record { f = let z = b0 in λ a b. a }\n
no_face : (R : (i : 𝕀) → Type 0 [ i = 0 ↦ Hidden | i = 1 ↦ Three ]) (i : 𝕀) → [ i = 0 ∨ i = 1 ] → R i
no_face R i = record { f = let z = b0 in λ a b. a }\n",
    );
    // (in some of these, the second `elim` repeats the shape of the first)
    for (n, m) in (0..9).flat_map(|n| (0..9).map(move |m| (n, m))) {
        let [a, b] = [n, m].map(|n| format!("{}zero{}", "(suc ".repeat(n), ")".repeat(n)));
        refuses_those_named_so(&format!(
            "app : {{A : Type 0}} → (A → ℕ) → A → ℕ\napp f a = f a\n\npair : ℕ → ℕ × ℕ\npair a = (a, a)\n
abbrev f : ℕ → ℕ → ℕ\nf a b = g2 a b\n  where\n    g1 : ℕ → ℕ → ℕ
    g1 x y = let w = {a} in app (λ q. let z = elim x as (λ _. ℕ) [ zero ↦ q.0 | suc u ↦ u ] in z) (pair x)
    g2 : ℕ → ℕ → ℕ
    g2 x y = let w = {b} in let h : ℕ → ℕ = λ q. elim y as (λ _. ℕ) [ zero ↦ zero | suc u ↦ u ] in h zero\n
by_y : f 1 3 ≡ 2\nby_y = refl\n"
        ));
    }
    // (a part of one member looks like a part of the other's signature)
    for n in 0..12 {
        let binders: String = (0..n).map(|k| format!("(x{k} : ℕ) → ")).collect();
        let xs: String = (0..n).map(|k| format!("x{k} ")).collect();
        refuses_those_named_so(&format!(
            "mutual\n  with_no_f : {binders}ℕ → ℕ\n  with_no_f {xs}zero = zero\n  with_no_f {xs}(suc n) = no_g n\n
  no_g : ℕ → ℕ\n  no_g zero = zero\n  no_g (suc n) = let z : ℕ = zero in let g : {{y : ℕ}} → ℕ = λ y. y in g z\n"
        ));
    }
}

/// An equation about a field also rewrites inside the record where that stands whole. If the rest is then refused, a note tells.
#[test]
fn a_rewrite_inside_a_whole_record_is_told() {
    let src = format!(
        "{PRE}
axiom P : ℕ × ℕ → ℕ → Type 0

by_rw : (s : ℕ × ℕ) → s.0 ≡ zero → P s zero → P s s.0
by_rw s e p = rw e p

neither : (s : ℕ × ℕ) → s.0 ≡ zero → P s s.1 → P s s.0
neither s e p = rw e p

by_simp : (s : ℕ × ℕ) → s.0 ≡ zero → P s zero → P s s.0
by_simp s e p = simp e p

nested : (g : ℕ × ℕ → ℕ) (at : (x y : ℕ) → g (x, y) ≡ x) (s t : ℕ × ℕ) → s.0 ≡ zero → P (zero, s.1) t.0 → P s (g t)
nested g at s t e p = rw e (rw at p)

shown : (R : ℕ × ℕ → ℕ → ℕ → Type 0) (g : ℕ × ℕ → ℕ) (at : (x y : ℕ) → g (x, y) ≡ x) (s t : ℕ × ℕ) → s.0 ≡ zero → R (zero, s.1) zero t.0 → R s s.0 (g t)
shown R g at s t e p = rw e (rw at p)

at_a_term : (s : ℕ × ℕ) → s.0 ≡ zero → P s s.0 → P s zero
at_a_term s e p = rw e at p

both : (s : ℕ × ℕ) → s.0 ≡ zero → P s zero → P s s.0
both s e p = rw e (rw e at p)

both_at : (s : ℕ × ℕ) → s.0 ≡ zero → P s s.0 → P s zero
both_at s e p = rw e (rw e at p)

meant : (s : ℕ × ℕ) → s.0 ≡ zero → P (zero, s.1) zero → P s s.0
meant s e p = rw e p

axiom T : ℕ → Type 0
axiom Q : (n : ℕ) × T n → ℕ → Type 0

left : (s : (n : ℕ) × T n) → s.0 ≡ zero → ℕ → Q s s.0
left s e p = rw e p
"
    );
    with(&src, |c| {
        let told = |name: &str| {
            let it = c.decls.iter().find(|d| d.name == name).expect("declared");
            (it.notes.iter()).any(|(_, note)| note.contains("looks inside a term of a record type"))
        };
        assert!(told("by_rw") && told("neither") && told("at_a_term"));
        assert!(!told("meant") && !told("left"));
        let by_rw = c.decls.iter().find(|d| d.name == "by_rw");
        assert!(by_rw.is_some_and(|d| d.status.is_rejected()));
        for name in ["by_simp", "nested", "shown", "both", "both_at", "meant"] {
            admitted(c, name);
        }
    });
}

/// The note on a field that was rewritten inside a record stands first.
#[test]
fn the_note_on_a_whole_record_stands_first() {
    let src = format!(
        "{PRE}
forth : (Q : ℕ × ℕ → ℕ → Type 0) (s : ℕ × ℕ) → s.0 ≡ zero → Q s zero → Q s s.0
forth Q s e p = rw e p
"
    );
    with(&src, |c| {
        let notes = &c.decls.last().expect("declared").notes;
        assert!(notes.len() > 1 && notes[0].1.contains("looks inside a term of a record type"));
    });
}

/// A stuck call of a record type has its fields as positions, as the record of its projections has.
#[test]
fn a_stuck_call_and_the_record_of_its_projections_are_rewritten_alike() {
    let mut src = format!(
        "{PRE}
abbrev walk : ℕ → ℕ × ℕ
walk zero = (zero, suc zero)
walk (suc n) = ((walk n).1, (walk n).0)

mod _ (P : ℕ × ℕ → ℕ → Type 0) (m : ℕ) (e : (walk m).0 ≡ zero) (l : (n : ℕ) → (walk n).0 ≡ n) where
"
    );
    for (n, s) in ["walk m", "((walk m).0, (walk m).1)"].iter().enumerate() {
        src += &format!(
            "  both{n} : P (zero, (walk m).1) zero → P ({s}) (walk m).0\n  both{n} p = rw e p
  at{n} : P ({s}) (walk m).0 → P (zero, (walk m).1) zero\n  at{n} p = rw e at p
  lemma{n} : P (m, (walk m).1) zero → P ({s}) zero\n  lemma{n} p = rw l p
  beside{n} : P (walk m) zero → P ({s}) (walk m).0\n  beside{n} p = rw e p\n"
        );
    }
    with(&src, |c| {
        for n in 0..2 {
            for name in ["both", "at", "lemma"] {
                admitted(c, &format!("{name}{n}"));
            }
            assert_eq!(verdict(c, &format!("beside{n}")).1, Some(EK::TypeMismatch));
        }
    });
}

/// A stuck call does not show what its clauses build of an argument, unless the list names its function.
#[test]
fn a_stuck_call_shows_its_arguments_alone() {
    let src = format!(
        "{PRE}
abbrev f : ℕ → ℕ → ℕ
f a zero = a + a
f a (suc k) = k

mod _ (a m : ℕ) (e : a + a ≡ zero) (Q : ℕ → ℕ → Type 0) where
  left : Q (f a m) zero → Q (f a m) (a + a)
  left p = rw e p
  named : Q (f zero m) zero → Q (f a m) (a + a)
  named p = rw (e, f) p
  written : Q (f zero m) zero → Q (elim m as (λ _. ℕ) [ zero ↦ a + a | suc k ↦ k ]) (a + a)
  written p = rw e p
"
    );
    with(&src, |c| {
        for name in ["left", "named", "written"] {
            admitted(c, name);
        }
    });
}

/// A call that has computed, and waits again or is still a function, has a stuck term rewritten in its arguments, and is opened only if the term is still in what it computes to.
#[test]
fn a_call_is_rewritten_in_its_arguments_first() {
    let steps = (0..12).fold("s".to_string(), |s, _| format!("(step {s})"));
    let many = (0..40).fold("zero".to_string(), |n, _| format!("(suc {n})"));
    let states = (0..40).fold("s".to_string(), |s, _| format!("let s = g s s in {s}"));
    let states = format!("let s = n in {states}");
    let binds = (0..24).fold("op n".to_string(), |m, _| format!("next (op n) (λ x. {m})"));
    let uses = (0..200).fold("op x".to_string(), |m, _| {
        format!("bind (op (n + x)) (λ x. {m})")
    });
    let nest = (0..1800).fold("n".to_string(), |m, _| format!("G (λ x. x + {m})"));
    let updates = (0..1200).fold("test".to_string(), |f, _| format!("(upd {f} n m)"));
    let src = format!(
        "{PRE}
axiom test : ℕ → ℕ
axiom D : ℕ → Type 0
axiom sym-law : {{a b : ℕ}} (p : a ≡ b) → sym (sym p) ≡ p

abbrev clamp : ℕ → ℕ → ℕ
clamp zero m = m
clamp (suc n) m = elim (test m) [ zero ↦ suc n | suc _ ↦ n ]

abbrev step : ℕ × ℕ → ℕ × ℕ
step s = elim (test s.0) [ zero ↦ (s.1, s.0) | suc k ↦ (s.0 + s.1, k) ]

abbrev bind : (ℕ → ℕ) → (ℕ → ℕ → ℕ) → ℕ → ℕ
bind m k = λ s. elim (m s) [ zero ↦ zero | suc p ↦ k p s ]

abbrev next : (ℕ → ℕ) → (ℕ → ℕ → ℕ) → ℕ → ℕ
next m k = bind m (λ r. elim r [ zero ↦ m | suc a ↦ k a ])

abbrev wrap : ℕ → ℕ
wrap n = test n

abbrev upd : (ℕ → ℕ) → ℕ → ℕ → ℕ → ℕ
upd f i v j = elim (test (i + j)) [ zero ↦ v | suc _ ↦ f j ]

abbrev shift : (g : ℕ → ℕ → ℕ) {{x y : ℕ}} → x ≡ y → (a b : ℕ) → g (g a b) x ≡ g (g a b) y
shift g p a b = ap (λ u. g (g a b) u) p

abbrev spin : ℕ → ℕ → ℕ
spin a zero = a
spin a (suc n) = spin (spin a n) n

abbrev tree : ℕ → ℕ → ℕ
tree a zero = a
tree a (suc d) = tree (suc a) d + tree (test a) d

abbrev first : ℕ → ℕ → ℕ
first a b = a

abbrev at : (n : ℕ) → D n → ℕ
at n d = elim (test n) [ zero ↦ n | suc j ↦ j ]

abbrev or : ℕ → ℕ → ℕ
or n m = elim (test n) [ zero ↦ m | suc j ↦ j ]

mod _ (Q : ℕ → ℕ → Type 0) (n m k : ℕ) where
  a_lemma_next : ((a b : ℕ) → clamp (suc a) b ≡ b) → n ≡ k → clamp (suc n) m ≡ m
  a_lemma_next l e = rw (e, l)
  after_a_lemma : ((a b : ℕ) → clamp (suc a) b ≡ b) → ((a : ℕ) → test a ≡ a) → clamp (suc (test n)) m ≡ m
  after_a_lemma l e = rw (e, l)
  nested : (s t : ℕ × ℕ) → s ≡ t → {steps} ≡ {}
  nested s t e = rw e
  not_there : (op : ℕ → ℕ → ℕ) (R : (ℕ → ℕ) → ℕ → Type 0) → test n ≡ k → R ({binds}) k → R ({binds}) (test n)
  not_there op R e q = rw e q
  beside_binds : (op : ℕ → ℕ → ℕ) (R : (ℕ → ℕ) → ℕ → Type 0) (x : ℕ) → test n ≡ k → R ({uses}) k → R ({uses}) (test n)
  beside_binds op R x e q = rw e q
  beside_updates : (R : (ℕ → ℕ) → ℕ → Type 0) → test n ≡ k → R {updates} k → R {updates} (test n)
  beside_updates R e q = rw e q
  one_code : (g : ℕ → ℕ → ℕ) (p : n ≡ m) (w : (f : ℕ → ℕ) → f n ≡ f m) (R : (a b c d : ℕ) → a ≡ b → c ≡ d → Type 0) → ((f : ℕ → ℕ) → ap f p ≡ w f) → g n m ≡ k → R _ _ _ _ (w (g k)) (shift g p m n) → R _ _ _ _ (shift g p n m) (shift g p m n)
  one_code g p w R l e q = rw (e, l) q
  two_types : (H : (wrap n ≡ k → ℕ) → ℕ) (I : (test n ≡ k → ℕ) → ℕ) (K : ℕ → ℕ → n ≡ m) (P : n ≡ m → Type 0) (R : Type 0 → Type 0 → Type 0) → test n ≡ k
    → R (ℕ → P (K m (I (λ p. k)))) (P (sym (sym (K (I (λ p. k)) (H (λ p. k))))))
    → let f : test n ≡ k → ℕ = λ p. p 0 in R (ℕ → P (sym (sym (K m (I f))))) (P (sym (sym (K (I f) (H f)))))
  two_types H I K P R e q = rw (e, sym-law) q
  two_binders : (G : (ℕ → ℕ) → n ≡ m) (P : n ≡ m → Type 0) (R : (test n ≡ k → Type 0) → (wrap n ≡ k → Type 0) → Type 0) → test n ≡ k
    → R (λ p. P (G (λ y. k))) (λ p. P (G (λ y. k)))
    → let F : test n ≡ k → Type 0 = λ p. P (sym (sym (G (λ y. p 0)))) in R (λ p. F p) (λ p. F p)
  two_binders G P R e q = rw (e, sym-law) q
  beside_a_nest : (G : (ℕ → ℕ) → ℕ) → test zero ≡ k → Q k (or ({nest}) m) → Q (test zero) (or ({nest}) m)
  beside_a_nest G e q = rw e q
  a_function : (p q : n ≡ m) → p ≡ q → sym (sym p) ≡ q
  a_function p q e = rw (e, sym-law)
  not_computed : n ≡ k → first (n + m) (spin n {many}) ≡ k + m
  not_computed e = rw e
  with_a_lambda : (H : (ℕ → ℕ) → n ≡ m) (q : n ≡ m) → H (λ u. u) ≡ q → sym (sym (H (λ u. u))) ≡ q
  with_a_lambda H q e = rw (e, sym-law)
  shared : (g : ℕ → ℕ → ℕ) → test n ≡ k → Q (or (test ({states})) k) m → Q (or (test ({states})) (test n)) m
  shared g e q = rw e q
  named_and_dropped : n ≡ k → first (n + m) (tree n {many}) ≡ k + m
  named_and_dropped e = rw (e, tree)
  dropped : (d : D n) (d' : D k) → n ≡ k → at n d ≡ at k d'
  dropped d d' e = rw e
  and_inside : test n ≡ zero → or n (test n) ≡ zero
  and_inside e = rw e
  a_field : (s : ℕ × ℕ) → test s.0 ≡ zero → step s ≡ (s.1, s.0)
  a_field s e = rw e
",
        steps.replace(" s)", " t)")
    );
    with(&src, |c| {
        let refused = c.decls.iter().find(|d| d.status.is_rejected());
        assert!(refused.is_none(), "{:?}", refused.map(|d| &d.name));
    });
}

/// The recursive call that a clause leaves is a call: a function at a constructor and what it computes to are rewritten alike.
#[test]
fn the_call_that_a_clause_leaves_is_a_call() {
    let functions = "data L : Type 0 where\n  nil : L\n  cons : ℕ → L → L\n
data V : ℕ → Type 0 where\n  vnil : V zero\n  vcons : {n : ℕ} → V n → V (suc n)\n
abbrev len : L → ℕ\nlen nil = zero\nlen (cons x l) = suc (len l)\n
abbrev half : ℕ → ℕ\nhalf zero = zero\nhalf (suc zero) = zero\nhalf (suc (suc n)) = suc (half n)\n
abbrev mutual\n  ev : ℕ → ℕ\n  ev zero = zero\n  ev (suc n) = suc (od n)\n\n  od : ℕ → ℕ\n  od zero = zero\n  od (suc n) = suc (ev n)\n
abbrev size : {n : ℕ} → V n → ℕ\nsize vnil = zero\nsize (vcons v) = suc (size v)\n
abbrev skip : L → ℕ\nskip nil = zero\nskip (cons zero l) = skip l\nskip (cons x l) = suc (skip l)\n
shut : ℕ → ℕ\nshut zero = zero\nshut (suc n) = suc (shut n)\n
abbrev out : ℕ → ℕ\nout n = go n\n  where\n    go : ℕ → ℕ\n    go zero = zero\n    go (suc m) = suc (go m)\n";
    let mut src =
        format!("{PRE}\n{functions}\nmod _ (n k : ℕ) (l : L) (v : V n) (e : zero ≡ k) where\n");
    let calls = [
        ("len (cons n l)", "len l"),
        ("half (suc (suc n))", "half n"),
        ("ev (suc n)", "od n"),
        ("size (vcons v)", "size v"),
        ("skip (cons zero (cons (suc n) l))", "skip l"),
        ("shut (suc n)", "shut n"),
        ("out (suc n)", "out n"),
        ("len (cons n l) + n", "(len l + n)"),
    ];
    for (i, (call, left)) in calls.iter().enumerate() {
        src += &format!(
            "  at{i} : suc ({left}) ≡ k → {call} ≡ zero\n  unfolding shut\n  at{i} h = rw e h\n"
        );
    }
    src += "  folded : (a : ℕ) → ((x y : ℕ) → x + y ≡ y + x) → a ≡ k → suc n + a ≡ k + suc n\n  folded a comm p = rw (p, comm)\n";
    src += "  no_inside : len (cons n l) ≡ suc n\n  no_inside = rw e ?\n  no_shut : shut n ≡ k → shut (suc n) ≡ suc k\n  no_shut h = rw h\n";
    with(&src, |c| {
        for d in &c.decls {
            let refused = d.name.starts_with("no_");
            assert_eq!(d.status.is_rejected(), refused, "{}", d.name);
        }
    });
}

/// A part that names the term's variable by another field alone is not opened.
#[test]
fn another_field_of_the_variable_is_passed_by() {
    let many = (0..40).fold("zero".to_string(), |n, _| format!("(suc {n})"));
    let src = format!(
        "{PRE}
abbrev spin : ℕ → ℕ → ℕ
spin a zero = a
spin a (suc n) = spin (spin a n) n

mod _ (Q : ℕ → ℕ → Type 0) (c d : ℕ × ℕ × ℕ) where
  aside : c.0 ≡ zero → Q zero (spin c.1 {many}) → Q c.0 (spin c.1 {many})
  aside e q = rw e q
  whole : c ≡ d → Q d.2 d.1 → Q c.2 c.1
  whole e q = rw e q
  by_a_type : (R : (ℕ → ℕ) → Type 0) (r : (n : ℕ) × (n ≡ zero)) → r.0 ≡ c.0 → R (λ u. c.0) → R (let p = r.1 in λ u. p 0)
  by_a_type R r e q = rw e q
"
    );
    with(&src, |c| {
        for name in ["aside", "whole", "by_a_type"] {
            admitted(c, name);
        }
    });
}

/// A stuck call that takes a dependent pair whole is opened. Where a rewrite of the calls as written would leave another goal, a note names `simp`.
#[test]
fn a_call_around_a_dependent_pair_is_opened_and_simp_is_named() {
    let src = format!(
        "{PRE}
axiom test : ℕ → ℕ
axiom D : ℕ → Type 0

abbrev pick : (n : ℕ) × D n → ℕ → ℕ
pick r zero = r.0
pick r (suc m) = zero

abbrev clamp : ℕ → ℕ → ℕ
clamp zero m = m
clamp (suc n) m = elim (test m) [ zero ↦ suc n | suc _ ↦ n ]

abbrev fold : (e : ℕ) × D e → ℕ → ℕ
fold r n = elim (test n) [ zero ↦ r.0 | suc j ↦ j ]

mod _ (Q : ℕ → ℕ → Type 0) (r : (n : ℕ) × D n) (n m k : ℕ) where
  opened : r.0 ≡ k → Q (elim m as (λ _. ℕ) [ zero ↦ k | suc _ ↦ zero ]) n → Q (pick r m) n
  opened e q = rw e q
  taken_apart : suc n ≡ k → clamp (suc n) m ≡ clamp k m
  taken_apart e = rw e
  one_is_left : (R : (n : ℕ) → D n → ℕ → ℕ → Type 0) → r.0 ≡ k → R r.0 r.1 (fold r (suc n)) k → R r.0 r.1 (fold r (suc n)) r.0
  one_is_left R e q = rw e q
"
    );
    with(&src, |c| {
        admitted(c, "opened");
        for name in ["taken_apart", "one_is_left"] {
            let it = c.decls.iter().find(|d| d.name == name).expect("declared");
            let told = |(_, note): &(_, String)| note.contains("`simp` with the same list");
            assert!(
                it.status.is_rejected() && it.notes.iter().any(told),
                "{name}"
            );
        }
    });
}

/// Where the motive with every occurrence is ill typed, those that typing ties to the endpoint are left, and no others.
#[test]
fn the_occurrences_that_typing_ties_to_the_endpoint_are_left() {
    let more = "axiom D : ℕ → Type 0\naxiom mk : (n : ℕ) → D n\naxiom Q : (n : ℕ) → D n → ℕ → Type 0\naxiom Lt : ℕ → ℕ → Type 0\n\
                axiom P : ℕ → ℕ → ℕ → Type 0\naxiom at : (n : ℕ) → P n n n → ℕ\naxiom all : (a b c : ℕ) → P a b c\n\n\
                abbrev W : ℕ → Type 0\nW n = D n\n\nabbrev Le : ℕ → ℕ → Type 0\nLe a b = Lt a (suc b)\n\nabbrev first : ℕ → ℕ → ℕ\nfirst a b = a\n\n\
                axiom via : (n : ℕ) → W n → ℕ\naxiom get : (n i : ℕ) → Le i n → ℕ\naxiom two : (n m : ℕ) → D (first n m) → ℕ\n\
                axiom R : (a b : ℕ) → a ≡ b → Type 0\naxiom many : (n : ℕ) → D n → ℕ\n";
    // (what is left, and the goal: `k` stands for `n` wherever it can)
    for left in [
        "Q n d k",
        "Q n d k × Q k (mk k) k",
        "Q k (mk k) k × Q n d k",
        "Q n d (via k (mk k))",
        "((i : ℕ) (l : Le i k) → Q n d (get k i l))",
        "two n k d ≡ k",
        "Q n d (at k (all k k k))",
        "(at n p ≡ k) × Q k (mk k) (via n d)",
        "many (n + (n + (n + (n + (n + (n + (n + (n + (n + n))))))))) m ≡ k",
        "Q n d k × Q (k + (k + (k + (k + k)))) (mk (k + (k + (k + (k + k))))) k",
        "Q n d k × R k k refl",
        "Q n d k × R k k (λ _. k)",
    ] {
        let goal = left.replace(" k", " n").replace("(k ", "(n ");
        let ten = "D (n + (n + (n + (n + (n + (n + (n + (n + (n + n)))))))))";
        let signature = format!("(n k : ℕ) (d : D n) (p : P n n n) (m : {ten})");
        let src = format!(
            "{PRE}\n{more}
it : {signature} → n ≡ k → {left} → {goal}\nit n k d p m e h = rw e h\n
back : {signature} → k ≡ n → {left} → {goal}\nback n k d p m e h = rw (← e) h\n
in_hand : {signature} → n ≡ k → {goal} → {left}\nin_hand n k d p m e h = rw e at h\n"
        );
        with(&src, move |c| {
            for name in ["it", "back", "in_hand"] {
                admitted(c, name);
            }
            let it = c.decls.iter().find(|d| d.name == "it").expect("it");
            // (each `n` among the arguments stays)
            let stay = left
                .split([' ', '(', ')'])
                .filter(|word| *word == "n")
                .count();
            let told = format!("left {stay} of the");
            let notes = &it.notes;
            assert!(
                matches!(&notes[..], [(_, note)] if note.contains(&told)),
                "{left}: {notes:?}"
            );
        });
    }
    let src = format!(
        "{PRE}\n{more}\nit : (n k : ℕ) (d d' : D n) → n ≡ k → Q n d zero × Q n d' zero\nit n k d d' e = rw e ?\n"
    );
    with(&src, |c| {
        let (_, kind, said) = verdict(c, "it");
        assert_eq!(kind, Some(EK::RewriteMotiveIllTyped), "{said}");
    });
}

/// A dependent occurrence: `v : T (n + zero)` in the context and the goal `Q (n + zero) v`; abstracting
/// `n + zero` gives `λ x. Q x v`, ill-typed at `v` — refused showing the motive; the remedy the message
/// names (generalize `v` into the goal) is accepted.
#[test]
fn a_dependent_occurrence_gives_an_ill_typed_motive_and_the_remedy_works() {
    let src = format!("{PRE}
abbrev dep : (T : ℕ → Type 0) (Q : (m : ℕ) → T m → Type 0) (n : ℕ) (e : n + zero ≡ n) (v : T (n + zero)) → ((w : T n) → Q n w) → Q (n + zero) v
dep T Q n e v q = rw e (q (subst T e v))

abbrev remedy : (T : ℕ → Type 0) (Q : (m : ℕ) → T m → Type 0) (n : ℕ) (e : n + zero ≡ n) (v : T (n + zero)) → ((w : T n) → Q n w) → Q (n + zero) v
remedy T Q n e v q = let r : (w : T (n + zero)) → Q (n + zero) w = rw e q in r v

infix 4 ◌≈◌
◌≈◌ : {{A : Type 0}} → A → A → Type 0
a ≈ b = ℕ

abbrev under-an-implicit : (T : Type 0 → Type 0) (Q : (m : ℕ) → T (m ≈ m) → Type 0) (n : ℕ) (e : n + zero ≡ n) (v : T ((n + zero) ≈ (n + zero))) (w : T (n ≈ n)) → Q n w → Q (n + zero) v
under-an-implicit T Q n e v w q = rw e q
");
    with(&src, |c| {
        let (s, k, m) = verdict(c, "dep");
        assert_eq!(s, Status::Rejected);
        assert_eq!(k, Some(EK::RewriteMotiveIllTyped), "{m}");
        assert!(
            m.contains("with its variable `x` in place") && m.contains("`Q x v`"),
            "{m}"
        );
        // the kernel's complaint: its terms write the module's items as the motive beside them does,
        // and they are terms in the message's parts too. (Nothing is left out of a term that failed its check;
        // the operator form of `n + 0` leaves nothing out, so it stays.)
        assert!(
            m.contains("`v` has type `T (n + 0)` but is expected to have type `T x`"),
            "{m}"
        );
        // That complaint and the advice come first, and the occurrences and the motive last: they can be long, and a long
        // message is cut at its end.
        let at = |part: &str| m.find(part).unwrap_or_else(|| panic!("no {part}: {m}"));
        assert!(
            at("is expected to have type") < at("write the motive yourself"),
            "{m}"
        );
        assert!(
            at("write the motive yourself")
                < at("The motive, with its variable `x` in place of the 1 occurrence"),
            "{m}"
        );
        assert!(m.ends_with(": `Q x v`"), "{m}");
        let e = &c.decls.iter().find(|d| d.name == "dep").unwrap().errors[0];
        let terms = (e.message.found().iter()).filter_map(|part| match part {
            crate::message::Part::Term(term) => Some(crate::message::antt_syntax::term(term)),
            _ => None,
        });
        let terms: Vec<String> = terms.collect();
        // an operator of which an implicit argument is left out elsewhere is prefix here, with the argument written
        let (_, k, m) = verdict(c, "under-an-implicit");
        assert_eq!(k, Some(EK::RewriteMotiveIllTyped), "{m}");
        assert!(
            m.contains("`v` has type `T (◌≈◌ {A = ℕ} (n + 0) (n + 0))`"),
            "{m}"
        );
        for shown in ["v", "T (n + 0)", "T x"] {
            assert!(terms.iter().any(|t| t == shown), "{shown}: {terms:?}");
        }
        admitted(c, "remedy");
    });
}

/// A pretype goal — a function out of `𝔽`, met through a typed `let` — is refused: a coercion
/// needs a Kan type. (A cubical subtype goal is not refused this way, §4.4.)
#[test]
fn a_pretype_goal_is_refused() {
    let src = format!(
        "{PRE}
abbrev intoPre : (n m : ℕ) (e : n ≡ m) → ℕ
intoPre n m e = let q : (φ : 𝔽) → ℕ = rw e (λ φ. m) in n
"
    );
    with(&src, |c| {
        let (s, k, m) = verdict(c, "intoPre");
        assert_eq!(s, Status::Rejected);
        assert_eq!(k, Some(EK::RewriteIntoPretype), "{m}");
        let e = &c.decls.iter().find(|d| d.name == "intoPre").unwrap().errors[0];
        let goal = e.expected().expect("the goal");
        assert!(
            m.contains(&format!("the goal `{goal}` is a pretype")),
            "{m}"
        );
        assert_eq!(e.actual(), None);
    });
}

/// A type of paths whose own type names the motive's variable is shown as `Path`: the operator could only stand in front.
#[test]
fn a_motive_over_paths_of_paths_is_shown_with_path() {
    let src = format!(
        "{PRE}
abbrev nest : (p : (x : ℕ) → x ≡ x) (n m : ℕ) → n ≡ m → p m ≡ p m → p n ≡ p n
nest p n m e h = rw e h
"
    );
    with_info(&src, |c| {
        let shown = |it: &str| c.info.iter().any(|i| i.ty.contains(it));
        assert!(
            shown("motive `λ x. Path (Path ℕ x x) (p x) (p x)`") && !shown("{_}"),
            "{:?}",
            c.info.iter().map(|i| &i.ty).collect::<Vec<_>>()
        );
    });
}

/// The motive shown for the `+-comm` step: `suc k + n`, on the way to the occurrence, is shown as what it computed to,
/// `suc (k + n)`. `◌≡◌`, which only stands for the path type, was opened for the search and stays open, and is printed by its name.
/// `n + suc k`, where nothing was found, is as written.
#[test]
fn the_motive_shows_what_computed_on_the_way_to_an_occurrence() {
    let src = format!(
        "{PRE}
abbrev +-comm : (m n : ℕ) → m + n ≡ n + m
+-comm zero n = sym (+-zero n)
+-comm (suc k) n = rw (+-comm k n) (sym (+-suc n k))
"
    );
    with_info(&src, |c| {
        admitted(c, "+-comm");
        let note = c
            .info
            .iter()
            .find(|i| i.ty.starts_with("`rw`: motive"))
            .unwrap_or_else(|| {
                panic!(
                    "no rw info among {:?}",
                    c.info.iter().map(|i| &i.ty).collect::<Vec<_>>()
                )
            });
        assert!(
            note.ty.contains("motive `λ x. suc x ≡ n + suc k`"),
            "{}",
            note.ty
        );
        assert!(note.ty.contains("1 occurrence: (1) the goal › face 1 of the path type › argument 1 of `suc`, after unfolding `◌≡◌`, `◌+◌`"), "{}", note.ty);
    });
}

/// The path to an occurrence begins with what was rewritten: for `rw e at h`, the type of `h`. In the hover, and in the refusal for
/// an ill-typed motive.
#[test]
fn an_occurrences_path_begins_with_what_was_rewritten() {
    let src = format!(
        "{PRE}
abbrev inHand : (P : ℕ → Type 0) (k : ℕ) → P (k + zero) → P k
inHand P k h = rw (+-zero k) at h
abbrev illTyped : (T : ℕ → Type 0) (Q : (m : ℕ) → T m → Type 0) (n : ℕ) (v : T (n + zero)) → Q (n + zero) v → ℕ
illTyped T Q n v h = let r = rw (+-zero n) at h in zero
"
    );
    with_info(&src, |c| {
        admitted(c, "inHand");
        let hovers: Vec<&str> = c.info.iter().map(|i| i.ty.as_str()).collect();
        assert!(
            (hovers.iter())
                .any(|h| h.contains("1 occurrence: (1) the hypothesis's type › argument 1 of `P`")),
            "{hovers:?}"
        );
        let (s, k, m) = verdict(c, "illTyped");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteMotiveIllTyped)),
            "{m}"
        );
        assert!(m.contains("[(1) the hypothesis's type › "), "{m}");
        assert!(!m.contains("the goal ›"), "{m}");
    });
}

/// What `rw` found is shown at the tactic's name as the call writes it, whatever that name is.
#[test]
fn what_rw_found_is_shown_at_the_name_as_written() {
    for (header, name) in [
        ("", "rw"),
        ("", "Prim.rw"),
        ("from Prim use rw as rewrite\n", "rewrite"),
    ] {
        let src = format!(
            "{header}{PRE}
abbrev t : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k
t f k = {name} (+-zero k) refl
"
        );
        let (text, name) = (src.clone(), name.to_string());
        with_info(&src, move |c| {
            admitted(c, "t");
            let note = (c.info.iter())
                .find(|i| i.ty.starts_with("`rw`: motive"))
                .expect("what rw found");
            let at = note.span.start as usize..note.span.end as usize;
            assert_eq!(&text[at], name);
        });
    }
}

/// `W` uses its argument twice. A tower of thirty costs little, with an editor listening too.
#[test]
fn what_stands_at_two_places_of_the_motive_is_built_once() {
    let src = format!(
        "{PRE}
data T : Type 0 where
  leaf : T
  node : T → T → T

abbrev W : T → T
W x = node x x

abbrev tower : (P : T → Type 0) (a b : T) → a ≡ b → P (W (W (W a)))
tower P a b e = rw e ?

abbrev tall : (P : T → Type 0) (a b : T) → a ≡ b → P ({0}b{1}) → P ({0}a{1})
tall P a b e h = rw e h
",
        "W (".repeat(30),
        ")".repeat(30)
    );
    with_info(&src, |c| {
        let note = (c.info.iter())
            .find(|i| i.ty.starts_with("`rw`: motive"))
            .expect("rw info");
        assert!(
            note.ty.contains(
                "motive `λ x. P (node (node (node x x) (node x x)) (node (node x x) (node x x)))`"
            ),
            "{}",
            note.ty
        );
        let d = c
            .decls
            .iter()
            .find(|d| d.name == "tower")
            .expect("reported");
        assert_eq!(
            d.goals[0].goal.as_ref().expect("a goal").glued,
            "P (node (node (node b b) (node b b)) (node (node b b) (node b b)))"
        );
        admitted(c, "tall");
        let steps = c.decls.last().expect("tall").steps;
        assert!(steps.elaboration + steps.kernel < 50_000, "{steps:?}");
    });
}

/// With those `let`s, N calls of `W`, nested in one another, cost some 140 steps each. Without them each of these six meets the limit.
/// They are no fixture: the reference checker would take 2^N steps on such a tower, with the `let`s too.
#[test]
fn a_tower_of_calls_that_use_their_argument_twice_costs_what_it_is_tall() {
    let tower = |n: usize, x: &str| format!("{}{x}{}", "(W ".repeat(n), ")".repeat(n));
    let mut src = format!(
        "{PRE}
data T : Type 0 where
  leaf : T
  node : T → T → T

abbrev W : T → T
W x = node x x
"
    );
    for n in [20, 30] {
        let (a, b) = (tower(n, "a"), tower(n, "b"));
        src.push_str(&format!(
            "
abbrev by-rw-{n} : (P : T → Type 0) (a b : T) → a ≡ b → P {b} → P {a}
by-rw-{n} P a b e h = rw e h

abbrev by-simp-{n} : (P : T → Type 0) (a b : T) → a ≡ b → P {b} → P {a}
by-simp-{n} P a b e h = simp e h

abbrev by-rw-at-{n} : (P : T → Type 0) (a b : T) → a ≡ b → P {a} → P {b}
by-rw-at-{n} P a b e h = rw e at h
"
        ));
    }
    let c = antt_terms::with_large_stack(move |_| {
        check_file_with(
            &src,
            CheckOptions::under(
                antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED)
                    .with_max_steps(100_000),
            ),
        )
    });
    for n in [20, 30] {
        for form in ["rw", "simp", "rw-at"] {
            admitted(&c, &format!("by-{form}-{n}"));
        }
    }
}

/// A tower in which a part stands inside another and beside it, and a chain of equations between calls that use their argument three times,
/// stay within the step limit.
#[test]
fn what_a_rewrite_leaves_is_read_as_shared_as_it_is() {
    let mut src = format!(
        "{PRE}
data T : Type 0 where
  leaf : T
  sep : T → T → T

abbrev z0 : T → T
z0 x = x

abbrev y0 : T → T → T
y0 b x = b

record St : Type 0 where
  a : ℕ
  c : ℕ

abbrev pick : ℕ → ℕ → ℕ → ℕ
pick zero x _ = x
pick (suc _) _ y = y

abbrev step : St → ℕ → St
step s k = record {{ a = pick (s.a + s.c) (k + s.a) s.a; c = s.c }}
"
    );
    for k in 0..24 {
        let n = k + 1;
        src.push_str(&format!(
            "
abbrev z{n} : T → T
z{n} x = sep (z{k} x) (z{k} x)

abbrev y{n} : T → T → T
y{n} b x = sep (y{k} b x) (z{k} x)
"
        ));
    }
    let each = |f: &dyn Fn(usize) -> String, between: &str| {
        (1..=16).map(f).collect::<Vec<_>>().join(between)
    };
    let binders = each(&|n| format!("s{n}"), " ");
    let equations = each(&|n| format!("s{n} ≡ step s{} k", n - 1), " → ");
    let names = each(&|n| format!("h{n}"), " ");
    let nest = format!("{}s0{}", "step (".repeat(16), ") k".repeat(16));
    let tower = |from: &str, to: &str| {
        format!(
            "(P : T → Type 0) (a b c : T) → a ≡ c → P (sep (y24 b {from}) (z24 {from})) → P (sep (y24 b {to}) (z24 {to}))"
        )
    };
    let chain = format!("(s0 {binders} : St) (k : ℕ) → {equations} → s16 ≡ {nest}");
    let last_first = |between: &str| each(&|n| format!("h{}", 17 - n), between);
    let calls = [
        ("tower-rw", tower("c", "a"), "rw e h".to_string()),
        ("tower-simp", tower("c", "a"), "simp e h".to_string()),
        ("tower-rw-at", tower("a", "c"), "rw e at h".to_string()),
        (
            "chain-rw",
            chain.clone(),
            format!("rw ({})", last_first(", ")),
        ),
        (
            "chain-simp",
            chain.clone(),
            format!("simp ({})", last_first(", ")),
        ),
        (
            "chain-nested",
            chain.clone(),
            format!("rw {} (refl{}", last_first(" (simp "), ")".repeat(16)),
        ),
    ];
    for (name, ty, call) in &calls {
        let left = match name.starts_with("tower") {
            true => "P a b c e h".to_string(),
            false => format!("s0 {binders} k {names}"),
        };
        src.push_str(&format!("\n{name} : {ty}\n{name} {left} = {call}\n"));
    }
    let c = antt_terms::with_large_stack(move |_| {
        check_file_with(
            &src,
            CheckOptions::under(
                antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED)
                    .with_max_steps(2_000_000),
            ),
        )
    });
    for (name, ..) in &calls {
        admitted(&c, name);
    }
}

/// `h a` stands at two places. It has type `F a` in the goal, and the rebuilt `h x` has type `F x`.
#[test]
fn a_term_at_two_places_is_rewritten_though_its_type_moves() {
    let src = format!(
        "{PRE}
abbrev Dup : (F : ℕ → Type 0) (G : (k : ℕ) → F k → F k → Type 0) (k : ℕ) → F k → Type 0
Dup F G k y = G k y y

abbrev by-rw : (F : ℕ → Type 0) (h : (k : ℕ) → F k) (G : (k : ℕ) → F k → F k → Type 0) (a b : ℕ) → a ≡ b → Dup F G b (h b) → Dup F G a (h a)
by-rw F h G a b e g = rw e g

abbrev by-simp : (F : ℕ → Type 0) (h : (k : ℕ) → F k) (G : (k : ℕ) → F k → F k → Type 0) (a b : ℕ) → a ≡ b → Dup F G b (h b) → Dup F G a (h a)
by-simp F h G a b e g = simp e g
"
    );
    with(&src, |c| {
        admitted(c, "by-rw");
        admitted(c, "by-simp");
    });
}

/// The text of `fixtures/surface/accept/core/RwLeavesOpenWhatItOpened.antt`. With `uses nothing x` for a call the motive would be ill
/// typed: the call's type turns on `n`, and its place's on `m`, which is rewritten. The call is on the way to a rewritten place, so it
/// stays open, and the pair has the type that the place wants. `plain`, where the call as written would do no harm, is left open too.
#[test]
fn a_call_left_open_takes_the_type_that_its_place_wants() {
    let src = format!(
        "{PRE}
data 𝔹 : Type 0 where
  ff : 𝔹
  tt : 𝔹

data Maybe (A : Type 0) : Type 0 where
  nothing : Maybe A
  just : A → Maybe A

abbrev size : {{A : Type 0}} → Maybe A → ℕ
size nothing = zero
size (just _) = suc zero

abbrev G : Maybe ℕ → Type 0
G n = Maybe ℕ × (Maybe 𝔹 × Maybe (size n ≡ zero))

abbrev uses : (n : Maybe ℕ) → Maybe 𝔹 → G n
uses n b = (n , (b , nothing))

abbrev by-rw : (Q : (m : Maybe 𝔹) → Maybe ℕ × (Maybe 𝔹 × Maybe (size m ≡ zero)) → Type 0) (y : Maybe 𝔹) → nothing ≡ y → Q nothing (uses nothing nothing)
by-rw Q y e = rw e ?

abbrev by-simp : (Q : (m : Maybe 𝔹) → Maybe ℕ × (Maybe 𝔹 × Maybe (size m ≡ zero)) → Type 0) (y : Maybe 𝔹) → nothing ≡ y → Q nothing (uses nothing nothing)
by-simp Q y e = simp e ?

abbrev plain : (R : G nothing → Type 0) (y : Maybe 𝔹) → nothing ≡ y → R (uses nothing nothing)
plain R y e = rw e ?
"
    );
    with(&src, |c| {
        let left = |name: &str| {
            let d = c.decls.iter().find(|d| d.name == name).expect("reported");
            assert!(d.errors.is_empty(), "{name}: {:?}", d.errors);
            d.goals[0].goal.as_ref().expect("a goal").glued.clone()
        };
        let open = "Q y (nothing, (y, nothing))";
        assert_eq!(left("by-rw"), open);
        assert_eq!(left("by-simp"), open);
        assert_eq!(left("plain"), "R (nothing, (y, nothing))");
    });
}

/// One value at two types (`fixtures/surface/accept/core/RwAndSimpTellOneValueAtTwoTypesApart.antt` says how that comes about), as
/// the two arguments of a call that is opened for the search. Only the one at the endpoint's type is rewritten.
#[test]
fn of_two_arguments_that_are_one_value_at_two_types_one_is_rewritten() {
    let src = format!(
        "{PRE}
data Maybe (A : Type 0) : Type 0 where
  nothing : Maybe A
  just : A → Maybe A

data Both (A B : Type 0) : Type 0 where
  both : Maybe A → Maybe B → Both A B

abbrev two : (A B : Type 0) → Maybe A → Maybe B → Both A B
two A B x y = both x y

abbrev dup : (A B : Type 0) (p : A ≡ B) → Maybe A → Both A B
dup A B p x = two A B x (coe 0 1 (i. Maybe (p i)) x)

abbrev first : (A B : Type 0) (p : A ≡ B) (Q : Both A B → Type 0) (m : Maybe A) → nothing ≡ m → Q (dup A B p nothing)
first A B p Q m e = rw e ?

abbrev second : (A B : Type 0) (p : A ≡ B) (Q : Both A B → Type 0) (m : Maybe B) → nothing ≡ m → Q (dup A B p nothing)
second A B p Q m e = rw e ?
"
    );
    with(&src, |c| {
        let left = |name: &str| {
            let d = c.decls.iter().find(|d| d.name == name).expect("reported");
            assert!(d.errors.is_empty(), "{:?}", d.errors);
            d.goals[0].goal.as_ref().expect("a goal").glued.clone()
        };
        assert_eq!(left("first"), "Q (both m nothing)");
        assert_eq!(left("second"), "Q (both nothing m)");
    });
}

/// A call that only stands for something is opened for the search, and on the way to a rewritten place it stays open in what
/// `rw` and `simp` leave, `◌≡◌` too, which is printed `Path`. It makes no difference whether the occurrence lies in
/// an argument or is made by the definition's own text, nor whether the definition drops an argument.
#[test]
fn a_call_on_the_way_to_an_occurrence_stays_open() {
    let src = format!(
        "{PRE}
abbrev Le : ℕ → ℕ → Type 0
Le m n = (k : ℕ) → k + m ≡ n → ℕ

abbrev by-rw : (f : ℕ → ℕ) (k n : ℕ) → k + n ≡ n + k → Le (f (k + n)) (f zero)
by-rw f k n e = rw e ?

abbrev by-simp : (f : ℕ → ℕ) (k : ℕ) → Le (f (k + zero)) (f zero)
by-simp f k = simp +-zero ?

abbrev Own : ℕ → Type 0
Own m = (f : ℕ → ℕ) → f (m + zero) ≡ f m

abbrev stays : (m : ℕ) → Own m
stays m = rw (+-zero m) ?

abbrev Own2 : ℕ → ℕ → Type 0
Own2 a b = (f : ℕ → ℕ) → f (b + zero) ≡ f a

abbrev stays2 : (m : ℕ) → Own2 (m + zero) m
stays2 m = rw (+-zero m) ?

abbrev Drop : ℕ → ℕ → ℕ
Drop a b = suc a

abbrev dropped : (Q : ℕ → Type 0) (k n : ℕ) → k + n ≡ n + k → Q (Drop (k + n) zero)
dropped Q k n e = rw e ?

abbrev Applies : (ℕ → ℕ) → ℕ → Type 0
Applies g a = g a ≡ a

abbrev applied : (g : ℕ → ℕ) (k n : ℕ) → k + n ≡ n + k → Applies g (k + n)
applied g k n e = rw e ?

abbrev Same : ℕ → ℕ
Same x = x

abbrev same : (Q f : ℕ → ℕ) (k n : ℕ) → k + n ≡ n + k → Q (Same (f (k + n))) ≡ zero
same Q f k n e = rw e ?

record Mon : Type 0 where
  op : ℕ → ℕ

abbrev Wrap : (P : ℕ → ℕ → Type 0) (H : (ℕ → ℕ) → ℕ) (f : ℕ → ℕ) → ℕ → Type 0
Wrap P H f n = P (H f) n

abbrev awaited : (P : ℕ → ℕ → Type 0) (H : (ℕ → ℕ) → ℕ) (M : Mon) (k : ℕ) → Wrap P H M.op (k + zero)
awaited P H M k = rw (+-zero k) ?
"
    );
    with(&src, |c| {
        let left = |name: &str| {
            let d = c.decls.iter().find(|d| d.name == name).expect("reported");
            assert!(d.errors.is_empty(), "{:?}", d.errors);
            d.goals[0].goal.as_ref().expect("a goal").glued.clone()
        };
        assert_eq!(left("by-rw"), "(k' : ℕ) → k' + f (n + k) ≡ f 0 → ℕ");
        assert_eq!(left("by-simp"), "(k' : ℕ) → k' + f k ≡ f 0 → ℕ");
        assert_eq!(left("stays"), "(f : ℕ → ℕ) → f m ≡ f m");
        assert_eq!(left("stays2"), "(f : ℕ → ℕ) → f m ≡ f m");
        assert_eq!(left("dropped"), "Q (suc (n + k))");
        assert_eq!(left("applied"), "g (n + k) ≡ n + k");
        assert_eq!(left("same"), "Q (f (n + k)) ≡ 0");
        assert_eq!(left("awaited"), "P (H M.op) k");
    });
}

/// `shared` and `written` convert: the one shares `M.op` by a `let`, the other writes it twice. They are left alike, since what is
/// left does not go by which values are shared.
/// `Hold` and `Hold'` drop `f`.
#[test]
fn two_spellings_of_one_goal_are_left_alike() {
    let src = format!(
        "{PRE}
record Mon : Type 0 where
  op : ℕ → ℕ

abbrev Hold : (P : ℕ → ℕ → ℕ → Type 0) (H : ℕ → ℕ) (K : (a : ℕ) × ℕ → ℕ) (f : ℕ → ℕ) (g : (a : ℕ) × ℕ) (n : ℕ) → Type 0
Hold P H K f g n = P (K g) (H g.0) n

abbrev Hold' : (P : ℕ → ℕ → ℕ → Type 0) (H : ℕ → ℕ) (K : (a : ℕ) × ℕ → ℕ) (f : ℕ → ℕ) (g : (a : ℕ) × ℕ) (n : ℕ) → Type 0
Hold' P H K f g n = P (H g.0) (K g) n

abbrev shared : (P : ℕ → ℕ → ℕ → Type 0) (H : ℕ → ℕ) (K : (a : ℕ) × ℕ → ℕ) (G : (ℕ → ℕ) → ℕ) (M : Mon) (k : ℕ)
   → let fo : ℕ → ℕ = M.op in Hold P H K fo (G fo , zero) (k + zero)
shared P H K G M k = rw (+-zero k) ?

abbrev written : (P : ℕ → ℕ → ℕ → Type 0) (H : ℕ → ℕ) (K : (a : ℕ) × ℕ → ℕ) (G : (ℕ → ℕ) → ℕ) (M : Mon) (k : ℕ)
   → Hold P H K M.op (G M.op , zero) (k + zero)
written P H K G M k = rw (+-zero k) ?

abbrev swapped : (P : ℕ → ℕ → ℕ → Type 0) (H : ℕ → ℕ) (K : (a : ℕ) × ℕ → ℕ) (G : (ℕ → ℕ) → ℕ) (M : Mon) (k : ℕ)
   → let fo : ℕ → ℕ = M.op in Hold' P H K fo (G fo , zero) (k + zero)
swapped P H K G M k = rw (+-zero k) ?
"
    );
    with(&src, |c| {
        let left = |name: &str| {
            let d = c.decls.iter().find(|d| d.name == name).expect("reported");
            assert!(d.errors.is_empty(), "{:?}", d.errors);
            d.goals[0].goal.as_ref().expect("a goal").glued.clone()
        };
        assert_eq!(left("shared"), "P (K (G M.op, 0)) (H (G M.op)) k");
        assert_eq!(left("written"), left("shared"));
        assert_eq!(left("swapped"), "P (H (G M.op)) (K (G M.op, 0)) k");
    });
}

/// Definitions are opened down to a stuck call whose arguments hold the term: `quadruple n` is `double (double n)`. What was opened stays open.
#[test]
fn definitions_are_opened_down_to_a_stuck_call() {
    let src = format!(
        "{PRE}
abbrev double : ℕ → ℕ
double n = n + n

abbrev quadruple : ℕ → ℕ
quadruple n = double (double n)

abbrev quad : (n m k : ℕ) → double n ≡ m → double m ≡ k → quadruple n ≡ k
quad n m k e h = rw e h
"
    );
    with_info(&src, |c| {
        admitted(c, "quad");
        let note = c
            .info
            .iter()
            .find(|i| i.ty.starts_with("`rw`: motive"))
            .expect("rw info");
        assert!(
            note.ty.contains("motive `λ x. double x ≡ k`"),
            "{}",
            note.ty
        );
    });
}

/// A call whose own elimination is stuck stays a call, of an opaque definition too where it unfolds: `double n` is shown as
/// `double x`. A list that names the definition opens the call even then.
#[test]
fn a_stuck_call_of_an_opaque_definition_stays_a_call_unless_the_list_names_it() {
    let motive = |list: &str| {
        let src = format!(
            "{PRE}
double : ℕ → ℕ
double zero = zero
double (suc n) = suc (suc (double n))

abbrev over : (T : ℕ → Type 0) (n m : ℕ) → n ≡ m → T (double m) → T (double n)
unfolding double
over T n m e h = rw {list} h
"
        );
        with_info(&src, |c| {
            admitted(c, "over");
            let note = (c.info.iter()).find(|i| i.ty.starts_with("`rw`: motive"));
            note.expect("rw info").ty.clone()
        })
    };
    let (kept, opened) = (motive("e"), motive("(double, e)"));
    assert!(kept.contains("T (double x)"), "{kept}");
    // (what the call has opened is shown as the call again, and the account tells)
    assert!(
        opened.contains("after unfolding `double`") && !kept.contains("unfolding"),
        "{opened}"
    );
}

/// A path-typed target: `e : p ≡ q` between paths rewrites the HEAD of the path application
/// `p i` in the goal's family, and the motive is accepted.
#[test]
fn a_path_application_head_is_rewritten_and_its_carried_boundary_recomputed() {
    let src = format!(
        "{PRE}
abbrev overPath : (T : ℕ → Type 0) (x y : ℕ) (p q : x ≡ y) → p ≡ q → (u : T x) (v : T y)
    → ((i : 𝕀) → T (q i) [ i = 0 ↦ u | i = 1 ↦ v ]) → (i : 𝕀) → T (p i) [ i = 0 ↦ u | i = 1 ↦ v ]
overPath T x y p q e u v h = rw e h
"
    );
    with(&src, |c| admitted(c, "overPath"));
}

/// η for Π: a function variable at a complete position is its η-expansion in the normal form;
/// rewriting it along a path of functions works.
#[test]
fn a_function_is_rewritten_along_a_path_of_functions() {
    let src = format!(
        "{PRE}
abbrev etaPi : (F : (ℕ → ℕ) → Type 0) (f g : ℕ → ℕ) → f ≡ g → F g → F f
etaPi F f g e r = rw e r
"
    );
    with(&src, |c| admitted(c, "etaPi"));
}

/// The note's "square" (§2 step 5): a goal with a system one of whose faces is a path OUT OF `a`
/// — `[ i = 0 ↦ p j | j = 0 ↦ a ]` with `p : a ≡ c`. The `j = 0` face is an occurrence, `p j` is not (it is
/// `a` only on the corner), and the abstracted system is incoherent: refused as an ill-typed motive.
#[test]
fn a_square_whose_other_face_leaves_the_endpoint_is_an_ill_typed_motive() {
    let src = format!(
        "{PRE}
abbrev square : (a b c : ℕ) (p : a ≡ c) (e : a ≡ b) → (i j : 𝕀) → ℕ [ i = 0 ↦ p j | j = 0 ↦ a ]
square a b c p e = rw e refl
"
    );
    with(&src, |c| {
        let (s, k, m) = verdict(c, "square");
        assert_eq!(s, Status::Rejected);
        assert_eq!(k, Some(EK::RewriteMotiveIllTyped), "{m}");
    });
}

/// Systems are searched on their MINIMAL clause cover (the note's Appendix A.2): a redundant
/// component `i = 0 ∧ j = 0 ↦ g y` — whose value the `i = 0` face already gives on the corner — is not
/// a position, so it holds no occurrence of `y`, and the rewrite elaborates exactly as for
/// the same goal written without it. The two goals are convertible; they behave alike.
#[test]
fn a_redundant_system_component_is_not_searched() {
    let src = format!(
        "{PRE}
abbrev P : ℕ → Type 0
P n = n ≡ n

abbrev plain : (g : ℕ → ℕ) (y y' m : ℕ) (p q : y ≡ y') (e : y ≡ m)
    → P m × ((i j : 𝕀) → ℕ [ i = 0 ↦ g (p j) | j = 0 ↦ g (q i) ])
    → P y × ((i j : 𝕀) → ℕ [ i = 0 ↦ g (p j) | j = 0 ↦ g (q i) ])
plain g y y' m p q e t = rw e t

abbrev padded : (g : ℕ → ℕ) (y y' m : ℕ) (p q : y ≡ y') (e : y ≡ m)
    → P m × ((i j : 𝕀) → ℕ [ i = 0 ↦ g (p j) | j = 0 ↦ g (q i) ])
    → P y × ((i j : 𝕀) → ℕ [ i = 0 ↦ g (p j) | j = 0 ↦ g (q i) | i = 0 ∧ j = 0 ↦ g y ])
padded g y y' m p q e t = rw e t
"
    );
    with(&src, |c| {
        admitted(c, "plain");
        admitted(c, "padded");
    });
}

/// A CLOSED target (the note's §3 "pays in full" case): `a₀` is `2`, `K m = m + a₀`, and the goal `K a₀ ≡ k`
/// computes to `4 ≡ k`, in which `2` occurs once, two `suc`s down — the first summand was consumed by
/// computation. So the motive is `λ x. suc (suc x) ≡ k` (with `◌≡◌` open, printed `Path`), and not `x + x ≡ k` or `K x ≡ k`,
/// which are stuck on `x` and other families.
#[test]
fn a_call_that_computes_on_the_target_is_not_left_standing() {
    let src = format!(
        "{PRE}
abbrev a₀ : ℕ
a₀ = suc (suc zero)

abbrev K : ℕ → ℕ
K m = m + a₀

abbrev foldNo : (b k : ℕ) → a₀ ≡ b → suc (suc b) ≡ k → K a₀ ≡ k
foldNo b k e h = rw e h
"
    );
    with_info(&src, |c| {
        admitted(c, "foldNo");
        let note = c
            .info
            .iter()
            .find(|i| i.ty.starts_with("`rw`: motive"))
            .expect("rw info");
        assert!(
            note.ty.contains("motive `λ x. suc (suc x) ≡ k`"),
            "{}",
            note.ty
        );
    });
}

/// A value holding an occurrence met at two context depths in one branch: `≡`'s type argument
/// `T a` stands under the path type's bound dimension and also as an argument of the application.
/// Both places are rewritten correctly.
#[test]
fn the_same_value_under_a_binder_and_outside_it_is_read_back_at_each_depth() {
    let src = format!(
        "{PRE}
abbrev atType : (T : ℕ → Type 0) (a b : ℕ) (e : a ≡ b) (g h : (k : ℕ) → T k) → g b ≡ h b → g a ≡ h a
atType T a b e g h t = rw e t

abbrev F : Type 0 → Type 0
F T = T → T

abbrev viaF : (P : ℕ → Type 0) (a b : ℕ) (e : a ≡ b) → F (P b) → F (P a)
viaF P a b e f = rw e f

abbrev direct : (P : ℕ → Type 0) (a b : ℕ) (e : a ≡ b) → (P b → P b) → P a → P a
direct P a b e f = rw e f
"
    );
    with(&src, |c| {
        admitted(c, "atType");
        admitted(c, "viaF");
        admitted(c, "direct");
    });
}

/// Occurrences are found up to judgmental equality, whatever variables a position spells: a subterm
/// of `a` at a unit record type is anything of that type (`g u` with `u : One` is `g (record {{}})`),
/// so the convertible goal `Q (g v)` is rewritten like `Q (g u)`; and the boundary a path
/// application carries may spell variables that normalize away.
#[test]
fn an_occurrence_is_found_whatever_variables_its_position_spells() {
    let src = format!(
        "{PRE}
record One : Type 0 where

abbrev unitKey : (g : One → ℕ) (u v : One) (Q : ℕ → Type 0) (b : ℕ) (e : g u ≡ b) → Q b → Q (g v)
unitKey g u v Q b e q = rw e q

abbrev const : ℕ → ℕ → ℕ
const a b = a

abbrev keyB : (y c : ℕ) (p : const zero y ≡ c) (Q : ℕ → Type 0) (d : ℕ) → ((i : 𝕀) → p i ≡ d) → Q d → (i : 𝕀) → Q (p i)
keyB y c p Q d e q = λ i. let pp : zero ≡ c = p in let r : Q (pp i) = rw (e i) q in r
"
    );
    with(&src, |c| {
        admitted(c, "unitKey");
        admitted(c, "keyB");
    });
}

/// Siblings of the occurrence that mention some or all of `a`'s variables without holding it are
/// left as they are: `f (k + n) (g k) (h k n)`.
#[test]
fn siblings_that_mention_the_variables_without_the_term_are_left_alone() {
    let src = format!(
        "{PRE}
abbrev sib : (f : ℕ → ℕ → ℕ → ℕ) (g : ℕ → ℕ) (h : ℕ → ℕ → ℕ) (k n m : ℕ) → k + n ≡ m
    → f m (g k) (h k n) ≡ zero → f (k + n) (g k) (h k n) ≡ zero
sib f g h k n m e t = rw e t
"
    );
    with(&src, |c| admitted(c, "sib"));
}

/// A face that restricts `a` itself: under the tube face `i = 0` the endpoint `p i` is `y`, so `y`
/// there is an occurrence.
#[test]
fn under_a_face_that_restricts_the_endpoint_its_restriction_is_an_occurrence() {
    let src = format!(
        "{PRE}
abbrev rekey : (y y' : ℕ) (p : y ≡ y') (g : ℕ → ℕ) (Q : ℕ → Type 0) (d : ℕ)
  → ((i : 𝕀) → p i ≡ d)
  → ((i : 𝕀) → Q (hcom 0 1 (g d) [ i = 0 ↦ j. g d | i = 1 ↦ j. g d ]))
  → (i : 𝕀) → Q (hcom 0 1 (g (p i)) [ i = 0 ↦ j. g y | i = 1 ↦ j. g y' ])
rekey y y' p g Q d e t = λ i. rw (e i) (t i)
"
    );
    with(&src, |c| admitted(c, "rekey"));
}

/// A solved metavariable in the goal (`p ∙ rw e q`, where `◌∙◌`'s middle point is decided by `p`): the
/// occurrence inside its solution is found, and the rewrite is admitted (the note's §2 step 3 promise that `p ∙ rw e t` works).
#[test]
fn an_occurrence_inside_a_solved_metavariable_is_found_and_the_ill_typed_fold_declined() {
    let src = format!(
        "{PRE}
infixr 30 ◌∙◌
abbrev ◌∙◌ {{ℓ}} : {{A : Type ℓ}} {{a b c : A}} → a ≡ b → b ≡ c → a ≡ c
◌∙◌ {{a = a}} p q = λ i. hcom 0 1 (p i) [ i = 0 ↦ _. a | i = 1 ↦ j. q j ]

abbrev argOk : (f : ℕ → ℕ) (a b c d : ℕ) (p : d ≡ f a) (e : a ≡ b) (q : f b ≡ c) → d ≡ c
argOk f a b c d p e q = p ∙ rw e q
"
    );
    with(&src, |c| admitted(c, "argOk"));
}

/// A call that only stands for something is opened: `K3 n p = suc n` with `p : n ≡ n`. (With the call shut the motive
/// would be `K3 x p`, ill-typed, since `p : a ≡ a`.)
#[test]
fn a_call_with_a_dependent_telescope_is_opened() {
    let src = format!(
        "{PRE}
abbrev K3 : (n : ℕ) → n ≡ n → ℕ
K3 n p = suc n

abbrev depFold : (a b : ℕ) (p : a ≡ a) (e : a ≡ b) → suc b ≡ zero → K3 a p ≡ zero
depFold a b p e t = rw e t
"
    );
    with(&src, |c| admitted(c, "depFold"));
}

/// A stuck coercion INSIDE the endpoint (`subst Q p u` as `a`): the rewrite goes through.
#[test]
fn a_stuck_transport_as_the_endpoint_is_rewritten() {
    let src = format!(
        "{PRE}
abbrev substTarget : (Q : ℕ → Type 0) (n m : ℕ) (p : n ≡ m) (u : Q n) (w : Q m) (R : Q m → Type 0) → subst Q p u ≡ w → R w → R (subst Q p u)
substTarget Q n m p u w R e r = rw e r

abbrev keyCoeP : (P : 𝕀 → Type 0) (v : P 0) (Q : P 1 → Type 0) (b : P 1) → coe 0 1 (i. P i) v ≡ b → Q b → Q (coe 0 1 (i. P i) v)
keyCoeP P v Q b e q = rw e q
"
    );
    with(&src, |c| {
        admitted(c, "substTarget");
        admitted(c, "keyCoeP");
    });
}

/// Under a diagonal face `a`'s dimension may be named by another variable; the verdict does not depend on binder order.
#[test]
fn under_a_diagonal_face_the_endpoint_is_restricted_whatever_the_representative() {
    let src = format!(
        "{PRE}
abbrev diag : (y z : ℕ) (p : y ≡ z) (g : ℕ → ℕ) (Q : ℕ → Type 0) (d : ℕ) → ((i : 𝕀) → p i ≡ d)
  → ((i j : 𝕀) → Q (hcom 0 1 (g d) [ i = j ↦ k. hcom 0 k (g d) [ j = 0 ↦ m. g d | j = 1 ↦ m. g d ] ]))
  → (i j : 𝕀) → Q (hcom 0 1 (g (p i)) [ i = j ↦ k. hcom 0 k (g (p i)) [ j = 0 ↦ m. g y | j = 1 ↦ m. g z ] ])
diag y z p g Q d e t = λ i j. rw (e i) (t i j)

abbrev diagB : (y z : ℕ) (p : y ≡ z) (g : ℕ → ℕ) (Q : ℕ → Type 0) (d : ℕ) → ((i : 𝕀) → p i ≡ d)
  → ((j i : 𝕀) → Q (hcom 0 1 (g d) [ j = i ↦ k. hcom 0 k (g d) [ j = 0 ↦ m. g d | j = 1 ↦ m. g d ] ]))
  → (j i : 𝕀) → Q (hcom 0 1 (g (p i)) [ j = i ↦ k. hcom 0 k (g (p i)) [ j = 0 ↦ m. g y | j = 1 ↦ m. g z ] ])
diagB y z p g Q d e t = λ j i. rw (e i) (t j i)
"
    );
    with(&src, |c| {
        admitted(c, "diag");
        admitted(c, "diagB");
    });
}

/// η is for FINDING projections that are occurrences. Where no projection is an occurrence the motive is η-short,
/// so a position whose record type is computed from the occurrence (`Vec A (suc n) = A × Vec A n`) is rewritten as `v x`,
/// which is well typed at the stuck `Vec A x`, and not as a pair of projections, which would not be. At a type with no positions
/// in η-long form (`U zero = One`) nothing beneath is an occurrence, for a term and for the record it equals alike:
/// both spellings are refused the same way.
#[test]
fn eta_finds_projections_but_builds_the_motive_eta_short() {
    let src = format!(
        "{PRE}
record One : Type 0 where

abbrev Vec : Type 0 → ℕ → Type 0
Vec A zero = One
Vec A (suc n) = A × Vec A n

abbrev vecEta : (A : Type 0) (Q : (n : ℕ) → Vec A n → Type 0) (v : (n : ℕ) → Vec A n) (n m : ℕ) → suc n ≡ m → Q m (v m) → Q (suc n) (v (suc n))
vecEta A Q v n m e q = rw e q

abbrev U : ℕ → Type 0
U zero = One
U (suc n) = ℕ

abbrev unitA : (Q : (n : ℕ) → U n → Type 0) (h : (n : ℕ) → U n) (b : ℕ) → zero ≡ b → Q b (h b) → Q zero (h zero)
unitA Q h b e q = rw e q

abbrev unitB : (Q : (n : ℕ) → U n → Type 0) (h : (n : ℕ) → U n) (b : ℕ) → zero ≡ b → Q b (h b) → Q zero (record {{}})
unitB Q h b e q = rw e q
"
    );
    with(&src, |c| {
        admitted(c, "vecEta");
        let (sa, ka, ma) = verdict(c, "unitA");
        let (sb, kb, mb) = verdict(c, "unitB");
        assert_eq!(sa, Status::Rejected, "{ma}");
        assert_eq!(sb, Status::Rejected, "{mb}");
        assert_eq!(ka, Some(EK::RewriteMotiveIllTyped), "{ma}");
        assert_eq!(kb, Some(EK::RewriteMotiveIllTyped), "{mb}");
    });
}

/// A call of a `where`-bound function is opened like a top-level one's.
#[test]
fn a_where_bound_function_is_opened() {
    let src = format!(
        "{PRE}
abbrev whereFold : (Q : ℕ → Type 0) (n m : ℕ) → n ≡ m → ((k : ℕ) → Q (suc (k + k))) → ℕ
whereFold Q n m e h = let r : Q (dbl n) = rw e (h m) in zero
  where
    dbl : ℕ → ℕ
    dbl k = suc (k + k)
"
    );
    with_info(&src, |c| {
        admitted(c, "whereFold");
        let note = c
            .info
            .iter()
            .find(|i| i.ty.starts_with("`rw`: motive"))
            .expect("rw info");
        assert!(
            note.ty.contains("motive `λ x. Q (suc (x + x))`"),
            "{}",
            note.ty
        );
    });
}

/// The same at a TYPE position: `K3T P n p = P n` with `p : n ≡ n`.
#[test]
fn a_call_with_a_dependent_telescope_at_a_type_position_is_opened() {
    let src = format!(
        "{PRE}
abbrev K3T : (P : ℕ → Type 0) (n : ℕ) → n ≡ n → Type 0
K3T P n p = P n

abbrev depFoldT : (P : ℕ → Type 0) (a b : ℕ) (p : a ≡ a) (e : a ≡ b) → P b → K3T P a p
depFoldT P a b p e t = rw e t
"
    );
    with(&src, |c| admitted(c, "depFoldT"));
}

/// A path constructor's PARAMETERS are its type's data, like a point constructor's (which carries
/// none): not positions. So rewriting a type `A` under which `sq a j` and `pt a` stand treats them alike.
#[test]
fn a_path_constructors_parameters_are_not_positions() {
    let src = format!(
        "{PRE}
data Q₀ (A : Type 0) : Type 0 where
  pt : A → Q₀ A
  sq : (a : A) → (i : 𝕀) → Q₀ A [ i = 0 ↦ pt a | i = 1 ↦ pt a ]

abbrev h6 : (A B : Type 0) (e : A ≡ B) (F : Type 0 → Q₀ A → Type 0) (a : A) → F B (pt a) → F A (pt a)
h6 A B e F a t = rw e t

abbrev h5 : (A B : Type 0) (e : A ≡ B) (F : Type 0 → Q₀ A → Type 0) (a : A) → ((j : 𝕀) → F B (sq a j) [ ]) → (j : 𝕀) → F A (sq a j) [ ]
h5 A B e F a t = rw e t
"
    );
    with(&src, |c| {
        admitted(c, "h6");
        admitted(c, "h5");
    });
}

const PATH_ONLY: &str = "\
infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
";

/// Restriction makes a term over OTHER variables an occurrence: under `i = 0` the endpoint `p i` is
/// `x`, and under `φ` a variable `s : A [ φ ↦ u ]` is `u *`. So a position is searched even when its
/// own free variables do not cover the endpoint's: the two spellings `[ i = 0 ↦ x ]` and `[ i = 0 ↦ p i ]` of one
/// partial element rewrite alike, and the `t` that keeps the occurrence is refused.
#[test]
fn beneath_a_face_a_term_over_other_variables_can_be_the_occurrence() {
    let src = format!(
        "{PATH_ONLY}
abbrev d-spec : (A : Type 0) (x y c : A) (p : x ≡ y) (R : A → Type 0)
   (e : (i : 𝕀) → p i ≡ c) (i : 𝕀) (P' : ([ i = 0 ] → A) → Type 0)
   → P' ([ i = 0 ↦ c ]) × R c
   → P' ([ i = 0 ↦ x ]) × R (p i)
d-spec A x y c p R e i P' t = rw (e i) t

abbrev d-miss : (A : Type 0) (x y c : A) (p : x ≡ y) (R : A → Type 0)
   (e : (i : 𝕀) → p i ≡ c) (i : 𝕀) (P' : ([ i = 0 ] → A) → Type 0)
   → P' ([ i = 0 ↦ x ]) × R c
   → P' ([ i = 0 ↦ x ]) × R (p i)
d-miss A x y c p R e i P' t = rw (e i) t

abbrev d-ctl : (A : Type 0) (x y c : A) (p : x ≡ y) (R : A → Type 0)
   (e : (i : 𝕀) → p i ≡ c) (i : 𝕀) (P' : ([ i = 0 ] → A) → Type 0)
   → P' ([ i = 0 ↦ c ]) × R c
   → P' ([ i = 0 ↦ p i ]) × R (p i)
d-ctl A x y c p R e i P' t = rw (e i) t

abbrev h-spec : (φ : 𝔽) (A : Type 0) (u : [ φ ] → A) (s : A [ φ ↦ u ]) (c : A)
   (P' : ([ φ ] → A) → Type 0) (R : A → Type 0)
   → ◌≡◌ {{A = A}} s c
   → P' ([ φ ↦ c ]) × R c
   → P' u × R s
h-spec φ A u s c P' R e t = rw e t

abbrev h-miss : (φ : 𝔽) (A : Type 0) (u : [ φ ] → A) (s : A [ φ ↦ u ]) (c : A)
   (P' : ([ φ ] → A) → Type 0) (R : A → Type 0)
   → ◌≡◌ {{A = A}} s c
   → P' u × R c
   → P' u × R s
h-miss φ A u s c P' R e t = rw e t
"
    );
    with(&src, |c| {
        admitted(c, "d-spec");
        admitted(c, "d-ctl");
        admitted(c, "h-spec");
        for n in ["d-miss", "h-miss"] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Rejected, "{n}: {m}");
            assert_eq!(k, Some(EK::TypeMismatch), "{n}: {m}");
        }
    });
}

/// The endpoint `x` mentions no dimension variable, but its type does: `T` is the unit record under `i = 0` (or `φ`), where every
/// `record {}` is `x` by η. So a position is searched though it does not mention `x`: the partial element holds the one occurrence.
#[test]
fn beneath_a_face_that_changes_the_endpoints_type_a_unit_is_the_occurrence() {
    let src = format!(
        "record ⊤ : Type 0 where

{PATH_ONLY}
abbrev u-only : (i : 𝕀) (T : (Type 0) [ i = 0 ↦ ⊤ ]) (x c : T) (P' : ([ i = 0 ] → T) → Type 0)
   → x ≡ c
   → P' ([ i = 0 ↦ record {{}} ])
   → P' ([ i = 0 ↦ record {{}} ])
u-only i T x c P' e t = rw e t

abbrev u-two : (i : 𝕀) (T : (Type 0) [ i = 0 ↦ ⊤ ]) (x c : T) (R : T → Type 0) (P' : ([ i = 0 ] → T) → Type 0)
   → x ≡ c
   → P' ([ i = 0 ↦ record {{}} ]) × R c
   → P' ([ i = 0 ↦ record {{}} ]) × R x
u-two i T x c R P' e t = rw e t

abbrev u-phi : (φ : 𝔽) (T : (Type 0) [ φ ↦ ⊤ ]) (x c : T) (P' : ([ φ ] → T) → Type 0)
   → x ≡ c
   → P' ([ φ ↦ record {{}} ])
   → P' ([ φ ↦ record {{}} ])
u-phi φ T x c P' e t = rw e t
"
    );
    with(&src, |c| {
        for n in ["u-only", "u-two", "u-phi"] {
            admitted(c, n);
        }
    });
}

/// An occurrence that only a variable's type shows is found: `y` at `A [ φ ↦ x ]` is `x` under `φ`, so a partial element that
/// holds `y` holds `x`; and an endpoint `y * c` with `y` at `ℕ [ φ ↦ zero ]` is `zero` there. So is one inside what a
/// `where`-bound function or a `let` captures.
#[test]
fn an_occurrence_that_only_a_variables_type_or_a_binding_shows_is_found() {
    let src = format!(
        "{PRE}
infixl 7 ◌*◌
abbrev ◌*◌ : ℕ → ℕ → ℕ
zero * n = zero
suc m * n = n + m * n

abbrev c-spec : (φ : 𝔽) (y : ℕ [ φ ↦ zero ]) (c d : ℕ) (R : ℕ → Type 0) (P' : ([ φ ] → ℕ) → Type 0)
   → y * c ≡ d
   → P' ([ φ ↦ d ]) × R d
   → P' ([ φ ↦ zero ]) × R (y * c)
c-spec φ y c d R P' e t = rw e t

abbrev c-miss : (φ : 𝔽) (y : ℕ [ φ ↦ zero ]) (c d : ℕ) (R : ℕ → Type 0) (P' : ([ φ ] → ℕ) → Type 0)
   → y * c ≡ d
   → P' ([ φ ↦ zero ]) × R d
   → P' ([ φ ↦ zero ]) × R (y * c)
c-miss φ y c d R P' e t = rw e t

abbrev k-spec : (i : 𝕀) (y : ℕ [ i = 0 ↦ zero ]) (c d : ℕ) (R : ℕ → Type 0) (P' : ([ i = 0 ] → ℕ) → Type 0)
   → y * c ≡ d
   → P' ([ i = 0 ↦ d ]) × R d
   → P' ([ i = 0 ↦ zero ]) × R (y * c)
k-spec i y c d R P' e t = rw e t

abbrev o-spec : (φ : 𝔽) (A : Type 0) (x c : A) (y : A [ φ ↦ x ]) (R : A → Type 0) (P' : ([ φ ] → A) → Type 0)
   → x ≡ c
   → P' ([ φ ↦ c ]) × R c
   → P' ([ φ ↦ y ]) × R x
o-spec φ A x c y R P' e t = rw e t

abbrev o-miss : (φ : 𝔽) (A : Type 0) (x c : A) (y : A [ φ ↦ x ]) (R : A → Type 0) (P' : ([ φ ] → A) → Type 0)
   → x ≡ c
   → P' ([ φ ↦ y ]) × R c
   → P' ([ φ ↦ y ]) × R x
o-miss φ A x c y R P' e t = rw e t

abbrev o-dim : (A : Type 0) (x c : A) (i : 𝕀) (y : A [ i = 0 ↦ x ]) (R : A → Type 0) (P' : ([ i = 0 ] → A) → Type 0)
   → x ≡ c
   → P' ([ i = 0 ↦ c ]) × R c
   → P' ([ i = 0 ↦ y ]) × R x
o-dim A x c i y R P' e t = rw e t

abbrev o-solo : (φ : 𝔽) (A : Type 0) (x c : A) (y : A [ φ ↦ x ]) (P' : ([ φ ] → A) → Type 0)
   → x ≡ c
   → P' ([ φ ↦ c ])
   → P' ([ φ ↦ y ])
o-solo φ A x c y P' e t = rw e t

abbrev w-fun : (x c : ℕ) (R : ℕ → Type 0) → x ≡ c → R c → R x
w-fun x c R e t = let r : R (g x) = rw e t in r
  where
    g : ℕ → ℕ
    g n = n

abbrev w-cap : (x c : ℕ) (R : ℕ → Type 0) → x ≡ c → R c → R x
w-cap x c R e t = let r : R g = rw e t in r
  where
    g : ℕ
    g = x

abbrev w-let : (x c : ℕ) (R : ℕ → Type 0) → x ≡ c → R c → R x
w-let x c R e t = let y : ℕ = x in let r : R y = rw e t in r
"
    );
    with(&src, |c| {
        for n in [
            "c-spec", "k-spec", "o-spec", "o-dim", "o-solo", "w-fun", "w-cap", "w-let",
        ] {
            admitted(c, n);
        }
        for n in ["c-miss", "o-miss"] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(
                (s, k),
                (Status::Rejected, Some(EK::TypeMismatch)),
                "{n}: {m}"
            );
        }
    });
}

/// The parameter line of a stuck total-space coercion (`coe` along `z. Vec (pth k z) n` at a neutral
/// vector) is a coercion's line, hence a position (rule (4)); an occurrence in it is refused as not
/// yet supported rather than rebuilt or passed over (§4.13's limits): whether or not other
/// occurrences stand beside it, and when it is the only one the refusal is not "no occurrence".
#[test]
fn an_occurrence_in_a_stuck_total_space_coercions_line_is_refused_not_passed_over() {
    let src = format!(
        "{PRE}
data Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero
  cons : {{n : ℕ}} → A → Vec A n → Vec A (suc n)

abbrev t1-miss : (B C : Type 0) (pth : ℕ → B ≡ C) (n k m : ℕ) (v : Vec B n)
     (Q : Vec C n → Type 0) (R : ℕ → Type 0)
     → k ≡ m
     → Q (coe 0 1 (z. Vec (pth k z) n) v) × R m
     → Q (coe 0 1 (z. Vec (pth k z) n) v) × R k
t1-miss B C pth n k m v Q R e t = rw e t

abbrev t1-only : (B C : Type 0) (pth : ℕ → B ≡ C) (n k m : ℕ) (v : Vec B n)
     (Q : Vec C n → Type 0)
     → k ≡ m
     → Q (coe 0 1 (z. Vec (pth m z) n) v)
     → Q (coe 0 1 (z. Vec (pth k z) n) v)
t1-only B C pth n k m v Q e t = rw e t

-- control: an ordinary coercion's line is rewritten
abbrev c0 : (B C : Type 0) (pth : ℕ → B ≡ C) (k m : ℕ) (b : B)
     (Q : C → Type 0)
     → k ≡ m
     → Q (coe 0 1 (z. pth m z) b)
     → Q (coe 0 1 (z. pth k z) b)
c0 B C pth k m b Q e t = rw e t
"
    );
    with(&src, |c| {
        admitted(c, "c0");
        for n in ["t1-miss", "t1-only"] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Rejected, "{n}: {m}");
            assert_eq!(k, Some(EK::NotYetSupported), "{n}: {m}");
            assert!(m.contains("total-space coercion"), "{n}: {m}");
        }
    });
}

/// Under a face the rewritten term's normal form can be CLOSED (`p i` with `p : x ≡ zero` is `zero`
/// under `i = 1`), and then a closed position under that face is an occurrence.
#[test]
fn under_a_face_a_closed_position_can_be_the_occurrence() {
    let src = format!(
        "{PRE}
abbrev cl-spec : (x c : ℕ) (p : x ≡ zero) (R : ℕ → Type 0)
   (e : (i : 𝕀) → p i ≡ c) (i : 𝕀) (P' : ([ i = 1 ] → ℕ) → Type 0)
   → P' ([ i = 1 ↦ c ]) × R c
   → P' ([ i = 1 ↦ zero ]) × R (p i)
cl-spec x c p R e i P' t = rw (e i) t

abbrev cl-miss : (x c : ℕ) (p : x ≡ zero) (R : ℕ → Type 0)
   (e : (i : 𝕀) → p i ≡ c) (i : 𝕀) (P' : ([ i = 1 ] → ℕ) → Type 0)
   → P' ([ i = 1 ↦ zero ]) × R c
   → P' ([ i = 1 ↦ zero ]) × R (p i)
cl-miss x c p R e i P' t = rw (e i) t
"
    );
    with(&src, |c| {
        admitted(c, "cl-spec");
        let (s, k, m) = verdict(c, "cl-miss");
        assert_eq!(s, Status::Rejected, "{m}");
        assert_eq!(k, Some(EK::TypeMismatch), "{m}");
    });
}

/// Beneath a face with several clauses (`[ i = 0 ∨ i = 1 ] → A`) the rewritten partial element is a split over the clauses.
/// Each branch restricts the rewritten term differently: `p i` is `x` under `i = 0` and `y` under `i = 1`.
/// A component that does not change (`dj-one`: `q i` under `i = 1`) stands beside the rewritten one.
#[test]
fn beneath_a_face_with_several_clauses_the_split_is_rebuilt_where_it_is_placed() {
    let src = format!(
        "{PRE}
abbrev PathD {{ℓ}} : (A : Type ℓ) → A → A → Type ℓ
PathD A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev dj-spec : (A : Type 0) (x y c : A) (p : PathD A x y) (R : A → Type 0)
   (E : (i : 𝕀) → PathD A (p i) c) (i : 𝕀) (P' : ([ i = 0 ∨ i = 1 ] → A) → Type 0)
   → P' ([ i = 0 ↦ c | i = 1 ↦ c ]) × R c
   → P' ([ i = 0 ↦ x | i = 1 ↦ y ]) × R (p i)
dj-spec A x y c p R E i P' t = rw (E i) t

abbrev dj-miss : (A : Type 0) (x y c : A) (p : PathD A x y) (R : A → Type 0)
   (E : (i : 𝕀) → PathD A (p i) c) (i : 𝕀) (P' : ([ i = 0 ∨ i = 1 ] → A) → Type 0)
   → P' ([ i = 0 ↦ x | i = 1 ↦ y ]) × R c
   → P' ([ i = 0 ↦ x | i = 1 ↦ y ]) × R (p i)
dj-miss A x y c p R E i P' t = rw (E i) t

abbrev dj-half : (A : Type 0) (x y c : A) (p : PathD A x y) (R : A → Type 0)
   (E : (i : 𝕀) → PathD A (p i) c) (i : 𝕀) (P' : ([ i = 0 ∨ i = 1 ] → A) → Type 0)
   → P' ([ i = 0 ↦ c | i = 1 ↦ y ]) × R c
   → P' ([ i = 0 ↦ x | i = 1 ↦ y ]) × R (p i)
dj-half A x y c p R E i P' t = rw (E i) t

abbrev dj-one : (A : Type 0) (x y c z : A) (p : PathD A x y) (q : PathD A z z) (R : A → Type 0)
   (E : (i : 𝕀) → PathD A (p i) c) (i : 𝕀) (P' : ([ i = 0 ∨ i = 1 ] → A) → Type 0)
   → P' ([ i = 0 ↦ c | i = 1 ↦ q i ]) × R c
   → P' ([ i = 0 ↦ x | i = 1 ↦ q i ]) × R (p i)
dj-one A x y c z p q R E i P' t = rw (E i) t

abbrev dj-one-miss : (A : Type 0) (x y c z : A) (p : PathD A x y) (q : PathD A z z) (R : A → Type 0)
   (E : (i : 𝕀) → PathD A (p i) c) (i : 𝕀) (P' : ([ i = 0 ∨ i = 1 ] → A) → Type 0)
   → P' ([ i = 0 ↦ x | i = 1 ↦ q i ]) × R c
   → P' ([ i = 0 ↦ x | i = 1 ↦ q i ]) × R (p i)
dj-one-miss A x y c z p q R E i P' t = rw (E i) t
"
    );
    with(&src, |c| {
        admitted(c, "dj-spec");
        admitted(c, "dj-one");
        for n in ["dj-miss", "dj-half", "dj-one-miss"] {
            let (s, k, m) = verdict(c, n);
            assert_eq!(s, Status::Rejected, "{n}: {m}");
            assert_eq!(k, Some(EK::TypeMismatch), "{n}: {m}");
        }
    });
}

/// A rewrite that goes through says on the declaration what its search left untested (the
/// refusals and the hover always did): a V type's equivalence is searched inside but
/// not compared as a whole. The note says what follows and what to do; a
/// rewrite with nothing of the kind carries no note.
#[test]
fn an_admitted_rewrite_notes_what_its_search_left_untested() {
    let src = format!(
        "{PRE}
abbrev PathT {{ℓ}} : (A : Type ℓ) → A → A → Type ℓ
PathT A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev Fib : (A B : Type 0) (f : A → B) (b : B) → Type 0
Fib A B f b = (a : A) × PathT {{0}} B (f a) b

abbrev Contr : (C : Type 0) → Type 0
Contr C = (c : C) × ((x : C) → PathT {{0}} C x c)

abbrev Eqv : (A B : Type 0) → Type 0
Eqv A B = (f : A → B) × ((b : B) → Contr (Fib A B f b))

abbrev v-spec : (X Y C' B : Type 0) (p : ◌≡◌ {{A = Type 0}} X Y) (E : (T : Type 0) → Eqv T B)
   (W : Type 0 → Type 0) (R : Type 0 → Type 0)
   (e : (i : 𝕀) → ◌≡◌ {{A = Type 0}} (p i) C') (i : 𝕀)
   → W (V i C' B (E C')) × R C'
   → W (V i X B (E X)) × R (p i)
v-spec X Y C' B p E W R e i t = rw (e i) t

abbrev plain : (f : ℕ → ℕ) (n k m : ℕ) → k + n ≡ m → f m ≡ zero → f (k + n) ≡ zero
plain f n k m e h = rw e h

"
    );
    with(&src, |c| {
        admitted(c, "v-spec");
        admitted(c, "plain");
        let notes = |n: &str| {
            c.decls
                .iter()
                .find(|d| d.name == n)
                .expect("declared")
                .notes
                .iter()
                .map(|(_, m)| m.clone())
                .collect::<Vec<_>>()
        };
        let v = notes("v-spec");
        assert!(
            v.iter().any(|m| {
                m.contains("because the search could not derive its type")
                    && m.contains(
                        "if such a position is itself the rewritten term, it was left as it is",
                    )
                    && m.contains("write the motive yourself with `subst`")
            }),
            "{v:?}"
        );
        assert_eq!(v.len(), 1, "{v:?}");
        assert!(notes("plain").is_empty(), "{:?}", notes("plain"));
    });
}

/// The note on what a search left untested counts only what was searched inside: a pruned position is not (here, the closed
/// equivalence `idE`). And one value that is the endpoint at two places is listed as two occurrences, each with its place.
#[test]
fn what_was_pruned_is_not_noted_and_an_occurrence_met_again_is_listed_at_each_place() {
    let src = format!(
        "{PRE}
abbrev PathT {{ℓ}} : (A : Type ℓ) → A → A → Type ℓ
PathT A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev Fib : (A B : Type 0) (f : A → B) (b : B) → Type 0
Fib A B f b = (a : A) × PathT {{0}} B (f a) b

abbrev Contr : (C : Type 0) → Type 0
Contr C = (c : C) × ((x : C) → PathT {{0}} C x c)

abbrev Eqv : (A B : Type 0) → Type 0
Eqv A B = (f : A → B) × ((b : B) → Contr (Fib A B f b))

abbrev idE : Eqv ℕ ℕ
idE = ?

abbrev v-closed : (x c : ℕ) (p : x ≡ c) (i j : 𝕀) (E : (k : 𝕀) → p k ≡ c) (W : Type 0 → Type 0) (R : ℕ → Type 0)
   → W (V j ℕ ℕ idE) × R c
   → W (V j ℕ ℕ idE) × R (p i)
v-closed x c p i j E W R t = rw (E i) t

abbrev twice : (x c : ℕ) (F : ℕ → ℕ → Type 0) → x ≡ c → F c c → F x x
twice x c F e t = rw e t
"
    );
    antt_terms::with_large_stack(move |_| {
        let opts = CheckOptions {
            allow_holes: true,
            record_info: true,
            ..CheckOptions::on(antt_terms::StackBudget::UNLIMITED)
        };
        let c = check_file_with(&src, opts);
        admitted(&c, "v-closed");
        admitted(&c, "twice");
        let d = (c.decls.iter())
            .find(|d| d.name == "v-closed")
            .expect("declared");
        assert!(d.notes.is_empty(), "{:?}", d.notes);
        let shown = (c.info.iter())
            .rfind(|i| i.ty.starts_with("`rw`: motive"))
            .expect("the second form's");
        assert!(
            shown.ty.contains("argument 1 of `F`")
                && shown.ty.contains("argument 2 of `F`")
                && !shown.ty.contains("a term met before"),
            "{}",
            shown.ty
        );
    });
}

/// A step limit that stops a declaration INSIDE `rw`'s search of the goal says so: which endpoint
/// of which path was being searched for, for which form, and the two ways round a costly search.
/// The note ends with the search: a limit met later, while `t` is checked against the rewritten
/// goal, says nothing of it.
#[test]
fn a_step_limit_inside_the_search_names_the_form_the_path_and_the_ways_round() {
    // the search is costly: `big n8 j` computes to a tree of 2⁸ leaves that all mention `j`. And `t` is costly
    // to check without any search: six `sym`s, each checked against the goal
    let src = format!(
        "{PRE}{TREES}
abbrev +-comm : (m n : ℕ) → m + n ≡ n + m
+-comm zero n = sym (+-zero n)
+-comm (suc k) n = rw (+-comm k n) (sym (+-suc n k))

abbrev n8 : ℕ
n8 = suc (suc (suc (suc (suc (suc (suc (suc zero)))))))

abbrev back : (f : T → ℕ) (k n : ℕ) → f (big n8 (n + k)) ≡ f (big n8 (k + n))
back f k n = rw⁻¹ (+-comm k n) refl

abbrev many : (f : T → ℕ) (k n : ℕ) → f (big n8 (k + n)) ≡ f (big n8 (n + k))
many f k n = rw (+-comm k n) (sym (sym (sym (sym (sym (sym (refl)))))))

"
    );
    let checked = move |max_steps: Option<u64>| {
        let src = src.clone();
        antt_terms::with_large_stack(move |_| {
            let limits = antt_terms::store::Limits::on(antt_terms::StackBudget::UNLIMITED);
            check_file_with(
                &src,
                CheckOptions::under(max_steps.map_or(limits, |n| limits.with_max_steps(n))),
            )
        })
    };
    let c = checked(None);
    admitted(&c, "many");
    admitted(&c, "back");
    let steps_of = |name: &str| {
        (c.decls.iter().find(|d| d.name == name).expect("declared"))
            .steps
            .largest_task
            .elaboration
    };
    // the refusal of `name`'s ELABORATION at a step limit (none when the limit was too small for
    // something it depends on: it is then not elaborated at all)
    let refusal = |name: &'static str, max_steps: u64| -> Option<String> {
        let c = checked(Some(max_steps));
        (c.decls.iter())
            .filter(|d| d.name == name)
            .flat_map(|d| d.errors.iter())
            .find(|e| {
                e.message.finding().starts_with("in its elaboration")
                    && e.message.finding().contains("stopped at the step limit")
            })
            .map(|e| e.message.finding())
    };
    let question = "; it stopped while deciding where the left endpoint of `rw`'s path `+-comm k n` occurs in the goal): stopped at the step limit (";
    // `many` at thirty-seconds of its step count: first the search, then the check of `t`
    let whole = steps_of("many");
    let samples: Vec<(u64, String)> = (2..32)
        .filter_map(|j| refusal("many", whole * j / 32).map(|m| (j, m)))
        .collect();
    let named: Vec<u64> = (samples.iter())
        .filter(|(_, m)| m.contains(question))
        .map(|(j, _)| *j)
        .collect();
    assert!(named.len() >= 3, "{whole}: {samples:?}");
    for (_, m) in samples.iter().filter(|(j, _)| named.contains(j)) {
        assert!(
            m.contains(
                " — about that question: `rw` looks for that endpoint at every position of the goal once the goal has computed"
            ) && m.contains("in a function that takes that term as a parameter")
                && m.ends_with("write the motive yourself with `subst`, which searches nothing"),
            "{m}"
        );
    }
    // every sample past the last that names the search is silent about it, and there are several:
    // the check of `t` is not labeled as the search
    let last_named = *named.last().expect("some");
    let later: Vec<&(u64, String)> = samples.iter().filter(|(j, _)| *j > last_named).collect();
    assert!(later.len() >= 3, "{whole}: named {named:?}, {samples:?}");
    for (_, m) in &later {
        assert!(!m.contains("it stopped while deciding"), "{m}");
    }
    // `rw⁻¹` searches for the RIGHT endpoint and says so
    let whole = steps_of("back");
    let right = "where the right endpoint of `rw⁻¹`'s path `+-comm k n` occurs in the goal";
    assert!(
        (2..=6)
            .filter_map(|j| refusal("back", whole * j / 8))
            .any(|m| m.contains(right)),
        "{whole}"
    );
}

/// Trees for tests of an endpoint's normal form. `big n k` has 2ⁿ different leaves that all mention `k`.
/// So has `lazy n k`, which is computed only as far as it is looked at (a branch is a function).
/// `blind n k` is like `lazy n k`, but no leaf mentions `k`, though a branch not yet computed looks as if it did.
const TREES: &str = "\
data T : Type 0 where
  leaf : ℕ → T
  node : T → T → T
  fork : (ℕ → T) → (ℕ → T) → T

left : ℕ → ℕ
left j = j

right : ℕ → ℕ
right j = suc j

abbrev big : ℕ → ℕ → T
big zero j = leaf j
big (suc n) j = node (big n (left j)) (big n (right j))

abbrev lazy : ℕ → ℕ → T
lazy zero j = leaf j
lazy (suc n) j = fork (λ _. lazy n (left j)) (λ _. lazy n (right j))

abbrev blind : ℕ → ℕ → T
blind zero j = leaf zero
blind (suc n) j = fork (λ _. blind n (left j)) (λ _. blind n (right j))

abbrev n17 : ℕ
n17 = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero))))))))))))))))

abbrev n22 : ℕ
n22 = suc (suc (suc (suc (suc n17))))
";

/// The closed `lazy n22 zero` is skipped within the default step limit, as is `big n17 k` with its 2¹⁷ leaves.
/// Opening the closed tree in full would pass the default step limit.
#[test]
fn the_scan_of_a_huge_endpoint_ends_at_its_first_variable() {
    let src = format!(
        "{PRE}{TREES}
abbrev early : (f : T → T → ℕ) (k : ℕ) (t : T) → lazy n22 k ≡ t → f t (lazy n22 zero) ≡ zero → f (lazy n22 k) (lazy n22 zero) ≡ zero
early f k t e h = rw e h

abbrev at-once : (f : T → T → ℕ) (k : ℕ) (t : T) → big n17 k ≡ t → f t (lazy n22 zero) ≡ zero → f (big n17 k) (lazy n22 zero) ≡ zero
at-once f k t e h = rw e h
"
    );
    with(&src, |c| {
        admitted(c, "early");
        admitted(c, "at-once");
    });
}

/// An endpoint whose normal form shows no variable within the steps that a call's work may take is refused there,
/// and the refusal says that the endpoint was being read.
#[test]
fn a_scan_that_finds_no_variable_within_the_calls_steps_is_refused_by_name() {
    let src = format!(
        "{PRE}{TREES}
abbrev small : (f : T → ℕ) (k : ℕ) (t : T) → blind (suc (suc zero)) k ≡ t → f t ≡ zero → f (blind (suc (suc zero)) k) ≡ zero
small f k t e h = rw e h

abbrev late : (f : T → ℕ) (k : ℕ) (t : T) → blind n22 k ≡ t → f t ≡ zero → f (blind n22 k) ≡ zero
late f k t e h = rw e h
"
    );
    with(&src, |c| {
        admitted(c, "small");
        let (s, _, m) = verdict(c, "late");
        assert_eq!(s, Status::Rejected, "{m}");
        assert!(
            m.contains("`rw` broke off: the call's work took more than 10000000 steps")
                && m.contains("It stopped while deciding whether the normal form of the left endpoint of `rw`'s path `e` mentions a variable.")
                && m.contains("it reads that normal form as far as its first variable, all of it if there is none, before it searches the goal, and again under each face that may change it")
                && m.contains("If one term in the endpoint is what grows large when unfolded, do the `rw` in a function that takes that term as a parameter"),
            "{m}"
        );
    });
}

/// A lemma over a family, `(P : A → Type ℓ') {x : A} (u : P x) → …`, is used bare, and `rw` admits it.
/// `ℓ'` shows only under the binder of `P`'s type. (The library's `subst_refl` is of this shape.)
#[test]
fn a_lemma_over_a_family_is_used_bare() {
    let src = "\
data U : Type 0 where
  u0 : U
  u1 : U

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ _. a

keep {ℓ ℓ'} : {A : Type ℓ} (P : A → Type ℓ') {x : A} → P x → P x
keep P u = u

keep-id {ℓ ℓ'} : {A : Type ℓ} (P : A → Type ℓ') {x : A} (u : P x) → keep P u ≡ u
keep-id P u = unfold keep in refl

by-rw : (Q : U → Type 0) (h : Q u0) → keep Q h ≡ h
by-rw Q h = rw keep-id refl

by-simp : (Q : U → Type 0) (h : Q u0) → keep Q h ≡ h
by-simp Q h = simp keep-id refl

by-rw-at-a-call : (Q : U → Type 0) (f : (x : U) → Q x) → keep Q (f u1) ≡ f u1
by-rw-at-a-call Q f = rw keep-id refl

by-simp-at-a-call : (Q : U → Type 0) (f : (x : U) → Q x) → keep Q (f u1) ≡ f u1
by-simp-at-a-call Q f = simp keep-id refl

data Wr (T : U → Type 0) : T u0 → T u0 → Type 0 where
  wr : (x : T u0) → Wr T x x

wr' : (T : U → Type 0) (x : T u0) → Wr T x x
wr' T x = wr x

by-search : (T : U → Type 0) (t : T u0) → Wr T t t
by-search T t = search wr'

by-search-at-a-call : (T : U → Type 0) (f : U → T u0) → Wr T (f u1) (f u1)
by-search-at-a-call T f = search wr'

by-a-constructor : (T : U → Type 0) (f : U → T u0) → Wr T (f u1) (f u1)
by-a-constructor T f = search wr
";
    with(src, |c| {
        for n in [
            "by-rw",
            "by-simp",
            "by-rw-at-a-call",
            "by-simp-at-a-call",
            "by-search",
            "by-search-at-a-call",
            "by-a-constructor",
        ] {
            admitted(c, n);
        }
    });
}

/// In the pattern itself a variable applied still does not match.
#[test]
fn in_the_pattern_itself_a_variable_applied_fits_nothing() {
    let src = "\
data U : Type 0 where
  u0 : U

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ _. a

g : U → U
g x = x

axiom applied : (f : U → U) (x : U) → g (f x) ≡ x

goal : g (g u0) ≡ u0
goal = rw applied refl
";
    with(src, |c| {
        let (s, k, m) = verdict(c, "goal");
        assert_eq!(
            (s, k),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{m}"
        );
    });
}

/// `B → B` against `U → U`: `f := flip` would be taken for `f : B → B`, and `Chk (f tt)`, the type of a later argument,
/// would then eliminate a constructor of another type. `search` and `simp` must not panic or fail with a bare `TypeMismatch` here,
/// at a right goal too, in either order of the list. The ill-typed candidate is left, and the next is tried.
/// The last five texts are of three more such cases.
#[test]
fn what_the_matcher_noted_is_held_to_its_type_before_anything_computes_with_it() {
    /// A text; the declarations of it that are proved; and those that are refused, each with the kind of its refusal.
    type Text = (
        &'static str,
        &'static [&'static str],
        &'static [(&'static str, EK)],
    );
    let texts: [Text; 20] = [
        (
            "\
data U : Type 0 where
  u0 : U
  u1 : U

data B : Type 0 where
  tt : B
  ff : B

data One : Type 0 where
  one : One

data Two : Type 0 where
  two : Two

abbrev Chk : B → Type 0
Chk tt = One
Chk ff = One

abbrev flip : U → U
flip u0 = u1
flip u1 = u0

abbrev Is2 : {D : Type 0} (F : D → Type 0) (d : D) → Type 0
Is2 F d = Two

rule3 : (T : (B → B) → Type 0) (f : B → B) (z : Chk (f tt)) → Is2 {D = B → B} T f
rule3 T f z = two

rightq : (G : (U → U) → Type 0) (z : One) → Is2 {D = U → U} G flip
rightq G z = two

g-rule-first : (G : (U → U) → Type 0) → Is2 {D = U → U} G flip
g-rule-first G = search (rule3, rightq, one)
",
            &["g-rule-first"],
            &[],
        ),
        (
            "\
data U : Type 0 where
  u0 : U
  u1 : U

data B : Type 0 where
  tt : B
  ff : B

data One : Type 0 where
  one : One

data Two : Type 0 where
  two : Two

abbrev Chk : B → Type 0
Chk tt = One
Chk ff = One

abbrev flip : U → U
flip u0 = u1
flip u1 = u0

abbrev Is2 : {D : Type 0} (F : D → Type 0) (d : D) → Type 0
Is2 F d = Two

rule3 : (T : (B → B) → Type 0) (f : B → B) (z : Chk (f tt)) → Is2 {D = B → B} T f
rule3 T f z = two

data Wrap : Type 0 where
  wrap : One → Wrap

rightr : (G : (U → U) → Type 0) (w : Wrap) → Is2 {D = U → U} G flip
rightr G w = two

g-deep-rule-first : (G : (U → U) → Type 0) → Is2 {D = U → U} G flip
g-deep-rule-first G = search (rule3, rightr, wrap, one)
