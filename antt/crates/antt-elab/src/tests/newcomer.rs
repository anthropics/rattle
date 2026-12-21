// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a newcomer meets in the first hour, and what antt then says: advice that can be written as it stands, a definition with holes that
//! does not compute, a hole with no type, and an `elim` on a term that is no variable.

use crate::session::{
    CheckOptions, Checked, DeclReport, MemoryModules, Status, check_file_with, check_with,
};

const PRE: &str = "\
pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl : {A : Type 0} {a : A} → a ≡ a
refl {a = a} = λ i. a

half : ℕ → ℕ
half zero = zero
half (suc zero) = zero
half (suc (suc n)) = suc (half n)

pick : ℕ → ℕ
pick n = elim (half n) [ zero ↦ zero | suc k ↦ n ]

record Lift {ℓ κ} (A : Type ℓ) : Type (ℓ ⊔ κ) where
  lower : A

ph {ℓ κ} : {A : Type ℓ} → A → ℕ
ph a = zero

ph2 {ℓ κ} : {A : Type κ} → A → ℕ
ph2 a = zero

same : {A : Type 0} → A → A → ℕ
same a b = zero

";

fn check(text: &str) -> Checked {
    let src = format!("{PRE}{text}");
    antt_terms::with_large_stack(move |stack| {
        check_file_with(
            &src,
            CheckOptions {
                allow_holes: true,
                ..CheckOptions::on(stack)
            },
        )
    })
}

/// [`check`] of `text` by itself, with nothing put in front of it; `steps`: the step limit, if not the default.
fn check_alone(text: &str, steps: Option<u64>) -> Checked {
    let src = text.to_string();
    antt_terms::with_large_stack(move |stack| {
        let limits = antt_terms::store::Limits::on(stack);
        let limits = steps.map_or(limits, |steps| limits.with_max_steps(steps));
        check_file_with(
            &src,
            CheckOptions {
                allow_holes: true,
                ..CheckOptions::under(limits)
            },
        )
    })
}

fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
    (c.decls.iter().find(|d| d.name == name))
        .unwrap_or_else(|| panic!("no {name}: {:?}", c.stopped))
}

fn refusal(d: &DeclReport) -> String {
    let words = d.errors.iter().map(|e| e.words().into_owned());
    words.collect::<Vec<_>>().join("\n")
}

/// The advice for a shared or hidden constructor passes when followed. An index that names a dimension is told why it is refused.
#[test]
fn a_shared_or_hidden_constructor_is_told_a_way_that_passes() {
    let fin = "data Fin : ℕ → Type 0 where\n  zero : {n : ℕ} → Fin (suc n)\n  suc : {n : ℕ} → Fin n → Fin (suc n)\n\n";
    let word = "infixr 15 while◌go◌\nwhile◌go◌ : ℕ → ℕ → ℕ\nwhile◌go◌ a b = a\n\ndata Ok : ℕ → Type 0 where\n  while : {n : ℕ} → Ok n\n\n";
    let ring = "data S : Type 0 where\n  b : S\n  l : b ≡ b\n\n";
    for (above, wrong, told, right) in [
        (
            fin,
            "t : (i : Fin zero) → suc i ≡ suc i\nt i = refl",
            "write it with its data type in front, `Fin.suc` or `ℕ.suc`, and its arguments after",
            "t : (i : Fin zero) → Fin.suc i ≡ suc i\nt i = refl",
        ),
        (
            fin,
            "t : Fin (suc zero)\nt = ℕ.zero",
            "write `Fin.zero` for the one that `Fin` has",
            "t : Fin (suc zero)\nt = Fin.zero",
        ),
        (
            word,
            "t : Ok zero\nt = while {n = zero}",
            "write `(while)`",
            "t : Ok zero\nt = (while) {n = zero}",
        ),
        (
            ring,
            "data t : S → Type 0 where\n  a : t b\n  p : (i : 𝕀) → t (l i) [ i = 0 ↦ a | i = 1 ↦ a ]",
            "write an `fcoe` along the path in a face",
            "data t : S → Type 0 where\n  a : t b\n  p : Path (t b) (fcoe 0 1 (i. t (l i)) a) a",
        ),
    ] {
        let said = refusal(decl(&check(&format!("{above}{wrong}\n")), "t"));
        assert!(said.contains(told), "{wrong}: {said}");
        let c = check(&format!("{above}{right}\n"));
        assert_eq!(decl(&c, "t").status, Status::Admitted, "{right}");
    }
    let said = refusal(decl(&check("t : ℕ\nt = half ({n = zero})\n"), "t"));
    assert!(!said.contains("part of an operator"), "{said}");
}

/// No walk doubles at each level of a nest of binder groups.
#[test]
fn a_nest_of_binder_groups_costs_its_text() {
    super::growth::grows_less_than(3, [30, 60], Status::Admitted, |n| {
        let (opens, closes) = ("(a b : ".repeat(n), ") → Type 0".repeat(n));
        format!("f : Type 1\nf = {opens}Type 0{closes}\n")
    });
}

/// What a writer from Agda is told when a shared constructor's name stands in a boundary, when a comma ends a λ, and when a mismatch is stuck on a refused definition.
#[test]
fn shared_constructors_and_commas_are_told_what_to_write() {
    for (text, name, says) in [
        (
            "data C : Type 0 where\n  zero : C\n  pt : ℕ → C\n  eq : pt zero ≡ zero\n",
            "C",
            "if another type's constructor is meant, write `ℕ.zero`",
        ),
        (
            "t : ℕ → ℕ × ℕ\nt = (λ x. x, x)\n",
            "t",
            "a comma ends the λ or `let` that binds it",
        ),
        (
            "t : ℕ → ℕ × ℕ\nt = (λ x. x, zero)\n",
            "t",
            "a comma ends a λ: if a tuple under it is meant, write `λ x. (a, b)`",
        ),
    ] {
        let said = refusal(decl(&check(text), name));
        assert!(said.contains(says), "{said}");
    }
    for text in [
        "t : ℕ\nt = (λ x. x, zero)\n",
        "t : ℕ → ℕ × ℕ\nt = ((λ x. x), zero)\n",
        "t : (ℕ → ℕ) × ℕ\nt = let f : ℕ → ℕ = λ y. y in (λ x. x, y)\n",
    ] {
        let said = refusal(decl(&check(text), "t"));
        assert!(!said.is_empty() && !said.contains("a comma ends"), "{said}");
    }
    let c = check("data C : Type 0 where\n  zero : C\n  pt : ℕ → C\n  eq : pt ℕ.zero ≡ zero\n");
    assert_eq!(refusal(decl(&c, "C")), "");
    // (a mismatch that is stuck on a refused definition begins with that)
    let c = check("abbrev p : ℕ → ℕ\np zero = zero\n\nt : p zero ≡ zero\nt = refl\n");
    let lines = decl(&c, "t").errors[0].lines(0);
    assert!(lines[0].starts_with("`p` stands by its signature alone, since it was refused"));
    // (a name of the prelude's is hidden by a constructor of that name, and is not shared)
    let c = check("data V : Type 0 where\n  tt : Id (Unit {0}) tt tt → V\n");
    assert!(refusal(decl(&c, "V")).contains("is not in scope in its own type"));
}

/// Before a projection the edit stands in brackets, since `both {A = ℕ}.0` is refused.
#[test]
fn the_advice_before_a_projection_can_be_written_as_it_stands() {
    let both = "both {ℓ} : {A : Type ℓ} → (A → A) × (A → A)\nboth = (λ x. x, λ x. x)\n\nk {ℓ} : {C : Type ℓ} → C → ℕ\nk c = zero\n\nup : ℕ\n";
    let c = check(&format!("{both}up = k both.0\n"));
    let edits = (decl(&c, "up").obligations.iter()).flat_map(|o| &o.decided_by);
    let edits: Vec<&str> = edits.map(|e| e.edit.as_str()).collect();
    assert_eq!(edits, ["(both {A = ▢})", "k { ▢ }"]);
    let c = check(&format!("{both}up = k (both {{A = ℕ}}).0\n"));
    assert_eq!(decl(&c, "up").status, Status::Admitted);
    let first = "first : {A : Type 0} → A × A\nfirst = ?\n\nup : ℕ\nup = first.0 zero\n";
    let said = refusal(decl(&check(first), "up"));
    assert!(
        said.contains("as `first {A = …}`, in brackets before the projection"),
        "{said}"
    );
}

/// A projection that was meant of a call is told where the brackets go.
#[test]
fn a_projection_that_was_meant_of_a_call_is_told_its_brackets() {
    let pairs = "one : ℕ → ℕ × ℕ\none n = (n, n)\n\ntwo : ℕ → ℕ → ℕ × ℕ\ntwo m n = (m, n)\n\nnone : ℕ → ℕ\nnone n = n\n\nup : ℕ → ℕ\n";
    for (body, said) in [
        ("one n.0", "write `(one n).0`"),
        ("two n n.1", "write `(two n n).1`"),
        ("two.0 n n", "put the call in brackets: `(two …).0`"),
        // (nothing where the brackets would not mend it)
        ("none n.0", ""),
        ("none.0 n", ""),
        ("two n.0 n", ""),
        ("one n.5", ""),
        ("one (n).0", ""),
    ] {
        let words = refusal(decl(&check(&format!("{pairs}up n = {body}\n")), "up"));
        let hint = words.split_once(" — ").map_or("", |(_, hint)| hint);
        assert!(
            hint.ends_with(said) && said.is_empty() == hint.is_empty(),
            "{words}"
        );
    }
}

/// The edit for a level argument that is not determined is the whole list, since level arguments are written all or none: what is
/// known stands in it, and with the blank filled it is admitted.
#[test]
fn the_advice_for_a_level_can_be_written_as_it_stands() {
    let c = check("up : Lift ℕ\nup = record { lower = zero }\n");
    let edits: Vec<&str> = (decl(&c, "up").obligations.iter())
        .flat_map(|o| &o.decided_by)
        .map(|e| e.edit.as_str())
        .collect();
    assert_eq!(edits, ["Lift {0, ▢}"]);
    let c = check("up : Lift {0, 1} ℕ\nup = record { lower = zero }\n");
    assert_eq!(decl(&c, "up").status, Status::Admitted);
    // (a level parameter of the declaration by its name)
    let c = check("up {μ} : (A : Type μ) → A → Lift A\nup A a = record { lower = a }\n");
    let edits: Vec<&str> = (decl(&c, "up").obligations.iter())
        .flat_map(|o| &o.decided_by)
        .map(|e| e.edit.as_str())
        .collect();
    assert_eq!(edits, ["Lift {μ, ▢}"]);
    // (A text that is read twice leaves its level arguments twice: an argument whose check is put off and taken up again, the
    // branches of a disjunction. The list is one reading's.)
    for text in [
        "up : ℕ → ℕ\nup n = same (elim (ph n) [ zero ↦ zero | suc k ↦ zero ]) n\n",
        "up : (i j : 𝕀) → ℕ [ i = 0 ∨ j = 0 ↦ ph zero ]\nup i j = zero\n",
    ] {
        let c = check(text);
        let edits = (decl(&c, "up").obligations.iter()).flat_map(|o| &o.decided_by);
        let edits: Vec<&str> = edits.map(|e| e.edit.as_str()).collect();
        assert!(
            !edits.is_empty() && edits.iter().all(|e| *e == "ph {0, ▢}"),
            "{text}{edits:?}"
        );
    }
    let c =
        check("up : ℕ → ℕ\nup n = same (elim (ph {0, 0} n) [ zero ↦ zero | suc k ↦ zero ]) n\n");
    assert_eq!(decl(&c, "up").status, Status::Admitted);
    // (Two readings' runs abut, and the open one is the run's FIRST: nothing of the earlier run's end is taken for it.)
    let sig = "up {μ} : (A : Type μ) → A → ℕ → ℕ\n";
    let c = check(&format!(
        "{sig}up A a n = same (elim (ph2 a) [ zero ↦ zero | suc k ↦ zero ]) n\n"
    ));
    let edits = (decl(&c, "up").obligations.iter()).flat_map(|o| &o.decided_by);
    let edits: Vec<&str> = edits.map(|e| e.edit.as_str()).collect();
    assert!(
        !edits.is_empty() && edits.iter().all(|e| *e == "ph2 { ▢, μ }"),
        "{edits:?}"
    );
    let c = check(&format!(
        "{sig}up A a n = same (elim (ph2 {{0, μ}} a) [ zero ↦ zero | suc k ↦ zero ]) n\n"
    ));
    assert_eq!(decl(&c, "up").status, Status::Admitted);
}

/// A definition that has holes stands by its signature alone. A refusal that shows it says so, whether or not an `unfolding` line names it.
#[test]
fn a_refusal_says_that_a_definition_with_holes_does_not_compute() {
    let says = "`m` stands by its signature alone, since it or its `mutual` block has holes, and nothing of its body computes until they are filled";
    for line in ["", "unfolding m\n"] {
        let c = check(&format!(
            "m : ℕ × ℕ\nm = (zero, ?)\n\nt : m.0 ≡ zero\n{line}t = refl\n"
        ));
        assert_eq!(decl(&c, "t").status, Status::Rejected);
        assert!(
            refusal(decl(&c, "t")).contains(says),
            "{}",
            refusal(decl(&c, "t"))
        );
    }
    // (filled, it computes under the line, and without the line the refusal speaks of the line alone)
    let c = check(
        "m : ℕ × ℕ\nm = (zero, zero)\n\nt : m.0 ≡ zero\nunfolding m\nt = refl\n\nu : m.0 ≡ zero\nu = refl\n",
    );
    assert_eq!(decl(&c, "t").status, Status::Admitted);
    let said = refusal(decl(&c, "u"));
    assert!(
        said.contains("`m` does not unfold here") && !said.contains("holes"),
        "{said}"
    );
    // (two of them)
    let c = check("a : ℕ\na = ?\n\nb : ℕ\nb = ?\n\nt : a ≡ b\nt = refl\n");
    let said = refusal(decl(&c, "t"));
    assert!(
        said.contains("`a`, `b` stand by their signatures alone"),
        "{said}"
    );
    // So too a tactic that has found nothing, once, over a hole and over a refused body; and not of a definition that it did not meet.
    for (body, since) in [("?", "it or its"), ("ℕ", "it was refused")] {
        for call in ["search", "cc e", "rw e", "simp e"] {
            let c = check(&format!(
                "abbrev up : ℕ → ℕ\nup n = {body}\n\nother : ℕ\nother = ?\n\nt : (n m : ℕ) → suc n ≡ m → up n ≡ m\nt n m e = {call}\n"
            ));
            let said = refusal(decl(&c, "t"));
            let says = format!("`up` stands by its signature alone, since {since}");
            assert_eq!(said.matches(&says).count(), 1, "{call}: {said}");
            assert!(!said.contains("`other`"), "{call}: {said}");
        }
    }
    // So too a refusal that compares nothing, and wants the type's head form.
    for text in [
        "t : F\nt = λ x. x\n",
        "t : F → ℕ\nt f = f zero\n",
        "t : F → ℕ\nt r = r.0\n",
        "t : F\nt = (zero, zero)\n",
        "t : G zero\nt = zero\n",
        "t : F\nt = 3\n",
        "t : F → ℕ\nt zero = zero\nt (suc n) = n\n",
    ] {
        let c = check(&format!(
            "abbrev F : Type 0\nF = ?\n\nabbrev G : ℕ → Type 0\nG n = F\n\n{text}"
        ));
        let said = refusal(decl(&c, "t"));
        assert!(
            said.contains("`F` stands by its signature alone"),
            "{text}{said}"
        );
    }
    let c = check("abbrev U : Type 1\nU = ?\n\nt : (A : U) → A → ℕ\nt A x = zero\n");
    let said = refusal(decl(&c, "t"));
    assert!(said.contains("`U` stands by its signature alone"), "{said}");
    // So too a boundary's refusal, which compares two values: at a path's end, at the end of a path constructor's case, where a tube
    // meets its cap, and at a cubical subtype. With the hole filled, each is admitted.
    let helper = "data W : Type 0 where\n  wr : ℕ → W\n\nabbrev unW : W → ℕ\nunW (wr m) = BODY\n\n\
                  data C : Type 0 where\n  base : C\n  loop : (i : 𝕀) → C [ i = 0 ↦ base | i = 1 ↦ base ]\n\n";
    let users = [
        "t : (m : ℕ) → unW (wr m) ≡ m\nt m = λ i. m\n",
        "t : C → ℕ\nt base = unW (wr zero)\nt (loop i) = zero\n",
        "t : (m : ℕ) → m ≡ m\nt m = λ i. hcom 0 1 m [ i = 0 ↦ _. unW (wr m) | i = 1 ↦ _. m ]\n",
        "abbrev into : (m : ℕ) → (i : 𝕀) → (ℕ [ i = 0 ↦ unW (wr m) ]) → ℕ\ninto m i x = zero\n\nt : (m : ℕ) → (i : 𝕀) → ℕ\nt m i = into m i m\n",
        // the helper reached through another definition, which the refusal shows in its place
        "abbrev g : ℕ → ℕ\ng m = unW (wr m)\n\nt : (m : ℕ) → g m ≡ m\nt m = λ i. m\n",
        // a comparison that had to wait for a blank: a tube against its cap, and a term against its cubical subtype
        "abbrev kk : ℕ → (c : ℕ) → c ≡ zero → ℕ\nkk x c e = x\n\nt : 𝕀 → ℕ\nt = λ i. let c : ℕ = _ in kk (hcom 0 1 c [ i = 0 ↦ j. unW (wr zero) ]) c refl\n",
        "abbrev kk : ℕ → (c : ℕ) → c ≡ zero → ℕ\nkk x c e = x\n\ninfix 5 ◌⊠◌\nabbrev ◌⊠◌ : (i : 𝕀) → (ℕ [ i = 0 ↦ unW (wr zero) ]) → ℕ\n◌⊠◌ = λ i n. n\n\nt : 𝕀 → ℕ\nt = λ i. let c : ℕ = _ in kk (i ⊠ c) c refl\n",
    ];
    let says = "`unW` stands by its signature alone, since it or its `mutual` block has holes, and nothing of its body computes until they are filled";
    // (and a constructor that lands at another index than the expected type's: two values again, in a `TypeMismatch`)
    let indexed = "data Q : ℕ → Type 0 where\n  q : (n : ℕ) → Q n\n\nt : (m : ℕ) → Q (unW (wr m))\nt m = q m\n";
    let c = check(&format!("{}{indexed}", helper.replace("BODY", "?")));
    assert_eq!(decl(&c, "t").status, Status::Rejected);
    let said = refusal(decl(&c, "t"));
    assert!(
        said.contains("lands at index") && said.contains(says),
        "{said}"
    );
    let c = check(&format!("{}{indexed}", helper.replace("BODY", "m")));
    assert_eq!(decl(&c, "t").status, Status::Admitted);
    // (a helper with no arguments, of a cubical subtype, behind another definition)
    let c = check(
        "hs : ℕ [ 0 = 1 ↦ zero ]\nhs = ?\n\nabbrev g0 : ℕ\ng0 = hs\n\nt : g0 ≡ zero\nt = λ i. zero\n",
    );
    let said = refusal(decl(&c, "t"));
    assert!(
        said.contains("`hs` stands by its signature alone"),
        "{said}"
    );
    // (a helper that has no hole and merely does not unfold draws no such note)
    let shut = "unV : W → ℕ\nunV (wr m) = m\n\nabbrev g1 : ℕ → ℕ\ng1 m = unV (wr m)\n\nt : (m : ℕ) → g1 m ≡ m\nt m = λ i. m\n";
    let c = check(&format!("{}{shut}", helper.replace("BODY", "m")));
    assert_eq!(decl(&c, "t").status, Status::Rejected);
    let said = refusal(decl(&c, "t"));
    assert!(!said.contains("signature alone"), "{said}");
    for user in users {
        let c = check(&format!("{}{user}", helper.replace("BODY", "?")));
        let t = decl(&c, "t");
        assert_eq!(t.status, Status::Rejected, "{user}");
        assert_eq!(t.errors[0].kind.name(), "BoundaryMismatch", "{user}");
        assert!(refusal(t).contains(says), "{user}: {}", refusal(t));
        let c = check(&format!("{}{user}", helper.replace("BODY", "m")));
        assert_eq!(decl(&c, "t").status, Status::Admitted, "{user}");
    }
}

/// The note on a definition with holes goes by where the two sides of the failed comparison differ: it names what they are stuck on at each judgment that does not hold, down
/// to the one at which conversion answered "different". So the definition may stand further in than a side's head, behind another definition
/// that the refusal shows in its place. And where the sides differ before conversion comes to the definition, it is not named.
#[test]
fn a_refusal_names_the_definition_with_holes_that_its_sides_are_stuck_on_where_they_differ() {
    let above = "data W : Type 0 where\n  wr : ℕ → W\n\nabbrev unW : W → ℕ\nunW (wr m) = BODY\n\nabbrev g : ℕ → ℕ\ng m = unW (wr m)\n\n\
                 data Q : ℕ → Type 0 where\n  q : (n : ℕ) → Q n\n\nabbrev kk : ℕ → (c : ℕ) → c ≡ zero → ℕ\nkk x c e = x\n\n\
                 data Q2 : ℕ → ℕ → Type 0 where\n  q2 : (a b : ℕ) → Q2 a b\n\ndata P : Type 0 where\n  mk : ℕ → ℕ → P\n\n\
                 abbrev pick2 : ℕ → ℕ\npick2 zero = suc zero\npick2 (suc n) = zero\n\n\
                 abbrev k10 : (c : ℕ) → Q (pick2 c) → c ≡ zero → ℕ\nk10 c p e = zero\n\n\
                 abbrev Fib : (A B : Type 0) (f : A → B) (b : B) → Type 0\nFib A B f b = (a : A) × (f a ≡ b)\n\n\
                 abbrev Contr : (C : Type 0) → Type 0\nContr C = (c : C) × ((x : C) → x ≡ c)\n\n\
                 abbrev Eqv : (A B : Type 0) → Type 0\nEqv A B = (f : A → B) × ((b : B) → Contr (Fib A B f b))\n\n\
                 abbrev T : 𝕀 → Type 0\nT i = hcom 0 1 ℕ [ i = 0 ↦ _. ℕ ]\n\n";
    let says = "`unW` stands by its signature alone, since it or its `mutual` block has holes, and nothing of its body computes until they are filled";
    // the text of `t`; the kind of its refusal; whether it is admitted once the hole is filled
    let named = [
        // under a constructor, a λ and a pair, at a boundary
        (
            "t : (m : ℕ) → suc (g m) ≡ suc m\nt m = λ i. suc m\n",
            "BoundaryMismatch",
            true,
        ),
        (
            "t : ◌≡◌ {A = ℕ → ℕ} (λ n. g n) (λ n. n)\nt = λ i. λ n. n\n",
            "BoundaryMismatch",
            true,
        ),
        (
            "t : (m : ℕ) → ◌≡◌ {A = ℕ × ℕ} (g m, zero) (m, zero)\nt m = λ i. (m, zero)\n",
            "BoundaryMismatch",
            true,
        ),
        // at a constructor's index, and in two types
        (
            "t : (m : ℕ) → Q (suc (g m))\nt m = q (suc m)\n",
            "TypeMismatch",
            true,
        ),
        (
            "t : (m : ℕ) → Q m → Q (g m)\nt m x = x\n",
            "TypeMismatch",
            true,
        ),
        // the second index, while the first still waits for a blank
        (
            "abbrev k4 : (c m : ℕ) → Q2 (pick2 c) (g m) → c ≡ zero → ℕ\nk4 c m x e = zero\n\nt : (m : ℕ) → ℕ\nt m = let c : ℕ = _ in k4 c m (q2 (suc zero) m) refl\n",
            "TypeMismatch",
            true,
        ),
        // It goes by the first judgment that does not hold: the second fields differ too, so filling the hole does not mend this one.
        (
            "t : (m : ℕ) → mk (g m) zero ≡ mk m (suc zero)\nt m = λ i. mk m (suc zero)\n",
            "BoundaryMismatch",
            false,
        ),
        // a comparison that had to wait for a blank: a tube against its cap, and one that is worded as the bare pair, `… ≟ …`
        (
            "t : 𝕀 → ℕ\nt = λ i. let c : ℕ = _ in kk (hcom 0 1 c [ i = 0 ↦ j. g zero ]) c refl\n",
            "BoundaryMismatch",
            true,
        ),
        (
            "t : (x : Q (g zero)) → ℕ\nt x = let c : ℕ = _ in k10 c x refl\n",
            "TypeMismatch",
            false,
        ),
        // the premise of a `vin`, and that of a pair in a composite type
        (
            "t : (e : Eqv ℕ ℕ) (m : ℕ) (i : 𝕀) → V i ℕ ℕ e\nt e m i = vin i m (unW (wr (e.0 m)))\n",
            "BoundaryMismatch",
            true,
        ),
        (
            "t : (i : 𝕀) → T i\nt i = (unW (wr zero), zero)\n",
            "BoundaryMismatch",
            true,
        ),
        // On the way to where they differ: the last judgment is `m` against `n`, and above it `unW (wr m)` stands against `unW (wr n)`, which a constant `unW` would make equal.
        // (Filled with `m`, they differ.)
        (
            "t : (m n : ℕ) → suc (g m) ≡ suc (g n)\nt m n = λ i. suc (g n)\n",
            "BoundaryMismatch",
            false,
        ),
        (
            "t : (m n : ℕ) → Q (suc (g m)) → Q (suc (g n))\nt m n x = x\n",
            "TypeMismatch",
            false,
        ),
        // in the code of two eliminations that wait
        (
            "abbrev e1 : ℕ → ℕ\ne1 zero = g zero\ne1 (suc j) = j\n\nabbrev e2 : ℕ → ℕ\ne2 zero = zero\ne2 (suc j) = j\n\nt : (n : ℕ) → suc (e1 n) ≡ suc (e2 n)\nt n = λ i. suc (e2 n)\n",
            "BoundaryMismatch",
            true,
        ),
    ];
    // each refusal of a declaration is asked: two parts of a tuple
    let c = check(&format!(
        "{}t : (m n : ℕ) → (suc (g m) ≡ suc m) × (suc (g n) ≡ suc n)\nt m n = (λ i. suc m, λ i. suc n)\n",
        above.replace("BODY", "?")
    ));
    let both = &decl(&c, "t").errors;
    assert_eq!(both.len(), 2, "{both:?}");
    assert!(both.iter().all(|e| e.words().contains(says)), "{both:?}");
    // in a `mutual` block of functions
    let c = check(&format!(
        "{}mutual\n  data E : Type 0 where\n    ez : E\n    es : O → E\n  data O : Type 0 where\n    os : E → O\n\n\
         mutual\n  t : E → (m : ℕ) → suc (g m) ≡ suc m\n  t ez m = λ i. suc m\n  t (es o) m = u o m\n  u : O → (m : ℕ) → suc (g m) ≡ suc m\n  u (os e) m = t e m\n",
        above.replace("BODY", "?")
    ));
    assert!(
        refusal(decl(&c, "t")).contains(says),
        "{}",
        refusal(decl(&c, "t"))
    );
    for (user, kind, fills) in named {
        let c = check(&format!("{}{user}", above.replace("BODY", "?")));
        let t = decl(&c, "t");
        assert_eq!(t.status, Status::Rejected, "{user}");
        assert_eq!(t.errors[0].kind.name(), kind, "{user}");
        assert!(refusal(t).contains(says), "{user}: {}", refusal(t));
        let c = check(&format!("{}{user}", above.replace("BODY", "m")));
        let admitted = decl(&c, "t").status == Status::Admitted;
        assert_eq!(admitted, fills, "{user}: {}", refusal(decl(&c, "t")));
    }
    // Other refusals that go through the door (`error::Why`): a binder's annotation; a written motive at its scrutinee; where a `com` lands; a call whose
    // implicit argument is written otherwise than the expected type has it. Each row names its refusal's kind and part of the sentence that it must reach: a text that another sentence refuses would
    // show nothing of its door.
    let doors = [
        (
            "t : (m : ℕ) → Q m → ℕ\nt m = λ (x : Q (g m)). zero\n",
            "TypeMismatch",
            "this binder is annotated `",
        ),
        (
            "t : (m n : ℕ) → Q m\nt m n = elim n as (λ _. Q (g m)) [ zero ↦ q (g m) | suc (k → h) ↦ h ]\n",
            "TypeMismatch",
            "the `as` motive at the scrutinee gives `",
        ),
        (
            "t : (m : ℕ) → Q m → Q m\nt m x = com 0 1 (_. Q (g m)) x [ ]\n",
            "TypeMismatch",
            "this `com` lands in `",
        ),
        (
            "data P3 (A : Type 0) (n : ℕ) : Type 0 where\n  mkp : P3 A n\n\nabbrev ff : {A : Type 0} → A → {b : ℕ} → P3 A b\nff x {b = b} = mkp\n\n\
             t : (m : ℕ) → P3 (ℕ → ℕ) m\nt m = ff (λ x. x) {b = g m}\n",
            "TypeMismatch",
            "`{b = ",
        ),
        // the two sides of a composite pair
        (
            "abbrev pick3 : ℕ → ℕ → ℕ\npick3 zero m = m\npick3 (suc k) m = zero\n\nabbrev T2 : 𝕀 → 𝕀 → Type 0\nT2 i j = hcom 0 1 ℕ [ i = 0 ↦ _. ℕ | j = 0 ↦ _. ℕ ]\n\n\
             abbrev kT : (i j : 𝕀) → T2 i j → (c : ℕ) → c ≡ zero → ℕ\nkT i j x c e = zero\n\n\
             t : (m : ℕ) → 𝕀 → 𝕀 → ℕ\nt m = λ i j. let c : ℕ = _ in kT i j ([ i = 0 ↦ g m | j = 0 ↦ m ], pick3 c m) c (λ _. zero)\n",
            "BoundaryMismatch",
            "the two sides of this pair must agree",
        ),
    ];
    for (user, kind, holds) in doors {
        let c = check(&format!("{}{user}", above.replace("BODY", "?")));
        let t = decl(&c, "t");
        assert_eq!(t.status, Status::Rejected, "{user}");
        assert_eq!(t.errors[0].kind.name(), kind, "{user}");
        assert!(refusal(t).contains(holds), "{user}: {}", refusal(t));
        assert!(refusal(t).contains(says), "{user}: {}", refusal(t));
        let c = check(&format!("{}{user}", above.replace("BODY", "m")));
        assert_eq!(
            decl(&c, "t").status,
            Status::Admitted,
            "{user}: {}",
            refusal(decl(&c, "t"))
        );
    }
    // the equivalence of a `vproj`, whose reason went into its error past the door until the reason itself became a `Why`
    let vproj = |body: &str| {
        check(&format!(
            "{}abbrev selE : W → Eqv ℕ ℕ → Eqv ℕ ℕ\nselE (wr m) e = {body}\n\n\
             t : (e : Eqv ℕ ℕ) (m : ℕ) (i : 𝕀) (v : V i ℕ ℕ e) → ℕ\nt e m i v = vproj i v (selE (wr m) e)\n",
            above.replace("BODY", "m")
        ))
    };
    let c = vproj("?");
    let said = refusal(decl(&c, "t"));
    assert!(
        said.contains("the equivalence given to this `vproj`, `"),
        "{said}"
    );
    assert!(said.contains(&says.replace("unW", "selE")), "{said}");
    assert_eq!(decl(&vproj("e"), "t").status, Status::Admitted);
    // The two sides differ before conversion comes to `unW`: a constructor against another, with the call beneath one of them; first components or fields, with the call
    // in the second; an index that the message does not speak of. (The text of each hides `unW` behind another definition, so the sides as written do not show it.)
    let not_named = [
        "abbrev h : ℕ → ℕ\nh m = suc (unW (wr m))\n\nt : (m : ℕ) → h m ≡ zero\nt m = λ i. zero\n",
        "abbrev h : ℕ → ℕ\nh m = suc (unW (wr m))\n\nt : (m : ℕ) → Q zero → Q (h m)\nt m x = x\n",
        "abbrev h : ℕ → ℕ × ℕ\nh m = (zero, unW (wr m))\n\nt : (m : ℕ) → ◌≡◌ {A = ℕ × ℕ} (h m) (suc zero, m)\nt m = λ i. (suc zero, m)\n",
        "t : (m : ℕ) → mk zero (g m) ≡ mk (suc zero) m\nt m = λ i. mk (suc zero) m\n",
        "abbrev k4 : (c m : ℕ) → Q2 (g m) zero → ℕ\nk4 c m x = zero\n\nt : (m : ℕ) → ℕ\nt m = let c : ℕ = _ in k4 c m (q2 (pick2 c) (suc zero))\n",
    ];
    for user in not_named {
        let c = check(&format!("{}{user}", above.replace("BODY", "?")));
        let t = decl(&c, "t");
        assert_eq!(t.status, Status::Rejected, "{user}");
        assert!(
            !refusal(t).contains("signature alone"),
            "{user}: {}",
            refusal(t)
        );
    }
}

/// A refusal of the kernel's inside a declaration's elaboration names a definition with holes among the terms that it shows: here the
/// motive of an `rw`. The text is a fixture with one helper's body made a hole; as it stands the fixture is admitted.
#[test]
fn a_refusal_of_the_kernels_names_a_definition_with_holes_that_it_shows() {
    let whole =
        include_str!("../../../../fixtures/surface/accept/core/RwLeavesOpenWhatItOpened.antt");
    let body = "drops' n b = (nothing , (b , nothing))";
    assert!(whole.contains(body));
    let c = check_alone(&whole.replace(body, "drops' n b = ?"), None);
    let says = "`drops'` stands by its signature alone, since it or its `mutual` block has holes";
    let told: Vec<String> = (c.decls.iter())
        .filter(|d| d.errors.iter().any(|e| e.words().contains(says)))
        .map(|d| format!("{}: {}", d.name, d.errors[0].kind.name()))
        .collect();
    assert_eq!(
        told,
        [
            "two: RewriteMotiveIllTyped",
            "two-list: RewriteMotiveIllTyped"
        ]
    );
    let c = check_alone(whole, None);
    assert!(c.decls.iter().all(|d| d.status == Status::Admitted));
}

/// A hole in an earlier declaration costs a later one nothing, and turns no right sketch into a refusal. In the first two texts the clause compiler's first
/// attempt reads the call's last argument at `F 0`, which is refused: by a constructor's index, and by the mode switch's mismatch. That refusal is caught, and the next attempt takes
/// the call. What a definition with holes may have to do with a refusal is therefore not sought where the refusal is made: with `unW` holed and with `unW` filled, `f` takes the
/// same steps, and at every step limit it ends alike. So too a member of a `mutual` block that is refused for good, in the third text.
#[test]
fn a_refusal_that_is_caught_costs_nothing_for_the_holes_of_earlier_declarations() {
    let above = "data W : Type 0 where\n  wr : ℕ → W\n\nabbrev unW : W → ℕ\nunW (wr m) = BODY\n\n\
                 data Q : ℕ → Type 0 where\n  q : (n : ℕ) → Q n\n\n\
                 abbrev dbl : ℕ → ℕ\ndbl zero = zero\ndbl (suc n) = suc (suc (dbl n))\n\n\
                 abbrev bigA : ℕ\nbigA = dbl (dbl (dbl (dbl (suc (suc zero)))))\n\nabbrev bigB : ℕ\nbigB = suc bigA\n\n\
                 abbrev F : ℕ → Type 0\nF zero = Q bigA\nF (suc n) = Q bigB\n\n";
    let sketches = [
        "abbrev f : (n : ℕ) → ℕ → F n → ℕ\nf zero zero x = zero\nf zero (suc b) x = f ? b (q bigB)\nf (suc a) zero x = zero\nf (suc a) (suc b) x = zero\n",
        "abbrev f : (n : ℕ) → ℕ → Q bigB → F n → ℕ\nf zero zero y x = zero\nf zero (suc b) y x = f ? b y y\nf (suc a) zero y x = zero\nf (suc a) (suc b) y x = zero\n",
        "mutual\n  f : ℕ → Q bigA\n  f zero = q bigB\n  f (suc k) = q bigA\n\n  s : ℕ → ℕ\n  s zero = zero\n  s (suc n) = s n\n",
    ];
    let run = |text: &str, steps: Option<u64>| {
        let src = format!("{PRE}{text}");
        antt_terms::with_large_stack(move |stack| {
            let limits = antt_terms::store::Limits::on(stack);
            let limits = steps.map_or(limits, |steps| limits.with_max_steps(steps));
            check_file_with(
                &src,
                CheckOptions {
                    allow_holes: true,
                    ..CheckOptions::under(limits)
                },
            )
        })
    };
    for sketch in sketches {
        let [holed, filled] =
            ["?", "m"].map(|body| format!("{}{sketch}", above.replace("BODY", body)));
        let took = |c: &Checked| (decl(c, "f").status, decl(c, "f").steps.elaboration);
        let (whole, beside) = (run(&filled, None), run(&holed, None));
        let ends = match sketch.starts_with("mutual") {
            true => Status::Rejected,
            false => Status::HasHoles,
        };
        assert_eq!(took(&whole).0, ends, "{sketch}");
        // (the member is refused for a comparison, not for the block's shape)
        if ends == Status::Rejected {
            assert_eq!(decl(&whole, "f").errors[0].kind.name(), "TypeMismatch");
        }
        assert_eq!(took(&whole), took(&beside), "{sketch}");
        // (every limit from well below what `f` takes to a little past it)
        let takes = took(&whole).1;
        for limit in (takes / 2..takes + 200).step_by(7) {
            let ends = |c: &Checked| {
                let f = decl(c, "f");
                (
                    f.status,
                    f.errors.first().map(|e| e.kind.name().to_string()),
                )
            };
            let (filled, holed) = (run(&filled, Some(limit)), run(&holed, Some(limit)));
            assert_eq!(ends(&filled), ends(&holed), "{sketch} at {limit}");
        }
    }
}

/// A call that writes more arguments than its head takes is told so, beside the refusal of the argument that does not fit its place. With
/// an argument too many, the one that is refused is seldom the one too many.
#[test]
fn a_call_with_an_argument_too_many_is_told_so() {
    let above = "data Bool : Type 0 where\n  true false : Bool\n\ndata Unit : Type 0 where\n  tt : Unit\n\ndata Empty : Type 0 where\n\n\
                 So : Bool → Type 0\nSo true = Unit\nSo false = Empty\n\neven : ℕ → Bool\neven zero = true\neven (suc n) = false\n\n\
                 below : (a b : ℕ) → So (even a) → ℕ\nbelow a b t = a\n\nidf : {A : Type 0} → A → A\nidf x = x\n\n\
                 abbrev Fun : Type 0\nFun = ℕ → ℕ\n\nk : ℕ → Fun\nk n = λ m. n\n\nShut : Type 0\nShut = ℕ → ℕ\n\nks : ℕ → Shut\nunfolding Shut\nks n = λ m. n\n\n\
                 sq : (a : ℕ) → (i j : 𝕀) → ℕ [ i = 0 ↦ a ]\nsq a = λ i j. a\n\nflat : ℕ → (i j : 𝕀) → ℕ [ i = 0 ↦ zero ]\nflat a = λ i j. zero\n\ndep : (a : ℕ) → a ≡ a → ℕ\ndep a p = a\n\n\
                 app : {A B : Type 0} → (A → B) → A → B\napp f x = f x\n\nplus : ℕ → ℕ → ℕ\nplus n m = n\n\n\
                 abbrev Pick : Bool → Type 0\nPick true = ℕ → ℕ\nPick false = ℕ\n\nchosen : (c : Bool) → Pick c\nchosen true = λ n. n\nchosen false = zero\n\n";
    // (a control: what the rows call is there to be called)
    for d in &check(above).decls {
        assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
    }
    let told = |body: &str| {
        let c = check(&format!(
            "{above}t : (a b : ℕ) (i : 𝕀) → So (even a) → ℕ\nt a b i h = {body}\n"
        ));
        let d = decl(&c, "t");
        let first = d.errors.first();
        (
            d.status,
            first.map_or_else(String::new, |e| e.kind.name().to_string()),
            first.map_or_else(String::new, |e| e.words().into_owned()),
            first.map_or_else(Vec::new, |e| e.lines(0)),
        )
    };
    let left_over =
        |n: &str, head: &str| format!(" — this call writes {n} more than `{head}` takes");
    let also = |head: &str| {
        format!(
            " — this call also writes 1 explicit argument more than `{head}` takes: an argument after an extra one stands at the wrong place, so an extra one may be this argument or one before it"
        )
    };
    // the author's shape: `true` stands where the proof is wanted. The clause comes before the hint on what does not unfold
    let (_, kind, words, lines) = told("below a b true h");
    assert_eq!(kind, "ConstructorOfWrongType");
    assert!(words.contains(&also("below")), "{words}");
    assert!(
        words.find(&also("below")) < words.find(" — to compute this type further"),
        "{words}"
    );
    assert!(
        lines[0].starts_with("`true`, a constructor of `Bool`, is checked against"),
        "{lines:#?}"
    );
    // every argument fits its place, and some are left over
    let (_, kind, words, _) = told("below a b h h");
    assert_eq!(kind, "ExpectedFunctionType");
    assert!(
        words.ends_with(&left_over("1 explicit argument", "below")),
        "{words}"
    );
    assert!(
        told("below a b h h a")
            .2
            .ends_with(&left_over("2 explicit arguments", "below"))
    );
    // an implicit argument is not counted, written or not: left out, `true` fits and `a` is left over; written, `true` is refused
    assert!(
        told("idf true a")
            .2
            .ends_with(&left_over("1 explicit argument", "idf"))
    );
    assert!(told("idf {A = ℕ} true a").2.ends_with(&also("idf")));
    // Not said, since the call is not over: a result that computes to a function type; a signature that ends in an extension type, whose dimensions the skeleton leaves out.
    // Nor where antt cannot tell: a result that is stuck, on a definition which does not unfold here or on a variable; a type that depends on the refused argument, or on
    // what the refused argument has determined.
    assert_eq!(told("k a b").0, Status::Admitted);
    assert_eq!(told("app plus a b").0, Status::Admitted);
    // (Each row says what its refusal begins with: a row that is refused for something else would show nothing by the clause's absence.)
    let refused_true = "`true`";
    let applied = "write the line `unfolding Shut` under the signature, as its one such line: a trial run with it got past this refusal; this is applied to an argument but has type";
    for (body, kind, begins) in [
        ("k true b", "ConstructorOfWrongType", refused_true),
        ("sq true i i", "ConstructorOfWrongType", refused_true),
        // (the type after the refused argument does not mention it, so the walk comes to the extension type itself)
        ("flat true i i", "ConstructorOfWrongType", refused_true),
        ("ks true b", "ConstructorOfWrongType", refused_true),
        ("dep true refl b", "ConstructorOfWrongType", refused_true),
        ("app true a b", "TypeMismatch", refused_true),
        ("ks a b", "ExpectedFunctionType", applied),
    ] {
        let (status, its_kind, words, _) = told(body);
        assert_eq!(status, Status::Rejected, "{body}");
        assert_eq!(its_kind, kind, "{body}: {words}");
        assert!(words.starts_with(begins), "{body}: {words}");
        assert!(!words.contains("more than"), "{body}: {words}");
    }
    // (stuck on a variable of the declaration's own: with `true` for `c` the call is right)
    let c = check(&format!(
        "{above}t : (c : Bool) → ℕ → ℕ\nt c a = chosen c a\n"
    ));
    let e = &decl(&c, "t").errors[0];
    assert_eq!(e.kind.name(), "ExpectedFunctionType", "{}", e.words());
    assert!(
        e.words()
            .starts_with("this is applied to an argument but has type `Pick c`"),
        "{}",
        e.words()
    );
    assert!(!e.words().contains("more than"), "{}", e.words());
    // nor of a call that writes as many as its head takes; nor of a refusal further in, which is not this call's
    for body in ["below a b true", "below a (suc true) h h"] {
        let (status, kind, words, _) = told(body);
        assert_eq!(
            (status, &*kind),
            (Status::Rejected, "ConstructorOfWrongType"),
            "{body}: {words}"
        );
        assert!(!words.contains("more than"), "{body}: {words}");
    }
    // an argument that is itself a call with an argument left over: that call is told, and the one around it, which is over too, is not told beside it
    let (_, kind, words, _) = told("plus (plus a b a) b a");
    assert_eq!(kind, "ExpectedFunctionType");
    assert_eq!(words.matches("more than").count(), 1, "{words}");
    assert!(
        words.ends_with(&left_over("1 explicit argument", "plus")),
        "{words}"
    );
    // a recursive call, of which the clause compiler reads the arguments after the one that it recurs on
    let c = check("add : ℕ → ℕ → ℕ\nadd zero m = m\nadd (suc n) m = add n m m\n");
    let said = refusal(decl(&c, "add"));
    assert!(
        said.ends_with(&left_over("1 explicit argument", "add")),
        "{said}"
    );
    // a constructor's call, a λ, a type that is a variable; and the same calls with the right count
    let more = "data L : Type 0 where\n  nil : L\n  cons : ℕ → L → L\n\ntw : ℕ → (ℕ → ℕ) → ℕ\ntw n f = f n\n\nid2 : (A : Type 0) → A → A\nid2 A a = a\n\n";
    for (text, ends) in [
        ("t : L → L\nt xs = cons zero zero xs\n", Some(also("cons"))),
        ("t : L → L\nt xs = cons zero zero\n", None),
        ("t : L → L\nt xs = cons zero (cons nil xs) xs\n", None),
        ("t : ℕ\nt = tw (λ x. x) zero (λ x. x)\n", Some(also("tw"))),
        ("t : ℕ\nt = tw (λ x. x) (λ x. x)\n", None),
        (
            "t : (A : Type 0) → A → A\nt A a = id2 A a zero\n",
            Some(left_over("1 explicit argument", "id2")),
        ),
        (
            "t : (A : Type 0) → A → A\nt A a = id2 A zero a\n",
            Some(also("id2")),
        ),
    ] {
        let said = refusal(decl(&check(&format!("{more}{text}")), "t"));
        match ends {
            Some(ends) => assert!(said.contains(&ends), "{text}{said}"),
            None => assert!(!said.contains("more than"), "{text}{said}"),
        }
    }
    // a lemma that ends in an equation: told when a term follows its last argument, or when an earlier argument is refused and terms alone follow; not told of a blank, a hole, a
    // dimension, or a path that was given no argument before the term; and no count at a path that may give a function
    let lemmas = "lem : (a : ℕ) → a ≡ a\nlem a = refl\n\nif : (a : ℕ) → a ≡ a → a ≡ a\nif a h = h\n\nfe : (a : ℕ) → a ≡ a → (i : 𝕀) → (ℕ → ℕ) [ ]\nfe a h = λ i x. x\n\n\
                  line : (P : Path (Type 0) ℕ (ℕ → ℕ)) → (a : ℕ) → a ≡ a → (i : 𝕀) → P i [ ]\nline P a h = λ i. coe 0 i (j. P j) a\n\n\
                  t : (a b : ℕ) (i : 𝕀) → a ≡ a → ((y : ℕ) → y ≡ y) → ℕ\n";
    let a_path = |of: &str| {
        format!(
            " — the call{of} is already a path here (a proof of an equation is one), and a path takes a dimension next: this argument may be one too many, or a dimension may be missing before it"
        )
    };
    for (body, ends) in [
        ("lem a b", Some(a_path(" of `lem`"))),
        ("lem a (suc b)", Some(a_path(" of `lem`"))),
        ("k a b", Some(a_path(""))),
        ("lem a _", None),
        ("lem a ?", None),
        ("lem a (i ∧ i)", None),
        ("h b", None),
        ("if a b h", Some(also("if"))),
        ("if a b 7", Some(also("if"))),
        ("if a b i", None),
        ("if a b b i", None),
        ("fe a b b", None),
        ("line ? a b b", None),
    ] {
        let c = check(&format!("{lemmas}t a b i h k = {body}\n"));
        assert_eq!(decl(&c, "line").status, Status::Admitted);
        let said = refusal(decl(&c, "t"));
        match ends {
            Some(ends) => assert!(said.contains(&ends), "{body}: {said}"),
            None => assert!(
                !said.contains("more than") && !said.contains("too many"),
                "{body}: {said}"
            ),
        }
    }
    // a proof's place is no written argument's
    let c = check("f : (i : 𝕀) → [ i = 0 ] → ℕ → ℕ\nf i n = n\n\nt : ℕ → ℕ → ℕ\nt a b = f 0 a b\n");
    let said = refusal(decl(&c, "t"));
    assert!(
        said.ends_with(&left_over("1 explicit argument", "f")),
        "{said}"
    );
}

/// `{-` opens a comment, also where a brace and a name were meant.
#[test]
fn a_brace_before_a_dash_is_told_to_leave_a_space() {
    let stopped = |text| {
        check_alone(text, None)
            .stopped
            .expect("it does not lex")
            .words()
            .into_owned()
    };
    let advice = "leave a space: `{ -`";
    assert!(stopped("open r use f.{-x, y}\n").contains(advice));
    assert!(!stopped("{- never closed\n").contains(advice));
}

/// A type that stands inside another type in its own field: the refusal's kind and its first words, on one line and in lines, say that nested recursion is not supported, and
/// nothing in it says that the type is not strictly positive, which it may well be. What to write instead comes after the sentence.
#[test]
fn a_type_inside_another_type_in_its_own_field_is_told_of_nested_recursion_first() {
    let list = "data List (A : Type 0) : Type 0 where\n  nil : List A\n  cons : A → List A → List A\n\nabbrev Same : Type 0 → Type 0\nSame A = A\n\n";
    let first = "nested recursion is not supported: here `T` stands inside another type, `";
    // the field; what the way round begins with, or holds
    for (field, way) in [
        (
            "List T",
            "if `List` only stores values of the type being declared, declare a copy of it",
        ),
        ("ℕ → List T", "and write the copy for `List T`"),
        ("ℕ × T", "give the constructor one field for each component"),
        (
            "Same T",
            "`Same` is a definition, which antt does not look through here",
        ),
    ] {
        let c = check(&format!(
            "{list}data T : Type 0 where\n  leaf : T\n  node : ({field}) → T\n"
        ));
        let e = &decl(&c, "T").errors[0];
        assert_eq!(e.kind.name(), "NestedRecursion", "{field}");
        assert!(e.words().starts_with(first), "{field}: {}", e.words());
        let lines = e.lines(0);
        assert!(lines[0].starts_with(first), "{field}: {lines:#?}");
        let at = lines.iter().position(|l| l.contains(way));
        assert!(at.is_some_and(|at| at > 0), "{field}: {lines:#?}");
        assert!(
            !e.words().contains("not strictly positive"),
            "{field}: {}",
            e.words()
        );
    }
    // a truly negative occurrence is what it was, also where another type stands inside it or around it
    for field in ["T → ℕ", "List T → ℕ", "List (T → ℕ)"] {
        let c = check(&format!(
            "{list}data T : Type 0 where\n  leaf : T\n  node : ({field}) → T\n"
        ));
        let e = &decl(&c, "T").errors[0];
        assert_eq!(e.kind.name(), "NotStrictlyPositive", "{field}");
        assert!(
            e.words().contains("(strict positivity)"),
            "{field}: {}",
            e.words()
        );
    }
    // nothing that a type can be headed by: no nesting, and a kind that says "against the text" to a front end
    for field in ["(T , T)", "cons T nil", "λ X. T"] {
        let c = check(&format!(
            "{list}data T : Type 0 where\n  leaf : T\n  node : ({field}) → T\n"
        ));
        let e = &decl(&c, "T").errors[0];
        assert_eq!(e.kind.name(), "NotASignature", "{field}: {}", e.words());
        assert!(
            e.words().contains("is not of that form"),
            "{field}: {}",
            e.words()
        );
        assert!(
            !e.words().contains("nested recursion"),
            "{field}: {}",
