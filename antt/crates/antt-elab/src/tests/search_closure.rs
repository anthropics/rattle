



























            "(k : Kind) (n : ℕ) (xs : L) → xs ≡ down some → k ≡ C n → n ≡ code-of k\nit k n xs much arm",
            "(k : Kind) (xs : L) → k ≡ A → xs ≡ down some → zero ≡ code-of k\nit k xs arm much",
            "(k : Kind) (xs : L) → xs ≡ down some → Arm k B → suc zero ≡ code-of k\nit k xs much arm",
            "(k : Kind) (xs : L) → xs ≡ down some → k ≡ A → zero ≡ code-of k\nit k xs much arm",
            "(k : Kind) (xs : L) → xs ≡ down some → k ≡ A → zero ≡ code-of k\nit k xs much arm",
            "(k : Kind) (xs : L) → xs ≡ down some → k ≡ B → suc (suc zero) ≡ suc (code-of k)\nit k xs much arm",
            "cc",
            "data Tag (n : ℕ) : Type 0 where\n  tag : Tag n\n\nit : (a b : ℕ) → {hypotheses}a ≡ b\nit a b {names}= {call}"
            "search",
            "search",
            "search",
            "search",
            "search",
            "{idle_path}it : (f : ℕ → Known) → (f zero).y ≡ (f zero).w\nit f = search {list}"
            "{list}: {beside}"
            "{text}"
            "{text}"
            "{text}: {}",
            && cut_short.contains("Not every way was tried"),
            && read.contains("congruence closure, which found this proof"),
            (d.status, super::search::own_steps(d))
            (it.status, it.kind),
            (it.status, it.kind),
            (it.status, it.kind),
            (Status::Admitted, None),
            (Status::Rejected, Some(EK::NoProofFound)),
            (Status::Rejected, Some(EK::NoProofFound)),
            .to_string(),
            beside.contains("`search` made no use of `same`"),
            format!("(t{n} : Tag {index}) → t{n} ≡ tag → ")
            found: first.map(|e| e.message.finding()).unwrap_or_default(),
            it.found
            kind: first.map(|e| e.kind.clone()),
            let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
            let d = (c.decls.iter().find(|d| d.name == "it")).expect("`it` has a report");
            let index = (0..n).fold(large.clone(), |inner, _| format!("(suc {inner})"));
            notes: d.notes.iter().map(|(_, m)| m.to_string()).collect(),
            status: d.status,
            words: first.map(|e| e.words().into_owned()).unwrap_or_default(),
         abbrev mk : (x : ℕ) → Tag {large}\nmk = λ x. tag\n\n\
         it : (a b : E) (g : (x : ℕ) → Tag {large}) (u v : ℕ) (f : ℕ → ℕ) → mk ≡ g → pick u v ≡ u → ◌≡◌ {{A = ℕ → ℕ}} (λ x. suc (seq endless x)) f → Empty → a ≡ b\n\
         it : Tag → V zero → E\nit q x = search only (step, fin, x, q)"
         it a b g u v f e1 e2 e3 z = search"
         step : ⦃t : Tag⦄ {n : ℕ} → V n → W n\nstep ⦃t⦄ _ = w t.tag\n\nfin : {n : ℕ} → W n → E\nfin _ = Q\n\n\
        "(k : Kind) (n : ℕ) (xs : L) → xs ≡ down some → k ≡ C n → suc n ≡ code-of k\nit k n xs much arm",
        "(k : Kind) (xs : L) → xs ≡ down some → k ≡ B → zero ≡ code-of k\nit k xs much arm",
        "`search` broke off",
        "axiom known : Known\n\nit : known.y ≡ known.w\nit = search known",
        "axiom p : E\naxiom y : ℕ\naxiom w : ℕ\naxiom matched : p ≡ P y\naxiom required : p ≡ P w\n\nit : y ≡ w\nit = search (matched, required)",
        "data Tag (n : ℕ) : Type 0 where\n  tag : Tag n\n\ndata Empty : Type 0 where\n\nabbrev seq : ℕ → ℕ → ℕ\nseq zero y = y\nseq (suc _) y = y\n\n\
        "it : (a b : ℕ) → a ≡ b → E → ℕ → Known\nit a b p e n = search",
        "it : (a b : ℕ) → a ≡ b\nit a b = search",
        "it : (c : Known) → c.y ≡ c.w\nit c = search",
        "it : (c : Known) → pick c.y endless ≡ pick (pick c.w endless) endless\nit c = search",
        "it : (f : ℕ → Known) → (f zero).y ≡ (f zero).w\nit f = search (f zero)",
        "it : (f : ℕ → ℕ) (a b : ℕ) → f (pick a endless) ≡ f b\nit f a b = search",
        "it : (f : ℕ → ℕ) (a b c : ℕ) → a ≡ b → c ≡ b → f a ≡ f c\nit f a b c p q = search",
        "it : (f : ℕ → ℕ) (a b c : ℕ) → a ≡ b → f (pick a endless) ≡ f c\nit f a b c p = search",
        "it : (k : Kind) (c : Arm k A) → zero ≡ code-of k\nit k c = let e = c.given in search",
        "it : (k : Kind) (c : Arm k A) → zero ≡ code-of k\nit k c = search",
        "it : (k : Kind) (n : ℕ) (c : Arm k (C n)) → n ≡ code-of k\nit k n c = search",
        "it : (k : Kind) → k ≡ A → zero ≡ code-of k\nit k e = search",
        "it : (k : ℕ) → {l} ≡ {r} → k ≡ zero\nit k e = search"
        "it : (lemma : (n : ℕ) → suc n ≡ suc n) {arm}\nit lemma p y w m r = search (lemma, m)"
        "it : (p : E) (w : ℕ) → p ≡ Q → p ≡ P w → zero ≡ w\nit p w m r = search",
        "it : (p : E) (y w : ℕ) → (y ≡ y) × (p ≡ P y → p ≡ P w → y ≡ w)\nit p y w = search",
        "it : (p : E) (y w : ℕ) → p ≡ P y → p ≡ P w → y ≡ w\nit = cc",
        "it : (p : E) (y w : ℕ) → p ≡ P y → p ≡ P w → y ≡ w\nit p y w = search",
        "it : (p : E) (y w : ℕ) → p ≡ P y → p ≡ P w → y ≡ w\nit p y w m r = search",
        "it : (R : ℕ → Type 0) (by : (y w : ℕ) → y ≡ w → R w) (p : E) (y w : ℕ) → p ≡ P y → p ≡ P w → R w\nit R by p y w m r = search by",
        "it : (t : (n : ℕ) → T n) (f : ℕ → ℕ) (m n : ℕ) → suc m ≡ suc n → f (t (suc m)) ≡ f (t (suc n))\nit t f m n p = search",
        "it : (y : ℕ) → suc y ≡ zero → ⊥\nit = cc",
        "it : (y w : ℕ) → ℕ × (w ≡ y) → y ≡ w\nit y w = cc",
        "it : (y w v : ℕ) (f : ℕ → y ≡ w) → w ≡ v → v ≡ y\nit y w v f = cc (f y)",
        "record Tag : Type 0 where\n  tag : ℕ\n\ndata V (n : ℕ) : Type 0 where\n  v : V n\n\ndata W (n : ℕ) : Type 0 where\n  w : ℕ → W n\n\n\
        "What the searches had come to: `search`: no proof of `f x ≡ f y` was found",
        "while deciding whether congruence closure joins the goal's two sides, for `search`",
        "wrap : {b c x : ℕ} → (b ≡ x → b ≡ c) → x ≡ c → ℕ\nwrap f p = zero\n\nit : (b c : ℕ) → c ≡ c → ℕ\nit b c p = wrap {b = b} {c = c} (cc) p",
        "{apart}"
        "{broken_off}"
        "{cut_short}"
        "{ill_typed}"
        "{read}"
        "{}",
        (
        (
        (
        (
        (
        (
        (it.status, it.kind),
        (Status::Rejected, Some(EK::NoProofFound)),
        )
        ));
        ),
        ),
        ),
        ),
        ),
        ),
        );
        );
        );
        );
        .collect();
        .map(|n| {
        // (a function type that ends in a path: `search` enters it, and the closure is not asked under `search`'s own binders)
        // (a lemma's premise)
        // (a part that is one)
        // (A table function's arms. An equation has put a constructor in `k`'s place, and `code-of` computes there: the equation a hypothesis, a field, a field with a bound value, a `let`.)
        // (before the arm's equation, and after it)
        // (by declared names that are paths as they stand)
        // (by the fields of a hypothesis; by transitivity and congruence alone)
        // (by the fields of a listed term and of a listed name that are records, which no hypothesis's field is)
        // (it waits for `x`, as under a λ)
        // (Past the small shares the goal's sides are computed at their heads. Each throws away parts that would take the whole call, and the two are of unlike shapes, so congruence does not do.)
        // (the arm's equation is a field of a record; the arm binds a field)
        // (the term that is stuck stands under a constructor)
        // (the two arms: a constructor is injective; two constructors are apart)
        antt_terms::with_large_stack(move |_| {
        apart.contains("Congruence closure does not join the two sides: `cc` in place of `search` goes further, and says which equations it took"),
        assert!(
        assert!(!beside.contains("`f zero`"), "{list}: {beside}");
        assert!(!said.contains("ongruence closure"), "{text}: {said}");
        assert!(it.words.contains(part), "{part}: {}", it.words);
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(it.found.contains("bind them, `λ x. search …`"), entered);
        assert_eq!(it.status, Status::Admitted, "{text}: {}", it.found);
        assert_eq!(it.status, Status::Admitted, "{text}: {}", it.found);
        assert_eq!(it.status, Status::Admitted, "{text}: {}", it.words);
        broken_off.contains("Not every way was tried"),
        cut_short.contains("`cc` in place of `search` goes further, and says what it left out")
        format!(
        format!("(double {inner})")
        format!("(double {inner})")
        ill_typed.contains("Congruence closure joins the goal's two sides, but no proof that it gives is well typed"),
        it.found
        it.notes.join("\n")
        let beside = notes(format!(
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = (c.decls.iter().find(|d| d.name == "it")).expect("`it` has a report");
        let entered = text.ends_with("w = search");
        let first = d.errors.first();
        let it = told(&text);
        let it = told(&text);
        let it = told(&text);
        let it = told(text);
        let it = told(text);
        let it = told(text);
        let said = told(text).found;
        let src = format!("{PRE}\n{text}\n");
        let text = format!("{MUCH}\nit : {signature} = search");
        let text = format!("{MUCH}\nit : {signature} = {by}");
        notes("it : (f : ℕ → Known) → (f zero).y ≡ (f zero).w\nit f = search (f zero)".to_string());
        read.contains("so the proof that it found is part of what others read")
        Status::Admitted
        Status::Rejected
        Told {
        told(&format!("{MUCH}\nit : {under_a_function} = cc")).status,
        told(&format!("{MUCH}\nit : {under_a_function} = search")).status,
        }
        })
        })
    )
    )
    ))
    ));
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    .found;
    .found;
    .found;
    // (a bound of the walk over the fields leaves something out too)
    // (a false twin of each kind is refused)
    // (a listed record of which the proof took a field was of use)
    // (a small share has left something out, so `cc` would compute more)
    // (a term that fills an argument of a lemma which runs forward was of use)
    // (an entry that ends in a path and rewrites nothing is told where no proof is found, which is not so here; a marked one is told in any case)
    // (an entry that the proof did not take is told as idle, and one that it took is not)
    // (beside a path that the proof did not take, before the record or after it, the path alone is told; and a listed record of which no field was taken is told)
    // (each hypothesis stands at a type of its own, whose index is a numeral of 131,072 and more: far longer to read than either bound allows)
    // (eight readings that are thrown away)
    // (the false twin of a table function's arm)
    // (the laws of constructors were broken off)
    // (there are equations, and they leave the sides apart)
    // (there is no equation to go by, and then nothing is computed either; the goal is no path)
    // (they join the sides, and the types bear no proof that is read off: `t` of the equation's line stands at a type that is stuck)
    // (Under a stuck head nothing is computed ahead: a part there may be one that the proof has no need of, and nothing bounds what it takes. `cc` comes to it in its whole turn.)
    // (where others read the proof, the note says what found it)
    /// of its first error: the kind, what it found, and all its words
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    ] {
    antt_terms::with_large_stack(move |_| {
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(!forward.contains("made no use of"), "{forward}");
    assert!(!idle.contains("`m`"), "{idle}");
    assert!(!record.contains("made no use of"), "{record}");
    assert!(!unmarked.contains("does not rewrite by"), "{unmarked}");
    assert!(by_cc > by_search + 30_000, "{by_cc} steps");
    assert!(by_search < 120_000, "{by_search} steps");
    assert!(idle.contains("`search` made no use of `lemma`"), "{idle}");
    assert!(it.found.contains("were taken: `y ≡ w`"), "{}", it.found);
    assert!(marked.contains("`search` does not rewrite by"), "{marked}");
    assert!(other.contains("`search` made no use of `d`"), "{other}");
    assert!(walked.contains("Not every way was tried"), "{walked}");
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(it.kind, Some(EK::TacticRefused), "{}", it.words);
    assert_eq!(status, Status::Rejected);
    assert_eq!(status, Status::Rejected);
    assert_eq!(told.status, Status::Admitted, "{}", told.words);
    const MUCH: &str = "data L : Type 0 where
    for (signature, by) in [
    for list in ["(f zero, same)", "(same, f zero)"] {
    for part in [
    for signature in [
    for text in [
    for text in [
    for text in [
    for text in [
    found: String,
    kind: Option<EK>,
    let (l, r) = (deep(500), deep(501));
    let (status, by_cc) = steps(&text("cc"));
    let (status, by_search) = steps(&text("search"));
    let apart = told("it : (a b c : ℕ) → a ≡ b → a ≡ c\nit a b c p = search").found;
    let arm = "(p : E) (y w : ℕ) → p ≡ P y → p ≡ P w → y ≡ w";
    let broken_off = told(&format!(
    let cut_short = told(
    let deep = format!("{}ℕ{}", "(ℕ × ".repeat(70), ")".repeat(70));
    let deep = |n: usize| format!("{}zero{}", "(suc ".repeat(n), ")".repeat(n));
    let forward = notes(
    let hypotheses: String = (0..8)
    let idle = notes(format!(
    let idle_path = "axiom same : zero ≡ zero\n\n";
    let ill_typed = told(
    let it = told("it : (f : ℕ → ℕ) (x y : ℕ) → x ≡ endless → f x ≡ f y\nit f x y h = search");
    let it = told("it : (k : Kind) (c : Arm k B) → zero ≡ code-of k\nit k c = search");
    let it = told("it : (y w v : ℕ) → y ≡ w → y ≡ v\nit = cc");
    let large = (0..17).fold("(suc zero)".to_string(), |inner, _| {
    let large = (0..17).fold("(suc zero)".to_string(), |inner, _| {
    let marked = notes(format!("{wild}it : {arm}\nit p y w m r = search (← wild)"));
    let names: String = (0..8).map(|n| format!("t{n} e{n} ")).collect();
    let notes = |text: String| {
    let other = notes("it : (c d : Known) → c.y ≡ c.w\nit c d = search d".to_string());
    let read = notes(format!("abbrev it : {arm}\nit p y w m r = search"));
    let record =
    let src = format!("{PRE}\n{text}\n");
    let steps = |text: &str| {
    let text = format!(
    let text = |call: &str| {
    let told = told(&text);
    let under_a_function = "(f : ℕ → ℕ) (k : Kind) (xs : L) → xs ≡ down (double (double (double some))) → k ≡ A → f zero ≡ f (code-of k)\nit f k xs much arm";
    let unmarked = notes(format!("{wild}it : {arm}\nit p y w m r = search wild"));
    let walked = told(&format!("it : (a b : ℕ) → {deep} → T a\nit a b p = search")).found;
    let wild = "axiom wild : (n : ℕ) → n ≡ zero\n\n";
    notes: Vec<String>,
    status: Status,
    words: String,
    }
    }
    }
    }
    }
    }
    }
    }
    })
    });
    });
    };
    };
    };
  A : Kind
  B : Kind
  C : ℕ → Kind
  cons : ℕ → L → L
  given : k ≡ v
  matched : p ≡ P y
  nil : L
  p : E
  P : ℕ → E
  Q : E
  required : p ≡ P w
  suc : ℕ → ℕ
  w : ℕ
  y : ℕ
  zero : ℕ
"#;
";
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
#[test]
-- 2 ^ 9
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `search` asks congruence closure at its own goal, once, after all its searches (spec §4.13, "The closure"), end to end.
/// `E` is the enum of Rattle's plainest contract: `match p { P(y) => y, Q => 0 }` under `requires p ≡ P w ensures r ≡ w`. `Kind` and `code-of` are a table function's: in an arm of
/// `match k { .. }` the need is `zero ≡ code-of k`, and a hypothesis has the arm's equation. `endless` computes for longer than a call may take.
/// A constructor's application does not tell its own type, so the closure reads the normal form of the type at which it stands. Where that takes longer than the bound,
/// A hypothesis that has nothing to do with the goal, and computes to much, took the proof away: it spent the small shares of the closure's first turn
/// before any term was written anew, so that `code-of k` was never computed at `A`. The fault showed after a `match`, where other fields of the context unfold to machine values. The goal's own
/// has 50,000.
/// Nothing bounds one evaluation but the call's ceiling. The closure is asked when the refusal is written: what stops the task in it says that the closure was under way, and what the
/// searches had come to.
/// sides are written anew, and computed, ahead of the rest. By `cc`, which goes on to whole shares, the proof was found, at over a hundred times the steps.
/// The closure is asked at the call's own goal alone.
/// The notes on a proof that the closure found are those on a proof that a search found.
/// the reading is thrown away, and the steps are spent all the same. A call of `search` that fails may have many such types in reach: for it the bound is 10,000 steps, where `cc`
/// What became of `it`, which `text` declares.
abbrev code-of : Kind → ℕ
abbrev double : ℕ → ℕ
abbrev down : ℕ → L
abbrev endless : ℕ
abbrev idle : ℕ → ℕ
abbrev pick : ℕ → ℕ → ℕ
abbrev some : ℕ
abbrev T : ℕ → Type 0
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
code-of (C n) = n
code-of A = zero
code-of B = suc zero
const PRE: &str = r#"data ℕ : Type 0 where
data E : Type 0 where
data Kind : Type 0 where
double (suc n) = suc (suc (double n))
double zero = zero
down (suc n) = cons n (down n)
down zero = nil
endless = idle (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (double (suc zero)))))))))))))))))))))))))))
fn a_hypothesis_that_computes_to_much_does_not_starve_the_goals_own_sides() {
fn a_type_that_is_left_unread_still_ends_the_first_turn() {
fn a_type_that_is_long_to_read_costs_search_little() {
fn cc_enters_a_function_type() {
fn the_notes_on_a_proof_by_the_closure() {
fn told(text: &str) -> Told {
fn what_only_the_closure_proves() {
fn what_stops_the_closure_tells_what_the_searches_had_come_to() {
fn what_the_closure_does_not_prove_either() {
fn what_the_refusal_says_of_the_closure() {
fn where_the_closure_is_not_asked() {
idle (suc n) = idle n
idle zero = zero
infix 4 ◌≡◌
pick x _ = x
record Arm (k v : Kind) : Type 0 where
record Known : Type 0 where
some = double (double (double (double (double (double (double (double (double (suc zero)))))))))
struct Told {
T (suc _) = ℕ
T zero = ℕ → ℕ
use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Status, check_file};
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
}
}
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
