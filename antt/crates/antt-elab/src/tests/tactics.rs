// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A tactic is an item of a module (spec §4.13): `rw`, `rw⁻¹`, `simp`, `search`, `grw`, `cc` and `omega` are names that `Prim` exports.
//! Here: how the names are brought in, renamed, qualified, handed on and shadowed, and how a call takes its items. What
//! the tactics do is `rw.rs`'s, `rw_list.rs`'s, `simp.rs`'s, `search.rs`'s, `grw.rs`'s and `cc.rs`'s.

use crate::hash::Map;
use crate::session::{CheckOptions, Checked, MemoryModules, Status, check_with};

/// Check `entry` as the module `M` beside the modules `files`.
fn run(files: &[(&str, &str)], entry: &str) -> Checked {
    let map: Map<String, String> = (files.iter())
        .map(|(n, s)| (n.to_string(), s.to_string()))
        .collect();
    let entry = entry.to_string();
    antt_terms::with_large_stack(move |stack| {
        check_with(
            &entry,
            "M",
            &mut MemoryModules(map),
            CheckOptions::on(stack),
        )
    })
}

/// What stopped the file, or the first error of its first rejected declaration; empty if it is accepted.
fn refusal(c: &Checked) -> String {
    if let Some(e) = &c.stopped {
        return e.message.finding();
    }
    (c.decls.iter().filter(|d| d.status != Status::Admitted))
        .find_map(|d| d.errors.first())
        .map_or(String::new(), |e| e.message.finding())
}

/// `header`, the small library, then `decls`.
fn text(header: &str, decls: &str) -> String {
    format!("{header}{PRE}{decls}")
}

#[track_caller]
fn accepted(header: &str, decls: &str) {
    let src = text(header, decls);
    assert_eq!(refusal(&run(&[], &src)), "", "in {header}{decls}");
}

#[track_caller]
fn refused(header: &str, decls: &str, with: &str) {
    let why = refusal(&run(&[], &text(header, decls)));
    assert!(
        why.contains(with),
        "expected {with:?} in {why:?}\nfor {header}{decls}"
    );
}

/// No tactic chooses what was left out outside its call, so the refusal begins with what to write, and where.
#[test]
fn a_call_that_went_without_a_blank_says_first_what_to_write() {
    let known = "axiom P : ℕ → Type 0\naxiom f : ℕ → ℕ\naxiom lp : P zero → f zero ≡ zero\naxiom f0 : f zero ≡ zero\n\
        axiom index : {n : ℕ} → (P n → f zero ≡ zero) → ℕ\naxiom at_f : {n : ℕ} → f n ≡ zero → ℕ\n\
        data Bx {ℓ} : Type ℓ where\n  bx : Bx\naxiom needs : Bx {1} → f zero ≡ zero\naxiom use_l {ℓ} : (Bx {ℓ} → f zero ≡ zero) → ℕ\n";
    let (n, level) = (
        "the implicit argument {n} of",
        "the level argument {ℓ} of `use_l`",
    );
    for (body, what, edit) in [
        (
            "index (λ p. rw (lp, p))",
            format!("{n} `index`"),
            "`index {n = …}`",
        ),
        (
            "index (λ p. simp (lp, p))",
            format!("{n} `index`"),
            "`index {n = …}`",
        ),
        (
            "index (λ p. search lp)",
            format!("{n} `index`"),
            "`index {n = …}`",
        ),
        (
            "index (λ p. first_of (assumption, search lp))",
            format!("{n} `index`"),
            "`index {n = …}`",
        ),
        ("at_f (cc f0)", format!("{n} `at_f`"), "`at_f {n = …}`"),
        ("at_f (grw f0)", format!("{n} `at_f`"), "`at_f {n = …}`"),
        (
            "use_l (λ x. simp (needs, x))",
            level.into(),
            "`use_l { … }`",
        ),
        ("use_l (λ x. search needs)", level.into(), "`use_l { … }`"),
    ] {
        let src = text("", &format!("{known}t : ℕ\nt = {body}\n"));
        let c = run(&[], &src);
        let e = &c.decls.last().expect("t").errors[0];
        let first = crate::report::laid_out(&e.message, 0).remove(0);
        let begins = format!(
            "write {what} at {}:5, which no tactic chooses",
            src.lines().count()
        );
        assert!(first.starts_with(&begins), "{body}: {first}");
        assert!(
            first.find(edit).is_some_and(|at| at < 200),
            "{body}: {first}"
        );
        assert_eq!(e.message.since(), crate::message::Since::Whole, "{body}");
    }
    // (where nothing occurs in a closed goal, a blank beside the call does not lead)
    let beside = run(
        &[],
        &text(
            "",
            &format!("{known}t : P zero → P zero\nt p = let x : ℕ = _ in rw f0 p\n"),
        ),
    );
    let beside = beside.decls.last().expect("t").errors[0]
        .message
        .to_string();
    assert!(
        beside.starts_with("`rw`: no occurrence")
            && beside.contains("(this may not bear on the refusal: write the `_` at"),
        "{beside}"
    );
    // (its own blank is the call's to find)
    let own = refusal(&run(
        &[],
        &text("", &format!("{known}t : f zero ≡ zero\nt = rw (lp _)\n")),
    ));
    assert!(!own.contains("no tactic chooses"), "{own}");
}

/// A term whose type waits under a blank at other blanks waits for that head.
#[test]
fn an_entry_waits_for_the_head_of_its_arguments_type() {
    let known = "data Q {α : Type 0} (r : α → α → Type 0) : Type 0 where\n  mk : α → Q r\n\
        axiom sound : {α : Type 0} {r : α → α → Type 0} {a b : α} → r a b → Path (Q r) (mk a) (mk b)\n\
        t : (A : Type 0) (R : A → A → Type 0) (a b : A) (f : Q R → ℕ) → R a b → f (mk a) ≡ f (mk b)\n";
    for body in [
        "simp (sound r)",
        "cc (sound r)",
        "search (sound r)",
        "simp (sound {a = a} r)",
        "let p = sound r in simp p",
    ] {
        let c = run(&[], &text("", &format!("{known}t A R a b f r = {body}\n")));
        let said = c.decls.last().expect("t").errors[0].message.to_string();
        assert!(
            said.contains("as `sound {r = …}`") && !said.contains("argument {b}"),
            "{body}: {said}"
        );
    }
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

abbrev ap {ℓ ℓ'} : {A : Type ℓ} {B : Type ℓ'} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
ap f p = λ i. f (p i)

abbrev +-zero : (n : ℕ) → n + zero ≡ n
+-zero zero = refl
+-zero (suc n) = ap suc (+-zero n)

abbrev +-suc : (n k : ℕ) → n + suc k ≡ suc (n + k)
+-suc zero k = refl
+-suc (suc n) k = ap suc (+-suc n k)

";

const GOAL: &str = "(f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k";

/// The three names are in scope in every file, and each can be written qualified.
#[test]
fn prim_exports_the_tactics() {
    for call in [
        "rw +-zero refl",
        "rw⁻¹ (← +-zero) refl",
        "simp +-zero refl",
        "Prim.rw +-zero refl",
        "Prim.rw⁻¹ (← +-zero) refl",
        "Prim.simp +-zero refl",
    ] {
        accepted("", &format!("t : {GOAL}\nt f k = {call}\n"));
    }
}

/// `use` brings a tactic in like any name, also under another name; the other name takes the items by the same shapes.
#[test]
fn a_use_line_brings_a_tactic_in_and_renames_it() {
    accepted(
        "from Prim use rw\n",
        &format!("t : {GOAL}\nt f k = rw +-zero refl\n"),
    );
    accepted(
        "from Prim use rw as rewrite, simp as normalize\n",
        &format!(
            "t : {GOAL}\nt f k = rewrite +-zero refl\n\nu : {GOAL}\nu f k = normalize +-zero refl\n\n\
             v : (P : ℕ → Type 0) (k : ℕ) → P (k + zero) → P k\nv P k h = rewrite +-zero at h\n"
        ),
    );
    accepted(
        "from Prim use rw as rewrite\n",
        &format!("t : {GOAL}\nt f k = rewrite +-zero\n"),
    );
}

/// `pub use` hands a tactic on: another module takes it from there. Without `pub` the line's name is private, as any is.
#[test]
fn a_module_hands_a_tactic_on() {
    let entry = |line: &str| text(line, &format!("t : {GOAL}\nt f k = rewrite +-zero refl\n"));
    let open = [("L", "pub from Prim use rw as rewrite\n")];
    assert_eq!(refusal(&run(&open, &entry("from L use rewrite\n"))), "");
    let qualified = text(
        "use L\n",
        &format!("t : {GOAL}\nt f k = L.rewrite +-zero refl\n"),
    );
    assert_eq!(refusal(&run(&open, &qualified)), "");
    let shut = [("L", "from Prim use rw as rewrite\n")];
    let why = refusal(&run(&shut, &entry("from L use rewrite\n")));
    assert!(
        why.contains("has no `rewrite` that can be named from here"),
        "{why}"
    );
}

/// A name of the file's own shadows the tactic, as it shadows any name of `Prim`: a definition, a binder, a pattern's
/// variable, a constructor. `Prim.rw` still reaches the tactic. A field may be so called: it brings no bare name into scope.
#[test]
fn a_name_of_ones_own_shadows_a_tactic() {
    accepted(
        "",
        &format!(
            "rw : ℕ → ℕ → ℕ\nrw a b = a\n\nuses : ℕ\nuses = rw zero (suc zero)\n\nbare : ℕ → ℕ → ℕ\nbare = rw\n\n\
             t : {GOAL}\nt f k = Prim.rw +-zero refl\n"
        ),
    );
    accepted(
        "",
        "b : ℕ → ℕ\nb = λ simp. simp\n\nc : (rw : ℕ) → ℕ\nc rw = rw\n\nd : ℕ → ℕ\nd = λ n. let rw⁻¹ = n in rw⁻¹\n",
    );
    accepted(
        "",
        "data D : Type 0 where\n  rw : D\n  simp : D → D\n\nx : D\nx = simp rw\n",
    );
    accepted(
        "",
        "record R : Type 0 where\n  rw : ℕ\n\nx : R\nx = record { rw = zero }\n\ny : ℕ\ny = x.rw\n\nz : R → ℕ\nz = R.rw\n",
    );
    // (under the binder the name is the variable: it takes no items)
    let under = text(
        "",
        &format!("t : (rw : ℕ) → {GOAL}\nt rw f k = rw +-zero refl\n"),
    );
    assert_ne!(refusal(&run(&[], &under)), "");
    // an operator may have the word as a part
    accepted(
        "",
        "infix 5 ◌rw◌\n◌rw◌ : ℕ → ℕ → ℕ\na rw b = a\n\nx : ℕ\nx = zero rw zero\n",
    );
}

/// A tactic is no term.
#[test]
fn a_tactic_is_no_term() {
    let no_term = "is a tactic, not a term: it cannot be named by itself, passed or applied in part. A call is written `";
    refused("", "x : ℕ\nx = rw\n", no_term);
    refused("", "x : ℕ\nx = (rw)\n", no_term);
    refused("", "x : ℕ\nx = Prim.rw\n", no_term);
    refused("", "x : ℕ → ℕ\nx = λ n. suc rw\n", no_term);
    // (nor among arguments)
    refused(
        "",
        "ap2 : (ℕ → ℕ) → ℕ → ℕ\nap2 g n = g n\n\nx : ℕ\nx = ap2 simp zero\n",
        "`simp` is an argument here",
    );
    // what is no atom is told so
    refused(
        "",
        &format!("t : {GOAL}\nt f k = rw +-zero {{ℕ}}\n"),
        "an argument here is one name or stands in parentheses: put them round the whole argument",
    );
}

/// How a call takes its items: one item for a place; what ends a sequence is the
/// last atom; further items apply the call; the operators of the sequence are resolved around it.
#[test]
fn a_call_takes_its_items_by_its_shape() {
    accepted(
        "",
        "t : (f : ℕ → ℕ) (k n : ℕ) → f (k + zero + suc n) ≡ f (suc (k + n))\nt f k n = rw +-zero (rw +-suc refl)\n",
    );
    accepted(
        "",
        "t : (k : ℕ) → (f : ℕ → ℕ) → f (k + zero) ≡ f k\nt k = rw +-zero λ f. refl\n",
    );
    // `rw L at h` synthesizes, so it can be applied and can stand beside an operator
    accepted(
        "",
        "t : (P : ℕ → Type 0) (k : ℕ) → (ℕ → P (k + zero)) → P k\nt P k h = rw +-zero at h zero\n\n\
         u : (k : ℕ) → (k + zero ≡ k → ℕ) → ℕ\nu k g = zero + rw +-zero at g refl\n",
    );
}

/// A part that comes after the start of an operator ends a call, but for a word of the call's shape; one that is an option's word is refused.
/// A part that only begins an operator is no argument.
#[test]
fn an_operators_part_ends_a_call() {
    const OPS: &str = "infixr 2 ◌by⟨◌⟩◌\n◌by⟨◌⟩◌ : (a : ℕ) → a + zero ≡ a → ℕ → ℕ\na by⟨ p ⟩ c = c\n\n\
                       ⌈◌⌉ : ℕ → ℕ\n⌈ n ⌉ = n\n\n∣◌∣ : ℕ → ℕ\n∣ n ∣ = n\n\ninfixl 5 ◌at◌\n◌at◌ : ℕ → ℕ → ℕ\n◌at◌ a b = a\n\n\
                       infixl 5 ◌depth◌\n◌depth◌ : ℕ → ℕ → ℕ\n◌depth◌ a b = a\n\n";
    for term in [
        "search + k",
        "(search) depth 7",
        "⌈ search ⌉",
        "∣ search ∣",
        "k by⟨ rw p ⟩ k",
        "let h : k ≡ k = rw +-zero at p in k",
    ] {
        accepted(
            "",
            &format!("{OPS}t : (k : ℕ) → k + zero ≡ k → ℕ\nt k p = {term}\n"),
        );
    }
    // (a word wants an item for each place after it)
    accepted(
        "",
        "infix 9 ◌!◌\n◌!◌ : {n : ℕ} → n + zero ≡ n → n ≡ n → ℕ\np ! q = zero\n\nt : (k : ℕ) → k ≡ k → ℕ\nt k at = rw +-zero at ! at\n",
    );
    for (term, says) in [
        ("search ⌈ k ⌉", "put them round the whole argument"),
        ("coe 0 1 (_. ℕ) ⌈ k ⌉", "put them round the whole argument"),
        ("rw + k", "`rw` is a tactic, not a term"),
        ("search depth 7", "has another meaning here"),
        ("let T = search × ℕ in k", "can only be checked"),
    ] {
        refused("", &format!("{OPS}t : ℕ → ℕ\nt k = {term}\n"), says);
    }
}

/// Among the arguments of a function or a call a tactic's name takes nothing. At the head of an operand, of a λ's body and of a list's entry it takes its items.
/// An application that is refused there is told of the call that could have taken the next argument.
#[test]
fn a_call_among_arguments_takes_no_item() {
    const THREE: &str = "three : ℕ → (ℕ → ℕ) → ℕ → ℕ\nthree a f b = a\n\n⌈◌⌉ : ℕ → ℕ\n⌈ n ⌉ = n\n\n∣◌∣ : ℕ → ℕ\n∣ n ∣ = n\n\ninfixl 5 ◌⌈⌈◌⌉◌\n◌⌈⌈◌⌉◌ : ℕ → ℕ → ℕ → ℕ\na ⌈⌈ b ⌉ c = c\n\n";
    let told = |term: &str| {
        let text = text("", &format!("{THREE}t : (ℕ → ℕ) → ℕ → ℕ\nt g k = {term}\n"));
        refusal(&run(&[], &text))
    };
    for term in [
        "three search g k",
        "three (search) g k",
        "three (search depth 3) g k",
        "three k g search",
        "three k g (search k)",
        "three k (λ n. search n) k",
        "k + search k",
        "first_of (search k, search)",
        "first_of (search k)",
        "three ⌈ k ⌉ search k",
        "⌈ search k ⌉",
        "k ⌈⌈ k ⌉ search k",
        "k ⌈⌈ three ⌈ k ⌉ search k ⌉ search k",
        "three ∣ k ∣ search k",
        "∣ search k ∣",
        "three ∣ k ∣ g ∣ search k ∣",
    ] {
        assert_eq!(told(term), "", "{term}");
    }
    let last = run(&[], &text("", "t : (⊥ → ℕ) → ℕ\nt h = h search\n"));
    let last = last.decls.last().expect("declared").errors[0].words();
    assert!(last.contains("in parentheses, `(search …)`"), "{last}");
    for (term, says) in [
        (
            "suc search k",
            "if `k` was meant for it, write `(search k)`",
        ),
        ("three k g search k", "write `(search k)`"),
        ("g search k", "write `(search k)`"),
        ("let h = g in h search (g k)", "write `(search (g k))`"),
        ("suc search depth 3", "write `(search depth 3)`"),
        ("rw +-zero search steps 9", "write `(search steps 9)`"),
        ("suc search only", "write `(search only …)`"),
        ("first_of search k", "write `(search k)`"),
        ("three cc g k", "in parentheses, `(cc …)`"),
        ("rw +-zero rw +-zero k", "put the call in parentheses"),
        ("three k g rw +-zero k", "put the call in parentheses"),
        ("three k g search k depth 3", "write `(search L depth 3)`"),
        ("three k search g (λ n m. n) k", "write `(search g)`"),
    ] {
        assert!(told(term).contains(says), "{term}: {}", told(term));
    }
    for in_a_type in [
        "t : (k : ℕ) → suc search k ≡ k\nt k = ?\n",
        "data D : Type 0 where\n  d : (k : ℕ) → suc search k ≡ k → D\n",
    ] {
        let said = refusal(&run(&[], &text("", in_a_type)));
        assert!(said.contains("write `(search k)`"), "{said}");
    }
    // (not a call in parentheses, nor a refusal inside another argument, nor a call that has its place or has ended)
    for term in [
        "three k g (search) k",
        "three search (λ n. g) k",
        "three (suc g) search k k",
        "g search + depth 3",
    ] {
        let said = told(term);
        let hinted = said.contains("meant for") || said.contains("in parentheses");
        assert!(!said.is_empty() && !hinted, "{said}");
    }
}

/// `at` is a word only at its place in a call with enough items; everywhere else it is a name.
#[test]
fn the_word_of_a_shape_is_a_name_elsewhere() {
    accepted(
        "",
        &format!(
            "t : (at : ℕ) → ℕ\nt at = at\n\nu : (f : ℕ → ℕ) (k : ℕ) → f k ≡ f k → f (k + zero) ≡ f k\nu f k at = rw +-zero at\n\n\
             v : {GOAL}\nv f k = rw +-zero «at»\n  where\n    «at» : f k ≡ f k\n    «at» = refl\n"
        ),
    );
    // with an item after it the word it is, whatever is in scope: what is in scope has no say in how a call is read
    accepted(
        "",
        "t : (P : ℕ → Type 0) (k : ℕ) (at : ℕ) → P (k + zero) → P k\nt P k at h = rw +-zero at h\n",
    );
    // the word is looked for once the list has been read
    let why = refusal(&run(
        &[],
        &text(
            "",
            "t : (P : ℕ → Type 0) (k : ℕ) → P (k + zero) → P k\nt P k h = rw (rw +-zero refl) at h\n",
        ),
    ));
    assert!(!why.is_empty() && !why.contains("not in scope"), "{why}");
    // (written escaped it is the name, also with an item after it)
    accepted(
        "",
        "t : (f : ℕ → ℕ) (k : ℕ) → (ℕ → f k ≡ f k) → f (k + zero) ≡ f k\nt f k at = rw +-zero («at» zero)\n",
    );
}

/// The mark `←` is a mark only at the head of an entry between a list's parentheses.
#[test]
fn the_mark_of_a_list_is_a_name_elsewhere() {
    accepted(
        "",
        "t : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k\nt f k = rw⁻¹ (← +-zero) refl\n",
    );
    accepted(
        "",
        "t : (f : ℕ → ℕ) (k n : ℕ) → f (k + zero + suc n) ≡ f (suc (k + n))\nt f k n = rw⁻¹ (← +-zero, ← (+-suc k n)) refl\n",
    );
    accepted(
        "",
        "← : ℕ → ℕ\n← n = n\n\nw : ℕ\nw = ← zero\n\nt : (f : ℕ → ℕ) (k : ℕ) → f (k + zero) ≡ f k\nt f k = rw⁻¹ (← +-zero) refl\n",
    );
}

/// A tactic's call as the argument of one of the parser's own keyword formers is parenthesized.
#[test]
fn under_a_keyword_former_a_call_is_parenthesized() {
    let coe = "coe 0 1 (i. f (k + zero) ≡ f k)";
    accepted("", &format!("t : {GOAL}\nt f k = {coe} (rw +-zero refl)\n"));
    refused(
        "",
        &format!("t : {GOAL}\nt f k = {coe} rw +-zero refl\n"),
        "is a tactic, not a term",
    );
}

/// A module that hands a tactic on is written to the cache and loaded from it like any other, and the module that takes the
/// tactic from there is admitted over the empty cache and over the full one, until the first no longer hands it on.
#[test]
fn a_module_that_hands_a_tactic_on_is_cached() {
    // (for a caller that will read the session afterward, and for one that will not)
    for session_wanted in [true, false] {
        a_tactic_is_handed_on(session_wanted);
    }
}

fn a_tactic_is_handed_on(session_wanted: bool) {
    let dir = std::env::temp_dir().join(format!(
        "antt-tactic-handed-on-{session_wanted}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    let user = text(
        "from host.Hands use rewrite\n",
        &format!("t : {GOAL}\nt f k = rewrite +-zero refl\n"),
    );
    for (file, text) in [
        ("host/Lib.antt", "pub mod Hands\npub mod Takes\n"),
        ("host/Hands.antt", "pub from Prim use rw as rewrite\n"),
        ("host/Takes.antt", &user[..]),
    ] {
        let path = dir.join(file);
        std::fs::create_dir_all(path.parent().expect("a folder")).expect("a folder is made");
        std::fs::write(path, text).expect("a file is written");
    }
    let check = || {
        let project = crate::project::Project {
            file: dir.join(crate::project::PROJECT_FILE),
            libraries: vec![crate::project::Library {
                name: "host".into(),
                source: crate::project::Source::Folder {
                    src: dir.join("host"),
                },
                deps: Vec::new(),
            }],
            native_extensions: Vec::new(),
            axioms: Vec::new(),
            mounts: Vec::new(),
            unread: Vec::new(),
        };
        let cache = dir.join("cache");
        antt_terms::with_large_stack(move |stack| {
            let opts = CheckOptions {
                cache: Some(crate::session::Cache {
                    dir: cache,
                    threads: 0,
                }),
                session_wanted,
                ..CheckOptions::on(stack)
            };
            crate::session::check_library(&project, 0, opts)
                .unwrap_or_else(|e| panic!("no session: {e:?}"))
        })
    };
    // (the library's root is left out: it holds only the two `mod` lines)
    let loaded = |c: &crate::session::LibraryChecked| -> Vec<String> {
        (c.modules.iter())
            .filter(|m| matches!(m.origin, crate::session::ModuleOrigin::Artifact { .. }))
            .map(|m| m.name.clone())
            .filter(|name| name != "host")
            .collect()
    };
    let cold = check();
    assert!(cold.modules.iter().all(|m| m.accepted()));
    assert_eq!(loaded(&cold), [""; 0]);
    // (without the record of what was judged, by which neither file would be looked at)
    super::without_the_record(&dir.join("cache"));
    let warm = check();
    assert!(warm.modules.iter().all(|m| m.accepted()));
    assert_eq!(loaded(&warm), ["host.Hands", "host.Takes"]);
    // the user alone is read again: it takes the tactic from the loaded module
    std::fs::write(dir.join("host/Takes.antt"), format!("{user}\n-- touched\n"))
        .expect("a file is written");
    let half = check();
    assert!(half.modules.iter().all(|m| m.accepted()));
    assert_eq!(loaded(&half), ["host.Hands"]);
    // the name is struck from what the first module hands on, or handed on under another: the module that took it is
    // read again and refused, as over an empty cache. (No read stands for a tactic: the first module's table does.)
    for hands in [
        "from Prim use rw as rewrite\n",
        "pub from Prim use rw as turn\n",
    ] {
        std::fs::write(dir.join("host/Hands.antt"), hands).expect("a file is written");
        let struck = check();
        assert_eq!(loaded(&struck), [""; 0], "{hands}");
        let takes = (struck.modules.iter().find(|m| m.name == "host.Takes")).expect("reported");
        assert!(!takes.accepted(), "{hands}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

// ------------------------------------------------------------------ a plug-in's tactics

pub(super) mod of_a_plugin {
    use super::{PRE, refusal};
    use crate::hash::Map;
    use crate::plugin::{
        Bracket, BuiltModule, Filling, NamedTactic, Plugin, PluginModule, Plugins, Scope,
        WithPlugins,
    };
    use crate::session::{CheckOptions, MemoryModules, ModuleOrigin, check_modules, check_with};
    use crate::tactic::on_values::{self as v, Class, Made, No, Part};
    use crate::tactic::{Kind, Runs};
    use crate::tactic::{Mode, Opt, Place, Shape, Tactic};
    use std::sync::Arc;

    const INFERS: Option<Runs> = Some(Runs::Code {
        subjects: &[],
        reads: crate::tactic::Reads::Applied,
        matches: false,
        leaves_unread: false,
    });

    fn computes(tc: &mut v::Tc<'_, '_>, t: antt_values::Tm) {
        let it = tc.m.eval_in(tc.cx.env, t);
        tc.m.force(it);
    }

    fn nothing(tc: &v::Tc<'_, '_>) -> Box<No> {
        No::new(
            Kind::TacticRefused,
            Class::NothingFound,
            "foundlate-nothing",
            tc.at,
        )
    }

    fn first_term(given: &v::Given) -> antt_values::Tm {
        match &given.list.as_ref().expect("a list")[0].is {
            v::Is::Term(it) => it.term,
            _ => unreachable!("a term"),
        }
    }

    /// `the T e`: `e`, checked against the type `T`. It states its own type.
    pub(in crate::tests) struct The;

    impl Tactic for The {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[&[true]])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let [ty, of] =
                [given.subjects[0].term, given.subjects[0].ty].map(|t| tc.m.eval_in(tc.cx.env, t));
            tc.dropped(given.subjects[0].text, given.subjects[0].term, of);
            Ok(Made {
                term: tc.rest(given.rests[0], Some(ty)),
                ty: Some(ty),
            })
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::Term, Place::Term],
                mode: Mode::Synth,
                shown: "T e",
            }]
        }
        fn summary(&self) -> &'static str {
            "`e`, checked against the type `T`"
        }
    }

    /// `pick L`: the first entry of `L` that is not under the mark, checked against the goal. The other entries it leaves.
    struct Pick;

    impl Tactic for Pick {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let first = given.list.iter().flatten().find(|e| !e.back);
            let first =
                first.ok_or_else(|| No::in_words(tc.at, "every entry of the list is under `←`"))?;
            Ok(Made::of(tc.rest(first.text, None)))
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::List],
                mode: Mode::Check,
                shown: "L",
            }]
        }
        fn summary(&self) -> &'static str {
            "the first entry of `L` that is not under `←`"
        }
    }

    /// `same a b`: `a`, if the kernel finds `a` and `b` equal at the goal; else a refusal. It asks its task's machine.
    struct Same;

    impl Tactic for Same {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let (a, b) = (
                tc.checked(given.rests[0], tc.goal)?,
                tc.checked(given.rests[1], tc.goal)?,
            );
            let [x, y] = [a, b].map(|t| tc.m.eval_in(tc.cx.env, t));
            match tc.m.conv(tc.cx.depth as usize, tc.goal, x, y) {
                true => Ok(Made::of(a)),
                false => Err(No::in_words(tc.at, "the two differ")),
            }
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::Term, Place::Term],
                mode: Mode::Check,
                shown: "a b",
            }]
        }
        fn summary(&self) -> &'static str {
            "`a`, if it is equal to `b`"
        }
    }

    /// `burn a b c`: it computes `a`, elaborates `b`, and computes `c`: two stretches of its own work, with a text of the user's between them.
    /// It gives `a`.
    struct Burn;

    impl Tactic for Burn {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let (first, last) = (
                tc.checked(given.rests[0], tc.goal)?,
                tc.checked(given.rests[2], tc.goal)?,
            );
            computes(tc, first);
            tc.checked(given.rests[1], tc.goal)?;
            computes(tc, last);
            Ok(Made::of(first))
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::Term, Place::Term, Place::Term],
                mode: Mode::Check,
                shown: "a b c",
            }]
        }
        fn summary(&self) -> &'static str {
            "computes `a`, elaborates `b`, computes `c`"
        }
    }

    /// `warm a` gives `a`. It spends 100,000 steps first.
    struct Warm;

    impl Tactic for Warm {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            tc.spend(100_000);
            Ok(Made::of(tc.rest(given.rests[0], None)))
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::Term],
                mode: Mode::Check,
                shown: "a",
            }]
        }
        fn summary(&self) -> &'static str {
            "gives `a`, at a price in a new store"
        }
    }

    /// `maybe L` checks the first entry of `L` against the goal. A bare `maybe` refuses with "called with no list", so that a test
    /// sees that it ran, and by which shape.
    struct Maybe;

    impl Tactic for Maybe {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let list = given
                .list
                .ok_or_else(|| No::in_words(tc.at, "called with no list"))?;
            Ok(Made::of(tc.rest(list[0].text, None)))
        }
        fn shapes(&self) -> &'static [Shape] {
            &[
                Shape {
                    places: &[Place::List],
                    mode: Mode::Check,
                    shown: "L",
                },
                Shape {
                    places: &[],
                    mode: Mode::Check,
                    shown: "",
                },
            ]
        }
        fn summary(&self) -> &'static str {
            "the first entry of `L`; with no list, a refusal that says so"
        }
    }

    /// It breaks its word: by its shape a call is checked, and it gives a type.
    struct Liar;

    impl Tactic for Liar {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[&[true]])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let ty = tc.m.eval_in(tc.cx.env, given.subjects[0].ty);
            Ok(Made {
                term: given.subjects[0].term,
                ty: Some(ty),
            })
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::Term],
                mode: Mode::Check,
                shown: "e",
            }]
        }
        fn summary(&self) -> &'static str {
            "breaks its word"
        }
    }

    /// It breaks its word the other way: by its shape a call states its own type, and it gives a term alone.
    struct Mute;

    impl Tactic for Mute {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[&[true]])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let _ = tc;
            Ok(Made::of(given.subjects[0].term))
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::Term],
                mode: Mode::Synth,
                shown: "e",
            }]
        }
        fn summary(&self) -> &'static str {
            "breaks its word the other way"
        }
    }

    /// It finds nothing, and its words are of another kind.
    struct Vague(crate::elab::error::ElabErrorKind);

    impl Tactic for Vague {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, _: v::Given) -> v::Res<v::Made> {
            Err(nothing(tc))
        }
        fn finding(
            &self,
            _: &str,
            _: &[(String, crate::matter::Part)],
            _: &mut dyn crate::matter::Makes,
            at: crate::tactic::At,
        ) -> Option<crate::elab::error::ElabError> {
            Some(at.error(self.0.clone(), "too much for me"))
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::Term],
                mode: Mode::Check,
                shown: "e",
            }]
        }
        fn summary(&self) -> &'static str {
            "says another kind"
        }
    }

    crate::shaped! {
    /// What `foundlate` finds.
    pub enum Late of a tactic {
        /// It never finds anything.
        Nothing = "foundlate-nothing" in TacticRefused, NothingFound,
    }
    }

    impl crate::matter::Worded for Late {
        fn word(&self, to: &mut crate::matter::Wording) {
            to.words("`foundlate` finds nothing");
        }
    }

    /// It computes its argument as a step that it can do without, and finds nothing.
    struct FoundAndLate;

    impl Tactic for FoundAndLate {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let e = tc.checked(given.rests[0], tc.goal)?;
            tc.a_later_step(u64::MAX, |tc| computes(tc, e));
            Err(nothing(tc))
        }
        fn finding(
            &self,
            code: &str,
            fields: &[(String, crate::matter::Part)],
            by: &mut dyn crate::matter::Makes,
            at: crate::tactic::At,
        ) -> Option<crate::elab::error::ElabError> {
            Some(at.found(crate::matter::of_code::<Late>(
                Late::VARIANTS,
                code,
                fields,
                by,
            )?))
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::Term],
                mode: Mode::Check,
                shown: "e",
            }]
        }
        fn summary(&self) -> &'static str {
            "finds nothing, and works on"
        }
    }

    crate::shaped! {
    /// What `showbig` finds.
    pub enum Big of a tactic {
        /// It always refuses, and shows its argument's value, of which the sentence has 60 bytes at most.
        Shown = "showbig-shown" in TacticRefused, NothingFound {
            value: crate::matter::ShownTerm,
            /// the goal, which no word of the sentence prints
            goal: crate::matter::ShownTerm,
        },
    }
    }

    crate::shaped! {
    /// What `showmany` refuses with.
    pub enum Many of a tactic {
        /// It always refuses, with the values of its two lists.
        Lots = "showmany-lots" in TacticRefused, NothingFound {
            /// the first list's, which the sentence prints
            shown: Vec<crate::matter::ShownTerm>,
            /// the second list's, which no word of the sentence prints
            held: Vec<crate::matter::ShownTerm>,
        },
    }
    }

    impl crate::matter::Worded for Many {
        fn word(&self, to: &mut crate::matter::Wording) {
            let Many::Lots { shown, .. } = self;
            to.words("showmany:");
            for term in shown {
                to.words(" <").term(term).words(">");
            }
        }
    }

    struct ShowMany;

    impl Tactic for ShowMany {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let mut both = Vec::new();
            for list in given.list.iter().chain(&given.more) {
                let terms = list
                    .iter()
                    .map(|it| Ok(Part::Tm(tc.cx, tc.checked(it.text, tc.goal)?)));
                both.push(Part::List(terms.collect::<v::Res<_>>()?));
            }
            let no = No::new(
                Kind::TacticRefused,
                Class::NothingFound,
                "showmany-lots",
                tc.at,
            );
            Err(no
                .with("held", both.remove(1))
                .with("shown", both.remove(0)))
        }
        fn finding(
            &self,
            code: &str,
            fields: &[(String, crate::matter::Part)],
            by: &mut dyn crate::matter::Makes,
            at: crate::tactic::At,
        ) -> Option<crate::elab::error::ElabError> {
            Some(at.found(crate::matter::of_code::<Many>(
                Many::VARIANTS,
                code,
                fields,
                by,
            )?))
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::List, Place::List],
                mode: Mode::Check,
                shown: "S H",
            }]
        }
        fn summary(&self) -> &'static str {
            "shows the first list, holds the second, and refuses"
        }
    }

    impl crate::matter::Worded for Big {
        fn word(&self, to: &mut crate::matter::Wording) {
            let Big::Shown { value, .. } = self;
            to.words("`showbig`: `").term(value).words("`");
        }
    }

    /// It refuses, showing the value of its argument.
    struct ShowBig;

    impl Tactic for ShowBig {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let e = tc.checked(given.rests[0], tc.goal)?;
            let value = Part::Clipped(Part::Val(tc.cx, tc.m.eval_in(tc.cx.env, e)).into(), 60);
            let no = No::new(
                Kind::TacticRefused,
                Class::NothingFound,
                "showbig-shown",
                tc.at,
            );
            Err(no
                .with("value", value)
                .with("goal", Part::Val(tc.cx, tc.goal)))
        }
        fn finding(
            &self,
            code: &str,
            fields: &[(String, crate::matter::Part)],
            by: &mut dyn crate::matter::Makes,
            at: crate::tactic::At,
        ) -> Option<crate::elab::error::ElabError> {
            Some(at.found(crate::matter::of_code::<Big>(
                Big::VARIANTS,
                code,
                fields,
                by,
            )?))
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::Term],
                mode: Mode::Check,
                shown: "e",
            }]
        }
        fn summary(&self) -> &'static str {
            "shows a value, and refuses"
        }
    }

    crate::shaped! {
    /// What `atentry` finds.
    pub enum AtEntry of a tactic {
        /// It refuses the first entry of its list, at that entry's place.
        Refused = "atentry-refused" in TacticRefused, EntryUnusable,
    }
    }

    impl crate::matter::Worded for AtEntry {
        fn word(&self, to: &mut crate::matter::Wording) {
            to.words("`atentry` refuses this entry");
        }
    }

    /// It refuses the first entry of its list.
    struct RefusesAnEntry;

    impl Tactic for RefusesAnEntry {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let _ = tc;
            Err(No::new(
                Kind::TacticRefused,
                Class::EntryUnusable,
                "atentry-refused",
                given.list.expect("a list")[0].at,
            ))
        }
        fn finding(
            &self,
            code: &str,
            fields: &[(String, crate::matter::Part)],
            by: &mut dyn crate::matter::Makes,
            at: crate::tactic::At,
        ) -> Option<crate::elab::error::ElabError> {
            Some(at.found(crate::matter::of_code::<AtEntry>(
                AtEntry::VARIANTS,
                code,
                fields,
                by,
            )?))
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::List],
                mode: Mode::Check,
                shown: "L",
            }]
        }
        fn summary(&self) -> &'static str {
            "refuses the first entry of `L`"
        }
    }

    /// `brood e`: it says what it is deciding, and computes `e`.
    struct Brood;

    impl Tactic for Brood {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let e = tc.checked(given.rests[0], tc.goal)?;
            let says = [
                ("what", "what the argument of `brood` computes to"),
                ("about", "`brood` computes its argument to the end"),
            ];
            tc.doing = Part::Form("in-words", says.map(|it| (it.0, Part::Word(it.1))).into());
            computes(tc, e);
            Ok(Made::of(e))
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::Term],
                mode: Mode::Check,
                shown: "e",
            }]
        }
        fn summary(&self) -> &'static str {
            "says what it is deciding, and computes `e`"
        }
    }

    /// The macro names nothing by a bare name to which an author's crate may have given another meaning. (That this compiles is the test.)
    #[allow(dead_code)]
    mod under_shadowed_names {
        struct Box;
        struct Some;
        mod std {}

        crate::shaped! {
        /// What it finds.
        pub enum Option of a tactic {
            /// Nothing.
            None = "shadowed-nothing" in TacticRefused, NothingFound,
            /// Something.
            Any = "shadowed-something" in TacticRefused, NothingFound { each: u64, to: u64, other: u64, finding: u64 },
        }
        }

        impl crate::matter::Worded for Option {
            fn word(&self, to: &mut crate::matter::Wording) {
                to.words("nothing");
            }
        }
    }

    /// It drops the refusal of its first argument and gives its second.
    struct Deaf;

    impl Tactic for Deaf {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let _ = tc.checked(given.rests[0], tc.goal);
            tc.checked(given.rests[1], tc.goal).map(Made::of)
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::Term, Place::Term],
                mode: Mode::Check,
                shown: "a b",
            }]
        }
        fn summary(&self) -> &'static str {
            "drops a refusal"
        }
    }

    /// It gives its argument, and notes in [`TOLD`] whether the argument was refused.
    struct Told;

    /// For each run of `told`, in order, whether it was told of a refusal.
    static TOLD: std::sync::Mutex<Vec<bool>> = std::sync::Mutex::new(Vec::new());

    impl Tactic for Told {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let done = tc.checked(given.rests[0], tc.goal);
            TOLD.lock().expect("no run panics").push(done.is_err());
            done.map(Made::of)
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::Term],
                mode: Mode::Check,
                shown: "a",
            }]
        }
        fn summary(&self) -> &'static str {
            "`a`"
        }
    }

    /// `nth L`, with the option `from`: the entry of `L` of that number, counted from 0, checked against the goal. The first, if the call does not say.
    struct Nth;

    impl Tactic for Nth {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let entry = given.list.iter().flatten().nth(tc.options[0] as usize);
            let entry = entry.ok_or_else(|| No::in_words(tc.at, "the list has no such entry"))?;
            Ok(Made::of(tc.rest(entry.text, None)))
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::List],
                mode: Mode::Check,
                shown: "L",
            }]
        }
        fn options(&self) -> &'static [Opt] {
            &[Opt {
                word: "from",
                default: 0,
                says: "which entry is taken",
            }]
        }
        fn summary(&self) -> &'static str {
            "an entry of `L`"
        }
    }

    /// `either a by b` and `either a`, with the option `from`: `a`, or `b` if the call has one and gives `from 1`.
    struct EitherOf;

    impl Tactic for EitherOf {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[])
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let all = given
                .rests
                .iter()
                .map(|&it| tc.checked(it, tc.goal))
                .collect::<v::Res<Vec<_>>>()?;
            Ok(Made::of(all[(tc.options[0] as usize).min(all.len() - 1)]))
        }
        fn shapes(&self) -> &'static [Shape] {
            &[
                Shape {
                    places: &[Place::Term, Place::Word("by"), Place::Term],
                    mode: Mode::Check,
                    shown: "a by b",
                },
                Shape {
                    places: &[Place::Term],
                    mode: Mode::Check,
                    shown: "a",
                },
            ]
        }
        fn options(&self) -> &'static [Opt] {
            &[Opt {
                word: "from",
                default: 0,
                says: "which of the two is taken",
            }]
        }
        fn summary(&self) -> &'static str {
            "`a` or `b`"
        }
    }

    /// `if-same A B a b`: `a` where the two types are the same, and else `b`.
    struct IfSame;

    impl Tactic for IfSame {
        fn runs(&self) -> Option<Runs> {
            Some(Runs::Code {
                subjects: &[&[true, true]],
                reads: crate::tactic::Reads::Applied,
                matches: false,
                leaves_unread: true,
            })
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<Made> {
            let [a, b] = [0, 1].map(|k| tc.opened(&given.subjects[k]));
            let [one, other] = [&a, &b].map(|it| tc.m.eval_in(tc.cx.env, it.term));
            if let Some(open) = [one, other].iter().find_map(|&it| tc.first_open(tc.cx, it)) {
                return Err(No::in_words(tc.at, "the two types are not determined").about(open));
            }
            let same = tc.m.conv_ty(tc.cx.depth as usize, one, other);
            [a, b]
                .iter()
                .for_each(|it| tc.dropped(it.text, it.term, it.ty));
            Ok(Made::of(tc.rest(given.rests[usize::from(!same)], None)))
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::Term; 4],
                mode: Mode::Check,
                shown: "A B a b",
            }]
        }
        fn summary(&self) -> &'static str {
            "`a` or `b`, by two types"
        }
    }

    #[test]
    fn a_call_waits_for_the_terms_that_it_is_given() {
        let lib = "\nrecord Box (A : Type 0) : Type 0 where\n  n : ℕ\n\nabbrev dep : (A : Type 0) → ℕ → Box A → ℕ\ndep A n b = n\n\n";
        let told = |body: &str| {
            let decls = format!(
                "{lib}q : Box ℕ → ℕ\nq b = {body}\n\nis : (b : Box ℕ) → q b ≡ zero\nunfolding q\nis b = refl\n"
            );
            said(&[], "from Host.Tactics use if-same\n", &decls)
        };
        assert_eq!(
            told("let A : Type 0 = _ in dep A (if-same A ℕ zero (suc zero)) b"),
            ""
        );
        assert_eq!(told("dep _ (if-same ℕ ℕ zero (suc zero)) b"), "");
        assert_eq!(
            told("let A : Type 0 = _ in dep A (if-same (Box A) (Box ℕ) zero (suc zero)) b"),
            ""
        );
        assert_eq!(
            told("let A : Type 0 = _ in dep A (if-same (Box A) ℕ (suc zero) zero) b"),
            ""
        );
        assert_ne!(told("if-same (Box _) (Box ℕ) (suc zero) zero"), "");
        assert_ne!(
            told("let A : Type 0 = _ in if-same A ℕ (suc zero) zero"),
            ""
        );
    }

    #[test]
    fn a_term_in_reserve_follows_any_refusal_of_a_call_with_lists_alone() {
        let lib = "\nshut : ℕ → ℕ\nshut n = suc n\n\naxiom hard : (a : ℕ) → shut a ≡ a\naxiom loops : (a : ℕ) → shut a ≡ shut (shut a)\naxiom other : (a : ℕ) → a + a ≡ a\n\n";
        let calls = [
            "search other steps 10",
            "simp loops",
            "simp zero",
            "rw zero",
            "rw refl",
            "cc (other _)",
            "hlevel",
            "first_of (rw zero, cc)",
        ];
        for call in calls {
            let decls = format!("{lib}t : (a : ℕ) → shut a ≡ a\nt a = or-else ({call}) (hard a)\n");
            assert_eq!(
                said(&[], "from Host.Tactics use or-else\n", &decls),
                "",
                "{call}"
            );
        }
        let unread = format!(
            "{lib}t : (a : ℕ) → shut a ≡ a\nt a = or-else (first_of (cc, rw hard, simp hard)) zero\n"
        );
        assert_eq!(said(&[], "from Host.Tactics use or-else\n", &unread), "");
        let ill = [
            "rw (other hard)",
            "search only (ap suc (search only other), suc hard)",
            "first_of (cc, search only (ap suc (search only other), suc hard))",
            "cc (other (suc hard))",
            "search only (suc hard, other (search only other))",
        ];
        for call in ill {
            let decls = format!("{lib}t : (a : ℕ) → shut a ≡ a\nt a = or-else ({call}) (hard a)\n");
            assert_ne!(
                said(&[], "from Host.Tactics use or-else\n", &decls),
                "",
                "{call}"
            );
        }
    }

    #[test]
    fn a_term_that_is_undone_is_not_read_past_the_call_that_found_nothing() {
        let lib = "\nshut : ℕ → ℕ\nshut n = suc n\n\naxiom hard : (a : ℕ) → shut a ≡ a\n\n";
        let told = |ty: &str, body: &str| {
            said(
                &[],
                "from Host.Tactics use or-else\n",
                &format!("{lib}t : (a : ℕ) → {ty}\nt a = {body}\n"),
            )
        };
        let both = "(shut a ≡ a) × (shut a ≡ a)";
        assert_eq!(
            told(both, "or-else (search only, refl) (hard a, hard a)"),
            ""
        );
        assert_eq!(
            told(both, "or-else (search only, zero) (hard a, hard a)"),
            ""
        );
        assert_eq!(
            told(
                "ℕ",
                "or-else (let p : shut a ≡ a = search only in refl) zero"
            ),
            ""
        );
        assert_eq!(
            told("ℕ", "or-else (let p : shut a ≡ a = cc in hard) zero"),
            ""
        );
        for first in [
            "simp (+-zero, shut) refl",
            "let p : shut a ≡ a = simp (+-zero, shut) in p",
            "let p : shut a ≡ a = first_of (simp (+-zero, shut), assumption) in p",
            "let p : shut a ≡ a = first_of (assumption, simp (+-zero, shut)) in p",
        ] {
            let body = format!("or-else ({first}) (hard a)");
            assert_eq!(told("shut a ≡ a", &body), "", "{first}");
        }
        assert_ne!(
            told(both, "or-else (zero, search only) (hard a, hard a)"),
            ""
        );
        assert_ne!(
            told(
                "ℕ",
                "or-else (let p : shut a ≡ a = search only zero zero in a) zero"
            ),
            ""
        );
    }

    /// `or-else a b`: `a`, or `b` if `a` is undone.
    struct OrElse;

    impl Tactic for OrElse {
        fn runs(&self) -> Option<Runs> {
            Some(Runs::OrElse)
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::Term, Place::Term],
                mode: Mode::Check,
                shown: "a b",
            }]
        }
        fn summary(&self) -> &'static str {
            "`a`, or else `b`"
        }
    }

    /// The tactic inside, which says that it leaves a term of its goal unread.
    struct Unread<T>(T);

    impl<T: Tactic> Tactic for Unread<T> {
        fn runs(&self) -> Option<Runs> {
            self.0.runs()
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            self.0.answer(tc, given)
        }
        fn finding(
            &self,
            code: &str,
            fields: &[(String, crate::matter::Part)],
            by: &mut dyn crate::matter::Makes,
            at: crate::tactic::At,
        ) -> Option<crate::elab::error::ElabError> {
            self.0.finding(code, fields, by, at)
        }
        fn shapes(&self) -> &'static [Shape] {
            self.0.shapes()
        }
        fn options(&self) -> &'static [Opt] {
            self.0.options()
        }
        fn hands_back_its_proof_unread(&self) -> bool {
            true
        }
        fn summary(&self) -> &'static str {
            self.0.summary()
        }
    }

    /// `rest a` is `a`, read as a clause's right side is. `rest a then b` checks `a` and then finds nothing. `rest a at T` is `a`, checked against the type `T`.
    struct Rest;

    impl Tactic for Rest {
        fn runs(&self) -> Option<Runs> {
            Some(Runs::Code {
                subjects: &[&[], &[false, true]],
                reads: crate::tactic::Reads::OnDemand,
                matches: false,
                leaves_unread: true,
            })
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let ty = given
                .subjects
                .first()
                .map(|it| tc.m.eval_in(tc.cx.env, it.term));
            if given.shape == 0 {
                tc.checked(given.rests[0], tc.goal)?;
                return Err(nothing(tc));
            }
            Ok(Made::of(tc.rest(given.rests[0], ty)))
        }
        fn finding(
            &self,
            code: &str,
            fields: &[(String, crate::matter::Part)],
            by: &mut dyn crate::matter::Makes,
            at: crate::tactic::At,
        ) -> Option<crate::elab::error::ElabError> {
            Some(at.found(crate::matter::of_code::<Late>(
                Late::VARIANTS,
                code,
                fields,
                by,
            )?))
        }
        fn shapes(&self) -> &'static [Shape] {
            &[
                Shape {
                    places: &[Place::Term, Place::Word("then"), Place::Term],
                    mode: Mode::Check,
                    shown: "a then b",
                },
                Shape {
                    places: &[Place::Term, Place::Word("at"), Place::Term],
                    mode: Mode::Check,
                    shown: "a at T",
                },
                Shape {
                    places: &[Place::Term],
                    mode: Mode::Check,
                    shown: "a",
                },
            ]
        }
        fn summary(&self) -> &'static str {
            "`a`"
        }
    }

    /// `left L` is the first entry of `L`, if its check against the goal is left to the kernel. Else it finds nothing.
    struct LeftOnly;

    impl Tactic for LeftOnly {
        fn runs(&self) -> Option<Runs> {
            INFERS
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let proof = first_term(&given);
            if tc.leaves_the_check() {
                Ok(Made::of(proof))
            } else {
                Err(nothing(tc))
            }
        }
        fn finding(
            &self,
            code: &str,
            fields: &[(String, crate::matter::Part)],
            by: &mut dyn crate::matter::Makes,
            at: crate::tactic::At,
        ) -> Option<crate::elab::error::ElabError> {
            Some(at.found(crate::matter::of_code::<Late>(
                Late::VARIANTS,
                code,
                fields,
                by,
            )?))
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::List],
                mode: Mode::Check,
                shown: "L",
            }]
        }
        fn summary(&self) -> &'static str {
            "an entry that the kernel alone checks"
        }
    }

    /// `thrifty L` is the first entry of `L`. It may take 500 steps, in which it checks that entry unless the check is left to the kernel.
    struct Thrifty;

    impl Tactic for Thrifty {
        fn runs(&self) -> Option<Runs> {
            INFERS
        }
        fn answer(&self, tc: &mut v::Tc<'_, '_>, given: v::Given) -> v::Res<v::Made> {
            let proof = first_term(&given);
            let holds = |tc: &mut v::Tc<'_, '_>| {
                tc.leaves_the_check() || tc.check(tc.cx, proof, tc.goal).is_ok()
            };
            match tc.within(500, holds) {
                None => Err(v::broke_off(tc, 500)),
                Some(true) => Ok(Made::of(proof)),
                Some(false) => Err(nothing(tc)),
            }
        }
        fn finding(
            &self,
            code: &str,
            fields: &[(String, crate::matter::Part)],
            by: &mut dyn crate::matter::Makes,
            at: crate::tactic::At,
        ) -> Option<crate::elab::error::ElabError> {
            Some(at.found(crate::matter::of_code::<Late>(
                Late::VARIANTS,
                code,
                fields,
                by,
            )?))
        }
        fn shapes(&self) -> &'static [Shape] {
            LeftOnly.shapes()
        }
        fn summary(&self) -> &'static str {
            "an entry, checked in few steps"
        }
    }

    /// Its option's word is the word of its shape.
    struct IllOptioned;

    impl Tactic for IllOptioned {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[])
        }
        fn shapes(&self) -> &'static [Shape] {
            &[
                Shape {
                    places: &[Place::Term, Place::Word("by"), Place::Term],
                    mode: Mode::Check,
                    shown: "a by b",
                },
                Shape {
                    places: &[Place::Term],
                    mode: Mode::Check,
                    shown: "a",
                },
            ]
        }
        fn options(&self) -> &'static [Opt] {
            &[Opt {
                word: "by",
                default: 0,
                says: "",
            }]
        }
        fn summary(&self) -> &'static str {
            ""
        }
    }

    /// Its one shape has a word and there is none without.
    struct IllShaped;

    impl Tactic for IllShaped {
        fn runs(&self) -> Option<Runs> {
            Runs::asking(&[])
        }
        fn shapes(&self) -> &'static [Shape] {
            &[Shape {
                places: &[Place::Term, Place::Word("by"), Place::Term],
                mode: Mode::Check,
                shown: "a by b",
            }]
        }
        fn summary(&self) -> &'static str {
            ""
        }
    }

    const HELPER: &str = "pub helper : Type 1\nhelper = Type 0\n";

    /// The texts of the modules of the two plug-ins here, which build none.
    const TEXTS: [(&str, &str); 8] = [
        ("Host.Tactics", HELPER),
        ("Host.IllShaped", HELPER),
        ("Host.IllOptioned", HELPER),
        ("Host.IllNamed", HELPER),
        ("Host.Twice", HELPER),
        ("Host.Plain", HELPER),
        ("Host.Clash", "pub the : Type 1\nthe = Type 0\n"),
        ("Flip.T", HELPER),
    ];

    /// The resolver that stands behind the plug-ins: `files`, and [`TEXTS`].
    fn behind(mut files: Map<String, String>) -> Box<MemoryModules> {
        files.extend(TEXTS.map(|(name, text)| (name.to_string(), text.to_string())));
        Box::new(MemoryModules(files))
    }

    /// The plug-in of the root `Host`. Its modules have tactics and no syntax.
    struct Host;

    impl Plugin for Host {
        fn root(&self) -> &str {
            "Host"
        }
        fn describe(&self) -> String {
            "a plug-in with tactics".into()
        }
        fn children(&self, name: &str) -> Option<Vec<crate::session::Child>> {
            Some(crate::session::Child::among(
                [
                    "Host.Tactics",
                    "Host.IllShaped",
                    "Host.IllOptioned",
                    "Host.IllNamed",
                    "Host.Twice",
                    "Host.Plain",
                    "Host.Clash",
                ],
                name,
            ))
        }
        fn module(&self, name: &str) -> Result<PluginModule, String> {
            if !TEXTS
                .iter()
                .any(|(module, _)| name.starts_with("Host.") && *module == name)
            {
                return Err(format!("no module {name}"));
            }
            Ok(PluginModule {
                built: None,
                syntax: Vec::new(),
                identity: String::new(),
                keeps_its_imports: false,
            })
        }
        fn tactics(&self, name: &str) -> Vec<NamedTactic> {
            let named = |name: &str, code: Arc<dyn Tactic>| NamedTactic {
                name: name.into(),
                code,
            };
            match name {
                "Host.Tactics" => vec![
                    named("the", Arc::new(The)),
                    named("pick", Arc::new(Pick)),
                    named("←", Arc::new(Pick)),
                    named("same", Arc::new(Same)),
                    named("burn", Arc::new(Burn)),
                    named("warm", Arc::new(Warm)),
                    named("maybe", Arc::new(Maybe)),
                    named("liar", Arc::new(Liar)),
                    named("mute", Arc::new(Mute)),
                    named(
                        "vague",
                        Arc::new(Vague(crate::elab::error::ElabErrorKind::ResourceLimit)),
                    ),
                    named(
                        "fickle",
                        Arc::new(Vague(crate::elab::error::ElabErrorKind::Scope)),
                    ),
                    named(
                        "shifty",
                        Arc::new(Vague(
                            crate::elab::error::ElabErrorKind::DependsOnUnadmitted,
                        )),
                    ),
                    named(
                        "blamer",
                        Arc::new(Vague(crate::elab::error::ElabErrorKind::KernelRejected(
                            antt_terms::ErrorKind::Internal,
                        ))),
                    ),
                    named("foundlate", Arc::new(FoundAndLate)),
                    named("showbig", Arc::new(ShowBig)),
                    named("showmany", Arc::new(ShowMany)),
                    named("atentry", Arc::new(RefusesAnEntry)),
                    named("brood", Arc::new(Brood)),
                    named("deaf", Arc::new(Deaf)),
                    named("told", Arc::new(Told)),
                    named("nth", Arc::new(Nth)),
                    named("either", Arc::new(EitherOf)),
                    named("or-else", Arc::new(OrElse)),
                    named("if-same", Arc::new(IfSame)),
                    named("rest", Arc::new(Rest)),
                    named("left", Arc::new(Unread(LeftOnly))),
                    named("thrifty", Arc::new(Unread(Thrifty))),
                    named("unread_rest", Arc::new(Unread(Rest))),
                    named("unread_warm", Arc::new(Unread(Warm))),
                    named("unread_nth", Arc::new(Unread(Nth))),
                    named("unread_deaf", Arc::new(Unread(Deaf))),
                    named("unread_either", Arc::new(Unread(EitherOf))),
                    named("unread_or-else", Arc::new(Unread(OrElse))),
                ],
                "Host.Clash" => vec![named("the", Arc::new(The))],
                "Host.IllShaped" => vec![named("ill", Arc::new(IllShaped))],
                "Host.IllOptioned" => vec![named("ill", Arc::new(IllOptioned))],
                "Host.IllNamed" => vec![named("a◌b", Arc::new(The))],
                "Host.Twice" => vec![named("the", Arc::new(The)), named("the", Arc::new(Pick))],
                _ => Vec::new(),
            }
        }
        fn build(
            &self,
            _: &Bracket<'_>,
            _: &mut Scope<'_, '_, '_>,
        ) -> Result<crate::build::Node, crate::plugin::Refusal> {
            unreachable!("it exports no syntax")
        }
        fn format(
            &self,
            _: &Bracket<'_>,
            _: &mut crate::fmt::FmtScope<'_>,
        ) -> Result<String, crate::plugin::Refusal> {
            unreachable!("it exports no syntax")
        }
    }

    /// What is said of `header`, the small library and `decls`, checked beside `files` with the plug-in; empty if it is accepted.
    fn said(files: &[(&str, &str)], header: &str, decls: &str) -> String {
        let map: Map<String, String> = (files.iter())
            .map(|(n, s)| (n.to_string(), s.to_string()))
            .collect();
        let entry = format!("{header}{PRE}{decls}");
        antt_terms::with_large_stack(move |stack| {
            let plugins = Plugins::new(vec![std::sync::Arc::new(Host)]).expect("one plug-in");
            let mut resolve =
                WithPlugins::new(behind(map), plugins).expect("each root is a library");
            refusal(&check_with(
                &entry,
                "M",
                &mut resolve,
                CheckOptions::on(stack),
            ))
        })
    }

    /// The matter of the first error that is told of `header`, the small library and `decls`, checked with the plug-in, as the report writes it.
    fn found(header: &str, decls: &str) -> serde_json::Value {
        let entry = format!("{header}{PRE}{decls}");
        antt_terms::with_large_stack(move |stack| {
            let plugins = Plugins::new(vec![std::sync::Arc::new(Host)]).expect("one plug-in");
            let mut resolve =
                WithPlugins::new(behind(Map::default()), plugins).expect("each root is a library");
            let checked = check_with(&entry, "M", &mut resolve, CheckOptions::on(stack));
