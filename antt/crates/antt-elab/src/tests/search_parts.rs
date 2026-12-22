




































































                    "`search`: no proof of `{goal}` was found. {ways} "
                ". Searched for by itself, the first part that is left is `{part}`, `x ≡ z`. Congruence closure does not join the two sides"
                "`search`: no proof of `x ≡ z × z ≡ x` was found. Not every way was tried. "
                "a-rewriting-that-was-stopped",
                "each-by-itself" => &["`search` made no use of `p`"],
                "is `.1`, `G0`, where the search met the call's depth of 2 (`depth n` at the end of the call sets it)",
                "is `.1`, `G0`, where the search spent the call's count of 2 (`fits n` at the end of the call sets it)",
                "is `.1`, `T (fn 0)`, where not every way was tried: `search` written at that part says why",
                "the-count",
                "the-depth",
                "{n}"
                "{n}"
                "{n}: {notes:?}"
                "{n}: {said}"
                "{n}: {said}"
                "{said}"
                (status, kind),
                (status, kind),
                (status, kind),
                (Status::Rejected, Some(EK::NoProofFound)),
                (Status::Rejected, Some(EK::NoProofFound)),
                (Status::Rejected, Some(EK::NoProofFound)),
                )),
                .collect();
                .filter(|note| note.starts_with("`search` does not rewrite by "))
                _ => &[],
                every_way,
                said.contains("A deeper search would find nothing either"),
                said.starts_with(&format!(
                told[0].starts_with(&format!("`search` does not rewrite by {first}")),
            "a-declared-record",
            "a-pair-in-a-pair",
            "a-record-of-data",
            "another-choice-would-do",
            "any-number-would-do",
            "by-the-closure",
            "each-by-itself",
            "{name} : (x y z : ℕ) → x ≡ y → y ≡ z → {goal}\n{name} x y z e f = search p parts {parts}\n\n"
            "{notes:?}"
            "{said}"
            "{said}"
            "{said}"
            (
            (
            (
            ("no-record", true, false),
            ("none", false, false),
            ("proved", Status::Admitted, "`← wildr`"),
            ("refused", Status::Rejected, "`wild`"),
            ("the-first", "x ≡ z × P", ".0", "A deeper"),
            ("the-second", "P × x ≡ z", ".1", "A deeper"),
            ("too-few", false, true),
            ("two-deep", "Q × Both x z", ".1.two", "Not every"),
            (notes.iter()).any(|note| note.starts_with("`search` does not rewrite by `wild`"))
            ),
            ),
            ),
            ),
            );
            );
            );
            );
            );
            );
            );
            // (written out, the call at the second part makes no use of the list, and is told so; the one call for both does)
            assert!(
            assert!(
            assert!(!said.contains("for by itself"), "{n}: {said}");
            assert!(!said.contains("for by itself"), "{n}: {said}");
            assert!(said.contains(&then), "{n}: {said}");
            assert!(said.contains(told), "{n}: {said}");
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(is, status, "{n}: {said}");
            assert_eq!(notes, idle, "{n}");
            assert_eq!(of(&c, name).0, Status::Admitted, "{}", of(&c, name).2);
            assert_eq!(of(c, n).0, Status::Admitted, "{n}: {}", of(c, n).2);
            assert_eq!(said.contains("for by itself"), by_parts, "{said}");
            assert_eq!(status, Status::Admitted, "{n}: {kind:?} {said}");
            assert_eq!(status, Status::Admitted, "{n}: {said}");
            assert_eq!(status, Status::Rejected);
            assert_eq!(status, Status::Rejected, "{n}");
            assert_eq!(told.len(), 1, "{n}: {notes:?}");
            let (is, _, said, notes) = of(c, n);
            let (status, _, said, _) = of(c, n);
            let (status, _, said, _) = of(c, n);
            let (status, _, said, _) = of(c, name);
            let (status, kind, said, _) = of(c, n);
            let (status, kind, said, _) = of(c, n);
            let (status, kind, said, _) = of(c, n);
            let (status, kind, said, notes) = of(c, n);
            let d = (c.decls.iter().find(|d| d.name == name)).expect("declared");
            let e = d.errors.first()?;
            let idle: &[&str] = match n {
            let then = format!(
            let told = e.words().contains("did not guess a function here");
            let told: Vec<&String> = (notes.iter())
            notes[0].contains("each of its parts by itself, which gave this proof"),
            said.contains("Each part of the goal was then searched for by itself. That broke off before `.1`, since the parts may take 1 steps together: write the record or the pair out, with a call of `search` at each part"),
            said.contains("Of the goal's own fields, no proof was found of `.1`. Searched for by itself, the first part that is left is `.1`, `Flat`"),
            said.starts_with(
            Some((e.message.matter()?.code(), told))
            };
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        "{PRE}
        (d.errors.first()).map_or_else(String::new, |e| e.words().into_owned()),
        )
        );
        );
        );
        );
        // (`.0` was left by hypotheses and lemmas, and its own search has proved it since)
        // (the search at `Both x z` itself stops early)
        ] {
        ] {
        ] {
        ] {
        ] {
        ] {
        abbrev read : {A B : Type 0} (f : A → B) (g : B → A) → Ok f → Ok g → Ok λ x. g (f x)\nread f g p q = search comp\n\n\
        abbrev unwanted : {A B : Type 0} (f g : A → B) → Ok f → Ok g\nunwanted f g p = search\n\n\
        assert!(
        assert!(
        assert!(
        assert!(
        assert!(!said.contains("for by itself"), "{said}");
        assert!(!told(&notes), "{notes:?}");
        assert!(of("tried").is_some_and(|it| !it.1));
        assert!(said.contains("Not every way was tried"), "{said}");
        assert!(said.contains("That broke off before `.2`"), "{said}");
        assert!(said.contains(left), "{said}");
        assert!(told(&notes), "{notes:?}");
        assert_eq!((status, kind), (Status::Rejected, Some(EK::NoProofFound)));
        assert_eq!([of(&c, "t").0, of(&c, "behind").0], [Status::Admitted; 2]);
        assert_eq!([of(c, "one").0, of(c, "two").0], [Status::Admitted; 2]);
        assert_eq!(notes, ["`search` made no use of `mk`"]);
        assert_eq!(notes, ["`search` made no use of `r`"]);
        assert_eq!(notes, Vec::<String>::new());
        assert_eq!(notes.len(), 1, "{notes:?}");
        assert_eq!(of("named"), Some(("search-no-proof", true)));
        assert_eq!(of("read"), Some(("search-no-proof", true)));
        assert_eq!(of("shut"), None);
        assert_eq!(of("unwanted"), Some(("search-no-proof", false)));
        assert_eq!(of(c, "no-proof").1, Some(EK::NoProofFound));
        assert_eq!(of(c, "written-out").0, Status::Admitted);
        assert_eq!(status, Status::Admitted, "{said}");
        assert_eq!(status, Status::Admitted, "{said}");
        assert_eq!(status, Status::Admitted, "{said}");
        assert_eq!(status, Status::Admitted, "{said}");
        assert_eq!(status, Status::Admitted, "{said}");
        assert_eq!(status, Status::Rejected);
        assert_eq!(status, Status::Rejected);
        assert_eq!(status, Status::Rejected);
        comp : {A B C : Type 0} {g : B → C} {f : A → B} → Ok g → Ok f → Ok λ x. g (f x)\ncomp p q = ok\n\n\
        compx : {A B C : Type 0} {g : B → C} {f : A → B} → Ix g → Ix f → Ix λ x. g (f x)\ncompx p q = ix _\n\n\
        COUNTS_OF_SEARCH.set([None, Some(1)]);
        COUNTS_OF_SEARCH.set([None, Some(1)]);
        COUNTS_OF_SEARCH.set([None; 2]);
        COUNTS_OF_SEARCH.set([None; 2]);
        d.errors.first().map(|e| e.kind.clone()),
        d.notes.iter().map(|(_, m)| m.clone()).collect(),
        d.status,
        data Ix {A B : Type 0} : (A → B) → Type 0 where\n  ix : (f : A → B) → Ix f\n  xi : (f : A → B) → Ix f\n\n\
        for (n, goal, part, ways) in [
        for (n, status, first) in [
        for (n, told) in [
        for (name, every_way, by_parts) in [
        for n in [
        for n in [
        for n in ["by-its-argument", "twice"] {
        for n in ["by-the-engine", "by-a-hypothesis"] {
        for n in ["depth-0", "fits-0"] {
        for name in ["t", "u", "whole", "forward", "by-a-later-search", "keeps"] {
        format!(
        let (status, _, _, notes) = of(c, "one-rewrites-nothing-and-it-is-refused");
        let (status, _, said, _) = of(c, "no-record");
        let (status, _, said, _) = of(c, "t");
        let (status, _, said, notes) = of(c, "each-serves-a-part");
        let (status, _, said, notes) = of(c, "one-fitted-the-whole");
        let (status, _, said, notes) = of(c, "one-rewrites-nothing");
        let (status, _, said, notes) = of(c, "one-serves-none");
        let (status, _, said, notes) = of(c, "t");
        let (status, kind, said, _) = of(&c, "t");
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let left = "Of the goal's own fields, no proof was found of `.1`.";
        let of = |name: &str| {
        let said = of(&c, "refused").2;
        let said = of(&c, "second").2;
        let told = |notes: &[String]| {
        named : {A B : Type 0} (f : A → B) (g : B → A) → Ix f → Ix g → Ix λ x. g (f x)\nnamed f g p q = let r : Ix (λ x. g (f x)) = search compx in r\n";
        PRE.to_string(),
        row("no-record", "Q", 0),
        row("none", flat, 0),
        row("one", flat, 1),
        row("too-few", nested, 1),
        row("two", nested, 2),
        shut : {A B : Type 0} (f : A → B) (g : B → A) → Ok f → Ok g → Ok λ x. g (f x)\nshut f g p q = search comp\n\n\
        tried : {A B : Type 0} (f : A → B) (g : B → A) → Ok f → Ok λ x. g (f x)\ntried f g p = search comp\n\n\
        use crate::session::hooks::COUNTS_OF_SEARCH;
        use crate::session::hooks::COUNTS_OF_SEARCH;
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
        };
        };
    (
    )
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
    );
    );
    );
    .concat();
    ]
    antt_terms::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
    antt_terms::with_large_stack(move |_| {
    antt_terms::with_large_stack(move |_| {
    let (flat, nested) = ("P × (x ≡ z)", "P × (P × (x ≡ z))");
    let d = (c.decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("no report for {n}"));
    let row = |name: &str, goal: &str, parts: u32| {
    let src = "data Ok {A B : Type 0} (f : A → B) : Type 0 where\n  ok : Ok f\n\n\
    let src = [
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = format!(
    let src = src.to_string();
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(&src, |c| {
    with(src, |c| {
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    });
    };
  again : x ≡ y → x ≡ y
  both : x ≡ y → (x ≡ y) × (x ≡ y)
  ok : size ≡ size
  one : P
  one : P
  one : x ≡ y
  one : x ≡ y
  one : x ≡ y
  other : x ≡ y → x ≡ z
  px : ℕ
  py : ℕ
  size : ℕ
  suc : ℕ → ℕ
  two : x ≡ y
  two : x ≡ y
  two : x ≡ y
  two : x ≡ z
  two : x ≡ z
  zero : ℕ
"
"
"
"
"
"
"
"
"
"
"
"
"
"#;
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
#[test]
#[test]
#[test]
#[test]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! `tests/search_omega.rs`.)
//! A part of the goal of a call of `search` is a goal of the call's own (spec §4.13, "The parts of a goal"), end to end. (With `omega`: crate antt's
/// (Here a test's switch makes the count small, so that the first part spends it.)
/// (status, first error's kind, first error's words, the notes) of the declaration `n`.
/// `parts n` bounds how many levels of parts are searched for by themselves. A refusal at that bound says that not every way was tried.
/// A bound of 0 lets no lemma be applied, and a record's constructor counts as one: so no record is built.
/// A bound that the searches of the part met is told beside the part.
/// A field that hypotheses and lemmas left unproved, and that its own search then proved, is not told as left.
/// An entry by which nothing can be rewritten is told once, by the call, and not again at a part that is proved: if the call is refused, each such entry; if not, those that are marked `←`.
/// An entry of the list is told as idle if no part made use of it. (Each part's own search would tell of every entry that the other parts needed.) One that fitted the whole goal, and served
/// first term of its type that is at hand; and where that is the wrong one, a proof that exists would be missed.
/// For its refusal the goal's search looks for each field under a variable for those that it has left. That variable is no hypothesis; the argument of a part that is entered is one.
/// no part, is idle too. And an entry by which nothing can be rewritten is told only where the call is refused.
/// NOTHING IS GUESSED: the rule does not apply where a later field's type depends on an earlier field. Searched for by itself, that field would be closed by the
/// The closure is asked "at the call's own goal": so it was asked at no part of a record or a pair. Each of these was refused but `each-by-itself`, which writes `search` at each part.
/// The parts have a count of steps together, looked at before each part: no part is begun once it is spent. The refusal is then the whole goal's, and says so, and that not every way was tried.
/// What the goal's own search left comes first, and what it proved follows though the count is spent (a test's switch makes it small). A part that a hypothesis or a lemma proves whole is so proved.
/// What was proved without the rule is still proved, and a goal that is no record is refused with no word of parts. (That proofs and steps are kept is held by rounds over real text.)
/// Where a part is not proved, the goal's refusal goes on to say which, by the fields that lead to it, and what that part's own searches came to: here, that the closure was asked.
/// Where others read the proof, as in an `abbrev`, ONE note shows the whole of it, and says how it was found. (Each part's own search would show its part.)
/// Where the last search was wanted and not made, the refusal says so, under its own code.
a-declared-record : (x y z : ℕ) → x ≡ y → y ≡ z → Both x z
a-declared-record x y z e f = search p
a-pair-in-a-pair : (x y z : ℕ) → x ≡ y → y ≡ z → (P × (x ≡ z)) × (Q × (z ≡ x))
a-pair-in-a-pair x y z e f = search (p, q)
a-record-of-data : (x y : ℕ) → Cfg
a-record-of-data x y = search
a-rewriting-that-was-stopped : (x y z : ℕ) → x ≡ y → y ≡ z → (x ≡ z) × T (fn zero)
a-rewriting-that-was-stopped x y z e f = search (loop)
abbrev t : (x y z : ℕ) → x ≡ y → y ≡ z → P × (x ≡ z)
abbrev value : (x y z : ℕ) (c : Pt) → x ≡ y → y ≡ z → (x ≡ z) × ((z ≡ x) × Pt)
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
another-choice-would-do : (f : ℕ → ℕ) (x c d w : ℕ) → f x ≡ d → d ≡ c → (m : ℕ) × (f m ≡ c)
another-choice-would-do f x c d w e g = search
any-number-would-do : (x y : ℕ) → (a : ℕ) × (a ≡ a)
any-number-would-do x y = search
axiom At : ℕ → Type 0
axiom both : (n : ℕ) → P → At n × At (suc n)
axiom Flat : Type 0
axiom Flat : Type 0
axiom Flat : Type 0
axiom fn : ℕ → ℕ
axiom from-a-path : (m n : ℕ) → suc m ≡ suc n → At m × At n
axiom from-u : U → P
axiom G0 : Type 0
axiom g1 : G1 → G0
axiom G1 : Type 0
axiom g2 : G2 → G1
axiom G2 : Type 0
axiom g3 : G3 → G2
axiom G3 : Type 0
axiom h1 : G1 → G0
axiom h2 : G2 → G0
axiom loop : (n : ℕ) → fn n ≡ fn (suc n)
axiom mk : (x z : ℕ) → Flat → P × (x ≡ z)
axiom p : P
axiom P : Type 0
axiom q : Q
axiom Q : Type 0
axiom r : ℕ
axiom T : ℕ → Type 0
axiom U : Type 0
axiom wild : (n : ℕ) → n ≡ zero
axiom wild : (n : ℕ) → n ≡ zero
axiom wildr : (n : ℕ) → zero ≡ n
behind : (x y z : ℕ) → x ≡ y → y ≡ z → (x ≡ z) × (P × Q)
behind x y z e f = search (p, q)
by-a-hypothesis : P × Q → P × Q
by-a-hypothesis h = search
by-a-later-search : (x y z : ℕ) → x ≡ y → y ≡ z → (x ≡ z) × (At x × At y)
by-a-later-search x y z e f = search (from-a-path x y)
by-its-argument : (x y z : ℕ) → x ≡ z → y ≡ z → Three x y
by-its-argument x y z e f = search
by-the-closure : (x y z : ℕ) → x ≡ y → y ≡ z → P × (x ≡ z)
by-the-closure x y z e f = search p
by-the-engine : P × Q
by-the-engine = search (p, q)
const PRE: &str = r#"data ℕ : Type 0 where
depth-0 : P → Q → P × Q
depth-0 a b = search depth 0
each-by-itself : (x y z : ℕ) → x ≡ y → y ≡ z → P × (x ≡ z)
each-by-itself x y z e f = (search p, search p)
each-serves-a-part : (x y z : ℕ) → x ≡ y → y ≡ z → (P × (x ≡ z)) × Q
each-serves-a-part x y z e f = search (p, q)
fits-0 : P → Q → P × Q
fits-0 a b = search fits 0
fn a_bound_that_a_part_met_is_told() {
fn a_call_bounds_the_levels_of_parts() {
fn a_field_on_which_a_later_one_depends_is_not_guessed() {
fn a_field_that_was_proved_by_itself_is_not_told_as_left() {
fn a_guess_that_is_held_back_is_told() {
fn a_part_is_closed_by_its_argument_after_fields_were_left() {
fn an_entry_is_idle_if_no_part_made_use_of_it() {
fn an_entry_that_rewrites_nothing_is_told_once() {
fn it_comes_last() {
fn no_part_is_begun_once_the_parts_count_is_spent() {
fn of(c: &Checked, n: &str) -> (Status, Option<EK>, String, Vec<String>) {
fn the_parts_that_were_left_come_first() {
fn the_refusal_tells_what_the_parts_own_searches_came_to() {
fn under_a_bound_of_0_no_record_is_built() {
fn what_is_asked_at_the_calls_own_goal_is_asked_at_each_part() {
fn where_others_read_the_proof_one_note_shows_the_whole() {
fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
forward : (x y z : ℕ) → x ≡ y → y ≡ z → U → (x ≡ z) × (At x × At (suc x))
forward x y z e f u = search (both x, from-u) depth 1
infix 4 ◌≡◌
keeps : (x y z : ℕ) (c : Pt) (e : x ≡ y) (f : y ≡ z) → (value x y z c e f).1.1 ≡ c
keeps x y z c e f = λ _. c
no-proof : (x y z u : ℕ) → x ≡ u → y ≡ u → Wrong x y z
no-proof x y z u e f = search
no-record : (x z : ℕ) → x ≡ z
no-record x z = search
one-fitted-the-whole : (x y z : ℕ) → x ≡ y → y ≡ z → P × (x ≡ z)
one-fitted-the-whole x y z e f = search (p, mk)
one-rewrites-nothing : (x y z : ℕ) → x ≡ y → y ≡ z → (P × (x ≡ z)) × Q
one-rewrites-nothing x y z e f = search (p, q, wild)
one-rewrites-nothing-and-it-is-refused : (x y z : ℕ) → x ≡ y → (P × (x ≡ z)) × Q
one-rewrites-nothing-and-it-is-refused x y z e = search (p, q, wild)
one-serves-none : (x y z : ℕ) → x ≡ y → y ≡ z → (P × (x ≡ z)) × Q
one-serves-none x y z e f = search (p, q, r)
proved : (x y z : ℕ) → x ≡ y → y ≡ z → (x ≡ z) × (z ≡ x)
proved x y z e f = search (wild, ← wildr)
record Both (x z : ℕ) : Type 0 where
record Both (x z : ℕ) : Type 0 where
record Cfg : Type 0 where
record Pairs (x y : ℕ) : Type 0 where
record Pt : Type 0 where
record Three (x y : ℕ) : Type 0 where
record Wrong (x y z : ℕ) : Type 0 where
refused : (x y z : ℕ) → x ≡ y → y ≡ z → (x ≡ z) × ((z ≡ x) × At x)
refused : (x y z : ℕ) → x ≡ y → y ≡ z → (x ≡ z) × Flat
refused x y z e f = search
refused x y z e f = search (wild, ← wildr)
second : (x y z : ℕ) → x ≡ y → y ≡ z → P × (x ≡ z) × (z ≡ x)
second x y z e f = search p
t : (x y z : ℕ) → x ≡ y → y ≡ z → (x ≡ z) × (z ≡ x)
t : (x y z : ℕ) → x ≡ y → y ≡ z → (x ≡ z) × Flat
t : (x y z : ℕ) → x ≡ y → y ≡ z → P × (x ≡ z)
t x y z e f = search
t x y z e f = search
t x y z e f = search p
t x y z e f = search p
the-count : (x y z : ℕ) → x ≡ y → y ≡ z → (x ≡ z) × G0
the-count x y z e f = search (g1, h1, h2, g2, g3) fits 2
the-depth : (x y z : ℕ) → x ≡ y → y ≡ z → (x ≡ z) × G0
the-depth x y z e f = search (g1, g2, g3) depth 2
the-first : (x y z : ℕ) → x ≡ y → (x ≡ z) × P
the-first x y z e = search p
the-second : (x y z : ℕ) → x ≡ y → P × (x ≡ z)
the-second x y z e = search p
twice : (x y z : ℕ) → x ≡ z → y ≡ z → Pairs x y
twice x y z e f = search
two-deep : (x y z : ℕ) → x ≡ y → Q × Both x z
two-deep x y z e = search (p, q)
u : (x y z : ℕ) → x ≡ y → y ≡ z → P × ((x ≡ z) × P)
u x y z e f = search p
use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, Status, check_file};
value x y z c e f = search
whole : (x y z : ℕ) → x ≡ y → y ≡ z → P × ((x ≡ z) × (P × (At x × At (suc x))))
whole x y z e f = search (p, both)
written-out : (f : ℕ → ℕ) (x c d w : ℕ) → f x ≡ d → d ≡ c → (m : ℕ) × (f m ≡ c)
written-out f x c d w e g = (x, search)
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
}
}
}
}
}
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]
