// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A pattern's variable that is spelled like a constructor of the type that it is matched at draws a warning, and the text is admitted, unless the variable catches cases.

use crate::hash::Map;
use crate::session::{CheckOptions, Checked, MemoryModules, Status, check_with};

const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub record Pair : Type 0 where\n  pub first : ℕ\n  pub second : ℕ\n\nabbrev pub both : Pair\nboth = record { first = suc zero; second = zero }\n\nabbrev pub MyNat : Type 0\nMyNat = ℕ\n\nabbrev pub MyNat2 : Type 0\nMyNat2 = MyNat\n\npub Sealed : Type 0\nSealed = ℕ\n\nunfoldable pub Locked : Type 0\nLocked = ℕ\n\nabbrev pub Same : Type 0 → Type 0\nSame A = A\n\nabbrev pub Pick : ℕ → Type 0\nPick = elim [ zero ↦ ℕ | suc n ↦ Pair ]\n\npub data Vec (A : Type 0) : ℕ → Type 0 where\n  nil : Vec A zero\n  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)\n\nabbrev pub Empty : Type 0 → Type 0\nEmpty A = Vec A zero\n\nmutual\n  pub data Tree : Type 0 where\n    leaf : Tree\n    node : Forest → Tree\n  pub data Forest : Type 0 where\n    none : Forest\n    more : Tree → Forest → Forest\n\npub data W : Type 0 where\n  below : W\n  up : W → W\n\npub data D : Type 0 where\n  diag : D\n  dn : D → D\n\npub data Both : Type 0 where\n  mk : ℕ × ℕ → Both\n\npub data Deep : Type 0 where\n  dp : (ℕ × ℕ) × ℕ → Deep\n";
/// Types that a computation gives.
const SH: &str = "from lib.Nat use ℕ, zero, suc\n\npub data Sh : Type 0 where\n  Circle Square dot : Sh\n\npub data Opt (A : Type 0) : Type 0 where\n  No : Opt A\n  Yes : A → Opt A\n\nabbrev pub El : ℕ → Type 0\nEl zero = Sh\nEl (suc n) = Opt (El n)\n\nabbrev pub Rev : ℕ → Type 0\nRev zero = Opt Sh\nRev (suc n) = Sh\n\nabbrev pub twice : ℕ → ℕ\ntwice zero = zero\ntwice (suc n) = suc (suc (twice n))\n\nabbrev pub none_of : ℕ → ℕ\nnone_of zero = zero\nnone_of (suc n) = none_of n\n\nabbrev pub big : ℕ → ℕ\nbig zero = suc zero\nbig (suc n) = twice (big n)\n\nabbrev pub far : ℕ → ℕ\nfar n = none_of (big n)\n";
/// All is imported, the constructor `zero` under two names.
const ALL: &str = "from lib.Nat use ℕ, zero, suc, Pair, both, MyNat, MyNat2, Sealed, Locked, Same, Pick, Vec, nil, cons, Empty, Tree, leaf, node, Forest, none, more\nfrom lib.Nat use zero as z0\n\n";
/// `zero` is imported as `z0` alone.
const NOT_AS_ZERO: &str = "from lib.Nat use ℕ, suc, Pair, both\nfrom lib.Nat use zero as z0\n\n";

fn run(entry: &str) -> Checked {
    run_under(entry, None)
}

fn run_under(entry: &str, steps: Option<u64>) -> Checked {
    let modules = [("lib.Nat", NAT), ("lib.Sh", SH)];
    let map = Map::from_iter(modules.map(|(name, text)| (name.to_string(), text.to_string())));
    let entry = entry.to_string();
    antt_terms::with_large_stack(move |stack| {
        let mut resolve = MemoryModules(map);
        let mut opts = CheckOptions::on(stack);
        opts.limits = steps.map_or(opts.limits, |most| opts.limits.with_max_steps(most));
        check_with(&entry, "lib.App", &mut resolve, opts)
    })
}

/// Of each declaration of `entry`: its name, its status, and the text at the place of each of its warnings.
fn warned(entry: &str) -> Vec<(String, Status, Vec<String>)> {
    let c = run(entry);
    assert!(c.stopped.is_none(), "{entry}: {:?}", c.stopped);
    (c.decls.iter())
        .map(|d| {
            let at = (d.noted.iter())
                .filter(|note| note.kind == crate::report::NoteKind::VariableLikeAConstructor)
                .inspect(|note| assert!(note.kind.is_a_warning(), "{note:?}"))
                .map(|note| note.at.text(entry).to_string())
                .collect();
            (d.name.clone(), d.status, at)
        })
        .collect()
}

/// The header that a row's text stands under.
#[derive(Clone, Copy)]
enum Under {
    /// [`ALL`]
    All,
    /// [`ALL`], and an opened field of this name, which hides the constructor
    Field(&'static str),
    /// [`NOT_AS_ZERO`]
    NotAsZero,
}

fn entry(under: Under, text: &str) -> String {
    match under {
        Under::All => format!("{ALL}{text}"),
        Under::Field(name) => format!("{ALL}open both use first as {name}\n\n{text}"),
        Under::NotAsZero => format!("{NOT_AS_ZERO}{text}"),
    }
}

/// The declaration `p` of each text is admitted, with a warning at each of these names, in the order of the text. Every row that fails is named.
#[track_caller]
fn admitted_and_warned(rows: &[(&str, Under, &str, &[&str])]) {
    let mut wrong = Vec::new();
    for (what, under, text, at) in rows {
        let all = warned(&entry(*under, text));
        let p = all.iter().find(|(name, ..)| name == "p").expect("p");
        if p.1 != Status::Admitted || p.2 != *at {
            wrong.push(format!("{what}: {:?}, warned at {:?}", p.1, p.2));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("; "));
}

const ZERO: Under = Under::Field("zero");

/// Each road on which the elaborator binds a pattern's variable: one clause of variables alone; the clause compiler's leaf, for clauses and for an
/// `elim` that is a split of the function; an `elim` that is none, flat and not flat; a tuple pattern.
#[test]
fn on_every_road_that_binds_a_patterns_variable() {
    admitted_and_warned(&[
        (
            "one clause",
            ZERO,
            "abbrev pub p : ℕ → ℕ\np zero = z0\n",
            &["zero"],
        ),
        (
            "clauses, nested",
            ZERO,
            "abbrev pub p : ℕ → ℕ\np z0 = z0\np (suc zero) = z0\n",
            &["zero"],
        ),
        (
            "a tail elim, nested",
            ZERO,
            "abbrev pub p : ℕ → ℕ\np = elim [ z0 ↦ z0 | suc zero ↦ z0 ]\n",
            &["zero"],
        ),
        (
            "a flat elim of a scrutinee",
            ZERO,
            "abbrev pub p : ℕ → ℕ\np n = elim n [ z0 ↦ z0 | suc zero ↦ z0 ]\n",
            &["zero"],
        ),
        (
            "a flat elim under a let",
            ZERO,
            "abbrev pub p : ℕ → ℕ\np n = let k = n in elim k [ z0 ↦ z0 | suc zero ↦ z0 ]\n",
            &["zero"],
        ),
        (
            "an elim of a scrutinee, not flat",
            ZERO,
            "abbrev pub p : ℕ → ℕ\np n = elim n [ z0 ↦ z0 | suc z0 ↦ z0 | suc (suc zero) ↦ z0 ]\n",
            &["zero"],
        ),
        (
            "a λ's tuple",
            ZERO,
            "abbrev pub p : ℕ × ℕ → ℕ\np = λ (zero, n). n\n",
            &["zero"],
        ),
        (
            "a let's tuple",
            ZERO,
            "abbrev pub p : ℕ × ℕ → ℕ\np = λ q. let (zero, n) = q in n\n",
            &["zero"],
        ),
        (
            "a tuple in a clause",
            ZERO,
            "abbrev pub p : ℕ × ℕ → ℕ → ℕ\np (zero, n) z0 = n\np (a, b) (suc m) = m\n",
            &["zero"],
        ),
        (
            "a where function",
            ZERO,
            "abbrev pub p : ℕ → ℕ\np n = go n\n  where\n    go : ℕ → ℕ\n    go zero = z0\n",
            &["zero"],
        ),
        (
            "twice",
            ZERO,
            "abbrev pub p : ℕ → ℕ → ℕ\np z0 zero = z0\np (suc zero) m = m\n",
            &["zero", "zero"],
        ),
        // (the declaration of `zero` is refused, since a `use` line brings that name, and hides the constructor all the same)
        (
            "under a refused definition",
            Under::All,
            "abbrev pub zero : ℕ\nzero = z0\n\nabbrev pub p : ℕ → ℕ\np = elim [ z0 ↦ z0 | suc zero ↦ z0 ]\n",
            &["zero"],
        ),
    ]);
    // (all that is said of a `mutual` block stands in its first member's report)
    let text = "mutual\n  pub a : ℕ → ℕ\n  a z0 = z0\n  a (suc zero) = b zero\n\n  pub b : ℕ → ℕ\n  b z0 = z0\n  b (suc n) = a n\n";
    let all = warned(&entry(ZERO, text));
    assert!(
        all.iter().all(|(_, status, _)| *status == Status::Admitted),
        "{all:?}"
    );
    assert_eq!(
        all.iter().flat_map(|(.., at)| at).collect::<Vec<_>>(),
        ["zero"],
        "{all:?}"
    );
}

/// It goes by the names that the type's constructors were declared with, whatever the file imports: a constructor that is imported under another
/// name alone; of an indexed family; of that very sort of a `mutual` declaration, and not of the other.
#[test]
fn by_the_declared_names_of_the_constructors_of_the_matched_type() {
    let none = Under::Field("none");
    admitted_and_warned(&[
        (
            "not imported; one clause",
            Under::NotAsZero,
            "abbrev pub p : ℕ → ℕ\np zero = z0\n",
            &["zero"],
        ),
        (
            "not imported; elim",
            Under::NotAsZero,
            "abbrev pub p : ℕ → ℕ\np = elim [ z0 ↦ z0 | suc zero ↦ z0 ]\n",
            &["zero"],
        ),
        (
            "an indexed family",
            Under::Field("nil"),
            "abbrev pub p : Vec ℕ z0 → ℕ\np nil = z0\n",
            &["nil"],
        ),
        (
            "the same sort",
            none,
            "abbrev pub p : Forest → ℕ\np none = z0\n",
            &["none"],
        ),
        (
            "the other sort",
            none,
            "abbrev pub p : Tree → ℕ\np none = z0\n",
            &[],
        ),
    ]);
}

/// No warning: where the name is the constructor; at another type; of a hypothesis's name, which is matched at nothing; of a plain λ's and a plain
/// `let`'s name, which are no patterns; at an abstract definition. AND WHAT IT MISSES: an alias that is hidden, which is spelled like no
/// constructor.
#[test]
fn what_draws_none() {
    admitted_and_warned(&[
        (
            "the constructor",
            Under::All,
            "abbrev pub p : ℕ → ℕ\np = elim [ z0 ↦ z0 | suc zero ↦ z0 | suc (suc n) ↦ n ]\n",
            &[],
        ),
        (
            "at a record type",
            ZERO,
            "abbrev pub p : Pair → ℕ\np zero = z0\n",
            &[],
        ),
        (
            "at a function type",
            ZERO,
            "abbrev pub p : (ℕ → ℕ) → ℕ\np zero = z0\n",
            &[],
        ),
        (
            "a hypothesis's name",
            ZERO,
            "abbrev pub p : ℕ → ℕ\np = elim [ z0 ↦ z0 | suc (n → zero) ↦ n ]\n",
            &[],
        ),
        (
            "a plain λ, a plain let",
            ZERO,
            "abbrev pub p : ℕ → ℕ\np = λ zero. let zero = z0 in zero\n",
            &[],
        ),
        (
            "MISSED: a hidden alias",
            Under::Field("z0"),
            "abbrev pub p : ℕ → ℕ\np = elim [ zero ↦ zero | suc z0 ↦ zero ]\n",
            &[],
        ),
        (
            "behind an abstract definition",
            ZERO,
            "abbrev pub p : Sealed → ℕ\np zero = z0\n",
            &[],
        ),
    ]);
}

/// In a lone clause of variables the type is computed too.
#[test]
fn a_lone_clause_is_warned_at_a_type_that_has_to_be_computed() {
    admitted_and_warned(&[
        (
            "a type that a computation gives",
            ZERO,
            "abbrev pub p : Pick z0 → ℕ\np zero = z0\n",
            &["zero"],
        ),
        (
            "an abbreviation whose head is its parameter",
            ZERO,
            "abbrev pub p : Same ℕ → ℕ\np zero = z0\n",
            &["zero"],
        ),
        (
            "MISSED: a sealed definition that a line unfolds",
            ZERO,
            "abbrev pub p : Locked → ℕ\nunfolding Locked\np zero = z0\n",
            &[],
        ),
    ]);
}

/// The type is computed, within a budget of steps.
#[test]
fn at_a_type_that_a_computation_gives() {
    let dear = format!("far {}zero{}", "(suc ".repeat(16), ")".repeat(16));
    for (what, text, at) in [
        (
            "nested in a case",
            "abbrev pub p : El (suc zero) → ℕ\np r = elim r [ No ↦ z0 | Yes Square ↦ z0 ]\n",
            &["Square"][..],
        ),
        (
            "used, in a clause",
            "abbrev pub p : El (suc zero) → El zero\np No = Circle\np (Yes Square) = Square\n",
            &["Square"],
        ),
        (
            "with no capital, in a case",
            "abbrev pub p : El (suc zero) → ℕ\np r = elim r [ No ↦ z0 | Yes dot ↦ z0 ]\n",
            &["dot"],
        ),
        (
            "near a constructor",
            "abbrev pub p : El (suc zero) → ℕ\np r = elim r [ No ↦ z0 | Yes Squar ↦ z0 ]\n",
            &["Squar"],
        ),
        (
            "near one, and used",
            "abbrev pub p : El (suc zero) → El zero\np r = elim r [ No ↦ Circle | Yes Squar ↦ Squar ]\n",
            &[],
        ),
        (
            "near one, and used, in a function of a mutual block",
            "mutual\n  pub p : ℕ → El (suc zero) → El zero\n  p z0 r = elim r [ No ↦ Circle | Yes Squar ↦ Squar ]\n  p (suc n) r = q n r\n  pub q : ℕ → El (suc zero) → El zero\n  q z0 r = elim r [ No ↦ Circle | Yes Circl ↦ Circl ]\n  q (suc n) r = p n r\n",
            &[],
        ),
        (
            "near one, in the tuple of a let",
            "abbrev pub p : El zero × ℕ → ℕ\np r = let (Squar, n) = r in n\n",
            &[],
        ),
        (
            "near one, in one alone of the cases that a clause covers",
            "abbrev pub p : (n : ℕ) → El n → ℕ\np (suc (suc k)) r = z0\np n Squar = z0\n",
            &[],
        ),
        (
            "exactly one in the first case, with a capital as all have in the second",
            "abbrev pub p : (n : ℕ) → El n → ℕ\np (suc (suc k)) r = z0\np n Square = z0\n",
            &["Square"],
        ),
        (
            "with a capital, as all the constructors have",
            "abbrev pub p : El (suc (suc zero)) → ℕ\np r = elim r [ No ↦ z0 | Yes Nothing ↦ z0 ]\n",
            &["Nothing"],
        ),
        (
            "with a capital, which one constructor lacks",
            "abbrev pub p : El (suc zero) → ℕ\np r = elim r [ No ↦ z0 | Yes Nothing ↦ z0 ]\n",
            &[],
        ),
        (
            "in the tuple of a let",
            "abbrev pub p : El zero × ℕ → ℕ\np r = let (Square, n) = r in n\n",
            &["Square"],
        ),
        (
            "in one of the cases that a clause covers",
            "abbrev pub p : (n : ℕ) → El n × ℕ → ℕ\np (suc (suc k)) r = z0\np n r = let (Square, m) = r in m\n",
            &["Square"],
        ),
        (
            "in the list of a call that is not made, which is read all the same",
            "pub p : ℕ → ℕ\np z0 = z0\np (suc k) = first_of (assumption, search (p k, λ (r : El zero × ℕ). let (Square, n) = r in n))\n",
            &["Square"],
        ),
        (
            "too dear to compute",
            &format!("abbrev pub p : El ({dear}) × ℕ → ℕ\np r = let (Square, n) = r in n\n"),
            &["Square"],
        ),
        (
            "too dear, in a case, whatever the name",
            &format!(
                "abbrev pub p : Opt (El ({dear})) → ℕ\np r = elim r [ No ↦ z0 | Yes x ↦ z0 ]\n"
            ),
            &["x"],
        ),
        (
            "too dear, and no name",
            &format!("abbrev pub p : Opt (El ({dear})) → ℕ\np No = z0\np (Yes _) = z0\n"),
            &[],
        ),
    ] {
        let text = format!("from lib.Sh use Circle, Opt, No, Yes, El, far\n\n{text}");
        admitted_and_warned(&[(what, Under::All, &text, at)]);
    }
    // (the exact spelling in a later case goes before a capital in an earlier one)
    let later = "from lib.Sh use Rev\n\nabbrev pub p : (n : ℕ) → Rev n → ℕ\np (suc (suc k)) r = z0\np n Square = z0\n";
    let notes = run(&entry(Under::All, later)).decls.remove(0).notes;
    assert!(
        matches!(&notes[..], [one] if one.1.contains("not only the constructor")),
        "{notes:?}"
    );
    let steps = |name: &str| {
        let lets = format!("let ({name}, n) = r in ").repeat(50);
        let text = format!(
            "from lib.Sh use El, far\n\nabbrev pub p : El ({dear}) × ℕ → ℕ\np r = {lets}n\n"
        );
        run(&entry(Under::All, &text)).decls[0].steps.elaboration
    };
    assert!(steps("Square") <= steps("square") + 8_300);
    // (at a limit that the text just meets, it is admitted)
    let text = format!(
        "from lib.Sh use El, far\n\nabbrev pub p : El ({dear}) × ℕ → ℕ\np r = let (Square, n) = r in n\n"
    );
    let notes = run(&entry(Under::All, &text)).decls.remove(0).notes;
    let told = |it: &str| {
        it.starts_with(crate::report::AT_A_DEAR_TYPE_NOTE)
            && crate::report::note_kind(it) == Some("variable-like-a-constructor")
    };
    assert!(matches!(&notes[..], [one] if told(&one.1)), "{notes:?}");
    let small = text.replace("Square", "square");
    let passes = |text: &str, most| run_under(&entry(Under::All, text), Some(most)).accepted();
    let least = (1..40).map(|k| 100 * k).find(|most| passes(&small, *most));
    assert!(passes(&text, least.expect("a limit that serves")));
}

/// A short name is near a constructor only if both begin with a capital.
#[test]
fn short_names_with_a_capital() {
    let with = |con: &str, clause: &str| {
        format!(
            "pub data W : Type 0 where\n  {con}\n  other : W\n\nabbrev pub p : W → W\np other = other\n{clause}\n"
        )
    };
    let rows = [
        (
            "three characters, near two",
            "Fp8 Fp4 : W",
            "p Fp9 = other",
            Some("Fp9"),
        ),
        ("two", "U8 : W", "p U9 = other", Some("U9")),
        ("one", "A : W", "p B = other", None),
        ("used", "Fp8 : W", "p Fp9 = Fp9", None),
        ("far", "Fp8 : W", "p Xs = other", None),
        ("a small constructor", "fp8 : W", "p Fp8 = other", None),
        ("a small variable", "Fp8 : W", "p fp8 = other", None),
    ];
    for (what, con, clause, at) in rows {
        admitted_and_warned(&[(what, Under::All, &with(con, clause), at.as_slice())]);
    }
    // (near no constructor, at a type whose constructors all begin with a capital)
    let colors =
        "pub data C : Type 0 where\n  Red Amber : C\n\nabbrev pub p : C → C\np Red = Amber\n";
    for (last, at) in [
        ("p Yellow = Red\n", &["Yellow"][..]),
        ("p Yellow = Yellow\n", &[]),
        ("p yellow = Red\n", &[]),
        ("p Y = Red\n", &[]),
        ("p Γ' = Red\n", &[]),
    ] {
        admitted_and_warned(&[(last, Under::All, &format!("{colors}{last}"), at)]);
    }
    let fields = "pub data B : Type 0 where\n  Box : ℕ → B\n\nabbrev pub p : B → ℕ\np Other = z0\n";
    admitted_and_warned(&[("no bare constructor", Under::All, fields, &[])]);
    let first = |text: &str| run(&entry(Under::All, text)).decls.remove(1);
    let tie = first(&with("Fp8 Fp4 : W", "p Fp9 = other"));
    assert!(tie.notes[0].1.contains("`Fp9` is near `Fp8`"), "{tie:?}");
    let overlap = first(&with("Fp8 : W", "p Fp9 = other\np Fp8 = other"));
    let said = overlap.errors[0].words();
    assert!(said.contains("for the constructor write `Fp8`"), "{said}");
    let pun = "pub data W : Type 0 where\n  Fp8 : W\n\npub data P : W → Type 0 where\n  c : P Fp8\n\nabbrev pub p : {Fp9 : W} → P Fp9 → W\np {Fp9} y = Fp8\n";
    for text in [pun, &pun.replace("p {Fp9}", "p {Fp9 = Fp9}")] {
        admitted_and_warned(&[("the signature's own name", Under::All, text, &[])]);
    }
}

/// What a later member of a `mutual` block uses is a variable too.
#[test]
fn a_near_spelling_that_a_later_member_uses() {
    let block = |body: &str| {
        format!(
            "mutual\n  pub a : ℕ → ℕ\n  a z0 = z0\n  a (suc n) = b n\n\n  pub b : ℕ → ℕ\n  b z0 = z0\n  b (suc zer0) = {body}\n"
        )
    };
    let warnings = |body| {
        let all = warned(&entry(Under::All, &block(body)));
        all.into_iter().flat_map(|it| it.2).count()
    };
    assert_eq!([warnings("a zer0"), warnings("z0")], [0, 1]);
}

/// A near spelling of a constructor that a bare word can match, by a variable that is not used.
#[test]
fn near_spellings() {
    admitted_and_warned(&[
        (
            "one edit",
            Under::All,
            "abbrev pub p : ℕ → ℕ\np zer0 = z0\n",
            &["zer0"],
        ),
        (
            "another case, under a constructor",
            Under::All,
            "abbrev pub p : ℕ → ℕ\np z0 = z0\np (suc Zero) = z0\n",
            &["Zero"],
        ),
        (
            "near one that has fields",
