// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The one pair in which the normal forms of a refusal's two sides differ (`session/words/unlike.rs`).

use crate::elab::error::{ElabError, Related};
use crate::message::Part;

/// `plus` and `times` are abstract, so a call of either is stuck. `Wide k` unfolds to 512 copies of `P zero` and then `P k`: over 4,096 bytes in
/// which `k` comes last.
const HEAD: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

plus : ℕ → ℕ → ℕ
plus zero m = m
plus (suc n) m = suc (plus n m)

times : ℕ → ℕ → ℕ
times zero m = zero
times (suc n) m = plus m (times n m)

data P : ℕ → Type 0 where
  mk : (n : ℕ) → P n

abbrev D0 : Type 0
D0 = P zero × P zero

abbrev D1 : Type 0
D1 = D0 × D0

abbrev D2 : Type 0
D2 = D1 × D1

abbrev D3 : Type 0
D3 = D2 × D2

abbrev D4 : Type 0
D4 = D3 × D3

abbrev D5 : Type 0
D5 = D4 × D4

abbrev D6 : Type 0
D6 = D5 × D5

abbrev D7 : Type 0
D7 = D6 × D6

abbrev D8 : Type 0
D8 = D7 × D7

abbrev Wide : ℕ → Type 0
Wide k = D8 × P k

abbrev Twice : ℕ → Type 0
Twice k = Wide k × Wide k

abbrev Both : ℕ → ℕ → Type 0
Both j k = Wide j × Wide k

data Q : (ℕ → ℕ) → Type 0 where
  mq : (f : ℕ → ℕ) → Q f

abbrev WQ : (ℕ → ℕ) → ℕ → Type 0
WQ f k = Q f × Wide k

data R : (ℕ × ℕ) → Type 0 where
  mr : (p : ℕ × ℕ) → R p

abbrev WR : (ℕ × ℕ) → ℕ → Type 0
WR p k = R p × Wide k
";

/// The first error of `name` in `HEAD` followed by `text`.
fn refusal(text: &str, name: &str) -> ElabError {
    let (src, name) = (format!("{HEAD}\n{text}"), name.to_string());
    super::with_large_stack(move |_| {
        let checked = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = (checked.decls.iter().find(|d| d.name == name)).expect("declared");
        d.errors.first().expect("refused").clone()
    })
}

/// A pair as an error holds it: its two halves with their labels, and at how many places.
type Held = ([(String, String); 2], u32);

/// The pair that `e` holds as data.
fn pair(e: &ElabError) -> Option<Held> {
    e.related.iter().find_map(|r| match r {
        Related::Unlike { sides, places } => {
            let [one, other] = &**sides;
            let half = |(is, term): &(String, Part)| (is.clone(), term.print().into_text());
            Some(([half(one), half(other)], *places))
        }
        _ => None,
    })
}

/// The same pair as the message's last addition holds it ([`crate::matter::Added::WhatTheyCompute`]): its two halves as they are spelled, the expected side's first, and at how many
/// places. The message is then all data.
fn pair_added(e: &ElabError) -> Option<((String, String), usize)> {
    use crate::matter::{Added, Compared, SideIs, Told};
    let Some(Added::WhatTheyCompute {
        compared: Compared::Types,
        one,
        other,
        told: Told::TheOnePair { places },
    }) = e.message.added().last()
    else {
        return None;
    };
    assert_eq!((&one.is, &other.is), (&SideIs::Expected, &SideIs::Found));
    assert_eq!(e.message.since(), crate::message::Since::Whole);
    let spelled = |term: &crate::matter::ShownTerm| {
        crate::message::antt_syntax::part(&term.part()).to_string()
    };
    Some(((spelled(&one.term), spelled(&other.term)), *places))
}

fn labeled(expected: &str, found: &str) -> [(String, String); 2] {
    [("expected", expected), ("found", found)].map(|(is, t)| (is.to_string(), t.to_string()))
}

/// What the refusal said where the two normal forms are alike for 4,096 bytes, and still says where there is no one pair.
const ALIKE_SO_FAR: &str =
    "computed as far as they go, the first 4096 bytes of the two types are identical: ";

/// The two normal forms are alike for more than 4,096 bytes, and differ in one pair.
#[test]
fn a_place_past_the_end_of_the_printed_text_is_shown() {
    let e = refusal(
        "w : (n : ℕ) → Wide n → Wide (plus n zero)\nw n x = x\n",
        "w",
    );
    let said = e.words();
    assert!(
        said.starts_with("computed as far as they go, the two types differ only where one has `plus n 0` (expected) and the other has `n` (found): expected type `Wide (plus n 0)`, but this has type `Wide n`"),
        "{said}"
    );
    assert_eq!(pair(&e), Some((labeled("plus n 0", "n"), 1)));
    let halves = ("plus n 0".to_string(), "n".to_string());
    assert_eq!(pair_added(&e), Some((halves, 1)));
    // (the two halves are terms, which a front end spells in its own syntax; the words around them hold no syntax)
    let [
        Part::Words(_),
        Part::Term(_),
        Part::Words(_),
        Part::Term(_),
        Part::Words(_),
        Part::Words(end),
        ..,
    ] = e.message.found()
    else {
        panic!("{:?}", e.message.found().iter().take(7).collect::<Vec<_>>())
    };
    assert_eq!(&**end, ": ");
    // (and the summary is still the refusal's own sentence)
    assert!(crate::report::summary(&said).starts_with("expected type `Wide (plus n 0)`"));
}

/// The refusal of a comparison that waits for `k`: `found`, a type over `n`, against `F k n`, which then computes to `expected`.
fn waited(found: &str, expected: &str) -> ElabError {
    let text = format!(
        "abbrev F : ℕ → ℕ → Type 0\nF zero n = {expected}\nF (suc k) n = ℕ\n\nabbrev G : ℕ → Type 0\nG n = D8 × P (suc n) × ℕ\n\n\
         late : (n k : ℕ) → F k n → P k → ℕ\nlate n k x p = zero\n\nw : (n : ℕ) → ({found}) → ℕ\nw n x = late n _ x (mk zero)\n"
    );
    refusal(&text, "w")
}

/// Two sides that differ in two ways past what a message quotes are printed further. Of one that is written out, the part that has waited is told.
#[test]
fn the_sides_of_a_comparison_that_waited_are_read_further() {
    let written_out = (0..9).fold("P zero".to_string(), |d, _| format!("({d} × {d})"));
    let (one, other) = ("`P (suc n) × ℕ`", "`P n × P 0`");
    let e = waited("G n", "D8 × P n × P zero");
    assert_eq!(pair(&e), None, "PREMISE");
    let told = format!(
        "computed as far as they go, the two sides differ only where one has {other} (left) and the other has {one} (right): `"
    );
    assert!(e.words().contains(&told), "{}", e.words());
    let e = waited(
        &format!("{written_out} × P (suc n) × ℕ"),
        "D8 × P n × P zero",
    );
    assert!(
        e.words().starts_with("`P n` ≟ `P (suc n)`"),
        "{}",
        e.words()
    );
}

/// Two names of one bound variable differ in length, so the two prints are cut at unlike places. A cut is no difference.
#[test]
fn a_cut_behind_a_longer_name_is_no_difference() {
    let past_the_last_cut =
        "(D8 × D8 × D8 × D8) × (D8 × D8 × D8 × D8) × (D8 × D8 × D8 × D8) × (D8 × D8 × D8 × D8)";
    let e = waited(
        &format!("((y : ℕ) → P y) × ({past_the_last_cut}) × P (suc n) × ℕ"),
        &format!("((a-longer-name : ℕ) → P a-longer-name) × ({past_the_last_cut}) × P n × P zero"),
    );
    let said = e.words();
    assert!(
        said.contains("computed as far as they go, the first 65536 bytes of the two sides are identical apart from the names of bound variables"),
        "{said}"
    );
}

/// One pair at several places is said once, with how often.
#[test]
fn one_pair_at_two_places_is_one_pair() {
    let e = refusal(
        "t : (n : ℕ) → Twice n → Twice (plus n zero)\nt n x = x\n",
        "t",
    );
    assert!(
        (e.words()).starts_with("computed as far as they go, the two types differ only where one has `plus n 0` (expected) and the other has `n` (found), in 2 places: "),
        "{}",
        e.words()
    );
    assert_eq!(pair(&e), Some((labeled("plus n 0", "n"), 2)));
    let halves = ("plus n 0".to_string(), "n".to_string());
    assert_eq!(pair_added(&e), Some((halves, 2)));
}

/// Two sides that look unlike in two ways have no one pair: either might be the harmless one. Nothing is pointed at, in words or in data.
#[test]
fn two_different_pairs_are_not_told() {
    let e = refusal(
        "b : (n : ℕ) → Both n n → Both (plus n zero) (times n zero)\nb n x = x\n",
        "b",
    );
    assert!(e.words().starts_with(ALIKE_SO_FAR), "{}", e.words());
    assert_eq!(pair(&e), None);
}

/// antt holds a function equal to its η-expansion, and the walk does not know that. With a real difference after it, such a place makes two ways
/// of looking unlike, so nothing is pointed at. The tuple of a pair's projections is printed as the pair if the other side has the pair there, so the real difference is told.
#[test]
fn a_harmless_difference_is_never_pointed_at() {
    let ef = "ef : (g : ℕ → ℕ) (n : ℕ) → WQ g n → WQ (λ x. g x) (plus n zero)\nef g n x = x\n";
    let e = refusal(ef, "ef");
    assert_eq!(pair(&e), None, "{}", e.words());
    assert!(!e.words().contains("differ only where"), "{}", e.words());
    let er = "er : (p : ℕ × ℕ) (n : ℕ) → WR p n → WR (p.0 , p.1) (plus n zero)\ner p n x = x\n";
    let e = refusal(er, "er");
    assert_eq!(pair(&e), Some((labeled("plus n 0", "n"), 1)));
    // (alone, such a place is no difference, and the text is accepted)
    let src =
        format!("{HEAD}\nok : (g : ℕ → ℕ) (n : ℕ) → WQ g n → WQ (λ x. g x) n\nok g n x = x\n");
    super::with_large_stack(move |_| {
        let checked = crate::session::check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = (checked.decls.iter().find(|d| d.name == "ok")).expect("declared");
        assert!(d.errors.is_empty(), "{:?}", d.errors);
    });
}

/// An abstract definition stays folded in the normal forms, as it was where the two sides were compared: `wrap x` is `same x` inside, and
/// `wrap` is not `same` here.
#[test]
fn what_is_abstract_at_the_refusal_is_abstract_in_the_pair() {
    let e = refusal(
        "same : ℕ → ℕ\nsame x = x\n\nwrap : ℕ → ℕ\nwrap x = same x\n\nab : (n : ℕ) → WQ same n → WQ wrap n\nab n x = x\n",
        "ab",
    );
    assert_eq!(
        pair(&e),
        Some((labeled("wrap", "same"), 1)),
        "{}",
        e.words()
    );
}

/// A closed numeral is printed as one thing, and is not taken apart.
#[test]
fn a_numeral_is_one_thing() {
    let e = refusal(
        "k : Wide (suc (suc (suc zero))) → Wide (suc (suc zero))\nk x = x\n",
        "k",
    );
    assert_eq!(pair(&e), Some((labeled("2", "3"), 1)), "{}", e.words());
    let e = refusal(
        "o : (n : ℕ) → Wide (suc (suc (suc zero))) → Wide (suc (suc n))\no n x = x\n",
        "o",
    );
    assert_eq!(
        pair(&e),
        Some((labeled("suc (suc n)", "3"), 1)),
        "{}",
        e.words()
    );
    // (under as many successors on both sides, what stands under them)
    let e = refusal(
        "s : (n : ℕ) → Wide (suc (suc n)) → Wide (suc (suc (plus n zero)))\ns n x = x\n",
        "s",
    );
    assert_eq!(
        pair(&e),
        Some((labeled("plus n 0", "n"), 1)),
        "{}",
        e.words()
    );
}

/// The two other rules that make a pair larger than the first unlike nodes, so that it reads as what was written.
#[test]
