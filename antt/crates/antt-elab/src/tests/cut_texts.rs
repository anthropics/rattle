// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A text that is cut at the display's cap is printed in full, operators prefix, only in the LEAF in which it is cut. The leaves before it are shown whole,
//! and read as they would in the whole text (`antt_text::show`, `Leaves`).

use crate::session::{CheckOptions, Checked, DeclReport, MemoryModules, check_with};

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + m = m
suc n + m = suc (n + m)

data L (A : Type 0) : Type 0 where
  nil : L A
  cons : A → L A → L A

abbrev len : {A : Type 0} → L A → ℕ
len nil = zero
len (cons x xs) = suc (len xs)

abbrev ten : ℕ → ℕ
ten n = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc n)))))))))

abbrev hundred : ℕ → ℕ
hundred n = ten (ten (ten (ten (ten (ten (ten (ten (ten (ten n)))))))))

abbrev Row : ℕ → L ℕ → ℕ → Type 0
Row x s zero = Unit {0}
Row x s (suc n) = (x + len s ≡ x) × Row x s n

abbrev Fun : ℕ → L ℕ → ℕ → Type 0
Fun x s zero = Unit {0}
Fun x s (suc n) = (x + len s ≡ x) → Fun x s n

";

fn check(text: &str) -> Checked {
    let src = format!("{PRE}{text}");
    antt_terms::with_large_stack(move |stack| {
        let options = CheckOptions {
            allow_holes: true,
            ..CheckOptions::on(stack)
        };
        check_with(
            &src,
            "lib.App",
            &mut MemoryModules(Default::default()),
            options,
        )
    })
}

fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
    (c.decls.iter().find(|d| d.name == name))
        .unwrap_or_else(|| panic!("no {name}: {:?}", c.stopped))
}

/// The numeral of `n` hundreds, as a term.
fn hundreds(n: usize) -> String {
    format!("{}zero{}", "(hundred ".repeat(n), ")".repeat(n))
}

/// The normal form of the first goal of `name`.
fn normal(c: &Checked, name: &str) -> String {
    let shown = decl(c, name).goals[0].goal.as_ref().expect("a type");
    shown.normal.clone().expect("a normal form")
}

/// A long tuple type, and a long function type: every component that is shown whole has its operator in its places and its implicit argument left out.
#[test]
fn the_leaves_before_the_cut_read_as_in_the_whole_text() {
    // (800 leaves of some 105 bytes, by a long name: more than a goal's record holds, in few steps)
    let (many, x) = (hundreds(8), "x".repeat(40));
    let c = check(&format!(
        "short : ({x} : ℕ) (s : L ℕ) → Row {x} s (suc (suc zero))
short {x} s = ?

long : ({x} : ℕ) (s : L ℕ) → Row {x} s {many}
long {x} s = ?

arrows : ({x} : ℕ) (s : L ℕ) → Fun {x} s {many}
arrows {x} s = ?
"
    ));
    let leaf = &format!("Path ℕ ({x} + len s) {x}");
    assert_eq!(
        normal(&c, "short"),
        format!("{leaf} × ({leaf} × Unit {{0}})")
    );
    for (name, between) in [("long", " × ("), ("arrows", " → ")] {
        let text = normal(&c, name);
        assert!(text.ends_with(antt_text::print::CUT_MARKER), "{text}");
        assert!(
            text.starts_with(&format!("{leaf}{between}{leaf}{between}{leaf}{between}")),
            "{text}"
        );
        // (at most the one leaf in which the text is cut is written in full)
        let in_full = text.matches("◌+◌").count() + text.matches("{A = ℕ}").count();
        assert!(in_full <= 2, "{in_full}: {text}");
        let whole = text.matches(leaf).count();
        assert!(whole > 500, "{whole}: {text}");
    }
}

/// The leaf in which the text is cut is printed in full: the argument that tells an implicit one may be what the cut took
/// away. The leaf before it is not.
#[test]
fn the_leaf_that_is_cut_is_printed_in_full() {
    // (800 summands of some 93 bytes, by a long name)
    let (many, x) = (hundreds(8), "x".repeat(80));
    let c = check(&format!(
        "abbrev sum : ℕ → L ℕ → ℕ → ℕ
sum x s zero = x
sum x s (suc n) = x + len s + sum x s n

two : ({x} : ℕ) (s : L ℕ) → ({x} + len s ≡ {x}) × (sum {x} s {many} ≡ {x})
two {x} s = ?
"
    ));
    let text = normal(&c, "two");
    assert!(text.ends_with(antt_text::print::CUT_MARKER), "{text}");
    let (first, second) = text.split_once(" × ").expect("two components");
    assert_eq!(first, format!("Path ℕ ({x} + len s) {x}"));
    assert!(
        second.starts_with(&format!("Path ℕ (◌+◌ (◌+◌ {x} (len {{A = ℕ}} s)) ")),
        "{text}"
    );
    assert!(!second.contains(" + "), "{text}");
}

/// A goal's record holds far more of a text than a message quotes, so a type of some kilobytes is whole in it. `antt check` shows it whole too, and it pastes back.
#[test]
fn a_goal_of_some_kilobytes_is_whole() {
    let src = format!(
        "long : (x : ℕ) (s : L ℕ) → Row x s {}\nlong x s = ?\n",
        hundreds(3)
    );
    let c = check(&src);
    let text = normal(&c, "long");
    assert!(
        text.len() > crate::report::SHOWN_CAP && text.len() < crate::report::WHOLE_IN_TEXT,
        "{}",
        text.len()
    );
    assert!(!text.contains('…'), "{text}");
    let g = &decl(&c, "long").goals[0];
    assert!(!g.goal.as_ref().expect("a type").cut);
    assert!(!crate::report::goal_text(g).contains('…'));
    let pasted = check(&format!(
        "{src}\nagain : (x : ℕ) (s : L ℕ) → {text}\nagain = long\n"
    ));
    let d = decl(&pasted, "again");
