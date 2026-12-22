

























                .collect::<Vec<_>>()
                .map(str::to_string)
            !whole,
            " bytes are shown; `host show` has all of it]\n    (computed from: Row x s ("
            "A hole further in shows more; `host show` has the stated and the computed type"
            "lib.App",
            "{lines:#?}"
            "{text}"
            && !shown.contains('…'),
            &mut MemoryModules(Default::default()),
            &src,
            ..CheckOptions::on(stack)
            allow_holes: true,
            lines[0].ends_with(" bytes are shown; `antt report` has all of it]"),
            options,
            text.split_whitespace()
            text.starts_with(&format!("{leaf}{between}{leaf}{between}{leaf}{between}")),
        "abbrev sum : ℕ → L ℕ → ℕ → ℕ
        "held : ({arrows}) → ℕ\nheld f = ?\n\nbad : ({arrows}) → ℕ\nbad f = f\n"
        "long : (x : ℕ) (s : L ℕ) → Row x s {}\nlong x s = ?\n",
        "long : (x : ℕ) (s : L ℕ) → Row x s {}\nlong x s = ?\n",
        "long : (x : ℕ) (s : L ℕ) → Row x s {}\nlong x s = ?\n",
        "longer : (x : ℕ) (s : L ℕ) → Row x s {}\nlonger x s = ?\n",
        "short : ({x} : ℕ) (s : L ℕ) → Row {x} s (suc (suc zero))
        "some : ({}) → ℕ\nsome f = ?\n\nmany : ({}) → ℕ\nmany f = ?\n",
        "{shown}"
        "{shown}"
        "{shown}"
        "{shown}"
        "{shown}"
        "{src}\nagain : (x : ℕ) (s : L ℕ) → {text}\nagain = long\n"
        "{text}"
        "{}",
        "{}",
        "{}",
        "{}",
        "…[cut: the first 4096 of {} bytes are shown; `antt report` has all of it]",
        )
        ) && !shown.contains("antt report"),
        ),
        );
        );
        ..little
        ..own
        ..own
        ..own
        ..TextRoom::default()
        .as_ref()
        .expect("a type");
        .ty
        .unwrap_or_else(|| panic!("no {name}: {:?}", c.stopped))
        // (at most the one leaf in which the text is cut is written in full)
        // (whole, it is filled over lines: the same words)
        arrows(1_000),
        arrows(2_500)
        assert!(
        assert!(in_full <= 2, "{in_full}: {text}");
        assert!(text.ends_with(antt_text::print::CUT_MARKER), "{text}");
        assert!(whole > 500, "{whole}: {text}");
        assert_eq!(
        assert_eq!((ty.glued.as_str(), ty.cut), (arrows(n).as_str(), false));
        assert_eq!(all, whole, "{lines:#?}");
        assert_eq!(lines.len() > 1, whole, "{lines:#?}");
        check_with(
        computed.ends_with(antt_text::print::CUT_MARKER),
        computed.len()
        elsewhere: None,
        elsewhere: Some("`host show`"),
        format!("{leaf} × ({leaf} × Unit {{0}})")
        hundreds(10)
        hundreds(10)
        hundreds(3)
        hundreds(40)
        let all = words(&lines.join(" ")) == words(&format!("f : {}", arrows(n)));
        let g = &decl(&c, name).goals[0];
        let in_full = text.matches("◌+◌").count() + text.matches("{A = ℕ}").count();
        let lines = crate::report::context_lines(g);
        let options = CheckOptions {
        let text = normal(&c, name);
        let ty = g.context[0].ty.as_ref().expect("a type");
        let whole = text.matches(leaf).count();
        let words = |text: &str| {
        normal(&c, "short"),
        said.len()
        said.len() < crate::report::SHOWN_CAP + 200,
        second.starts_with(&format!("Path ℕ (◌+◌ (◌+◌ {x} (len {{A = ℕ}} s)) ")),
        shown.contains(
        shown.contains(
        shown.contains(" bytes are shown]\n") && !shown.contains("host show"),
        shown.contains(&format!("  ⊢ {computed}\n    (computed from: Row x s ("))
        shown.len() <= crate::report::WHOLE_IN_TEXT + 1_000 && shown.contains("`antt report` has"),
        text.len()
        text.len()
        text.len()
        text.len() > crate::report::SHOWN_CAP && text.len() < crate::report::WHOLE_IN_TEXT,
        text.len() > crate::report::WHOLE_IN_TEXT && text.len() < crate::report::GOAL_PRINT_CAP,
        whole: computed.len() - 1,
        whole: GOAL_CAP,
        whole: SHOWN_CAP,
        };
        };
    (c.decls.iter().find(|d| d.name == name))
    ));
    ));
    ));
    ));
    ));
    ));
    ));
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
    );
    );
    );
    // (800 leaves of some 105 bytes, by a long name: more than a goal's record holds, in few steps)
    // (800 summands of some 93 bytes, by a long name)
    // (a display that is longer than a text may be gives way to the two forms, a line each: the computed form first, cut, and the stated type under it, whole if the room holds it)
    // (a form that the record itself cuts is no whole line, whatever the room: the display stays)
    // (all that the record holds: a display that leaves something out gives way to the computed form on one line, whole)
    // (in a larger room that does not hold that form whole, the display stays)
    // (the display of 400 lines leaves something out, and says where more is)
    // (What the check shows of this goal is its display by shape, as far as the room's lines go. That says where the whole is, too.)
    antt_terms::with_large_stack(move |stack| {
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(
    assert!(!crate::report::goal_text(g).contains('…'));
    assert!(!g.goal.as_ref().expect("a type").cut);
    assert!(!second.contains(" + "), "{text}");
    assert!(!text.contains('…'), "{text}");
    assert!(!text.contains('…'), "{text}");
    assert!(!ty.cut && ty.glued.len() > crate::report::SHOWN_CAP);
    assert!(between.whole > crate::report::WHOLE_IN_TEXT);
    assert!(forms.ends_with(&format!("{note})")), "{forms}");
    assert!(goal_text_in(g, &all).contains("A hole further in shows more"));
    assert!(goal_text_in(g, &between).contains("A hole further in shows more"));
    assert!(said.contains(antt_text::print::CUT_MARKER), "{said}");
    assert!(shown.len() < 2 * SHOWN_CAP + 1_000, "{}", shown.len());
    assert!(text.ends_with(antt_text::print::CUT_MARKER), "{text}");
    assert_eq!(
    assert_eq!(d.status, crate::session::Status::Admitted, "{:?}", d.errors);
    assert_eq!(first, format!("Path ℕ ({x} + len s) {x}"));
    assert_eq!(goal_text_in(g, &TextRoom::default()), goal_text(g));
    for (name, between) in [("long", " × ("), ("arrows", " → ")] {
    for (name, n, whole) in [("some", 1_000, true), ("many", 2_500, false)] {
    format!("{}zero{}", "(hundred ".repeat(n), ")".repeat(n))
    let (first, second) = text.split_once(" × ").expect("two components");
    let (many, x) = (hundreds(8), "x".repeat(40));
    let (many, x) = (hundreds(8), "x".repeat(80));
    let all = TextRoom {
    let arrows = "ℕ → ".repeat(1_000) + "ℕ";
    let arrows = |n: usize| "ℕ → ".repeat(n) + "ℕ";
    let between = TextRoom {
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&format!(
    let c = check(&src);
    let computed = g.computed.as_deref().expect("a computed form");
    let computed = g.computed.as_deref().expect("a computed form");
    let d = decl(&pasted, "again");
    let forms = crate::report::shown_text(g.goal.as_ref().expect("a type"));
    let g = &decl(&c, "long").goals[0];
    let g = &decl(&c, "long").goals[0];
    let g = &decl(&c, "long").goals[0];
    let g = &decl(&c, "longer").goals[0];
    let leaf = &format!("Path ℕ ({x} + len s) {x}");
    let little = TextRoom {
    let note = format!(
    let own = TextRoom {
    let pasted = check(&format!(
    let said = decl(&c, "bad").errors[0].message.to_string();
    let shown = crate::report::goal_text(g);
    let shown = decl(c, name).goals[0].goal.as_ref().expect("a type");
    let shown = goal_text_in(g, &all);
    let shown = goal_text_in(g, &little);
    let shown = goal_text_in(g, &own);
    let shown = goal_text_in(g, &silent);
    let silent = TextRoom {
    let src = format!(
    let src = format!("{PRE}{text}");
    let text = normal(&c, "long");
    let text = normal(&c, "long");
    let text = normal(&c, "two");
    let ty = decl(&c, "held").goals[0].context[0]
    shown.normal.clone().expect("a normal form")
    use crate::report::{GOAL_CAP, SHOWN_CAP, TextRoom, goal_text, goal_text_in};
    }
    }
    })
    };
    };
    };
    };
    };
  cons : A → L A → L A
  nil : L A
  suc : ℕ → ℕ
  zero : ℕ
"
"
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
//! A text that is cut at the display's cap is printed in full, operators prefix, only in the LEAF in which it is cut. The leaves before it are shown whole,
//! and read as they would in the whole text (`antt_text::show`, `Leaves`).
/// A goal's record holds far more of a text than a message quotes, so a type of some kilobytes is whole in it. `antt check` shows it whole too, and it pastes back.
/// A host chooses how much is shown, and what the reader is pointed to. Its words stand in the cut line and under a display that leaves something out; with none, both
/// A line of the context is a text of the record like the type: whole in the record, and in the check's text whole or short.
/// A long tuple type, and a long function type: every component that is shown whole has its operator in its places and its implicit argument left out.
/// A message quotes no more of a term than it did: a type that a goal's record holds whole is cut in a refusal.
/// A text that is too long for `antt check` to show whole is whole in the record all the same. The check shows how it begins, how long it is and where the whole is.
/// away. The leaf before it is not.
/// lines end before them.
/// The leaf in which the text is cut is printed in full: the argument that tells an implicit one may be what the cut took
/// The normal form of the first goal of `name`.
/// The numeral of `n` hundreds, as a term.
abbrev Fun : ℕ → L ℕ → ℕ → Type 0
abbrev hundred : ℕ → ℕ
abbrev len : {A : Type 0} → L A → ℕ
abbrev Row : ℕ → L ℕ → ℕ → Type 0
abbrev ten : ℕ → ℕ
abbrev ◌+◌ : ℕ → ℕ → ℕ
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
arrows : ({x} : ℕ) (s : L ℕ) → Fun {x} s {many}
arrows {x} s = ?
const PRE: &str = "\
data L (A : Type 0) : Type 0 where
data ℕ : Type 0 where
fn a_goal_of_some_kilobytes_is_whole() {
fn a_goal_too_long_to_show_is_whole_in_the_record() {
fn a_host_chooses_how_much_of_a_goal_is_shown() {
fn a_long_line_of_the_context_is_shown_whole_or_short() {
fn a_message_still_stops_where_it_did() {
fn check(text: &str) -> Checked {
fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
fn hundreds(n: usize) -> String {
fn normal(c: &Checked, name: &str) -> String {
fn the_leaf_that_is_cut_is_printed_in_full() {
fn the_leaves_before_the_cut_read_as_in_the_whole_text() {
Fun x s (suc n) = (x + len s ≡ x) → Fun x s n
Fun x s zero = Unit {0}
hundred n = ten (ten (ten (ten (ten (ten (ten (ten (ten (ten n)))))))))
infix 4 ◌≡◌
infixl 6 ◌+◌
len (cons x xs) = suc (len xs)
len nil = zero
long : ({x} : ℕ) (s : L ℕ) → Row {x} s {many}
long {x} s = ?
Row x s (suc n) = (x + len s ≡ x) × Row x s n
Row x s zero = Unit {0}
short {x} s = ?
suc n + m = suc (n + m)
sum x s (suc n) = x + len s + sum x s n
sum x s zero = x
ten n = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc n)))))))))
two : ({x} : ℕ) (s : L ℕ) → ({x} + len s ≡ {x}) × (sum {x} s {many} ≡ {x})
two {x} s = ?
use crate::session::{CheckOptions, Checked, DeclReport, MemoryModules, check_with};
zero + m = m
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
