// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `report::obligations_text`: what `antt check` prints for the obligations of one declaration (an
//! implicit argument, a level or a `_` that nothing determined), and what a program that hosts antt
//! prints for them too. First on obligations made by hand, then on what real texts leave. With them, the
//! note on a member of a `mutual` block that is withheld for what another member leaves open.

use std::cell::RefCell;

use crate::report::{
    ConstraintKind, ConstraintRef, Edit, Obligation, Origin, OriginKind, Shown, Stuck,
    obligations_text,
};
use crate::session::{CheckOptions, Checked, DeclReport, Status, check_file_with};
use crate::span::{LineMap, Span};

/// An obligation `id` at `span`, with one edit or none (its words, its place, the type of what it
/// asks for) and an equation `id ≟ rhs` for each of `tried`.
fn obligation(
    id: &str,
    span: Span,
    (kind, from, describe): (OriginKind, Option<&str>, &str),
    ty: &str,
    edit: Option<(&str, Span, &str)>,
    tried: &[&str],
) -> Obligation {
    Obligation {
        id: id.into(),
        span,
        origin: Origin {
            kind,
            head: None,
            binder: None,
            from: from.map(str::to_string),
            site: span,
            describe: describe.into(),
        },
        ty: Shown::text(ty),
        constraints: (tried.iter())
            .map(|rhs| {
                ConstraintRef::new(
                    ConstraintKind::Value,
                    id.into(),
                    rhs.to_string(),
                    span,
                    Stuck::FlexFlex,
                )
            })
            .collect(),
        decided_by: (edit.iter())
            .map(|(edit, at, slot)| Edit {
                edit: edit.to_string(),
                at: *at,
                slot_type: Shown::text(*slot),
            })
            .collect(),
        note: None,
    }
}

/// A string for each obligation, in order. The place is asked for once for each, with its own span. The
/// declaration's name is written as a term writes it. Two parts of one argument: the edit is said with
/// the first, and the second points at it and keeps its own `tried:` line.
#[test]
fn a_block_for_each_with_its_own_place_and_an_edit_is_said_once() {
    let edit = Some(("f {R = ▢}", Span::new(10, 11), "Rel"));
    let part =
        |field: &str| format!("the `.{field}` component of the implicit argument {{R}} of `f`");
    let (holds, mono) = (part("holds-prop"), part("mono"));
    let open = [
        obligation(
            "?1",
            Span::new(10, 12),
            (OriginKind::Projected, Some("?0"), &holds),
            "IsProp R",
            edit,
            &["a"],
        ),
        obligation(
            "?2",
            Span::new(20, 22),
            (OriginKind::Projected, Some("?0"), &mono),
            "Mono R",
            edit,
            &["b"],
        ),
        obligation(
            "?3",
            Span::new(30, 31),
            (OriginKind::Placeholder, None, "`_`"),
            "ℕ → ℕ",
            Some(("▢", Span::new(30, 31), "ℕ")),
            &[],
        ),
    ];
    let asked: RefCell<Vec<Span>> = RefCell::new(Vec::new());
    let blocks = obligations_text("--g", &open, |span| {
        asked.borrow_mut().push(span);
        format!("F@{}", span.start)
    });
    assert_eq!(
        blocks,
        [
            "F@10: unsolved ?1 in `«--g»`: the `.holds-prop` component of the implicit argument {R} of `f` was not determined\n  \
             to decide it, write: f {R = ▢} with ▢ : Rel\n  \
             ⊢ ?1 : IsProp R\n  \
             tried: `?1` ≟ `a`: both sides are undetermined\n",
            "F@20: unsolved ?2 in `«--g»`: the `.mono` component of the implicit argument {R} of `f` was not determined\n  \
             decided by the same edit as ?1, above\n  \
             tried: `?2` ≟ `b`: both sides are undetermined\n",
            "F@30: unsolved ?3 in `«--g»`: `_` was not determined\n  \
             to decide it, write: a term of type `ℕ` in place of `_`\n  \
             ⊢ ?3 : ℕ → ℕ  (as a function of the variables in scope there)\n",
        ]
    );
    assert_eq!(
        asked.into_inner(),
        [Span::new(10, 12), Span::new(20, 22), Span::new(30, 31)]
    );
    assert!(obligations_text("--g", &[], |_| unreachable!("no obligation, no place")).is_empty());
}

/// A `_` in a clause that covers two cases is one edit, at two types.
#[test]
fn the_same_edit_at_another_type_says_so() {
    let at = Span::new(30, 31);
    let blank = |id, ty| {
        let origin = (OriginKind::Placeholder, None, "`_`");
        obligation(id, at, origin, ty, Some(("▢", at, ty)), &[])
    };
    let open = [blank("?0", "F b"), blank("?1", "F c"), blank("?2", "F ?3")];
    let told = obligations_text("h", &open, |_| "F".to_string());
    assert!(told[2].ends_with("as ?0, above\n"), "{told:?}");
    assert_eq!(
        told[1],
        "F: unsolved ?1 in `h`: `_` was not determined\n  \
         decided by the same edit as ?0, above; what is written must also have the type `F c`\n"
    );
}

/// Of four or more later parts at one place, all but two share a string, with their `tried:` lines.
#[test]
fn many_parts_of_one_argument_share_a_line() {
    let s = Span::new(0, 1);
    let part = |k: usize| {
        let describe = format!("the `.f{k}` component of `_`");
        let origin = (OriginKind::Projected, Some("?0"), describe.as_str());
        // (from the 30th on at another place; the 7th has a `tried:` line)
        let (at, tried) = (Span::new(k / 30, 40), &["a"][..usize::from(k == 7)]);
        obligation(
            &format!("?{k}"),
            at,
            origin,
            "ℕ",
            Some(("▢", s, "R")),
            tried,
        )
    };
    let blocks = |n: usize| {
        let open = Vec::from_iter((1..=n).map(part));
        obligations_text("g", &open, |at| format!("F@{}", at.start))
    };
    let shared = |which: &str| {
        format!("F@0: unsolved {which} in all: decided by the same edit as ?1, above\n")
    };
    assert_eq!(blocks(4).len(), 4);
    assert_eq!(blocks(5)[3..], [shared("?4, ?5 in `g`, 2")]);
    let tried = "  tried: `?7` ≟ `a`: both sides are undetermined\n";
    assert_eq!(blocks(31)[3], shared("?4, …, ?29 in `g`, 26") + tried);
    assert_eq!(blocks(31).len(), 6);
}

/// The same words at ANOTHER place are another edit, and so are the same words under another note.
#[test]
fn the_same_words_elsewhere_or_under_another_note_are_another_edit() {
    let level = |id: &str, at: usize, note: &str| {
        let mut o = obligation(
            id,
            Span::new(at, at + 1),
            (OriginKind::Level, None, "the level argument {ℓ} of `f`"),
            "Level",
            Some(("f { ▢ }", Span::new(at, at + 1), "Level")),
            &[],
        );
        o.note = Some(note.into());
        o
    };
    let open = [
        level("?ℓ0", 5, "n"),
        level("?ℓ1", 9, "n"),
        level("?ℓ2", 5, "m"),
        level("?ℓ3", 5, "n"),
    ];
    let second_lines: Vec<String> = obligations_text("g", &open, |_| "F".into())
        .iter()
        .map(|b| b.lines().nth(1).expect("a second line").to_string())
        .collect();
    assert_eq!(
        second_lines,
        [
            "  to decide it, write: f { ▢ } with ▢ : Level",
            "  to decide it, write: f { ▢ } with ▢ : Level",
            "  to decide it, write: f { ▢ } with ▢ : Level",
            "  decided by the same edit as ?ℓ0, above",
        ]
    );
}

/// Where what another obligation's edit asks for has this one for its type, or for the level of its
/// universe, a line says that the other edit may decide both, above or below. Not where this one
/// stands deeper in that type, and `Type ?ℓ10` is not the universe at `?ℓ1`.
#[test]
fn an_edit_that_asks_for_something_of_this_type_is_pointed_at() {
    let s = Span::new(0, 1);
    let implicit = |id: &str, binder: &str, slot: &str| {
        let describe = format!("the implicit argument {{{binder}}} of `f`");
        let edit = format!("f {{{binder} = ▢}}");
        obligation(
            id,
            s,
            (OriginKind::Implicit, None, &describe),
            slot,
            Some((&edit, s, slot)),
            &[],
        )
    };
    let level = |id: &str| {
        obligation(
            id,
            s,
            (OriginKind::Level, None, "the level argument {ℓ} of `f`"),
            "Level",
            // (each its own edit, so that none is a repeat)
            Some((&format!("f {{ ▢ }} {id}"), s, "Level")),
            &[],
        )
    };
    let open = [
        implicit("?2", "A", "Type ?ℓ10"),
        implicit("?3", "a", "?2"),
        implicit("?5", "k", "ℕ"),
        implicit("?6", "H", "F (dbl ?5)"),
        level("?ℓ1"),
        level("?ℓ10"),
    ];
    let blocks = obligations_text("g", &open, |_| "F".into());
    let hints: Vec<Option<&str>> = (blocks.iter())
        .map(|b| b.lines().find(|l| l.starts_with("  try ")))
        .collect();
    assert_eq!(
        hints,
        [
            Some(
                "  try the edit for ?3, below, first: what it asks for has the type `?2`, so what is written there may decide this too"
            ),
            None,
            None,
            None,
            None,
            Some(
                "  try the edit for ?2, above, first: what it asks for has the type `Type ?ℓ10`, so what is written there may decide this too"
            ),
        ]
    );
    // (it stands before the obligation's own edit)
    let lines: Vec<&str> = blocks[5].lines().collect();
    assert!(
        lines[1].starts_with("  try the edit for ?2, above, first: "),
        "{}",
        blocks[5]
    );
    assert_eq!(
        lines[2], "  to decide it, write: f { ▢ } ?ℓ10 with ▢ : Level",
        "{}",
        blocks[5]
    );
}

/// A description that ends in a clause set off by a comma closes it with one before the verb.
#[test]
fn the_clause_of_a_term_that_waits_is_closed_by_a_comma() {
    let first_line = |describe: &str| {
        let o = obligation(
            "?4",
            Span::new(0, 1),
            (OriginKind::Placeholder, None, describe),
            "ℕ",
            None,
            &[],
        );
        let blocks = obligations_text("t", &[o], |_| "F".into());
        blocks[0].lines().next().expect("a line").to_string()
    };
    assert_eq!(
        crate::report::NOT_CONFIRMED,
        ", whose type antt has not confirmed"
    );
    assert_eq!(
        first_line("the term `x`, whose type antt has not confirmed"),
        "F: unsolved ?4 in `t`: the term `x`, whose type antt has not confirmed, was not determined"
    );
    assert_eq!(
        first_line("a term whose type antt has not confirmed"),
        "F: unsolved ?4 in `t`: a term whose type antt has not confirmed was not determined"
    );
}

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixr 5 ◌∷◌
data List {ℓ} (A : Type ℓ) : Type ℓ where
  [] : List A
  ◌∷◌ : A → List A → List A

length {ℓ} : {A : Type ℓ} → List A → ℕ
length [] = zero
length (a ∷ l) = suc (length l)

";

fn check(text: &str, allow_holes: bool) -> (String, Checked) {
    let src = format!("{PRE}{text}");
    let checked = {
        let src = src.clone();
        antt_terms::with_large_stack(move |stack| {
            check_file_with(
                &src,
                CheckOptions {
                    allow_holes,
                    ..CheckOptions::on(stack)
                },
            )
        })
    };
    (src, checked)
}

fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
    (c.decls.iter())
        .find(|d| d.name == name)
