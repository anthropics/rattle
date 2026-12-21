


















                "{when}, {s:?}: {words}"
                a: two,
                a: ty(0, 0),
                a: type0,
                b: two,
                b: ty(0, 0),
                b: type0,
                tm: ty(0, 0),
                tm: ty(0, 0),
                tm: type0,
                ty: ty(0, 0),
                ty: ty(1, 1),
                ty: type0,
                ty: type0,
                ty: type0,
                words.contains("Globals::judge: a term of the statement is a SCRATCH handle"),
            "{s:?}: {words}"
            &["u", "u"],
            &["u"],
            &["u"],
            (alias, old, true),
            (old, alias, true),
            (old, other, false),
            (other, alias, false),
            );
            .collect()
            .filter(|r| r.kind == ReadKind::Body)
            .map(|r| g.items().name_of(r.item()).expect("held").to_string())
            a,
            a: d,
            a: l,
            a: s_a,
            a: two,
            assert!(
            assert_eq!(ask(first, l, r).0, equal, "{first:?}");
            b: a,
            b: a,
            b: ascribed_a,
            b: ascribed_two,
            b: r,
            Err(TypeMismatch),
            Err(TypeMismatch),
            Err(TypeMismatch),
            Err(TypeMismatch),
            Err(TypeMismatch),
            let words = panics_saying(|| g.judge(&[], s));
            Ok(true),
            Statement::Equal {
            Statement::Equal {
            Statement::EqualTypes {
            Statement::Holds {
            Statement::Holds {
            Statement::Holds {
            ty: two,
            ty: two,
            ty: two,
            ty: two,
            words.contains("of the session's final table of terms"),
            },
            },
            },
            },
            },
            },
        "a second session with the same handles"
        "afterward"
        "Empty"
        "Empty".into()
        "it goes with the session, not with the variable"
        "Two"
        &[],
        &[],
        &[alias_id, other_id, old_id],
        &[alias_id],
        &[old_id],
        &[other_id, old_id],
        &g,
        (
        (
        (
        (
        (
        (
        (&["u", "u"], first_and_second, Ok(false)),
        (&["u", "v"], first_and_second, Ok(false)),
        (&["u", "v"], in_the_next(1), Ok(true)),
        (&["u"], first_and_second, Err(LevelScope)),
        (&["u"], in_the_next(0), Ok(true)),
        (&["u"], in_the_next(1), Err(LevelScope)),
        (&[][..], in_the_next(0), Err(LevelScope)),
        (j.reads().reads.iter())
        (said.is_some(), cost.steps)
        (Statement::Equal { ty: two, a, b }, Ok(false)),
        (Statement::Equal { ty: two, a, b: a }, Ok(true)),
        (Statement::EqualTypes { a, b: two }, Err(CannotInfer)),
        (Statement::EqualTypes { a: two, b: a }, Err(CannotInfer)),
        (Statement::EqualTypes { a: two, b: two }, Ok(true)),
        (Statement::EqualTypes { a: two, b: type0 }, Ok(false)),
        (Statement::Holds { ty: a, tm: a }, Err(CannotInfer)),
        (Statement::Holds { ty: two, tm: a }, Ok(true)),
        (Statement::Holds { ty: type0, tm: two }, Ok(true)),
        ),
        ),
        ),
        ),
        ),
        ),
        );
        ] {
        a: point(ts, data, 0, &[]),
        a: ty(0, 0),
        answer(&g, &[], Statement::Holds { ty: two, tm: a }),
        assert!(
        assert_eq!(answer(&g, &[], s), expected, "{s:?}");
        assert_eq!(answer(&g, levels, s), expected, "{s:?} under {levels:?}");
        assert_eq!(j.clone().statement(), s);
        assert_eq!(j.statement(), s);
        assert_eq!(names, ["u", "v"]);
        b: point(ts, data, 1, &[]),
        b: ty(1, 0),
        for (l, r, equal) in [
        for s in with_one {
        g.terms().add(Tm::The(two, a)),
        g.terms().add(Tm::The(type0, two)),
        j.is_of(&g1) && !j.is_of(&g2),
        j.is_of(&g2) && !j.is_of(&g1),
        j.is_of(&judged(Globals::on(antt_terms::StackBudget::UNLIMITED)))
        judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
        judged(Globals::on(antt_terms::StackBudget::UNLIMITED)),
        larger.terms().add(Tm::InS(t))
        let j = yes(&g, &["u", "v"], s);
        let mut cost = TaskCost::default();
        let names: Vec<&str> = j.level_params().iter().map(|n| &**n).collect();
        let s = Statement::Equal {
        let said = g.judge_with(&mut cost, first, &[], s).expect("well typed");
        let words = panics_saying(|| g.judge(&[], s));
        name.into()
        Ok(true),
        Printer::of(&g, antt_terms::StackBudget::UNLIMITED).term(&[], two),
        Printer::of(&g, antt_terms::StackBudget::UNLIMITED).term(&[], two),
        return "(no panic)".to_string();
        Statement::Equal {
        Statement::Equal {
        Statement::Equal {
        Statement::Equal { ty: s_two, a, b: a },
        Statement::Equal { ty: two, a, b: far },
        Statement::Equal { ty: two, a, b: s_a },
        Statement::EqualTypes {
        Statement::EqualTypes { a: s_two, b: two },
        Statement::EqualTypes { a: two, b: far },
        Statement::EqualTypes { a: two, b: s_two },
        Statement::Holds { ty: far, tm: a },
        Statement::Holds { ty: s_two, tm: a },
        Statement::Holds { ty: two, tm: a },
        Statement::Holds { ty: two, tm: far },
        Statement::Holds { ty: two, tm: s_a },
        tm: ty(param, 0),
        two: sort(ts, data, &[], &[]),
        ty: ty(param, 1),
        type0: universe(ts, zero()),
        }
        }
        },
        },
        },
        },
        };
    (d, g.terms().add(Tm::Def(d, levels(g.terms(), &[]))))
    );
    );
    );
    );
    );
    );
    );
    );
    // (the `Judged` holds a share of its session's identity, so that is not given out again)
    // (two handles for each side, so that a statement with its sides swapped is another)
    // the list is its own task's: the next question, asked with none, costs what it cost before
    ] {
    ] {
    ] {
    ] {
    ];
    ];
    a: TmId,
    assert!(
    assert!(
    assert!(!elsewhere.join().expect("the thread"));
    assert!((0..100).all(|_| !j.is_of(&judged(Globals::on(antt_terms::StackBudget::UNLIMITED)))));
    assert!(bodies(&beside).is_empty());
    assert!(j.is_of(&g) && g.trust_report().is_clean_under::<Decides>() && j.statement() == asked);
    assert!(plain.1 < ask(&[old_id], old, alias).1);
    assert!(s_two.is_scratch() && s_a.is_scratch() && !two.is_scratch() && !a.is_scratch());
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(ask(&[], old, alias), ask(&[alias_id], old, alias));
    assert_eq!(ask(&[], old, alias), plain);
    assert_eq!(bodies(&through), ["d"]);
    b: TmId,
    Cast {
    crosses_threads(&j);
    drop((g1, g2));
    drop(region);
    fn crosses_threads<T: Send + Sync + Clone + 'static>(_: &T) {}
    for (levels, s, expected) in [
    for (s, expected) in [
    for first in lists {
    for s in [
    for s in [
    g.judge(levels, s).expect("accepted").expect("a yes")
    g.judge(levels, s).map(|j| j.is_some()).map_err(|e| e.kind)
    if name == "Two" {
    let (_, Cast { two, a, .. }) = (cast(&mut g1), cast(&mut g2));
    let (_, d) = defined(&mut g, "d", two, a);
    let (alias_id, alias) = defined(&mut g, "alias", two, old);
    let (ascribed_a, ascribed_two) = (
    let (mut g1, mut g2) = (
    let (old_id, old) = defined(&mut g, "old", two, a);
    let (other_id, other) = defined(&mut g, "other", two, b);
    let (s_two, s_a) = (ts.add(Tm::The(type0, two)), ts.add(Tm::The(two, a)));
    let ask = |first: &[DefId], l: TmId, r: TmId| {
    let asked = Statement::Holds { ty: two, tm: a };
    let beside = yes(&g, &[], Statement::Equal { ty: two, a, b: a });
    let bodies = |j: &Judged| -> Vec<String> {
    let Cast { two, a, .. } = cast(&mut g);
    let Cast { two, a, .. } = cast(&mut g);
    let Cast { two, a, .. } = cast(&mut g);
    let Cast { two, a, b, .. } = cast(&mut g);
    let Cast { two, a, b, type0 } = cast(&mut g);
    let Cast { two, a, type0, .. } = cast(&mut g);
    let Cast { two, a, type0, .. } = cast(&mut g);
    let d = g.add_definition(name, &[], ty, body).expect("admitted");
    let data = two(g);
    let elsewhere = std::thread::spawn(move || {
    let Err(payload) = catch_unwind(AssertUnwindSafe(f)) else {
    let far = (0..100_000).fold(larger.terms().add(Tm::I0), |t, _| {
    let first_and_second = Statement::EqualTypes {
    let g = g.writing_names(two_as_empty);
    let g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let in_the_next = |param| Statement::Holds {
    let j = yes(&g, &[], asked);
    let j = yes(&g2, &[], Statement::Holds { ty: two, tm: a });
    let larger = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let lists: [&[DefId]; 5] = [
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
    let plain = ask(&[], old, alias);
    let refused = |when: &str| {
    let region = ts.scratch();
    let through = yes(
    let ts = g.terms();
    let ts = g.terms();
    let ts = g.terms();
    let ty = |param: u32, plus: u32| universe(ts, Level::param(LevelParam(param), plus));
    let with_one = [
    let words = payload.downcast_ref::<String>().cloned();
    let words = words.or_else(|| payload.downcast_ref::<&str>().map(|s| (*s).to_string()));
    refused("the region dropped");
    refused("the region open");
    refused("the region sealed");
    region.seal();
    std::mem::swap(&mut g1, &mut g2);
    two: TmId,
    type0: TmId,
    use antt_terms::trace::ReadKind;
    use ErrorKind::{CannotInfer, TypeMismatch};
    use ErrorKind::{LevelScope, TypeMismatch};
    words.unwrap_or_else(|| "(a payload that is no string)".to_string())
    }
    }
    }
    }
    }
    }
    }
    } else {
    });
    });
    };
    };
    };
    };
    };
    };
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
//! `Globals::judge`, `Statement` and `Judged` as a Rust caller outside the crate meets them:
//! precondition is refused. That no other code makes a `Judged` is held by a doctest at the type.
//! the three answers of each statement, what a `Judged` says, and how a broken
/// `name := body : ty`, admitted, and the term that names it.
/// `Ok(true)` for a `Judged`, `Ok(false)` for none, the kind of a refusal.
/// `Two` with its constructors `a` and `b`, and `Type 0`.
/// A `Judged` lists what its task read of admitted items, as an admitted item's trace does: here the body that the comparison looked
/// A handle past the end of the arena, here one of a larger session: the arena's own refusal.
/// A level parameter is in scope by its position among the question's. The names play no part.
/// costs: `alias` is `old` by definition, and looked through first, as the later admitted, it meets `old` by name. It moves no answer.
/// The list that `judge_with` takes says which of two different definitions conversion looks through first. It moves what the comparison
/// The words of the panic in which `f` ends.
/// through. A statement that names no definition reads none.
/// Why the documentation says to compare handles: the caller sets how the session's names are
/// written, also after the yes, and the session, its trust report and the statement stay as they were.
fn a_handle_that_names_nothing_is_refused() {
fn a_judged_is_of_the_session_that_judged_it_and_of_no_other() {
fn a_judged_says_what_its_task_read() {
fn a_judged_says_what_was_asked() {
fn a_scratch_handle_is_refused_in_every_place_of_a_statement() {
fn a_statement_stands_under_the_questions_level_parameters() {
fn answer(g: &Globals, levels: &[&str], s: Statement) -> Result<bool, ErrorKind> {
fn cast(g: &mut Globals) -> Cast {
fn defined(g: &mut Globals, name: &str, ty: TmId, body: TmId) -> (DefId, TmId) {
fn each_statement_has_its_yes_its_refusal_and_an_equality_its_no() {
fn panics_saying<T>(f: impl FnOnce() -> T) -> String {
fn the_list_moves_steps_and_no_answer() {
fn two_as_empty(name: &str) -> std::borrow::Cow<'_, str> {
fn what_is_printed_from_a_statement_is_not_the_kernels_word() {
fn yes(g: &Globals, levels: &[&str], s: Statement) -> Judged {
struct Cast {
use antt_terms::globals::{Judged, Statement, TaskCost};
use antt_terms::level::{Level, LevelParam};
use antt_terms::syntax::{DefId, Tm, TmId};
use antt_terms::{ErrorKind, Globals};
use common::*;
use common::print::Printer;
use crate::common;
use crate::judged::{Decides, judged};
use std::panic::{AssertUnwindSafe, catch_unwind};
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
