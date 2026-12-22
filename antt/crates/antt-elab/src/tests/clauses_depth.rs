














            assert_eq!(a == b, i == j, "{a:?} and {b:?}");
            cands: Vec::new(),
            cands: Vec::new(),
            explicit: vec![a],
            explicit: Vec::new(),
            named: vec![(braces(TokIx(0)), a)],
            named: Vec::new(),
            Pat::Con { .. } => "c".to_string(),
            Pat::Tuple(_) | Pat::Record(..) => ",".to_string(),
            Pat::Var(t) | Pat::Anon(t) | Pat::Hyp(t, _) => t.0.to_string(),
         (ArgLabel { tok: TokIx(9), instance: false }, Blank)] }"
         named: [(ArgLabel { tok: TokIx(8), instance: false }, Other), \
        "Con { cands: [GlobalId(1)], explicit: [Binder(TokIx(3), 0), Tuple([Blank, Other], None)], \
        .collect();
        .map(|p| match p {
        0 => ArgSpelling::Tuple(vec![a], None),
        0 => con_pat(vec![p]),
        1 => ArgSpelling::Con {
        1,
        _ => ArgSpelling::Con {
        _ => Pat::Tuple(vec![p]),
        assert!(a != deep_spelling(DEEP, ArgSpelling::Other));
        assert!(a == deep_spelling(DEEP, ArgSpelling::Blank));
        assert_eq!(binders, [TokIx(1), TokIx(2)]);
        assert_eq!(format!("{a:?}").matches("Tuple(").count(), DEEP.div_ceil(3));
        Binder(TokIx(0), 0),
        Binder(TokIx(0), 1),
        Binder(TokIx(1), 0),
        binders_of(&deep_pat(DEEP, Pat::Hyp(TokIx(1), TokIx(2))), &mut binders);
        Blank,
        cands: vec![GlobalId(cand)],
        con(0, vec![], vec![(8, Blank), (8, Blank)]),
        con(0, vec![], vec![(8, Blank)]),
        con(0, vec![], vec![(8, Other)]),
        con(0, vec![], vec![(9, Blank)]),
        con(0, vec![], vec![]),
        con(0, vec![Blank, Blank], vec![]),
        con(0, vec![Blank], vec![]),
        con(0, vec![Other], vec![]),
        con(1, vec![], vec![]),
        con: PatHead::Con(vec![GlobalId(0)]),
        con_pat(vec![]),
        explicit,
        for (j, b) in all.iter().enumerate() {
        format!("{a:?}"),
        instance: false,
        let a = deep_spelling(DEEP, ArgSpelling::Blank);
        let mut binders = Vec::new();
        named: (named.into_iter().map(|(x, a)| (braces(TokIx(x)), a))).collect(),
        Other,
        Pat::Hyp(TokIx(4), TokIx(5)),
        Pat::Tuple(vec![v(0), con_pat(vec![Pat::Anon(TokIx(1)), v(2)]), v(3)]),
        pats.insert(1, ArgPat::Named(braces(TokIx(9)), v(6)));
        pats: pats.into_iter().map(ArgPat::Explicit).collect(),
        span: Span { start: 0, end: 1 },
        tok,
        Tuple(vec![], None),
        Tuple(vec![Blank, Blank], None),
        Tuple(vec![Blank], None),
        Tuple(vec![Blank], Some(vec![TokIx(0)])),
        Tuple(vec![Blank], Some(vec![TokIx(1)])),
        Tuple(vec![Other], None),
        vec![(8, Other), (9, Blank)],
        vec![Binder(TokIx(3), 0), Tuple(vec![Blank, Other], None)],
        }
        })
        },
        },
    (0..deep).fold(leaf, |a, k| match k % 3 {
    (0..deep).fold(leaf, |p, k| match k % 2 {
    );
    );
    ]);
    ]);
    ArgLabel {
    assert_eq!(
    assert_eq!(binders, [0, 1, 2, 3, 6, 4, 5].map(TokIx));
    assert_eq!(seen, ["c", ",", "0", "c", "1", "2", "3", "6", "c", "4"]);
    binders_of(&p, &mut binders);
    bytes: usize,
    each_differs(&[
    f: impl FnOnce() -> T + Send + 'static,
    for (i, a) in all.iter().enumerate() {
    if let Pat::Con { pats, .. } = &mut p {
    let a = con(
    let con = |cand, explicit, named: Vec<(u32, ArgSpelling)>| ArgSpelling::Con {
    let mut binders = Vec::new();
    let mut p = con_pat(vec![
    let seen: Vec<String> = pat_walk(&p)
    let small = std::thread::Builder::new().stack_size(bytes);
    let v = |k| Pat::Var(TokIx(k));
    on_a_small_stack(|| drop(deep_spelling(DEEP, ArgSpelling::Blank)));
    on_a_small_stack(|| {
    on_a_small_stack(|| {
    on_a_stack_of(256 << 10, f)
    Pat::Con {
    small.spawn(f).expect("a thread").join().expect("no panic")
    use ArgSpelling::{Binder, Blank, Other, Tuple};
    }
    }
    }
    }
    })
    })
    });
    });
    };
#[test]
#[test]
#[test]
#[test]
#[test]
) -> T {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! is tested in that file's own `mod depth`.
//! source order, on a stack that does not grow with the depth. A traversal private to one file
//! Tests that the traversals of what nests as deep as the input visit it in
/// [`binders_of`] lists the binders in that order, a hypothesis after its field.
/// [`pat_walk`] gives a pattern before what it holds, and what it holds from left to right;
/// `f` on a thread with a 256 KiB stack. At [`DEEP`] levels a function that recurses once a level
/// `f` on a thread with a stack of `bytes`.
/// `leaf` under `deep` levels, by turns a constructor's only argument and a tuple's only component.
/// `leaf` under `deep` levels, by turns a tuple's component and a constructor's explicit and named argument.
/// A call's argument as the scan spells it, nested deep, is freed on a small stack.
/// Each of `all` is equal to itself and to no other.
/// Far more levels than [`on_a_small_stack`]'s thread has frames for.
/// one prints.
/// outside any task, where a refusal for deep recursion would have nowhere to go.
/// overflows it whatever its frame; the overflow aborts the whole test program.
/// The binders of a pattern nested deep are listed on a small stack: the cache's key needs them
/// The label `{tok}`.
/// Two of them are compared there, down to what stands at the bottom, and one is printed.
/// Two spellings that differ in a variant, a field or a length are not equal, and `Debug` prints what the derived
fn a_deep_spelling_is_compared_and_printed_on_a_small_stack() {
fn a_deep_spelling_is_freed_on_a_small_stack() {
fn a_pattern_is_walked_in_source_order() {
fn a_spelling_differs_from_what_differs_from_it_in_one_place() {
fn deep_spelling(deep: usize, leaf: ArgSpelling) -> ArgSpelling {
fn each_differs<T: PartialEq + std::fmt::Debug>(all: &[T]) {
fn the_binders_of_a_deep_pattern_are_listed_on_a_small_stack() {
pub(crate) const DEEP: usize = 200_000;
pub(crate) fn braces(tok: TokIx) -> ArgLabel {
pub(crate) fn con_pat(pats: Vec<Pat>) -> Pat {
pub(crate) fn deep_pat(deep: usize, leaf: Pat) -> Pat {
pub(crate) fn on_a_small_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
pub(crate) fn on_a_stack_of<T: Send + 'static>(
use crate::ast::{ArgLabel, ArgPat, GlobalId, Pat, PatHead};
use crate::elab::shows::matches_sem::scan::{ArgSpelling, binders_of, pat_walk};
use crate::span::Span;
use crate::token::TokIx;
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
