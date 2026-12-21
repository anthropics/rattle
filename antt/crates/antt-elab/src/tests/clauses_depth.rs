// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tests that the traversals of what nests as deep as the input visit it in
//! source order, on a stack that does not grow with the depth. A traversal private to one file
//! is tested in that file's own `mod depth`.

use crate::ast::{ArgLabel, ArgPat, GlobalId, Pat, PatHead};
use crate::elab::shows::matches_sem::scan::{ArgSpelling, binders_of, pat_walk};
use crate::span::Span;
use crate::token::TokIx;

/// Far more levels than [`on_a_small_stack`]'s thread has frames for.
pub(crate) const DEEP: usize = 200_000;

/// `f` on a thread with a 256 KiB stack. At [`DEEP`] levels a function that recurses once a level
/// overflows it whatever its frame; the overflow aborts the whole test program.
pub(crate) fn on_a_small_stack<T: Send + 'static>(f: impl FnOnce() -> T + Send + 'static) -> T {
    on_a_stack_of(256 << 10, f)
}

/// `f` on a thread with a stack of `bytes`.
pub(crate) fn on_a_stack_of<T: Send + 'static>(
    bytes: usize,
    f: impl FnOnce() -> T + Send + 'static,
) -> T {
    let small = std::thread::Builder::new().stack_size(bytes);
    small.spawn(f).expect("a thread").join().expect("no panic")
}

/// The label `{tok}`.
pub(crate) fn braces(tok: TokIx) -> ArgLabel {
    ArgLabel {
        tok,
        instance: false,
    }
}

pub(crate) fn con_pat(pats: Vec<Pat>) -> Pat {
    Pat::Con {
        con: PatHead::Con(vec![GlobalId(0)]),
        span: Span { start: 0, end: 1 },
        pats: pats.into_iter().map(ArgPat::Explicit).collect(),
    }
}

/// `leaf` under `deep` levels, by turns a constructor's only argument and a tuple's only component.
pub(crate) fn deep_pat(deep: usize, leaf: Pat) -> Pat {
    (0..deep).fold(leaf, |p, k| match k % 2 {
        0 => con_pat(vec![p]),
        _ => Pat::Tuple(vec![p]),
    })
}

/// [`pat_walk`] gives a pattern before what it holds, and what it holds from left to right;
/// [`binders_of`] lists the binders in that order, a hypothesis after its field.
#[test]
fn a_pattern_is_walked_in_source_order() {
    let v = |k| Pat::Var(TokIx(k));
    let mut p = con_pat(vec![
        Pat::Tuple(vec![v(0), con_pat(vec![Pat::Anon(TokIx(1)), v(2)]), v(3)]),
        con_pat(vec![]),
        Pat::Hyp(TokIx(4), TokIx(5)),
    ]);
    if let Pat::Con { pats, .. } = &mut p {
        pats.insert(1, ArgPat::Named(braces(TokIx(9)), v(6)));
    }
    let seen: Vec<String> = pat_walk(&p)
        .map(|p| match p {
            Pat::Var(t) | Pat::Anon(t) | Pat::Hyp(t, _) => t.0.to_string(),
            Pat::Con { .. } => "c".to_string(),
            Pat::Tuple(_) | Pat::Record(..) => ",".to_string(),
        })
        .collect();
    assert_eq!(seen, ["c", ",", "0", "c", "1", "2", "3", "6", "c", "4"]);
    let mut binders = Vec::new();
    binders_of(&p, &mut binders);
    assert_eq!(binders, [0, 1, 2, 3, 6, 4, 5].map(TokIx));
}

/// Each of `all` is equal to itself and to no other.
fn each_differs<T: PartialEq + std::fmt::Debug>(all: &[T]) {
    for (i, a) in all.iter().enumerate() {
        for (j, b) in all.iter().enumerate() {
            assert_eq!(a == b, i == j, "{a:?} and {b:?}");
        }
    }
}

