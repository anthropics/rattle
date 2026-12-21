// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The one pair of subterms in which the normal forms of a refusal's two sides differ, if there is one.
//!
//! A comparison that fails does not say where. The session computes the two sides' normal forms for the refusal's words, and those
//! can run to many thousands of bytes that differ in one small place.
//!
//! This walk evaluates nothing and knows nothing of conversion, which is typed: two terms that look unlike can be equal (η, the order
//! of a system's faces). So the FIRST place at which two terms look unlike may be a harmless one. What it gives is therefore only
//! this: a pair `p`, `q` such that the two terms are alike in all but places where one has `p` and the other has `q`. The two
//! sides were compared and not found equal ([`crate::elab::NfSide::differ`]), and each is equal to its normal form. Were `p` and `q` equal at every such
//! place, the two would be equal too. So the pair is a difference that counts. (An argument, not a proof.)

use antt_terms::syntax::{ConRef, DataId, Ix, Terms, Tm, TmId};
use antt_terms::{Globals, StackBudget};

/// How many pairs of nodes a walk looks at. Past this many it gives nothing.
const LOOKS: usize = 1 << 19;

/// At how many places a walk keeps an unlike pair. With more it gives nothing.
const KEPT: usize = 64;

/// Two calls of one function that are unlike in several arguments are taken whole if the two have no more nodes than this
/// between them.
const SMALL: usize = 40;

/// What [`unlike`] gives.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(in crate::session) struct Unlike {
    /// the first side's half, and the second's: terms over the context that the two sides share
    pub one: TmId,
    pub other: TmId,
    /// beneath how many binders of the sides the two stand. (They mention none of those: to read them over the context, bind so
    /// many variables more.)
    pub under: usize,
    /// at how many places the two sides have this pair
    pub places: usize,
}

/// A place at which the two sides look unlike.
struct Pair {
    one: TmId,
    other: TmId,
    under: u32,
}

struct Walk<'a> {
    globals: &'a Globals,
    ts: &'a Terms,
    stack: StackBudget,
    looked: usize,
    /// the walk has left something unseen
    cut: bool,
}

/// What `t` is made of, each part with how many variables `t` binds around it. An application is taken apart whole, into its head and
/// all that the head is applied to.
fn parts(ts: &Terms, t: TmId) -> Vec<(TmId, u32)> {
    match ts.get(t) {
        Tm::App(..) => {
            let (mut head, mut all) = (t, Vec::new());
            while let Tm::App(f, a) = ts.get(head) {
                all.push((a, 0));
                head = f;
            }
            all.push((head, 0));
            all.reverse();
            all
        }
        _ => ts.children_under(t),
    }
}

/// Whether the nodes `a` and `b` are of one kind and name one thing, their [`parts`] apart. They stand beneath `bound` binders of the two
/// terms that are compared. Those terms stand beneath `depths.0` and `depths.1` binders of the two sides: a variable that is free in
/// them counts as one thing only if it is bound outside all of those, in the context that the two sides share.
fn of_one_kind(ts: &Terms, a: TmId, b: TmId, bound: u32, depths: (u32, u32)) -> bool {
    match (ts.get(a), ts.get(b)) {
        (Tm::Var(Ix(i)), Tm::Var(Ix(j))) if i < bound || j < bound => i == j,
        (Tm::Var(Ix(i)), Tm::Var(Ix(j))) => {
            let (i, j) = (i - bound, j - bound);
            i >= depths.0 && j >= depths.1 && i - depths.0 == j - depths.1
        }
        _ => crate::elab::termmap::of_one_kind(ts, a, b),
    }
}

impl Walk<'_> {
    /// Counts a look. False once the walk has to stop.
    fn look(&mut self) -> bool {
        self.looked += 1;
        if self.looked > LOOKS || self.stack.exhausted() {
            self.cut = true;
        }
        !self.cut
    }

    /// Whether `a`, beneath `depths.0` binders of its side, and `b`, beneath `depths.1` of its own, are one term over the context that the
    /// sides share. (False too where the walk has to stop.)
    fn same(&mut self, a: TmId, b: TmId, depths: (u32, u32)) -> bool {
        let mut todo = vec![(a, b, 0u32)];
        while let Some((a, b, bound)) = todo.pop() {
            if !self.look() {
                return false;
            }
            let (xs, ys) = (parts(self.ts, a), parts(self.ts, b));
            if !of_one_kind(self.ts, a, b, bound, depths) || xs.len() != ys.len() {
                return false;
            }
            for ((x, k), (y, l)) in xs.into_iter().zip(ys) {
                if k != l {
                    return false;
                }
                todo.push((x, y, bound + k));
            }
        }
        true
    }

    /// How many nodes `t` has, counted up to `most`.
    fn size(&self, t: TmId, most: usize) -> usize {
        let (mut n, mut todo) = (0, vec![t]);
        while let Some(t) = todo.pop() {
            n += 1;
            if n > most {
                break;
            }
            self.ts.each_child(t, &mut |c| todo.push(c));
        }
        n
    }

    /// Whether `q` is the pair `p` again, at another place.
    fn again(&mut self, p: &Pair, q: &Pair) -> bool {
        let depths = (p.under, q.under);
        self.same(p.one, q.one, depths) && self.same(p.other, q.other, depths)
    }

    /// Whether every pair of `pairs` is the first of them again. (So is a first one that is alone, if it mentions no variable
    /// that is bound on the way down to it.)
