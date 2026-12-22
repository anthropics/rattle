


















                    (n, under) = (n + 1, self.ts.arg(args, 0));
                    return false;
                (false, false) if m == n => self.go(x, y, under),
                (true, true) if m == n => Vec::new(),
                _ => return Some((c.data, n, under, false)),
                _ => whole(),
                all.push((a, 0));
                break;
                head = f;
                if k != l {
                one: a,
                one: a,
                other: b,
                other: b,
                return false;
                return false;
                return whole();
                Tm::Con(k, args) => return Some((c.data, n, under, k == zero && args.is_empty())),
                Tm::Con(k, args) if k == suc && args.len() == 1 && self.look() => {
                todo.push((x, y, bound + k));
                under,
                under,
                }
                }
            && !self.all_one(&all)
            && d == e
            && self.size(a, SMALL) + self.size(b, SMALL) <= SMALL
            && unlike_parts > 1
            && xs.iter().zip(&ys).all(|(x, y)| x.1 == y.1);
            && xs.len() == ys.len()
            (self.successors(a), self.successors(b))
            // (the two heads are themselves unlike. A head that is a call or a projection may instead hold an unlike pair inside it)
            all
            all.extend(found.into_iter().take(room));
            all.push((head, 0));
            all.reverse();
            for ((x, k), (y, l)) in xs.into_iter().zip(ys) {
            i >= depths.0 && j >= depths.1 && i - depths.0 == j - depths.1
            if !of_one_kind(self.ts, a, b, bound, depths) || xs.len() != ys.len() {
            if !self.look() {
            if call && at == 0 && matches!(&found[..], [p] if p.one == *x && p.other == *y) {
            if n > most {
            let (i, j) = (i - bound, j - bound);
            let (mut head, mut all) = (t, Vec::new());
            let (xs, ys) = (parts(self.ts, a), parts(self.ts, b));
            let found = self.go(*x, *y, under + k);
            let room = KEPT.saturating_sub(all.len());
            match self.ts.get(under) {
            n += 1;
            None => true,
            return match (closed, shut) {
            return None;
            return Vec::new();
            return whole();
            return whole();
            self.cut = true;
            self.cut = true;
            self.cut |= found.len() > room;
            self.ts.each_child(t, &mut |c| todo.push(c));
            Some(first) => pairs.iter().all(|p| self.again(first, p)),
            unlike_parts += usize::from(!found.is_empty());
            vec![Pair {
            vec![Pair {
            while let Tm::App(f, a) = ts.get(head) {
            }
            }
            }
            }
            }
            }
            }
            };
            }]
            }]
        !self.cut
        (Tm::Var(Ix(i)), Tm::Var(Ix(j))) => {
        (Tm::Var(Ix(i)), Tm::Var(Ix(j))) if i < bound || j < bound => i == j,
        // ([`Walk::look`] asks this too, but tools/recursion-audit does not see through that helper: so it is asked here by name, first.
        // (a numeral is printed as one thing, so it is not taken apart; and successors are passed by a loop: such a term is as deep as
        // a number is large)
        // Here it also stops a walk that runs out of stack at two parts that are one node, which never came to `look`.)
        _ => crate::elab::termmap::of_one_kind(ts, a, b),
        _ => ts.children_under(t),
        all
        clippy::disallowed_methods,
        cut: false,
        for (at, ((x, k), (y, _))) in xs.iter().zip(&ys).enumerate() {
        globals,
        if !alike {
        if a == b || !self.look() {
        if function
        if let (Some((d, m, x, closed)), Some((e, n, y, shut))) =
        if self.looked > LOOKS || self.stack.exhausted() {
        if self.stack.exhausted() {
        let (mut all, mut unlike_parts) = (Vec::new(), 0usize);
        let (mut n, mut todo) = (0, vec![t]);
        let (mut n, mut under) = (0, t);
        let (xs, ys) = (parts(self.ts, a), parts(self.ts, b));
        let (zero, suc) = antt_text::copy::unary_shape(self.globals.data(c.data)?)?;
        let [zero, suc] = [zero, suc].map(|con| ConRef { data: c.data, con });
        let alike = of_one_kind(self.ts, a, b, 0, (0, 0))
        let call = matches!(self.ts.get(a), Tm::App(..));
        let depths = (p.under, q.under);
        let function = call && matches!(self.ts.get(xs[0].0), Tm::Def(..) | Tm::Elim(..));
        let mut todo = vec![(a, b, 0u32)];
        let Tm::Con(c, _) = self.ts.get(t) else {
        let whole = || {
        let whole = || {
        looked: 0,
        loop {
        match pairs.first() {
        n
        one: first.one,
        other: first.other,
        places: pairs.len(),
        reason = "asked in a run of a group that is refused, for the words of the refusal. If a later run admits the group, the words are dropped; a refusal that is kept has read what this looks at"
        self.apart(a, b, under)
        self.looked += 1;
        self.same(p.one, q.one, depths) && self.same(p.other, q.other, depths)
        stack,
        Tm::App(..) => {
        true
        ts: globals.terms(),
        under: first.under as usize,
        while let Some((a, b, bound)) = todo.pop() {
        while let Some(t) = todo.pop() {
        {
        {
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
        };
        };
        };
    #[expect(
    (one && !walk.cut).then_some(Unlike {
    )]
    /// [`Walk::go`] for two terms that are taken apart as any are.
    /// at how many places the two sides have this pair
    /// beneath how many binders of the sides the two stand. (They mention none of those: to read them over the context, bind so
    /// Counts a look. False once the walk has to stop.
    /// How many nodes `t` has, counted up to `most`.
    /// If `t` is headed by a constructor of a type that is shaped like the natural numbers: the type, how many successors `t` begins with,
    /// many variables more.)
    /// rules).
    /// sides share. (False too where the walk has to stop.)
    /// that is bound on the way down to it.)
    /// the first side's half, and the second's: terms over the context that the two sides share
    /// The places at which `a` and `b`, which stand beneath `under` binders, look unlike, in the order of the text ([`unlike`] has the
    /// the walk has left something unseen
    /// what stands under them, and whether that is the zero, so that `t` is printed as one numeral (`antt_text::copy::unary_shape`).
    /// Whether `a`, beneath `depths.0` binders of its side, and `b`, beneath `depths.1` of its own, are one term over the context that the
    /// Whether `q` is the pair `p` again, at another place.
    /// Whether every pair of `pairs` is the first of them again. (So is a first one that is alone, if it mentions no variable
    a: TmId,
    b: TmId,
    cut: bool,
    fn again(&mut self, p: &Pair, q: &Pair) -> bool {
    fn all_one(&mut self, pairs: &[Pair]) -> bool {
    fn apart(&mut self, a: TmId, b: TmId, under: u32) -> Vec<Pair> {
    fn go(&mut self, a: TmId, b: TmId, under: u32) -> Vec<Pair> {
    fn look(&mut self) -> bool {
    fn same(&mut self, a: TmId, b: TmId, depths: (u32, u32)) -> bool {
    fn size(&self, t: TmId, most: usize) -> usize {
    fn successors(&mut self, t: TmId) -> Option<(DataId, usize, TmId, bool)> {
    globals: &'a Globals,
    globals: &Globals,
    let first = pairs.first()?;
    let mut walk = Walk {
    let one = walk.all_one(&pairs);
    let pairs = walk.go(a, b, 0);
    looked: usize,
    match (ts.get(a), ts.get(b)) {
    match ts.get(t) {
    one: TmId,
    other: TmId,
    pub one: TmId,
    pub other: TmId,
    pub places: usize,
    pub under: usize,
    stack: StackBudget,
    stack: StackBudget,
    ts: &'a Terms,
    under: u32,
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
    })
    };
#[derive(Clone, Debug, PartialEq, Eq)]
) -> Option<Unlike> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//! A comparison that fails does not say where. The session computes the two sides' normal forms for the refusal's words, and those
//! can run to many thousands of bytes that differ in one small place.
//! of a system's faces). So the FIRST place at which two terms look unlike may be a harmless one. What it gives is therefore only
//! place, the two would be equal too. So the pair is a difference that counts. (An argument, not a proof.)
//! sides were compared and not found equal ([`crate::elab::NfSide::differ`]), and each is equal to its normal form. Were `p` and `q` equal at every such
//! The one pair of subterms in which the normal forms of a refusal's two sides differ, if there is one.
//! This walk evaluates nothing and knows nothing of conversion, which is typed: two terms that look unlike can be equal (η, the order
//! this: a pair `p`, `q` such that the two terms are alike in all but places where one has `p` and the other has `q`. The two
///
///
///   against `i`.
///   small ([`SMALL`]) and what is unlike beneath them is not one pair over and over: `(i + j) + 0` against `i + j`, not `i + j`
/// - A closed numeral of a type shaped like the natural numbers is not taken apart: `3` against `2`, not `1` against `0`.
/// - Two calls of one function, a definition or an eliminator, that are unlike in several arguments are one pair if they are
/// - Two calls whose heads are themselves unlike are one pair: `2 ^ suc n` against `(2 ^ n) * 2`, not `◌^◌` against `◌*◌`.
/// A place at which the two sides look unlike.
/// all that the head is applied to.
/// At how many places a walk keeps an unlike pair. With more it gives nothing.
/// between them.
/// How many pairs of nodes a walk looks at. Past this many it gives nothing.
/// None of the three bears on the argument at the head of this file, which holds however the unlike places are cut out.
/// terms that are compared. Those terms stand beneath `depths.0` and `depths.1` binders of the two sides: a variable that is free in
/// that do not is an UNLIKE PAIR. Three rules make a pair larger than that, so that it reads as what was written:
/// that is bound on the way down to it, which has no name that both sides' readers know; or the walk did not see all.
/// The one pair in which `a` and `b` differ. `None`: they look alike; they look unlike in more than one way; the pair mentions a variable
/// The two are walked side by side as long as their nodes are of one kind, name one thing and have as many parts. A pair of nodes
/// them counts as one thing only if it is bound outside all of those, in the context that the two sides share.
/// Two calls of one function that are unlike in several arguments are taken whole if the two have no more nodes than this
/// What [`unlike`] gives.
/// What `t` is made of, each part with how many variables `t` binds around it. An application is taken apart whole, into its head and
/// Whether the nodes `a` and `b` are of one kind and name one thing, their [`parts`] apart. They stand beneath `bound` binders of the two
const KEPT: usize = 64;
const LOOKS: usize = 1 << 19;
const SMALL: usize = 40;
fn of_one_kind(ts: &Terms, a: TmId, b: TmId, bound: u32, depths: (u32, u32)) -> bool {
fn parts(ts: &Terms, t: TmId) -> Vec<(TmId, u32)> {
impl Walk<'_> {
pub(in crate::session) fn unlike(
pub(in crate::session) struct Unlike {
struct Pair {
struct Walk<'a> {
use antt_terms::syntax::{ConRef, DataId, Ix, Terms, Tm, TmId};
use antt_terms::{Globals, StackBudget};
}
}
}
}
}
}
}
