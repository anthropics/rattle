// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Closed rationals, where Rat is the quotient of antt's library: what antt computes under the handle TrBase.Rat.computes is a soft step.
use crate::big::Big;
use crate::env::*;
use crate::kernel::*;
use crate::term::{N::*, *};

/// Whether it is below 0, the numerator's size, and the denominator; in lowest terms.
type Q = (bool, Big, Big);
fn lowest(neg: bool, n: Big, d: Big) -> Q { let g = n.gcd(&d); (neg && !n.is_zero(), n.divmod(&g).0, d.divmod(&g).0) }
fn add(a: &Q, b: &Q) -> Q {
    let (x, y, d) = (a.1.mul(&b.2), b.1.mul(&a.2), a.2.mul(&b.2));
    if a.0 == b.0 { lowest(a.0, x.add(&y), d) } else if y.le(&x) { lowest(a.0, x.sub(&y), d) } else { lowest(b.0, y.sub(&x), d) }
}
fn le(a: &Q, b: &Q) -> bool { if a.0 != b.0 { a.0 } else if a.0 { b.1.mul(&a.2).le(&a.1.mul(&b.2)) } else { a.1.mul(&b.2).le(&b.1.mul(&a.2)) } }

impl Cx {
    fn int_lit(&mut self, neg: bool, n: &Big) -> E {
        let n = self.nat(if neg { n.pred().unwrap() } else { n.clone() });
        self.call(if neg { "Int.negSucc" } else { "Int.ofNat" }, &[], &[n])
    }
    fn int_val(&mut self, e: E) -> Option<(bool, Big)> {
        let w = self.whnf(e);
        let App(_, a) = self.n(w) else { return None };
        let neg = self.is(w, "Int.negSucc");
        if !neg && !self.is(w, "Int.ofNat") { return None }
        let n = self.nat_val(a)?;
        Some((neg, if neg { n.add(&Big::of(1)) } else { n }))
    }
    fn rat_val(&mut self, e: E) -> Option<Q> {
        let w = self.whnf(e);
        if let Some(&(r, t)) = self.side().get(&(16, w)) {
            let App(z, d) = self.n(r) else { return None };
            self.push(t);
            let (z, d) = (self.int_val(z)?, self.nat_val(d)?);
            return Some((z.0, z.1, d));
        }
        let m = self.mark();
        let r = self.rat_op(w);
        let t = self.squash(m);
        let kept = match &r { Some(q) => { let (z, d) = (self.int_lit(q.0, &q.1), self.nat(q.2.clone())); self.app(z, d) } None => self.nat(Big::of(0)) };
        self.side().insert((16, w), (kept, t));
        r
    }
    fn rat_op(&mut self, w: E) -> Option<Q> {
        let xs = self.args(w).1;
