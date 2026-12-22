


                    "Rat.add" => add(&a, &b),
                    "Rat.mul" => lowest(a.0 != b.0, a.1.mul(&b.1), a.2.mul(&b.2)),
                    _ => if le(&a, &b) == op.ends_with("min") { a } else { b },
                    let (q, r) = v[0].1.divmod(&v[0].2);
                    let q = if !r.is_zero() && v[0].0 == (op == "Rat.floor") { q.add(&Big::of(1)) } else { q };
                    self.int_lit(v[0].0 && !q.is_zero(), &q)
                "Rat.den" => self.nat(v[0].2.clone()),
                "Rat.floor" | "Rat.ceil" => {
                "Rat.num" => self.int_lit(v[0].0, &v[0].1),
                _ => self.const0(if (op == "Rat.blt" && !le(&v[1], &v[0])) || (op != "Rat.blt" && le(&v[0], &v[1])) { known().tt } else { known().ff }),
                if d.is_zero() { (false, d, Big::of(1)) } else { lowest(z.0, z.1, d) }
                let (a, b) = (self.rat_val(xs[0])?, self.rat_val(xs[1])?);
                let (z, d) = (self.int_val(xs[0])?, self.nat_val(xs[1])?);
                match op {
                }
                }
            ("Rat.inv", 1) => { let a = self.rat_val(xs[0])?; if a.1.is_zero() { a } else { (a.0, a.2, a.1) } }
            ("Rat.mk'", 4) | ("Rat.normalize", 3) | ("mkRat", 2) => {
            ("Rat.neg", 1) => { let a = self.rat_val(xs[0])?; (!a.0 && !a.1.is_zero(), a.1, a.2) }
            ("Rat.pow", 2) => { let (a, n) = (self.rat_val(xs[0])?, self.nat_val(xs[1])?.small().filter(|&n| n <= 1000)?); (a.0 && n % 2 == 1, a.1.pow(n), a.2.pow(n)) }
            (op @ ("Rat.add" | "Rat.mul" | "TrBase.Rat.min" | "TrBase.Rat.max"), 2) => {
            _ => return None,
            if self.level(e) > 0 && !self.k.eager { return None }
            let (z, d) = (self.int_val(z)?, self.nat_val(d)?);
            let App(z, d) = self.n(r) else { return None };
            let mode = self.k.mode & LESS | SOFT;
            let Some(Some(v)) = self.bounded(1_000_000, |c| c.in_mode(mode, |c| xs.iter().map(|&x| c.rat_val(x)).collect::<Option<Vec<Q>>>())) else { self.drop_to(m); return None };
            match op {
            return Some((z.0, z.1, d));
            self.push(t);
            }
            }
            }
        if !neg && !self.is(w, "Int.ofNat") { return None }
        if let Some(&(r, t)) = self.side().get(&(16, w)) {
        if xs.len() != n || self.k.mode & LESS != 0 && !self.may_unfold(handle) { return None }
        let (op, xs) = (show(c), self.args(e).1);
        let App(_, a) = self.n(w) else { return None };
        let h = self.const0(handle);
        let handle = named("TrBase.Rat.computes");
        let kept = match &r { Some(q) => { let (z, d) = (self.int_lit(q.0, &q.1), self.nat(q.2.clone())); self.app(z, d) } None => self.nat(Big::of(0)) };
        let m = self.mark();
        let m = self.mark();
        let n = match op { "Rat.num" | "Rat.den" | "Rat.floor" | "Rat.ceil" | "TrBase.Rat.nat" => 1, "Rat.blt" | "TrBase.Rat.ble" => 2, _ => return None };
        let n = self.nat(if neg { n.pred().unwrap() } else { n.clone() });
        let n = self.nat_val(a)?;
        let neg = self.is(w, "Int.negSucc");
        let r = if op == "TrBase.Rat.nat" { self.sides(env().laws[&c].thm, &xs).1 } else {
        let r = self.rat_op(w);
        let t = self.squash(m);
        let t = self.unfold_trace(h);
        let w = self.whnf(e);
        let w = self.whnf(e);
        let xs = self.args(w).1;
        r
        self.call(if neg { "Int.negSucc" } else { "Int.ofNat" }, &[], &[n])
        self.push(t);
        self.side().insert((16, w), (kept, t));
        Some((neg, if neg { n.add(&Big::of(1)) } else { n }))
        Some(match (show(self.head_const(w)?), xs.len()) {
        Some(r)
        }
        })
        };
    /// num, den, floor, ceil or a comparison at closed rationals; and a natural number as its fraction.
    fn int_lit(&mut self, neg: bool, n: &Big) -> E {
    fn int_val(&mut self, e: E) -> Option<(bool, Big)> {
    fn rat_op(&mut self, w: E) -> Option<Q> {
    fn rat_val(&mut self, e: E) -> Option<Q> {
    if a.0 == b.0 { lowest(a.0, x.add(&y), d) } else if y.le(&x) { lowest(a.0, x.sub(&y), d) } else { lowest(b.0, y.sub(&x), d) }
    let (x, y, d) = (a.1.mul(&b.2), b.1.mul(&a.2), a.2.mul(&b.2));
    pub(crate) fn rat_step(&mut self, e: E, c: Name) -> Option<E> {
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Closed rationals, where Rat is the quotient of antt's library: what antt computes under the handle TrBase.Rat.computes is a soft step.
/// Whether it is below 0, the numerator's size, and the denominator; in lowest terms.
fn add(a: &Q, b: &Q) -> Q {
fn le(a: &Q, b: &Q) -> bool { if a.0 != b.0 { a.0 } else if a.0 { b.1.mul(&a.2).le(&a.1.mul(&b.2)) } else { a.1.mul(&b.2).le(&b.1.mul(&a.2)) } }
fn lowest(neg: bool, n: Big, d: Big) -> Q { let g = n.gcd(&d); (neg && !n.is_zero(), n.divmod(&g).0, d.divmod(&g).0) }
impl Cx {
type Q = (bool, Big, Big);
use crate::big::Big;
use crate::env::*;
use crate::kernel::*;
use crate::term::{N::*, *};
}
}
