






















                        || f.tag() == Tag::Lam && self.is_line_of_values(f)
                    .expect("listed")
                    .far(t)
                    .map(|(k, word)| below(word.0, x - 64 * k))
                    .partition_point(|&y| y < x) as u32
                    .sum()
                    .terms
                    .zip(words)
                    // a line of dimensions or of cofibrations is applied in the texts of the Kan rules alone
                    at,
                    bits,
                    by,
                    far: &[],
                    let f = self.get(env, x);
                    let waits = f.tag() == Tag::Cell && self.is_put_off(f);
                    light && (f.stuck() || waits)
                    words: all.from(1),
                (0..)
                (0..part.len().min(all.len())).for_each(|k| add(k, moved(k)));
                _ => false,
                at,
                at,
                below.extend(self.terms.kids(u).map(|(c, _)| (c, false)));
                below.push((u, true));
                bits,
                bits,
                by,
                by,
                continue;
                continue;
                Def(..) | Data(..) | Record(..) => light,
                Elim(..) => true,
                false
                far,
                far: &[],
                Free {
                let (bits, at) = (Bits(all.get(0).0 & !u64::from(by)), by.wrapping_neg());
                let (part, by) = (part.from(under as usize / 64), under % 64);
                let all = self.marked(t);
                let count = free.map(|x| add(x as usize / 64, 1 << (x % 64))).count();
                let free = self.free(u, false).filter_map(|x| x.checked_sub(under));
                let moved = |k| word(k) >> by | word(k + 1) << 1 << (63 - by);
                let word = |k: usize| part.0.get(k).map_or(0, Cell::get);
                let words = self.marked(t).to(x as usize / 64 + 1).iter();
                low + self
                return it;
                return self.gathered(t);
                return self.later(env, x);
                return Some(self.at.wrapping_add(bit));
                return Some(self.far.split_off_first()? - self.by);
                self.gathered(u);
                self.meter.probe();
                self.meter.tick(count as u64 / 8);
                self.meter.tick(part.len() as u64 / 8);
                self.meter.tick(u64::from(self.terms.loose(t)) / 16);
                self.meter.tick(u64::from(x) / 512);
                Var(x) => {
                words,
                words,
                work.extend(self.terms.kids(u).map(|(c, k)| (c, under + k)));
                }
                }
            && (!lv.levels().stand_for_themselves() || cfg!(antt_plain_way))
            (self.bits, self.at) = (Bits(word.get()), self.at.wrapping_add(64));
            0 => {
            0 if x < 64 => low,
            _ => true,
            _ => {
            App(f, _) => match self.terms.node(f) {
            Con(..) | Rec(..) | InS(_) | Sub(..) | Coe(_) => light,
            env
            Held::NONE
            if flags & term::SYM != 0 { SYM } else { 0 },
            if let Some(&part) = self.wide.get(&u) {
            if let Some(bit) = self.bits.next() {
            if let Some(it) = self.make_after(header, like, lv, (n, values)) {
            if ready {
            if self.marks > (1 << 20) + self.meter.spent() {
            if self.terms.flags(u) & FUZZY == 0 || self.wide.contains_key(&u) {
            if self.terms.loose(u) <= under || !seen.insert((u, under)) {
            let (n, like) = (few.count_ones() as u16, kind.tag() as u64 | own);
            let few = mask >> u32::from(under);
            let header = Header::new(kind, usize::from(n) + 1, t.0);
            let Some(word) = self.words.0.split_off_first() else {
            let values = Bits(few).map(|x| stack.get(env, x));
            Let(..) | Big(_) | Str(_) | ExtApp(..) | OutS(_) | Sys(_) | FCoe(_) | TCoe(..)
            Levels::NONE
            lv.held()
            lv.levels()
            Nat(n) => return Val::nat(n),
            None => self.later_slow(env, t),
            None => {
            Proj(r, _) => matches!(self.terms.node(r), Var(_) | Def(..)),
            return Free {
            self.close(Kind::Thunk, env, t)
            self.eval(env, t)
            self.lay(t, under, Lenv::of(parts.get(0)), |_, k, _| parts.get(k + 1)),
            self.make_now(env, x)
            self.raise(env, t)
            self.slot(top - 1 - x as usize).set(value(self, k, x).0);
            self.tick();
            self.tick();
            Self::trim(env.lv, flags).word(),
            Some(far) => Free {
            Some(x) => self.fetch(env, x),
            t,
            The(_, x) => {
            v
            | Cap(..) | Box(..) | V(_) | VIn(_) | VProj(_) | Moved(..) | Prim(..) | HCom(..) => {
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
            } else if self.terms.flags(u) & FUZZY == 0 {
            } else {
            } else {
            },
            },
            };
            };
        &mut self,
        (
        )
        );
        all
        assert!(header.kind().is_closure());
        Env { top, lv }
        for (k, x) in self.free(t, under).enumerate() {
        free.clone().for_each(|x| _ = self.fetch(env, x));
        if env.top == self.sp {
        if mask < DEEP && flags & FUZZY == 0 {
        if mask < DEEP && self.terms.flags(t) & FUZZY == 0 {
        if now {
        if v.as_unmade().is_none() {
        Lenv::new(levels, held)
        let (bits, at, words) = (Bits((mask & (DEEP - 1)) >> by), 0, Run::EMPTY);
        let (cases, sort) = self.get(env, x).as_unmade().expect("not made");
        let (flags, under) = (self.terms.flags(t), kind == Kind::Line);
        let (header, parts) = (self.header(clo), self.parts(clo));
        let (lv, own) = (
        let (mask, by) = (self.terms.mask(t), u32::from(under));
        let (mut work, mut seen) = (vec![(t, 0)], Set::default());
        let (stack, mask) = (self.stack(), self.terms.mask(t));
        let (t, under) = (Tm(header.aux()), header.kind() == Kind::Line);
        let add = |k: usize, bits: u64| all.0[k].set(all.0[k].get() | bits);
        let all = self.zeros(self.terms.loose(t).div_ceil(64) as usize);
        let below = |word: u64, x: u32| (word & !u64::MAX.unbounded_shl(x)).count_ones();
        let free = self.free(t, under);
        let held = if flags & term::SYM != 0 {
        let it = (self.0 != 0).then(|| self.0.trailing_zeros())?;
        let levels = if flags & term::LEVEL != 0
        let light = self.terms.weight(t) <= LIGHT;
        let low = below(self.terms.mask(t) & (DEEP - 1), x);
        let made = self.mk_frame(Kind::Elim, sort, self.get(env, x + 1), [cases]);
        let mut below = vec![(t, false)];
        let now = match self.terms.node(t) {
        let thunk = self.close(Kind::Thunk, env, t);
        let top = self.sp + self.terms.loose(t).saturating_sub(under.into()) as usize;
        let v = self.get(env, x);
        let values = free.map(|x| stack.get(env, x));
        loop {
        lv: Lenv,
        made
        match self.terms.far(t) {
        match self.terms.flags(t) & FUZZY {
        match self.terms.var(t) {
        self.0 &= self.0 - 1;
        self.close(Kind::Line, env, t)
        self.lay(t, false, env.lv, |m, _, x| m.fetch(env, x))
        self.make(kind, kind.tag(), t.0, own, [lv].into_iter().chain(values))
        self.marks += all.len() as u64;
        self.meter.probe();
        self.meter.probe();
        self.mk(Kind::Delay, 0, [thunk])
        self.raise_sp(top);
        self.slot(env.top - 1 - x as usize).set(made.0);
        self.wide.insert(t, all);
        self.wide[&t]
        Some(it)
        t: Tm,
        under: bool,
        use Node::*;
        value: impl Fn(&mut Self, usize, u32) -> Val,
        while let Some((u, ready)) = below.pop() {
        while let Some((u, under)) = work.pop() {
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
        } else {
        } else {
        } else {
        } else {
        } else {
        };
        };
        };
    #[cold]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    ) -> Env {
    /// A closure's node and environment. Whoever asks puts `sp` back.
    /// A frame in which the free variables of `t` have the values that `value` gives by place and index.
    /// A function of one more variable.
    /// A partial element: `t` is evaluated when it is applied.
    /// A variable's value, which is made if it has not been.
    /// An environment on top of the stack in which `t` has the value that it has in `env`.
    /// By a walk down to the parts whose variables are known.
    /// cofibration or a proof is never a cell.
    /// How many of them are less than x.
    /// The closure of this kind. Of a `Line`, `t` stands under one more variable than `env` has.
    /// The free variables of `t`. `under`: but for the innermost.
    /// The value of a term, or a cell for it where that would cost more than the cell. A dimension, a
    /// Those of a `FUZZY` text, a bit each; made once a task. Its parts get theirs first, while that takes little room.
    /// What of `lv` a text with these flags reads.
    at: u32,
    bits: Bits,
    by: u32,
    far: &'h [u32],
    fn gathered(&mut self, t: Tm) -> Run<'h> {
    fn later_slow(&mut self, env: Env, t: Tm) -> Val {
    fn make_now(&mut self, env: Env, x: u32) -> Val {
    fn marked(&mut self, t: Tm) -> Run<'h> {
    fn next(&mut self) -> Option<u32> {
    fn next(&mut self) -> Option<u32> {
    fn raise(&mut self, env: Env, t: Tm) -> Env {
    pub fn close(&mut self, kind: Kind, env: Env, t: Tm) -> Val {
    pub fn delay(&mut self, env: Env, t: Tm) -> Val {
    pub fn enter(&mut self, clo: Val) -> (Env, Tm) {
    pub fn later(&mut self, env: Env, t: Tm) -> Val {
    pub fn line(&mut self, env: Env, t: Tm) -> Val {
    pub fn on_top(&mut self, env: Env, t: Tm) -> Env {
    pub fn trim(lv: Lenv, flags: u8) -> Lenv {
    pub(crate) fn fetch(&mut self, env: Env, x: u32) -> Val {
    pub(crate) fn free(&mut self, t: Tm, under: bool) -> Free<'h> {
    pub(crate) fn lay(
    pub(crate) fn place(&mut self, t: Tm, x: u32) -> u32 {
    type Item = u32;
    type Item = u32;
    words: Run<'h>,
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
    }
    }
#[derive(Clone)]
#[derive(Clone)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Closures: a node with the values of its free variables, and the frames that they are entered into.
/// An argument up to this size is evaluated when it is met, if that unfolds and computes nothing.
/// The bits of a word, counted from `at`; then those of the next words, or the numbers of a list, each less `by`.
/// The set bits of a mask, the lowest first.
impl Iterator for Bits {
impl Iterator for Free<'_> {
impl<'h> Machine<'h> {
pub struct Bits(pub u64);
pub(crate) const LIGHT: u8 = 24;
pub(crate) struct Free<'h> {
use crate::hash::Set;
use crate::held::Held;
use crate::machine::Machine;
use crate::term::{self, DEEP, FUZZY, Levels, Node, Tm};
use crate::value::*;
use std::cell::Cell;
}
}
}
}
