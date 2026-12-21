// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Environments in the heap, and contexts. An environment is a list with one word for equal entries; a link also points to
//! the link whose length is its own less the lowest bit, so that the way to any entry is short.

use crate::cof::Subst;
use crate::eval::Mode;
use crate::held::Held;
use crate::limit::{Limit, limit};
use crate::machine::Machine;
use crate::term::{self, Tm};
use crate::value::*;
use crate::view::View;

/// The values of the variables in scope, with the levels and symbols that texts are read under.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Scope {
    /// `NONE`, a link, or a closure, which stands for what it holds
    pub list: Val,
    pub lv: Lenv,
}

impl Scope {
    pub const fn empty(lv: Lenv) -> Scope {
        Scope {
            list: Val::NONE,
            lv,
        }
    }
}

/// What a variable of a context is.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Entry {
    Var,
    Let,
    Dim,
    Cof,
    Proof,
    /// a dimension or cofibration to which a face has given a value
    Fixed,
    Dead,
}

/// A context: values and types by level. The variable of level k is the term variable, dimension or cofibration numbered k.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Cx {
    pub env: Scope,
    pub(crate) tys: Val,
    /// the values up to the innermost let
    pub lets: Val,
    pub depth: u32,
    /// the level after the last variable that is no let, and the lets up to there
    pub bound: u32,
    inner_lets: Val,
    /// a link of its own for each variable that was bound or defined, whatever has become of it
    pub(crate) born: Val,
    /// no level below this is dead
    alive: u32,
}

impl Cx {
    pub const fn empty(lv: Lenv) -> Cx {
        Cx {
            env: Scope::empty(lv),
            tys: Val::NONE,
            lets: Val::NONE,
            depth: 0,
            bound: 0,
            inner_lets: Val::NONE,
            born: Val::NONE,
            alive: u32::MAX,
        }
    }

    /// Of all its values and types.
    pub fn flags(self) -> u64 {
        self.env.list.flags() | self.tys.flags()
    }

    /// What `lets` is, unless someone has cut it.
    pub fn all_lets(self) -> Val {
        if self.depth > self.bound {
            self.env.list
        } else {
            self.inner_lets
        }
    }

    pub fn held(self) -> Held {
        self.env.lv.held()
    }
}

const LENGTH: u32 = (1 << 24) - 1;
const MANY: u32 = 31;
/// The aux of a `Put` that is [value, type].
pub(crate) const TYPED: u32 = u32::MAX;

impl<'h> Machine<'h> {
    #[inline(always)]
    fn is_link(&self, list: Val) -> bool {
        list.tag() == Tag::Obj && self.kind(list) == Kind::Link
    }

    /// How many entries a list has.
    #[inline]
    pub fn count(&self, list: Val) -> u32 {
        match list {
            Val::NONE => 0,
            _ if self.is_link(list) => self.aux(list) & LENGTH,
            _ => {
                self.assert_kind_in_tests(list, Kind::is_closure);
                (self.terms.loose(Tm(self.aux(list))))
                    .saturating_sub((self.kind(list) == Kind::Line).into())
            }
        }
    }

    /// One more entry.
    #[inline]
    pub(crate) fn link(&mut self, list: Val, v: Val, mark: u32) -> Val {
        let n = self.count(list) + 1;
        assert!(n < LENGTH);
        self.meter.charge(1);
        let mut far = list;
        for _ in 0..n.trailing_zeros() {
            if !self.is_link(far) {
                break;
            }
            far = self.part(far, 2);
        }
        if mark & 7 == 0 {
            let dead = u32::from(v == Val::DEAD || self.has_dead(list));
            return self.mk(Kind::Link, dead << 31 | n, [list, v, far]);
        }
        let other = self.up_to(list, mark & 7 != 1 + Entry::Let as u32);
        self.mk(Kind::Link, mark << 24 | n, [list, v, far, other])
    }

    /// Of a list of values: some entry is dead.
    #[inline]
    pub(crate) fn has_dead(&self, list: Val) -> bool {
        self.is_link(list) && self.aux(list) >> 31 == 1
    }

    /// A place goes on with nothing for so many lets.
    pub(crate) fn without_values(&mut self, list: Val, lets: u32) -> Val {
        self.meter.probe();
        let key = [u64::from(lets), list.0];
        let mut longer = Val(self.blanks.lacking.get(key));
        if longer == Val::NONE {
            // (runs that begin alike share their fronts)
            let front = 1 << (lets - 1).max(1).ilog2();
            longer = match lets {
                ..=8 => (0..lets).fold(list, |list, _| self.link(list, Val::DEAD, 0)),
                _ => {
                    let list = self.without_values(list, front);
                    self.without_values(list, lets - front)
                }
            };
            self.blanks.lacking.put(key, longer.0);
        }
        longer
    }

    /// The levels from `from` on that are no lets, ascending.
    pub fn bound_from(&self, cx: Cx, from: u32) -> Vec<u32> {
        let (mut all, mut tys) = (Vec::new(), self.up_to(cx.tys, false));
        while self.count(tys) > from {
            all.push(self.count(tys) - 1);
            tys = self.up_to(self.part(tys, 0), false);
        }
        all.reverse();
        all
    }

    /// The types up to the last entry that is a let, or is none.
    fn up_to(&self, tys: Val, is_let: bool) -> Val {
        match tys == Val::NONE || (self.class_of(tys) == Entry::Let) == is_let {
            true => tys,
            false => self.part(tys, 3),
        }
    }

    /// The first `n` entries; a closure as it is, if it holds no list of them.
    #[inline]
    pub fn cut(&self, mut list: Val, n: u32) -> Val {
        while list.tag() == Tag::Obj
            && let header = self.header(list)
            && header.kind() == Kind::Link
        {
            let len = header.aux() & LENGTH;
            if len <= n {
                return list;
            }
            list = self.part(list, if len & (len - 1) >= n { 2 } else { 0 });
        }
        match list {
            Val::NONE => list,
            _ if n == 0 => Val::NONE,
            _ => self.cut_closure(list, n),
        }
    }

    #[cold]
    fn cut_closure(&self, clo: Val, n: u32) -> Val {
        self.meter.probe();
        match self.terms.rooted(self.text_in(clo)) && n <= self.count(self.part(clo, 1)) {
            true => self.cut(self.part(clo, 1), n),
            false => clo,
        }
    }

    /// Entry `n − 1` of a list that has been cut to `n`.
    #[inline]
    pub(crate) fn last(&self, list: Val, n: u32) -> Val {
        match self.is_link(list) {
            true => self.part(list, 1),
            false => self.held_at(list, self.count(list) - n),
        }
    }

    /// The list with `f` of each entry, from the first on whose flags meet `dom`.
    pub fn map_list(
        &mut self,
        mut list: Val,
        (dom, of_lists): (u64, bool),
        f: &mut dyn FnMut(&mut Self, Val) -> Val,
    ) -> Val {
        let mut links = Vec::new();
        while self.is_link(list) && list.flags() & dom != 0 {
            // (of a long list the front is asked for as a whole, so that lists that share it share the work)
            if of_lists && !links.is_empty() && self.count(list).is_multiple_of(32) {
                list = f(self, list);
                break;
            }
            self.meter.walk(1);
            links.push(list);
            list = self.part(list, 0);
        }
        if !self.is_link(list) && list != Val::NONE {
            let (kind, parts) = (self.kind(list), self.parts(list));
            let held = parts.from(1).iter().map(|x| f(self, x));
            let all = Vec::from_iter([parts.get(0)].into_iter().chain(held));
            let own = list.flags() & (META | SYM);
            list = self.make(kind, kind.tag(), self.aux(list), own, all);
        }
        for old in links.into_iter().rev() {
            let v = f(self, self.part(old, 1));
            list = self.link(list, v, self.aux(old) >> 24);
        }
        list
    }

    /// The last entries of a list, and its front of a round length.
    pub(crate) fn last_of(&self, mut list: Val) -> Vec<Val> {
        let mut all = Vec::new();
        while self.is_link(list) && (all.is_empty() || !self.count(list).is_multiple_of(32)) {
            all.push(self.part(list, 1));
            list = self.part(list, 0);
        }
        all.push(list);
        all
    }

    /// The longest front that two lists have in common.
    pub fn common(&self, a: Val, b: Val) -> Val {
        let n = self.count(a).min(self.count(b));
        let (mut a, mut b) = (self.cut(a, n), self.cut(b, n));
        while a != b && self.is_link(a) && self.is_link(b) {
            let k = if self.part(a, 2) == self.part(b, 2) {
                0
            } else {
                2
            };
            (a, b) = (self.part(a, k), self.part(b, k));
        }
        if a == b { a } else { Val::NONE }
    }

    /// The entries from level `from` on, the oldest first.
    pub fn entries_from(&self, mut list: Val, from: u32) -> Vec<Val> {
        let mut all = Vec::new();
        for n in (from + 1..=self.count(list)).rev() {
            list = self.cut(list, n);
            all.push(self.last(list, n));
        }
        all.reverse();
        all
    }

    pub fn push_on(&mut self, at: Scope, v: Val) -> Scope {
        let list = self.link(at.list, v, 0);
        Scope { list, ..at }
    }

    pub fn push_all(&mut self, at: Scope, vs: impl IntoIterator<Item = Val>) -> Scope {
        vs.into_iter().fold(at, |at, v| self.push_on(at, v))
    }

    /// The value at a de Bruijn level; `NONE` where a closure holds none.
    #[inline]
    pub fn at_level(&self, at: Scope, level: u32) -> Val {
        self.last(self.cut(at.list, level + 1), level + 1)
    }

    /// The same at an index.
    #[inline]
    pub fn at_index(&self, at: Scope, ix: u32) -> Val {
        self.at_level(at, self.count(at.list) - 1 - ix)
    }

    /// What a closure (Π, λ, record or extension type, cases, thunk, line) holds, for the parts of its text.
    #[inline]
    #[track_caller]
    pub fn scope_of(&self, clo: Val) -> Scope {
        self.assert_kind_in_tests(clo, Kind::is_closure);
        let (t, lv) = (Tm(self.aux(clo)), Lenv::of(self.part(clo, 0)));
        let whole = self.terms.rooted(t) && self.count(self.part(clo, 1)) == self.count(clo);
        let list = if whole { self.part(clo, 1) } else { clo };
        Scope { list, lv }
    }

    pub fn subst_scope(&mut self, at: Scope, s: Subst) -> Scope {
        let list = match self.is_link(at.list) || at.list.flags() & s.dom == 0 {
            true => self.subst(at.list, s),
            false => self.map_list(at.list, (s.dom, false), &mut |m, x| m.subst(x, s)),
        };
        let lv = self.subst_lv(at.lv, s);
        Scope { list, lv }
    }

    /// A frame in which `t` finds its variables: `more`, the innermost last, under `at`. Whoever asks puts `sp` back.
    #[inline]
    fn laid(&mut self, at: Scope, more: &[Val], t: Tm, under: bool) -> Env {
        let (k, n) = (more.len() as u32, self.count(at.list));
        if self.terms.rooted(t) {
            let all = self.terms.loose(t) - u32::from(under);
            assert!(all == 0 || all == n + k, "a blank out of its depth");
            let list = if all == 0 { Val::NONE } else { at.list };
            let env = self.lay_rooted(t, under, at.lv, list, k, |_, _, _| Val::NONE);
            let slots = (env.top - all.min(k) as usize..env.top).rev();
            (slots.zip(more.iter().rev())).for_each(|(at, v)| self.slot(at).set(v.0));
            return env;
        }
        let list = std::cell::Cell::new(at.list);
        self.lay(t, under, at.lv, |m, _, x| match x.checked_sub(k) {
            None => more[(k - 1 - x) as usize],
            Some(x) => {
                list.set(m.cut(list.get(), n - x));
                let v = m.last(list.get(), n - x);
                m.peek_blank(v)
            }
        })
    }

    /// The value of a term, with calls folded.
    #[inline]
    pub fn eval_in(&mut self, at: Scope, t: Tm) -> Val {
        self.eval_with(at, &[], t)
    }

    /// The same under further variables, the innermost last.
    pub fn eval_with(&mut self, at: Scope, more: &[Val], t: Tm) -> Val {
        if let Some(x) = self.terms.var(t) {
            let v = match x.checked_sub(more.len() as u32) {
                None => more[more.len() - 1 - x as usize],
                Some(x) => self.at_index(at, x),
            };
            return self.peek(v);
        }
        if self.terms.loose(t) == 0 && !self.terms.rooted(t) {
            let v = self.closed(at.lv, t);
            return self.peek(v);
        }
        let mark = self.sp;
        let env = self.laid(at, more, t, false);
        let v = self.run(env, t, Mode::Folded);
        self.sp = mark;
        v
    }

    /// The value, or a cell for it where that costs less.
    #[inline]
    pub fn later_in(&mut self, at: Scope, t: Tm) -> Val {
        self.later_with(at, &[], t)
    }

    pub fn later_with(&mut self, at: Scope, more: &[Val], t: Tm) -> Val {
        if self.terms.var(t).is_some() {
            return self.eval_with(at, more, t);
        }
        if self.terms.loose(t) > 0 || self.terms.rooted(t) {
            return self.in_frame(at, more, t, false, Self::later);
        }
        // (a closed text is one value, however long ago it was met)
        let key = [
            Self::trim(at.lv, self.terms.flags(t)).word().0,
            2 << 32 | u64::from(t.0),
        ];
        if self.closed_values.get(key) == Val::NONE.0 {
            let v = self.in_frame(at, &[], t, false, Self::later);
            self.closed_values.put(key, v.0);
        }
        Val(self.closed_values.get(key))
    }

    /// A cell for the value, whatever it would cost.
    pub fn put_off_with(&mut self, at: Scope, more: &[Val], t: Tm) -> Val {
        self.in_frame(at, more, t, false, |m, env, t| m.close(Kind::Thunk, env, t))
    }

    /// A cell for the value, but for a variable.
    pub(crate) fn put_off_in(&mut self, at: Scope, t: Tm) -> Val {
        match self.terms.var(t) {
            Some(x) => self.at_index(at, x),
            None => self.in_frame(at, &[], t, false, |m, env, t| m.close(Kind::Thunk, env, t)),
        }
    }

    /// The function of a dimension whose body is `t`.
    pub fn line_in(&mut self, at: Scope, t: Tm) -> Val {
        self.in_frame(at, &[], t, true, Self::short_line)
