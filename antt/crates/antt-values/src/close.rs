



































                        || f.tag() == Tag::Lam && self.is_line_of_values(f)
                    ..env
                    // a line of dimensions or of cofibrations is applied in the texts of the Kan rules alone
                    few.extend(self.written(c, false).filter_map(|x| x.checked_sub(under)))
                    let f = self.get(env, x);
                    let waits = f.tag() == Tag::Cell && self.is_put_off(f);
                    light && (f.stuck() || waits)
                    top: env.top - 1 - x as usize,
                0 => few.extend(self.free(c, false).filter_map(|x| x.checked_sub(under))),
                _ => all = merged(&all, self.listed(c, 0), under),
                _ => false,
                _ if self.terms.loose(c) <= under => {}
                _ if self.terms.rooted(c) && self.terms.written(c).2.is_some() => {
                Def(..) | Data(..) | Record(..) => light,
                Elim(..) => true,
                Env {
                false
                false => Val::NONE,
                Kind::Cases,
                let v = self.later_slow(outer, t);
                list = self.cut(list, all - x);
                return self.cof_as_written(env, t);
                return self.last(self.cut(parts.get(1), all - x), all - x);
                return self.later(env, x);
                self.last(list, all - x)
                self.meter.probe();
                self.settle_argument(cases.payload(), v);
                Tm(cases.payload() as u32),
                true => parts.get(1 + (mask & ((1 << x) - 1)).count_ones() as usize),
                v
                value(self, k, x)
                Var(x) => {
                }
                }
                },
            ((_, mask, far), first) = (self.terms.written(t), 2);
            ),
            [lv, list].into_iter().chain(values),
            _ => self.mk_frame(Kind::Elim, sort, self.get(env, x + 1), [cases]),
            _ => true,
            all.push(y);
            App(f, _) => match self.terms.node(f) {
            ARGUMENT => self.put_off(cases.payload()).unwrap_or_else(|(outer, t)| {
            CASES => self.close(
            Con(..) | Rec(..) | InS(_) | Sub(..) | Coe(_) => light,
            env
            Eq(..) | And(..) | Or(..) | Sym(_) if self.names_lines => {
            Err((env, Tm((first >> 1) as u32)))
            Held::NONE
            if flags & term::SYM != 0 { SYM } else { 0 },
            if x >= inner {
            kind,
            kind.tag(),
            let (all, inner) = self.around(t, false);
            let (all, inner) = self.around(t, under);
            let from = |m: &mut Self, _, x| m.pass_on(env, x);
            let list = self.link(list, x, 0);
            let list = self.root_of(env, all, all - inner);
            let list = self.root_of(env, all, all);
            let mask = mask >> by;
            let under = more + by;
            let v = if x < inner {
            let v = self.fetch(env, all - 1 - level);
            Let(..) | Big(_) | Str(_) | ExtApp(..) | OutS(_) | Sys(_) | FCoe(_) | TCoe(..)
            Levels::NONE
            list = self.link(list, v, 0);
            lv.held()
            lv.levels()
            lv: Lenv::of(lv),
            match self.terms.flags(c) & FUZZY {
            Nat(n) => return Val::nat(n),
            new.add(self, self.get(env, x));
            None => Free(Bits(0), self.listed(t, by), 0, 0..0),
            None => Free(Bits(0), self.listed(t, by), 0, 0..0),
            None => self.later_slow(env, t),
            None => self.wide[&(t, by)].binary_search(&x).ok(),
            None if self.terms.rooted(t) => Free(Bits(0), &[], 0, 0..self.terms.loose(t) - by),
            Ok(Val(first))
            own,
            parts.get(2 + k)
            Proj(r, _) => matches!(self.terms.node(r), Var(_) | Def(..)),
            return (self.enter_rooted(clo, t, under), t);
            return Free(Bits(mask >> by), &[], 0, 0..0);
            return known;
            return match x < 63 && mask >> x & 1 == 1 {
            return self.close_rooted(kind, env, t, lv, own);
            return self.lay_rooted(t, false, env.lv, list, inner, from);
            return Val::NONE;
            self.0.count_ones() as usize,
            self.close(Kind::Thunk, env, t)
            self.eval(env, t)
            self.fetch(env, x);
            self.lay(t, under, Lenv::of(parts.get(0)), |_, k, _| parts.get(k + 1)),
            self.make_now(env, x)
            self.make_now(env, x)
            self.meter.tick(known.len() as u64 / 8);
            self.raise(env, t)
            self.slot(env.top - all as usize - 1).set(list.0);
            self.slot(top - 1 - x as usize).set(v.0);
            self.slot(top - 1 - x as usize).set(value(self, k, x).0);
            self.stack(),
            self.written(t, under).take_while(|&x| x < inner),
            Self::trim(env.lv, flags).word(),
            Some(far) => Free(Bits((mask & !DEEP) >> by), far, by, 0..0),
            Some(far) => Free(Bits((mask & !DEEP) >> by), far, by, 0..0).position(|y| y == x),
            Some(far) => Free(Bits((mask - DEEP) >> by), far, by, 0..0),
            Some(self.0.count_ones() as usize),
            Some(x) => self.fetch(env, x),
            t,
            t.0,
            The(_, x) | Both(x, _) => {
            top: (first >> 33) as usize,
            unreachable!()
            v
            v
            | Cap(..) | Box(..) | V(_) | VIn(_) | VProj(_) | Moved(..) | Prim(..) | HCom(..) => {
            }
            }
            }
            }
            }
            } else {
            }),
            },
            };
            };
        &mut self,
        &mut self,
        (
        (
        (all, Some(all))
        (self.0.next()).or_else(|| far(&mut self.1, self.2).or_else(|| self.3.next()))
        (self.terms.loose(t) - by, reach.saturating_sub(by))
        )
        )
        )
        );
        );
        .iter()
        .map(|x| x - by)
        .peekable();
        all
        all.push(x);
        assert!(header.kind().is_closure());
        at.map_or(Val::NONE, |k| parts.get(first + k))
        Env { top, lv }
        Env { top, lv }
        few.sort_unstable();
        for (c, more) in self.terms.kids(t) {
        for (k, x) in self.free(t, under).enumerate() {
        for (k, x) in self.written(t, under).enumerate() {
        for level in self.count(list)..keep {
        for x in free {
        for x in free.clone() {
        free.clone().for_each(|x| _ = self.fetch(env, x));
        if env.top == self.sp {
        if flags & FUZZY != 0 && self.terms.rooted(t) {
        if keep == 0 {
        if let Some(&known) = self.wide.get(&(t, by)) {
        if lv == Val::NONE {
        if mask < DEEP && self.terms.flags(t) & FUZZY == 0 {
        if mask < DEEP && self.terms.flags(t) & FUZZY == 0 {
        if matches!(v.as_unmade(), None | Some((_, ARGUMENT))) {
        if now {
        if self.terms.rooted(body) && self.terms.written(body).0 == 0 {
        if self.terms.rooted(t) {
        if self.terms.rooted(t) {
        if self.terms.rooted(t) {
        if v.as_unmade().is_none() {
        inner: u32,
        Lenv::new(levels, held)
        let ((_, mask, far), by) = (self.terms.written(t), u32::from(under));
        let (all, inner) = self.around(t, under);
        let (cases, sort) = self.get(env, x).as_unmade().expect("not made");
        let (first, lv) = (self.slot(at).get(), Val(self.slot(at + 1).get()));
        let (flags, under) = (self.terms.flags(t), kind == Kind::Line);
        let (header, parts) = (self.header(clo), self.words_of(clo));
        let (header, parts) = (self.header(clo), self.words_of(clo));
        let (lv, inner) = (Lenv::of(parts.get(0)), self.around(t, under).1);
        let (lv, own) = (
        let (mask, by) = (self.terms.mask(t), u32::from(under));
        let (mut few, mut all) = (Vec::new(), Vec::new());
        let (mut mask, by, mut first) = (self.terms.mask(t), u32::from(under), 1);
        let (stack, free) = (
        let (t, under) = (Tm(header.aux()), header.kind() == Kind::Line);
        let (t, under) = (Tm(header.aux()), header.kind() == Kind::Line);
        let all = merged(&all, &few, 0);
        let all = self.0.size_hint().0 + self.1.len() + self.3.len();
        let all = self.out().mk(Node::Big(&all));
        let all = self.terms.loose(t) - u32::from(under);
        let all = self.terms.loose(t);
        let at = match far {
        let by = u32::from(under);
        let env = Env {
        let env = if own { env } else { self.raise(env, t) };
        let far = |list: &mut &[u32], by| Some(list.split_off_first()? - by);
        let free = self.free(t, under);
        let held = if flags & term::SYM != 0 {
        let it = (self.0 != 0).then(|| self.0.trailing_zeros())?;
        let levels = if flags & term::LEVEL != 0 && !lv.levels().stand_for_themselves() {
        let light = self.terms.weight(t) <= LIGHT;
        let list = self.root_of(env, all, all - inner);
        let made = match sort {
        let mut far = self.terms.far(t);
        let mut list = self.cut(root, keep);
        let mut new = self.begin_object(kind.tag(), own, 1 + free.size_hint().0);
        let Node::Big(all) = self.terms.node(all) else {
        let now = match self.terms.node(t) {
        let own = env.top == self.sp && env.top > entry + all as usize;
        let own = own | self.lv_bit(Lenv::of(lv)) | if self.terms.hole(t) { META } else { 0 };
        let parts = self.parts(clo);
        let reach = self.terms.written(t).0;
        let root = Val(self.slot((env.top - all as usize).wrapping_sub(1)).get());
        let thunk = self.close(Kind::Thunk, env, t);
        let top = self.sp + all as usize;
        let top = self.sp + self.terms.loose(t).saturating_sub(under.into()) as usize;
        let under = kind == Kind::Line;
        let v = self.get(env, x);
        let v = self.get(env, x);
        let values = free.map(|x| stack.get(env, x));
        list
        lv: Lenv,
        lv: Lenv,
        made
        match far {
        match self.terms.far(t) {
        match self.terms.var(t) {
        mut list: Val,
        new.add(self, lv);
        self.0 &= self.0 - 1;
        self.assert_kind(list, |it| it == Kind::Link);
        self.assert_kind_in_tests(clo, Kind::is_closure);
        self.bind(env, x)
        self.close(Kind::Line, env, t)
        self.end_object(new, kind, kind.tag(), t.0)
        self.lay(t, false, env.lv, |m, _, x| m.pass_on(env, x))
        self.lay_rooted(t, under, lv, parts.get(1), inner, |_, k, _| {
        self.make(
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.tick(1 + all.len() as u64 / 4);
        self.mk(Kind::Delay, 0, [thunk])
        self.push(env.lv.word());
        self.push(list);
        self.push(Val::nat((env.top as u64) << 32 | u64::from(t.0)));
        self.raise_sp(top);
        self.raise_sp(top);
        self.slot(at + 1).set(Val::NONE.0);
        self.slot(at).set(v.0);
        self.slot(env.top - 1 - x as usize).set(made.0);
        self.wide.insert((t, by), all);
        Some(it)
        t: Tm,
        t: Tm,
        under: bool,
        under: bool,
        use Node::*;
        value: impl Fn(&mut Self, usize, u32) -> Val,
        value: impl Fn(&mut Self, usize, u32) -> Val,
        while let Some(y) = b.next_if(|&y| y < x) {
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
        } else {
        } else {
        })
        };
        };
        };
        };
        };
        };
        };
    #[cold]
    #[cold]
    #[cold]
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
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    ) -> Env {
    ) -> Env {
    /// [lenv, the list, the variables that are written out and not in it…]
    /// `let` in a rooted text: the list takes the variable at once, so that a run of them costs no more than its length.
    /// A closure's node and environment. Whoever asks puts `sp` back.
    /// A frame for a rooted text over this list. `value` gives the innermost `inner` variables by place and index.
    /// A frame in which the free variables of `t` have the values that `value` gives by place and index.
    /// A function of one more variable.
    /// A partial element: `t` is evaluated when it is applied.
    /// A rooted text runs in a frame under which lies a list of its oldest variables; of these the frame has only
    /// A variable's value, which is made if it has not been.
    /// An environment on top of the stack in which `t` has the value that it has in `env`.
    /// cofibration or a proof is never a cell.
    /// How many variables are around a rooted text, and how many of the innermost no blank shares.
    /// Lays an argument's text and environment on the stack.
    /// The closure of this kind. Of a `Line`, `t` stands under one more variable than `env` has.
    /// The free variables of `t`; of a rooted text all below its bound. `under`: but for the innermost.
    /// The same for a slot of a higher frame, where an argument may go on waiting.
    /// The value of a term, or a cell for it where that would cost more than the cell. A dimension, a
    /// The value that a closure holds for the variable `x` around its text; `NONE` if it holds none.
    /// The variables that a rooted text writes out.
    /// The variables that are written in a text whose node does not list them.
    /// those that the text writes out. The first `keep` of the `all` variables of such a frame, as a list.
    /// What lies at that place now: the value, or still those.
    /// What of `lv` a text with these flags reads.
    all
    all.dedup();
    all.extend(b);
    fn around(&self, t: Tm, under: bool) -> (u32, u32) {
    fn close_rooted(&mut self, kind: Kind, env: Env, t: Tm, lv: Val, own: u64) -> Val {
    fn enter_rooted(&mut self, clo: Val, t: Tm, under: bool) -> Env {
    fn later_slow(&mut self, env: Env, t: Tm) -> Val {
    fn listed(&mut self, t: Tm, by: u32) -> &'h [u32] {
    fn make_now(&mut self, env: Env, x: u32) -> Val {
    fn next(&mut self) -> Option<u32> {
    fn next(&mut self) -> Option<u32> {
    fn size_hint(&self) -> (usize, Option<usize>) {
    fn size_hint(&self) -> (usize, Option<usize>) {
    for &x in a {
    let mut all = Vec::with_capacity(a.len() + b.len());
    let mut b = b[b.partition_point(|&x| x < by)..]
    pub fn close(&mut self, kind: Kind, env: Env, t: Tm) -> Val {
    pub fn delay(&mut self, env: Env, t: Tm) -> Val {
    pub fn enter(&mut self, clo: Val) -> (Env, Tm) {
    pub fn fetch(&mut self, env: Env, x: u32) -> Val {
    pub fn free(&mut self, t: Tm, under: bool) -> Free<'h> {
    pub fn later(&mut self, env: Env, t: Tm) -> Val {
    pub fn lay(
    pub fn line(&mut self, env: Env, t: Tm) -> Val {
    pub fn on_top(&mut self, env: Env, t: Tm) -> Env {
    pub fn trim(lv: Lenv, flags: u8) -> Lenv {
    pub(crate) fn held_at(&self, clo: Val, x: u32) -> Val {
    pub(crate) fn lay_rooted(
    pub(crate) fn let_rooted(&mut self, env: Env, t: Tm, body: Tm, x: Val, entry: usize) -> Env {
    pub(crate) fn pass_on(&mut self, env: Env, x: u32) -> Val {
    pub(crate) fn put_aside(&mut self, env: Env, t: Tm) {
    pub(crate) fn put_off(&self, at: usize) -> Result<Val, (Env, Tm)> {
    pub(crate) fn raise(&mut self, env: Env, t: Tm) -> Env {
    pub(crate) fn root_of(&mut self, env: Env, all: u32, keep: u32) -> Val {
    pub(crate) fn settle_argument(&self, at: usize, v: Val) {
    pub(crate) fn written(&mut self, t: Tm, under: bool) -> Free<'h> {
    type Item = u32;
    type Item = u32;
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
/// Of two lists that ascend, the second less `by`.
/// The set bits of a mask, the lowest first.
/// Those, then the numbers of a list, each less the third, then a range.
const LIGHT: u8 = 24;
fn merged(a: &[u32], b: &[u32], by: u32) -> Vec<u32> {
impl Iterator for Bits {
impl Iterator for Free<'_> {
impl<'h> Machine<'h> {
pub struct Bits(pub u64);
pub struct Free<'h>(Bits, &'h [u32], u32, std::ops::Range<u32>);
use crate::held::Held;
use crate::machine::Machine;
use crate::term::{self, DEEP, FUZZY, Levels, Node, Tm};
use crate::value::*;
}
}
}
}
