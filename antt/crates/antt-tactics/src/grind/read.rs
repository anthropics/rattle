// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! From a value to its term. The reading is a loop, so no depth of value fills the stack.

use super::code::Part;
use super::equal::{READ, TERMS};
use super::terms::{Code, Head, N};
use super::told::{Count, OrBroken};
use super::{Search, Try};
use crate::int::Int;
use crate::omega::kit::{K, Numerals};
use crate::tc::RIGID;
use antt_values::cube::FIELDS;
use antt_values::value::{ATOMS, OPEN};
use antt_values::{Binder, Cx, DataId, Kind, Lenv, Machine, Node, Ren, Set, Tag, Tm, Val, View};

/// How many constructors and records in a row are read, as a rule and under `Means::far`, and how many codes one inside the other,
/// as a rule and under `Means::deep_code`. What lies below is left unread.
const IN_A_ROW: u16 = 10;
const FAR: u16 = 256;
const CODES: [u8; 2] = [3, 100];
/// How many terms of any kind are read one inside the other.
const DEEP: u32 = 2_000;
/// The steps in which a value that stands in code or far down must come to its head form: a hundredth of the search's, within these.
const IN_CODE: [u64; 2] = [300, 3_000];
/// How many calls are noted that have computed to one term.
const CALLS: usize = 16;
/// The steps for a value far down that is read at last; a third of them for one that an instance brings.
const FAR_DOWN: u64 = 30_000;
/// The steps in which to see what type a text gives to its part.
const BY_USE: u64 = 2_000;
/// How many of a call's arguments and their fields are gone through for the type of a value.
const IN_A_CALL: usize = 24;
/// So many calls at a value's head are opened one by one, so that a power is seen before it is computed.
const OPENED: u32 = 8;

/// What tells the type of a value, if that should be wanted.
#[derive(Clone, Copy)]
enum Place {
    Is(Val),
    /// argument k of an application or a constant
    Argument(Val, u32),
    /// index k of a match
    Index(Val, u32),
    /// field k of a value of this type
    Field(Val, Val, u32),
    /// a part of a closure, which comes with its type and the call that has computed to it
    Left((Val, Val), Val, Tm),
}

#[derive(Clone, Copy)]
struct Ask {
    v: Val,
    place: Place,
    row: u16,
    codes: u8,
    /// how many terms stand around it
    deep: u32,
    /// it stands in code or far down, and is computed only if that is quick
    quick: bool,
    /// the steps in which it has to come to its head form, if these are bounded
    most: Option<u64>,
    /// it is the cases of a match of this sort, and its place holds the call that computed to the match
    cases: Option<u32>,
}

/// A term whose parts are being read.
struct Begun {
    of: Val,
    is: Is,
    parts: usize,
    forms: [Val; 2],
    /// set if the value does not tell its type: that type, or `NONE`
    typed: Option<Val>,
}

enum Is {
    Head(Head),
    Cases(Head, u32),
    /// the function, then its arguments
    Applied,
    /// the value is read as its one part
    Part,
}

enum Work {
    Read(Ask),
    Make(Begun),
}

impl Begun {
    fn new((of, is): (Val, Is), parts: usize, forms: [Val; 2], typed: Option<Val>) -> Begun {
        Begun {
            of,
            is,
            parts,
            forms,
            typed,
        }
    }
}

impl Ask {
    fn part(self, v: Val, place: Place) -> Ask {
        Ask {
            v,
            place,
            row: 0,
            deep: self.deep + 1,
            cases: None,
            ..self
        }
    }

    fn told(self, v: Val) -> Ask {
        self.part(v, Place::Is(Val::NONE))
    }

    /// The type of a value that does not tell it.
    fn its_type(self, ty: Val) -> Ask {
        Ask {
            codes: 0,
            deep: 0,
            quick: true,
            ..self.told(ty)
        }
    }
}

impl Search<'_, '_, '_> {
    /// The term of a value of type `ty`, which may be `NONE` if the value is a type or tells its type. It is not yet in sight.
    pub fn read(&mut self, v: Val, ty: Val) -> N {
        self.read_at(v, Place::Is(ty))
    }

    fn read_at(&mut self, v: Val, place: Place) -> N {
        self.read_within(v, place, None)
    }

    /// `most`: the steps in which each part has to come to its head form, or else is left unread.
    fn read_within(&mut self, v: Val, place: Place, most: Option<u64>) -> N {
        self.probe();
        if let Some(&known) = self.terms.read.get(&v) {
            return known;
        }
        let first = Ask {
            v,
            place,
            row: 0,
            codes: 0,
            deep: 0,
            quick: false,
            most,
            cases: None,
        };
        let (mut work, mut done) = (vec![Work::Read(first)], Vec::new());
        while let Some(next) = work.pop() {
            match next {
                // Terms that wait for their parts count as nested computations.
                Work::Read(_) if !self.tc.m.meter.may_nest(work.len() as u32) => {
                    antt_values::limit::limit(antt_values::Limit::Nesting)
                }
                Work::Read(ask) => done.extend(self.begin(ask, &mut work)),
                Work::Make(it) => {
                    let from = done.len() - it.parts;
                    let n = self.finish(&it, &done[from..]);
                    done.truncate(from);
                    done.push(n);
                }
            }
        }
        done[0]
    }

    /// The values of the variables that a λ names only inside calls: they come into sight with it, though the calls do not.
    pub fn named_in_calls(&mut self, n: N) -> Vec<N> {
        let mut all = Vec::new();
        for (closure, call) in self.terms.closures.get(&n).cloned().unwrap_or_default() {
            let plan = self.code_plan(Code::Lam, closure);
            let text = self.tc.m.text_in(closure);
            let free = Vec::from_iter(self.tc.m.free(text, false));
            for (x, v) in (free.into_iter()).zip(self.tc.m.parts(closure).from(1).iter()) {
                let is_a_part =
                    (plan.parts.iter()).any(|it| self.tc.m.terms.var(it.text) == Some(x));
                if !is_a_part && self.is_in_scope(v) {
                    let (ty, x) = (self.type_of(n), self.tc.m.out().var(x));
                    all.push(self.read_at(v, Place::Left((closure, ty), call, x)));
                }
            }
        }
        all
    }

    /// Reads an unread value one stretch further, unless it is slow to compute.
    pub fn read_on(&mut self, n: N) -> N {
        let Head::Unread(v) = self.head(n) else {
            return n;
        };
        if self.far_head(n).is_none() {
            return n;
        }
        let (ty, most) = (
            self.type_of(n),
            if self.node(n).holes {
                IN_CODE[0]
            } else {
                FAR_DOWN
            },
        );
        let it = self.read_within(v, Place::Is(ty), Some(most));
        self.note_twins(n, it);
        it
    }

    /// Notes the call of a definition that has computed to the term.
    fn came_of(&mut self, n: N, shown: Val) {
        let (m, val) = (&*self.tc.m, self.node(n).val);
        let shut = || m.kind_of(val) == Some(Kind::Rigid) && m.aux(val) == m.aux(shown);
        if m.kind_of(shown) == Some(Kind::Call) && !shut() {
            let all = self.terms.calls.entry(n).or_default();
            if all.len() < CALLS && !all.contains(&shown) {
                all.push(shown);
            }
        }
    }

    /// The call as it is written: its definition, applied. It converts with what the call computes to.
    pub fn call_as_written(&mut self, call: Val) -> N {
        let View::Call(d, lv, args) = self.view(call) else {
            unreachable!("a call")
        };
        let (name, levels) = (self.tc.m.call_value(d, lv, &[]), self.tc.m.levels_at(call));
        let mut f = self.node_of(Head::Const(d, levels), &[], [name; 2], Val::NONE);
        for k in 0..args.len() {
            let x = self.read_at(args.get(k), Place::Argument(call, k as u32));
            let front = self.tc.m.like(call, self.tc.m.parts(call).to(k + 2).iter());
            f = self.node_of(Head::App, &[f, x], [front; 2], Val::NONE);
        }
        f
    }

    fn note_twins(&mut self, unread: N, read: N) {
        self.terms.twins.insert(unread, read);
        self.terms.twins.entry(read).or_insert(unread);
    }

    /// A late means: reads the unread values that soon come to a number, a stuck term or a constant; failing those, to code.
    pub fn read_far_down(&mut self) -> Try<bool> {
        let unread = |&n: &N| matches!(self.head(n), Head::Unread(_)) && self.is_added(n);
        let all = Vec::from_iter(self.terms.left.iter().copied().filter(unread));
        for code in [false, true] {
            let mut any = false;
            for &n in &all {
                let Some(head) = self.far_head(n) else {
                    continue;
                };
                let plain = head.stuck() || matches!(head.tag(), Tag::Nat | Tag::Lit | Tag::Con0);
                let suc = matches!(self.view(head), View::Con(c, _) if c == self.kit.suc);
                let built = matches!(head.tag(), Tag::Con | Tag::Rec);
                any |= (plain || suc || code && !built) && self.show_unread(n);
            }
            self.has_steps()?;
            if any {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn far_head(&mut self, n: N) -> Option<Val> {
        let v = (!self.terms.slow.contains(&n)).then(|| self.node(n).val);
        let head = v.and_then(|v| self.tc.a_look(FAR_DOWN, |tc| tc.m.force(v)));
        self.terms.slow.extend(head.is_none().then_some(n));
        head.or_broken(&self.broken)
    }

    /// The type that the value tells before it is computed.
    fn type_before(&mut self, v: Val) -> Option<Val> {
        let v = v.waits().then(|| self.tc.m.open(v))?;
        self.tc.own_type(v)
    }

    fn type_at(&mut self, v: Val, place: Place) -> Val {
        let ty = self.type_of_place(v, place).some();
        ty.or_else(|| self.type_before(v)).unwrap_or(Val::NONE)
    }

    /// Its type by the place that it has among the arguments of the call, or in their fields.
    fn type_in_the_call(&mut self, v: Val, call: Val) -> Option<Val> {
        let args = self.tc.m.parts(call.some()?).from(1);
        let placed = |(x, k)| (x, Place::Argument(call, k));
        let mut todo = Vec::from_iter(args.iter().zip(0..).map(placed));
        for at in 0..IN_A_CALL {
            let (x, place) = *todo.get(at)?;
            let known = self.tc.as_known(x);
            if x == v || known == v {
                return self.type_of_place(x, place).some();
            } else if matches!(known.tag(), Tag::Con | Tag::Rec) {
                let ty = self.type_of_place(x, place);
                let ty = self.force(ty);
                let fields = self.tc.m.parts(known).iter().zip(0..);
                todo.extend(fields.map(|(y, k)| (y, Place::Field(ty, known, k))));
            }
        }
        None
    }

    /// What `work` gives within so many steps. Running out of them does not count as a bound that the call has met.
    pub fn at_a_look<T>(&mut self, steps: u64, work: impl FnOnce(&mut Self) -> T) -> Option<T> {
        let met = self.tc.met_a_bound;
        let done = crate::tc::within(self, |it| it.tc, steps, work);
        self.tc.met_a_bound = met;
        done.or_broken(&self.broken)
    }

    fn type_of_place(&mut self, v: Val, place: Place) -> Val {
        self.probe();
        let m = &mut *self.tc.m;
        match place {
            Place::Is(ty) => ty,
            Place::Argument(whole, k) => {
                let (ty, args) = m.function(whole);
                m.along(ty, args.to(k as usize), true)
            }
            Place::Index(frame, k) => {
                let whole = m.elim_whole(frame, 0);
                let (ty, args) = m.function(whole);
                let before = args.len() - (m.parts(frame).len() - 2) + k as usize;
                m.along(ty, args.to(before), true)
            }
            Place::Field(ty, value, k) => self.type_of_field(ty, value, k as usize),
            Place::Left(code, call, part) => {
                let ty = (self.type_before(v)).or_else(|| self.type_in_the_call(v, call));
                let opened = self.tc.m.open(v);
                let used = |s: &mut Self| s.type_by_use(code, part, opened);
                let ty = ty.or_else(|| self.at_a_look(BY_USE, used)?);
                // (last, since the value may stand at another type here)
                let met = self.terms.type_met.get(&opened).copied();
                let fits = |&it: &Val| self.is_in_scope(it) || self.tc.names_a_rigid(opened);
                let ty = ty.or_else(|| met.filter(fits));
                ty.unwrap_or(Val::NONE)
            }
        }
    }

    /// The value with calls folded, its head form, and the last call that was opened. None if it had few steps and needs more.
    fn head_forms(&mut self, ask: Ask) -> Option<[Val; 3]> {
        let work = |s: &mut Self| {
            let folded = s.tc.fold(ask.v);
            let (mut v, mut last) = (folded, Val::NONE);
            for _ in 0..OPENED {
                if let (Tag::Flex, View::Elim(_, on, ..) | View::App(on, _) | View::Proj(on, _)) =
                    (v.tag(), s.view(v))
                {
                    // Forcing puts the head form in place of what is applied, projected or matched, so the folded form is noted first.
                    let head = s.force(on);
                    if head.neutral() {
                        s.terms.folded.insert(head, on);
                        break;
                    }
                    let next = s.tc.m.replay(v, head);
                    v = s.tc.m.open(next);
                    continue;
                } else if v.tag() != Tag::Call {
                    break;
                } else if s.tc.m.kind(v) == Kind::Op {
                    if s.is_too_costly(v) {
                        return [folded, v, last];
                    }
                    break;
                }
                last = v;
                let next = s.tc.m.step(v);
                v = s.tc.m.open(next);
            }
            let v = s.force(v);
            [folded, s.as_a_lambda(v).unwrap_or(v), last]
        };
        // (what an instance brings may compute for long at large numerals)
        let brought = self.terms.brought.tall > 0 && !self.reads_at_length();
        match (ask.v.waits(), ask.quick) {
            // (a hypothesis that the goal binds is first met as a part of its code)
            (true, true) if self.reads_at_length() => {
                self.at_a_look(self.until.saturating_sub(self.steps()) / 8, work)
            }
            (true, true) => {
                self.at_a_look((self.how.steps / 100).clamp(IN_CODE[0], IN_CODE[1]), work)
            }
            (true, false) if let Some(most) = ask.most => self.at_a_look(most, work),
            (true, false) if brought => self.at_a_look(FAR_DOWN / 3, work),
            _ => Some(work(self)),
        }
    }

    /// A power or a left shift at numerals for which the steps that are left cannot pay.
    fn is_too_costly(&mut self, call: Val) -> bool {
        let View::Call(d, _, args) = self.view(call) else {
            return false;
        };
        let power = self.kit.operation(d);
        if args.len() != 2 || power.is_some_and(|it| it != K::Pow) {
            return false;
        }
        let y = self.force(args.get(1));
        if y.as_nat().is_some_and(|it| it < 64)
            || power.is_none() && !self.tc.name_of(d.0).ends_with("shift_left")
        {
            return false;
        }
        self.tc.number(y).is_some_and(|y| {
            let x = self.force(args.get(0));
            let x = self.tc.number(x);
            x.is_some_and(|x| self.costs_too_much(power.is_some(), &x, &y))
        })
    }

    /// Whether the steps left cannot pay for `x ^ y`, or for `x` shifted left by `y`.
    pub fn costs_too_much(&mut self, power: bool, x: &Int, y: &Int) -> bool {
        let bits = u128::from(x.bits());
        let by = y.to_i128().map_or(u128::MAX, |it| it as u128);
        if bits <= u128::from(power) {
            return false;
        }
        let two = !power || *x == Int::pow2(x.bits() - 1);
        let all = match power {
            true => (bits - u128::from(two)).saturating_mul(by),
            false => bits.saturating_add(by),
        };
        let limbs = all / 64 + 1;
        let cost = match two && all <= 1 << 23 {
            true => limbs,
            false => limbs.saturating_mul(limbs) / 3,
        };
        let left = |end: u64| u128::from(self.tc.more(end.saturating_sub(self.steps())));
        if all > 1 << 30 || cost > left(self.until.max(self.ends)) {
            self.broken.at(Count::Steps);
            return true;
        } else if cost > left(self.until) / 2 {
            self.spares_the_tries(2 * cost as u64);
        }
        false
    }

    /// The search is about to end, and what is new is left unread.
    pub fn reads_no_more(&self) -> bool {
        self.terms.counted / READ > self.most(TERMS) || self.tries == 0 && self.has_steps().is_err()
    }

    /// The term if it is at hand; else the work for it is pushed.
    fn begin(&mut self, ask: Ask, work: &mut Vec<Work>) -> Option<N> {
        self.toil(1);
        if let Some(sort) = ask.cases {
            return self.begin_cases(ask, sort, work);
        }
        if let Some(&known) = self.terms.read.get(&ask.v) {
            return Some(known);
        }
        if ask.deep > 0 && self.reads_no_more() {
            // The top is still read, since callers count on its head.
            let untold = self.node_of(Head::Untold, &[], [Val::NONE; 2], Val::NONE);
            return Some(self.node_of(Head::Unread(ask.v), &[untold], [ask.v; 2], Val::NONE));
        }
        let place = self.keeps_its_type(ask.v).map_or(ask.place, Place::Is);
        let far = match self.how.means.far || !self.may_be_put_off() {
            true => FAR,
            false => IN_A_ROW,
        };
        let (down, built) = (ask.row > far, |v: Val| {
            matches!(v.tag(), Tag::Con | Tag::Rec)
        });
        let ask = Ask {
            quick: ask.quick || down,
            ..ask
        };
        let forms = match ask.deep > DEEP && (ask.deep > 4 * DEEP || !self.reads_at_length())
            || down && built(self.tc.as_known(ask.v))
        {
            true => None,
            false => self.head_forms(ask),
        };
        let Some([shown, v, last]) = forms.filter(|it| !(down && built(it[1]))) else {
            return self.unread(ask, place, work);
        };
        if let Some(&known) = self.terms.read.get(&v) {
            self.terms.read.insert(ask.v, known);
            self.came_of(known, shown);
            return Some(known);
        }
        let (mut parts, mut typed, mut is) = (Vec::new(), false, None);
        let mut of_type = Val::NONE;
        let arguments = |whole: Val, args: antt_values::Run| {
            let each = args.iter().zip(0..);
            Vec::from_iter(each.map(|(x, k)| ask.part(x, Place::Argument(whole, k))))
        };
        let folded = |s: &Self, v| s.terms.folded.get(&v).copied().unwrap_or(v);
        let code = ask.codes >= CODES[usize::from(self.how.means.deep_code)];
        match self.view(v) {
            View::Nat(_) | View::Big => {
                let n = self.tc.number(v).expect("a numeral");
                let it = self.numeral_term(&n);
                self.came_of(it, shown);
