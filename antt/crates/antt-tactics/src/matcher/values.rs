























                    (d, s) == (e, t)
                    frames.extend(args.iter().rev().map(Frame::App));
                    let f = self.m.open(f);
                    let kids = terms.children(x).len();
                    let moved = self.m.placed(id, at.list, self.m.count(own));
                    let own = self.m.common(self.m.row(id).cx.env.list, at.list);
                    return self.m.apps(f, args.to(args.len() - left).iter());
                    return self.m.call(d, lv, args.to(args.len() - left));
                    self.m.open_blanks_of(self.m.text_in(v), &mut named);
                    terms.tag(x) == terms.tag(y) && kids > 0 && kids == terms.children(y).len()
                    work.extend(moved.iter().rev().map(|it| it.1));
                    work.extend(self.m.parts(v).iter().rev());
                (Big(a), Big(b)) => a == b,
                (Blank(_), Blank(_)) => false,
                (Char(a), Char(b)) => a == b,
                (Con(c, xs), Con(d, ys)) => c == d && xs.len() == ys.len(),
                (Data(d, s, _), Data(e, t, _)) | (Elim(d, s, ..), Elim(e, t, ..)) => {
                (Def(d, _), Def(e, _)) => d == e,
                (Ext(n, _, a), Ext(m, _, b)) => n == m && a.len() == b.len(),
                (Nat(a), Nat(b)) => a == b,
                (PathCon(c, _), PathCon(d, _)) => c == d,
                (Proj(_, f), Proj(_, g)) => f == g,
                (Rec(f, _), Rec(g, _)) | (RecTy(f, _), RecTy(g, _)) => f == g,
                (Record(r, _), Record(s, _)) => r == s,
                (Str(a), Str(b)) => terms.spelling(a).eq(terms.spelling(b)),
                (Type(_), Type(_)) => true,
                (v, parts.from(2), [kind, item, sort as u32])
                _ => left -= 1,
                _ => return v,
                _ => unreachable!("cases"),
                _ => work.extend(self.m.parts(v).iter().rev()),
                _ => {
                _ => {}
                _ if self.key_of(v).is_some_and(|it| keys.contains(&it)) => return true,
                _ if self.m.is_closure(v) && self.m.terms.hole(self.m.text_in(v)) => {
                break;
                Cases | ElimPart | DataPart | RecordPart | PathConPart | Record => Data,
                Clo if of_a_proof(self.m.text_in(v)) => Delay,
                CofAnd | CofOr => CofEq,
                continue;
                HComType | StuckHCom => FHCom,
                kind => kind,
                Kind::App | Kind::Proj | Kind::ExtApp | Kind::Elim
                let sort = parts.get(1).as_nat().expect("a sort");
                Line | DimClo | Native => Clo,
                Node::Elim(d, ..) => d.0,
                return true;
                return true;
                return v;
                return v;
                self.m.kind(v),
                self.m.kind_of(on) == Some(Kind::Rigid) && self.m.aux(on) == self.m.aux(call.head);
                Some(Some(known)) => v = known,
                Str => Big,
                View::App(_, args) => left -= args.len(),
                View::App(_, args) | View::Call(.., args) | View::Rigid(.., args) => {
                View::App(f, args) if args.len() > left => {
                View::Blank(id, at) => {
                View::Call(d, lv, args) | View::Rigid(d, lv, args) => {
                View::Elim(..) => frames.push(Frame::Elim(head)),
                View::ExtApp(..) => frames.push(Frame::ExtApp(head)),
                View::Proj(_, label) => frames.push(Frame::Proj(label)),
                View::Var(_) => {}
                }
                }
                }
                }
                }
                }
                }
            && at == now
            && matches!(
            )
            0 | 1 => {
            _ => (v, parts.from(1), [kind, item, 0]),
            _ => match self.m.kind(v) {
            _ => None,
            _ => None,
            _ => return None,
            _ => self.m.aux(cases),
            cases = self.m.cell(cases);
            Frame::App(x) => Some(x),
            frames,
            head = self.m.below(head);
            head,
            if !(itself || waits) {
            if !(self.m.open_in(v) == Open::Terms || self.names_a_rigid(v)) || !seen.insert(v) {
            if !self.is_a_frame(head) {
            if !self.is_a_frame(v) {
            if left == 0 {
            if named.iter().any(|&b| keys.contains(&Key::Blank(b))) {
            Kind::Blank => Some(Key::Blank(BlankId(self.m.aux(head)))),
            Kind::Cases => (1, self.m.elim_part(v, None)),
            Kind::Cases => match self.m.node(self.m.terms.head_of(self.m.text_in(cases))) {
            Kind::Data | Kind::DataPart => (0, v),
            Kind::ElimPart => (1, v),
            Kind::PathCon | Kind::PathConPart => (3, v),
            Kind::Record | Kind::RecordPart => (2, v),
            Kind::Var if self.m.aux(head) >= RIGID => Some(Key::Rigid(self.m.aux(head))),
            let form = self.m.force(v);
            let head = self.head_of(v);
            let itself =
            let mut named = Vec::new();
            let on = self.head_of(form);
            let v = self.m.peek(v);
            let waits = form.stuck() && forms.iter().any(|&x| x.stuck() && self.head_of(x) == on);
            match (v.tag() == Tag::Cell).then(|| self.m.cell(v).some()) {
            match self.m.view(head) {
            match self.m.view(v) {
            match self.m.view(v) {
            return false;
            return head;
            return s.whole;
            self.far_head(whole, v)
            self.m.deeper();
            self.m.holds_beside(size_of::<(Val, Val, u32)>());
            self.m.kind(head) == Kind::Blank
            self.m.scope_of(v),
            self.m.tick();
            self.m.tick();
            Set::default(),
            short.filter(|&t| !terms.mentions(t, 0, n))?,
            v
            v = self.m.below(v);
            v = self.m.below(v);
            v = self.m.below(v);
            v = self.m.peek(v);
            v = self.within(TO_SHOW, |tc| tc.fold(v)).unwrap_or(v);
            Vec::from_iter((!keys.is_empty()).then_some(v)),
            View::CofSort => return 4,
            View::Con(..) => Con,
            View::Interval => return 3,
            View::Nat(_) | View::Char(_) => Big,
            View::Nothing => return 0,
            View::Star => return 2,
            View::Top | View::Bot | View::CofVar(_) | View::Symbol(_) => CofEq,
            View::Type(_) => return 5,
            View::Zero | View::One | View::Dim(_) => return 1,
            whole: v,
            || match (terms.node(x), terms.node(y)) {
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
            },
            },
        (data, self.m.aux(frame))
        (head.tag() == Tag::Call).then(|| DefId(self.m.aux(head)))
        (self.m.kind_of(v) == Some(Kind::Clo)).then_some(())?;
        );
        );
        6 + like as u8
        deep > 0 && call.arguments().any(|x| self.has_computed(x, deep - 1))
        false
        for _ in 0..FEW {
        frames.reverse();
        if forms.iter().any(|x| x.tag() == Tag::Con) {
        if let Some(&(head, at)) = self.matcher.values.heads.get(&whole)
        if self.is_a_frame(v) {
        if self.matcher.values.heads.insert(whole, (v, now)).is_none() {
        if v.meta() { self.m.moves() } else { 0 }
        if v.waits() && (closed(v) || self.m.kind(v) == Kind::Elim && closed(self.m.part(v, 0))) {
        let (at, short) = (
        let (f, args) = terms.applied(body);
        let (front, last) = args.split_at(args.len().checked_sub(n as usize)?);
        let (kind, v) = match self.m.kind_of(v)? {
        let (mut head, mut frames) = (v, Vec::new());
        let (mut work, mut seen) = (
        let (n, body) = terms.lams(self.m.text_in(v));
        let (parts, item) = (self.m.parts(v), self.m.aux(v));
        let bound = (last.iter().rev().zip(0..)).all(|(&x, k)| terms.var(x) == Some(k));
        let closed = |it: Val| it.flags() & antt_values::value::OPEN == 0;
        let data = match self.m.kind(cases) {
        let forms = Vec::from_iter(call.arguments().map(|x| self.m.force(x)));
        let head = v.waits().then(|| self.head_of(v))?;
        let like = match self.m.view(v) {
        let mut cases = self.m.part(frame, 1);
        let mut v = s.whole;
        let mut v = self.as_known(v);
        let mut v = whole;
        let now = self.moves_in(whole);
        let of_a_proof = |t| matches!(self.m.node(t), Node::Lam(antt_values::Binder::Proof(_), _));
        let short = bound.then(|| self.app(f, front));
        let Some(call) = self.spine(v).filter(|it| it.head.tag() == Tag::Call) else {
        let Some(mut left) = s.frames.len().checked_sub(n).filter(|&it| it > 0) else {
        let terms = self.m.terms;
        let terms = self.m.terms;
        let v = self.fold(v);
        loop {
        loop {
        loop {
        match self.m.kind_of(head)? {
        self.frames.iter().filter_map(|it| match *it {
        self.m.meter.probe();
        Some(match kind {
        Some(self.m.eval_with(at, &vec![Val::NONE; n as usize], short))
        Some(Spine {
        use Kind::*;
        use Node::*;
        v
        v.neutral()
        v.neutral().then_some(())?;
        v.stale() && {
        v.stuck() && self.m.kind(v) != Kind::StuckHCom
        v.tag() == Tag::Con
        while cases.tag() == Tag::Cell {
        while let Some(v) = work.pop() {
        while self.is_a_frame(v) {
        x == y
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
        }
        } else {
        })
        })
        })
        };
        };
        };
        };
        };
    #[cold]
    /// `[kind, item, sort]` with kind 0, 1, 2, 3 in that order and sort 0 for the last two. An eliminator's cases count as the eliminator at them.
    /// `None` if the value, folded or forced, is not neutral. It takes no step: whoever goes through the frames pays for them.
    /// `Val::stuck`, but false of a stuck `hcom` with no frame on it.
    /// A data type, eliminator, record type or path constructor with all or some of its arguments: the value that carries the levels, the arguments, and
    /// A number for the former of a head form, by which two are compared. Forms of one family share it: functions of a term, dimension or cofibration;
    /// An application, projection, elimination or path application of part 0. The other eliminations of the cube are heads.
    /// definition itself nor on what an argument is stuck on. Also true if that holds of an argument, down to `deep` levels. For advice.
    /// functions of a face's proof; the forms of `hcom`; cofibrations; literals; constructors; declared types and constants short of arguments.
    /// Of a folded value that can still compute: the definition at its head.
    /// of values under many frames, their heads, each with [`Tc::moves_in`] at its finding
    /// The arguments of all applications, in order.
    /// The data declaration and the sort that a [`Frame::Elim`] eliminates.
    /// The function of which a λ is the η-expansion, going by its text, over all its binders.
    /// The head with its first `n` frames; the whole if it has no more.
    /// The key of a blank or a rigid variable.
    /// The same, from the frame `v` on. It is kept until a blank is solved on which it may turn.
    /// The value as far as it has been computed already; it takes no step of evaluation. Calls stay, so that spellings can be told apart.
    /// What lies under all frames of an opened value; a call's node counts as a head. It is asked very often, also of values with thousands of frames.
    /// What was found of the value holds until this changes.
    /// Whether a clause has fired in this call: an argument computes to a constructor with fields, and the call's head form is stuck neither on the
    /// Whether a head form stands on a blank. An operation or a form of the cube that waits for one does not count.
    /// Whether it is a constructor with fields, as known. A closed value, or an elimination of one, may be folded for 16 steps.
    /// Whether one of these variables stands in the value as it is written.
    /// Whether two term nodes agree in form, name, labels and number of children; levels and children are not looked at. Leaves must be equal, literals by value.
    fn far_head(&mut self, whole: Val, mut v: Val) -> Val {
    heads: Map<Val, (Val, u32)>,
    pub fn arguments(&self) -> impl Iterator<Item = Val> {
    pub fn as_known(&mut self, mut v: Val) -> Val {
    pub fn called(&mut self, v: Val) -> Option<DefId> {
    pub fn constant(&mut self, v: Val) -> Option<(Val, Run<'h>, [u32; 3])> {
    pub fn cut(&mut self, s: &Spine, n: usize) -> Val {
    pub fn eliminator(&self, frame: Val) -> (u32, u32) {
    pub fn eta_short(&mut self, v: Val) -> Option<Val> {
    pub fn has_computed(&mut self, v: Val, deep: u32) -> bool {
    pub fn has_fields(&mut self, v: Val) -> bool {
    pub fn head_of(&mut self, whole: Val) -> Val {
    pub fn is_stuck(&self, v: Val) -> bool {
    pub fn key_of(&self, head: Val) -> Option<Key> {
    pub fn same_node(&self, x: Tm, y: Tm) -> bool {
    pub fn shape(&self, v: Val) -> u8 {
    pub fn spine(&mut self, v: Val) -> Option<Spine> {
    pub fn undetermined(&mut self, v: Val) -> bool {
    pub(super) fn is_a_frame(&self, v: Val) -> bool {
    pub(super) fn moves_in(&self, v: Val) -> u32 {
    pub(super) fn names_one_of(&mut self, v: Val, keys: &[Key]) -> bool {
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
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Values taken apart.
/// The steps in which a closed value has to show its constructor.
/// Under more frames than these a head is kept.
/// What this file keeps for a call.
const FEW: usize = 3;
const TO_SHOW: u64 = 16;
impl Spine {
impl<'h> Tc<'_, 'h> {
pub(super) struct Kept {
use antt_values::{BlankId, DefId, Kind, Map, Node, Open, Run, Set, Tag, Tm, Val, View};
use crate::tc::{RIGID, Tc};
use super::{Frame, Key, Spine};
}
}
}
