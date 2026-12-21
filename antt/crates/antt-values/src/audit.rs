// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The audit build: what is read back is evaluated again and must be the value that it was read from.
//! An open blank is a rigid head, equal to itself at places that agree. What breaks or is dear to compare is passed over.

use crate::cube::FIELDS;
use crate::hash::Map;
use crate::machine::Machine;
use crate::read::{Ren, Way, Why};
use crate::scope::Scope;
use crate::term::{Binder, BlankId, Node, Tm, tag};
use crate::value::*;
use crate::view::{Stopped, View};

const WORK: u64 = 1 << 24;

#[derive(Default)]
pub struct Audit {
    pub(crate) busy: bool,
    /// the hold is under way
    pub(crate) holds: bool,
    /// the machine is not to be used again
    pub(crate) spoiled: bool,
    /// the first that was not held
    pub(crate) apart: Option<crate::hold::Held>,
    /// the words of the first panic in the hold
    pub(crate) broke_the_hold: Option<String>,
    /// a term is being finished
    pub(crate) finishing: bool,
    /// two variables of one level have different types, or a dimension and a term have changed places
    captured: bool,
    /// a value is compared with itself, part by part
    alone: bool,
    /// calls were opened, so that one may have come to another of the same name
    opened: bool,
    /// the task declares a data type, with which nothing computes yet
    pub(crate) declares_data: bool,
    /// what is read is shown to a reader, in the names of the text
    shows: bool,
    /// of texts in their environments
    texts: Map<[(Scope, Tm); 2], bool>,
    failed: Option<String>,
}

impl Audit {
    /// A failure on a machine aside is the task's.
    pub(crate) fn takes_from(&mut self, aside: &mut Audit) {
        self.failed = self.failed.take().or(aside.failed.take());
    }
}

impl<'h> Machine<'h> {
    /// `t` was read from `v`. They are compared if the renaming's environment has a value for each variable of `t`.
    pub(crate) fn audit_reading(&mut self, site: &str, r: &Ren, t: Tm, [v, ty]: [Val; 2]) {
        let at = Scope {
            list: r.env,
            lv: r.home.env.lv,
        };
        let given = |m: &mut Self, l: u32, to: u32| {
            to < r.dst && {
                let x = m.at_level(at, to);
                let x = m.open(x);
                matches!(m.view(x), View::Var(k) | View::Dim(k) | View::CofVar(k) if k == l)
            }
        };
        if cfg!(antt_audit_read_back)
            && r.way != Way::Scan
            && self.count(r.env) == r.dst
            && r.extra
                .sorted()
                .into_iter()
                .all(|(l, to)| given(self, l, to))
        {
            self.audit.opened = r.opens;
            self.audit(site, r.src, ty, |m| [m.later_in(at, t), v], &[t]);
            self.audit.opened = false;
        }
    }

    pub fn fail_the_audit(&mut self, what: &str, shown: &[Tm]) {
        let terms = Vec::from_iter(shown.iter().map(|&t| self.show(t, 700))).join("  |  ");
        (self.audit.failed).get_or_insert(format!("audit: {what}: {terms}"));
    }

    /// At the end of a task, where nothing catches it.
    pub(crate) fn tell_the_audit(&mut self) {
        if let Some(failed) = self.audit.failed.take() {
            panic!("{failed}")
        }
    }

    /// What `work` reads back is not held to its values.
    pub fn unaudited<T>(&mut self, work: impl FnOnce(&mut Self) -> T) -> T {
        let busy = std::mem::replace(&mut self.audit.busy, true);
        let done = work(self);
        self.audit.busy = busy;
        done
    }

    /// While this is on, what is read back is not held to its values.
    pub fn reads_to_show(&mut self, shows: bool) {
        self.audit.shows = shows;
    }

    /// The value is one of the blank's own context.
    pub(crate) fn audit_scope(&mut self, id: BlankId, v: Val) {
        if cfg!(antt_audit_read_back) && !self.audit.busy {
            let (cx, ty, stamp) = (self.row(id).cx, self.row(id).ty, self.stamp());
            let (occurs, bars) = (Some(id), Some(Vec::new()));
            let r = Ren {
                occurs,
                bars,
                stamp,
                opens: true,
                opens_all: true,
                ..Ren::own(cx)
            };
            let there = |m: &mut Self| {
                *m.openings() = u32::MAX;
                let read = m.read_at(&r, v, ty, cx.depth);
                m.guards_met();
                match read {
                    Ok(t) => [m.eval_in(cx.env, t), v],
                    Err(stop) => [Val::nat((stop.why == Why::Scope).into()), Val::nat(0)],
                }
            };
            let openings = *self.openings();
            self.audit_opened("a solution's value", cx.depth, Val::NONE, there, &[]);
            *self.openings() = openings;
        }
    }

    /// The two that `sides` gives are equal, at `ty` if that is known.
    pub fn audit(
        &mut self,
        site: &str,
        depth: u32,
        ty: Val,
        sides: impl FnOnce(&mut Self) -> [Val; 2],
        shown: &[Tm],
    ) {
        if !cfg!(antt_audit_read_back) || self.audit.busy || self.audit.failed.is_some() {
            return;
        }
        let felt = self.felt();
        let held = !(self.audit.declares_data || self.audit.shows);
        if held && self.differ(depth, ty, WORK, sides) {
            self.fail_the_audit(&format!("{site} is not what it was read from"), shown);
        }
        self.felt_again(felt);
    }

    /// The same where calls were opened.
    pub fn audit_opened(
        &mut self,
        site: &str,
        depth: u32,
        ty: Val,
        sides: impl FnOnce(&mut Self) -> [Val; 2],
        shown: &[Tm],
    ) {
        self.audit.opened = true;
        self.audit(site, depth, ty, sides, shown);
        self.audit.opened = false;
    }

    /// Whether the sides are seen to differ within so much work, which no task is charged for.
    pub(crate) fn differ(
        &mut self,
        depth: u32,
        ty: Val,
        work: u64,
        sides: impl FnOnce(&mut Self) -> [Val; 2],
    ) -> bool {
        let busy = std::mem::replace(&mut self.audit.busy, true);
        self.audit.texts.clear();
        let (meter, broke, reading) = (self.meter.apart(), self.broke.len(), self.reading.mark());
        let mut old = Val::NONE;
        let mut equal = self.catch(|m| {
            m.within(work, |m| {
                let [a, b] = sides(m);
                old = b;
                m.same_untyped(a, b, depth, &mut Map::default())
                    || ty != Val::NONE && m.conv(depth as usize, ty, a, b)
            })
        });
        // (a panic counts against the first side if the second can be gone through by itself)
        if cfg!(antt_audit_read_back) && equal == Err(Stopped::Broke) && old != Val::NONE {
            self.audit.alone = true;
            self.audit.texts.clear();
            let whole = |m: &mut Self| m.same_untyped(old, old, depth, &mut Map::default());
            let alone = self.catch(|m| m.within(work, whole));
            self.audit.alone = false;
            equal = alone.map(|it| it.map(|_| false));
        }
        self.reading.cut_to(reading);
        self.broke.truncate(broke);
        self.meter.back(meter);
        self.audit.busy = busy;
        std::mem::take(&mut self.audit.captured) || equal == Ok(Some(false))
    }

    /// A value is not of the form that its use needs. The audit and the hold compare parts with no types and faces in hand: the one
    /// goes on in silence, the other keeps the words. Anywhere else it is a panic.
    #[cold]
    #[track_caller]
    pub(crate) fn ill_typed(&self, what: &str) -> ! {
        if self.audit.holds {
            std::panic::resume_unwind(Box::new(String::from(what)))
        }
        if self.audit.busy {
            Stopped::Broke.go_on()
        }
        panic!("{what}")
    }

    /// Conversion where a type shows, else by form: a variable that a λ binds has no type here.
    fn same_untyped(&mut self, a: Val, b: Val, d: u32, seen: &mut Map<(Val, Val), bool>) -> bool {
        self.meter.probe();
        let text =
            |m: &Self, v: Val| v.tag() > Tag::Lit && m.is_closure(v) && m.kind(v) != Kind::Line;
        if (a != b || self.audit.alone) && text(self, a) && text(self, b) {
            let [x, y] = [a, b].map(|v| (self.scope_of(v), self.text_in(v)));
            if self.terms.tag(x.1) == self.terms.tag(y.1)
                || [a, b].map(|v| self.kind(v)) == [Kind::Thunk; 2]
            {
                return self.same_texts([x, y], x.0 == y.0, d, seen);
            }
        }
        let (a, b) = (self.open(a), self.open(b));
        if let Some(known) = (a == b && (!self.audit.alone || a.tag() <= Tag::Lit))
            .then_some(true)
            .or(seen.get(&(a, b)).copied())
        {
            return known;
        }
        self.deeper();
        // (a face would act here, if the type were known)
        let blind = |m: &mut Self, mut v: Val| {
            let mut blind = false;
            while m.is_frame(v) {
                let acts = !matches!(m.kind(v), Kind::App | Kind::Proj | Kind::Elim);
                v = m.below(v);
                blind |= acts && v.neutral() && m.type_of(v) == Val::NONE;
            }
            blind
        };
        if self.header_differs(a, b) && (blind(self, a) || blind(self, b)) {
            return true;
        }
        let ty = [a, b]
            .into_iter()
            .filter(|v| v.neutral())
            .find_map(|v| self.type_of(v).some());
        if let (View::Call(f, _, args), true) = (self.view(a), cfg!(antt_audit_read_back)) {
            let mut ty = self.type_text(f);
            for x in args.iter() {
                let Node::Pi(dom, cod) = self.node(ty) else {
                    break;
                };
                let x = self.open(x);
                self.audit.captured |= (self.terms.tag(dom) == tag::ITYPE) != (x.tag() == Tag::Dim);
                ty = cod;
            }
        }
        // (two calls of one name are held argument by argument, also where the body drops one)
        let calls = matches!(self.view(a), View::Call(..) | View::Rigid(..))
            && !self.audit.opened
            && b.neutral()
            && self.header(a) == self.header(b);
        let same = self.same_forms(a, b, d, seen)
            || !calls
                && ty.is_some_and(|ty| match self.catch(|m| m.conv(d as usize, ty, a, b)) {
                    Err(limit @ Stopped::Limit(_)) => limit.go_on(),
                    said => said == Ok(true),
                })
            || !calls && (a.waits() || b.waits()) && {
                let (a, b) = (self.force(a), self.force(b));
                self.same_untyped(a, b, d, seen)
            };
        seen.insert((a, b), same);
        same
    }

    fn header_differs(&self, a: Val, b: Val) -> bool {
        a.tag() <= Tag::Lit || b.tag() <= Tag::Lit || self.header(a) != self.header(b)
    }

    fn same_forms(&mut self, a: Val, b: Val, d: u32, seen: &mut Map<(Val, Val), bool>) -> bool {
        let mut all = |m: &mut Self, xs: Run<'h>, ys: Run<'h>, d| {
            xs.len() == ys.len()
                && xs
                    .iter()
                    .zip(ys.iter())
                    .all(|(x, y)| m.same_untyped(x, y, d, seen))
        };
        let alike = a.tag() > Tag::Lit && b.tag() > Tag::Lit && self.header(a) == self.header(b);
        match (self.view(a), self.view(b)) {
            (View::Call(..) | View::Rigid(..) | View::Data(..) | View::Record(..), _) if alike => {
                let [x, y] = [a, b].map(|v| self.levels_at(v));
                self.levels_may_meet(x, y)
                    && all(self, self.parts(a).from(1), self.parts(b).from(1), d)
            }
            (View::Blank(id, x), View::Blank(_, y)) if alike => {
                let [xs, ys] = [x, y].map(|at| self.placed(id, at.list, 0));
                (xs.into_iter().zip(ys)).all(|(x, y)| {
                    [x.1, y.1]
                        .iter()
                        .any(|&it| it == Val::DEAD || it == Val::STAR)
                        || self.same_untyped(x.1, y.1, d, seen)
                })
            }
            (View::Type(l), View::Type(k)) => self.solved_level(l) == self.solved_level(k),
            (View::Pi(..), View::Pi(..)) => {
                let (dom, other) = (self.pi_dom(a), self.pi_dom(b));
