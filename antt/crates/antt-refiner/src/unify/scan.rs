














                        At::Unread
                        c.note(On::Blank(b));
                        let [family, side] = [family, faces.get(k + 1)].map(|v| c.subst(v, s));
                        let side = c.app(side, Val::STAR);
                        self.work.push((side, family, d + n, at));
                    && !matches!(c.pi_dom(ty), dom if c.kind_of(dom) == Some(Kind::ProofSort)) =>
                    && args.iter().all(|x| !c.offends(&inverse.ren, x, d)) =>
                    && c.kind(head) == Kind::Blank
                    .for_each(|r| self.work.push((r, Val::NONE, d, at)));
                    .push((x, if typed { start } else { Val::NONE }, d, at));
                    _ => At::NotFollowed,
                    _ => None,
                    at
                    At::NotFollowed
                    At::Read
                    At::Unread
                    c,
                    c.entry_type(of, which, k, |_, j| all.get(j))
                    d,
                    earlier.push(c.read_var(d, field));
                    for s in c.clauses(faces.get(k)) {
                    if cases { at.min(At::InCases) } else { at },
                    inverse,
                    let field = c.entry_type(v, FIELDS, k, |_, j| earlier[j]);
                    pattern &= entry == Entry::Var && !inverse.sees_some_of(c, level);
                    self.flexible(c, b, c.path(stop).last().expect("it"))
                    self.flexible(c, id, x);
                    self.work.push((field, Val::NONE, d, at));
                    Some(Reads::One | Reads::AtMostOne) => At::Unread,
                    Some(Reads::One) if inverse.ren.elements => return,
                    Some(Reads::Open(b)) => {
                    Some(Reads::Yes) => At::Read,
                    v,
                    variables.push(l);
                    View::Data(of, ..) => Some(c.con_ref(con)).filter(|it| it.data == of),
                    }
                    }
                (self.why, self.projected) = (Blocked::Occurs, true)
                );
                _ => self.rigid = Some(None),
                _ => self.work.push((x, Val::NONE, d, At::Unread)),
                _ if layers > LAYERS => c.force(v),
                At::InCases => self.why = Blocked::Occurs,
                At::Unread => self.why = Blocked::OccursUnread,
                break;
                dims.iter()
                false => c.on_its_head_form(v),
                for (k, d) in (0..fields.len()).zip(d..) {
                for k in (0..faces.len()).step_by(2) {
                if c.pi_dom(v) != Val::NONE && c.kind_of(c.cell(v)) != Some(Kind::ProofSort) =>
                if let Err(stop) = c.read_back(&inverse.ren, v, d) {
                if on != own
                if ty.tag() == Tag::Pi
                let (at_a_point, start) = (c.app(line, Val::dim(d)), c.app(line, from));
                let (body, cod) = (c.app(v, x), c.pi_cod(ty, x));
                let (family, faces) = (c.family(v, dims), c.boundary(v, dims));
                let [from, line, x] = [0, 2, 3].map(|k| c.part(v, k));
                let at = at.min(if c.lacks_its_body(f) {
                let cases = c.elim_whole(v, 0);
                let cases = super::cases::is_eliminated(c, below);
                let cod = c.pi_cod(v, x);
                let dims = c.run_of(&Vec::from_iter((d..d + n).map(Val::dim)));
                let dom = c.along(ty, args.to(k), true);
                let dom = c.pi_dom(ty);
                let dom = c.pi_dom(v);
                let mut earlier = Vec::new();
                let on = if c.take_nothing([v, v]) {
                let own = match ty.map(|ty| c.is_read(d, ty)) {
                let rest = c.parts(v).to(2).iter().chain(c.parts(v).from(4).iter());
                let ty = c.type_of(v).some().or(ty.some());
                let ty = which.map_or(Val::NONE, |which| {
                let typed = c.kind(v) == Kind::StuckCoe;
                let which = match c.view(ty) {
                let which = typed(c, &[Kind::RecTy, Kind::Record]).then_some(FIELDS);
                let which = which.map(|it| it.at);
                let x = c.read_variable(d, dom).1;
                let x = c.read_variable(d, dom).1;
                None => self.offends(c, inverse, last, at.min(At::NotFollowed)),
                None if stop.why == Why::Untyped => return self.why = Blocked::NotInvertible,
                return (self.why, self.occurs) = (Blocked::Occurs, true);
                return;
                return;
                return;
                return;
                self.another(c, inverse, v, d, at)
                self.arguments(
                self.arguments(c, inverse, cases, d, at.min(At::InCases));
                self.arguments(c, inverse, v, d, at)
                self.entries(c, inverse, fields, ty, which, d, at);
                self.entries(c, inverse, fields, ty, which, d, at);
                self.neutral(c, inverse, below, d, at);
                self.neutral(c, inverse, below, d, at);
                self.neutral(c, inverse, below, d, on);
                self.neutral(c, inverse, v, d, at.min(own));
                self.projected |= c.kind(it) == Kind::Proj;
                self.stays |= at >= At::InCases && inverse.has_no_place_for(l);
                self.why = Blocked::NonLinear;
                self.work
                self.work.extend(rest.map(|it| (it, Val::NONE, d, at)));
                self.work.push((at_a_point, Val::NONE, d + 1, at));
                self.work.push((body, cod, d + 1, at));
                self.work.push((cod, Val::NONE, d + 1, at));
                self.work.push((dom, Val::NONE, d, at));
                self.work.push((family, Val::NONE, d + n, at));
                self.work.push((x, dom, d, at));
                self.work.push((x, ty, d, at));
                Some(b) => return self.flexible(c, b, last),
                true => c.step(v),
                View::Var(level) | View::Dim(level) | View::CofVar(level) => {
                }
                }
                }
                }
                } else {
                } else {
                });
                });
                };
                };
                };
            (_, Some(b)) => {
            (all.into_iter()).for_each(|it| self.value(c, inverse, (it.1, Val::NONE, d, At::Read)));
            (ren.dst, ren.stamp) = (ren.dst + 1, c.stamp());
            (self.why, self.occurs) = (Blocked::Occurs, true);
            (View::App(below, _), _) => {
            (View::App(below, _), Some(_)) if on == own => self.neutral(c, inverse, below, d, at),
            (View::App(head, args) | View::ExtApp(head, args), Some(_))
            (View::Blank(..) | View::Var(_), _) => self.offends(c, inverse, v, at),
            (View::Blank(..), _) if on != own => self.another(c, inverse, v, d, at),
            (View::Elim(_, below, ..), _) => {
            (View::ExtApp(below, dims), _) => {
            (View::Kan(Kind::StuckCoe | Kind::StuckTCoe), _) => {
            (View::Proj(..), Some(_)) if on == own => {
            (View::Proj(below, _), _) => self.neutral(c, inverse, below, d, at),
            (View::Rigid(f, ..), _) => {
            .filter(|_| pattern && inverse.repeated.is_empty())
            .lacks_all_from(&inverse.ren, v)
            // (applied to terms it still occurs; applied to dimensions, a face of its solution may compute it away)
            // (by η a field of the blank is a blank of its own)
            // (the value may hang on another variable than the first)
            _ => self.not_followed(c, inverse, [v, ty], d, at),
            _ => self.not_followed(c, inverse, [v, Val::NONE], d, at),
            _ => self.why = Blocked::ScopeUnread,
            _ if inverse.sees_some_of(c, l) => {
            _ if v.neutral() => {
            At::InCases | At::Read => self.rigid = Some(Some(l)),
            At::NotFollowed if !self.doubtful.contains(&x) => self.doubtful.push(x),
            c.note(On::Blank(id));
            c.type_of(v)
            if !c.offends(&inverse.ren, v, d) || !self.seen.insert((v, at)) {
            if !v.waits() {
            if at >= At::InCases && !v.meta() && self.at_a_forced_place(c, inverse, v, d) {
            if c.offends(&inverse.ren, x, d) {
            if c.offends(&inverse.ren, x, d) {
            if c.send(&mut ren, last, to).is_some() {
            if let (Why::Occurs, Some(it)) = (stop.why, path.into_iter().rfind(taken_apart)) {
            layers += 1;
            let (entry, x) = (c.entry_at(own, l), c.at_level(place, l));
            let (View::Var(_) | View::Dim(_) | View::CofVar(_)) = c.view(last) else {
            let last = *path.last().expect("what offends");
            let on = c.principal_of(v);
            let path = Vec::from_iter(c.path(stop));
            let taken_apart = |&it: &Val| c.blocker(it) == ren.occurs && !whole(c, it);
            let to = ren.dst;
            let whole = |c: &C, it| matches!(c.kind_of(it), Some(Kind::Blank | Kind::App));
            let x = as_an_entry(c, x, Stage::Horizon);
            match at {
            match c.flexible(stop) {
            match c.view(x) {
            return false;
            return self.prune_from.push((id, from));
            return;
            return;
            return;
            self.occurs = true;
            self.prune.push((id, variables));
            v = c.open(v);
            v = match c.offends(&inverse.ren, on, d) {
            Val::NONE
            View::Con(con, fields) => {
            View::Data(..) | View::Record(..) => self.arguments(c, inverse, v, d, at),
            View::Dim(_) | View::CofVar(_) => self.offends(c, inverse, v, at),
            View::Ext(n, ..) => {
            View::Lam(..) | View::Function
            View::Pi(..)
            View::Rec(_, fields) => {
            View::RecTy(_, fields) => {
            {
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
        &mut self,
        all: Run,
        at: At,
        c.deeper();
        c.meter.probe();
        c.meter.walk(16);
        c.note(On::Blank(id));
        c.note(On::Blank(on));
        c: &mut C,
        d: u32,
        doubtful: Vec::new(),
        for (k, x) in all.iter().enumerate() {
        for (k, x) in args.iter().enumerate() {
        for l in c.unread(&inverse.ren, v) {
        found.value(c, inverse, next);
        found.work[from..].reverse();
        if !c.offends(&inverse.ren, v, d) {
        if let Some(from) = c
        if let View::Blank(..) = c.view(offense) {
        if pattern && !variables.is_empty() {
        if role == Role::StandIn && c.host.stage() > Stage::Walk && c.host.narrow(id) {
        if ty != Val::NONE && (forced.former || c.is_read(d, ty) == Reads::Yes) {
        inverse: &Inverse,
        let (id, place) = (BlankId(c.aux(v)), c.place_of(v));
        let (mut v, mut layers) = (c.open(v), 0);
        let (own, on) = (inverse.ren.occurs, c.blocker(v));
        let (own, role) = (c.row(id).cx, c.host.role(id));
        let (ty, args) = c.function(v);
        let (View::Var(l) | View::Dim(l) | View::CofVar(l)) = c.view(x) else {
        let all = Vec::from_iter((0..).zip(args.iter().map(|x| c.open(x))).filter(held));
        let at = if whole { at } else { At::Read };
        let forced = c.forced_of(f, lv.held(), args.len());
        let from = found.work.len();
        let held = |&(k, x): &(usize, Val)| forced.places.has(k) && x.tag() == Tag::Var;
        let mut pattern = at >= At::InCases && role == Role::Free && at_variables(c, applied, d);
        let mut ren = inverse.ren.clone();
        let mut variables = Vec::new();
        let ty = c.force(ty);
        let ty = if all.is_empty() {
        let typed = |c: &C, kinds: &[Kind]| c.kind_of(ty).is_some_and(|it| kinds.contains(&it));
        let v = c.principal_of(applied);
        let View::Call(f, lv, args) = c.view(v) else {
        let whole = at != At::InCases || c.blocker(v) == inverse.ren.occurs;
        loop {
        match (c.view(v), on) {
        match at {
        match c.view(v) {
        occurs: false,
        of: Val,
        projected: false,
        prune: Vec::new(),
        prune_from: Vec::new(),
        rigid: None,
        seen: Set::default(),
        self.rigid.is_some() || self.stays
        stays: false,
        which: Option<u32>,
        while let Err(stop) = c.read_at(&ren, v, ty, d) {
        why: Blocked::Scope,
        work: Vec::new(),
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
        };
        };
        };
    ) {
    /// a field is taken of it
    /// a repeated variable stands where no reading drops it
    /// A stuck value, whose type has been looked at.
    /// a value, its type if that is at hand, the depth, and how it is read
    /// A variable that is the argument at a forced place of a call stays, however the call is opened.
    /// a variable, or the blank itself
    /// blanks that lose all levels from one on
    /// read, but the blank itself may be dropped if it is all of a case, or of an argument of cases
    /// The offense lies in the environment of another open blank, which `applied` applies.
    /// variables at places that are not followed
    fn another(&mut self, c: &mut C, inverse: &Inverse, applied: Val, d: u32, at: At) {
    fn arguments(&mut self, c: &mut C, inverse: &Inverse, v: Val, d: u32, at: At) {
    fn at_a_forced_place(&mut self, c: &mut C, inverse: &Inverse, v: Val, d: u32) -> bool {
    fn entries(
    fn flexible(&mut self, c: &mut C, on: BlankId, offense: Val) {
    fn neutral(&mut self, c: &mut C, inverse: &Inverse, v: Val, d: u32, at: At) {
    fn not_followed(&mut self, c: &mut C, inverse: &Inverse, [v, ty]: [Val; 2], d: u32, at: At) {
    fn offends(&mut self, c: &C, inverse: &Inverse, x: Val, at: At) {
    fn value(&mut self, c: &mut C, inverse: &Inverse, (v, ty, d, at): (Val, Val, u32, At)) {
    found
    found.work.push((v, ty, j.cx.depth, At::Read));
    InCases,
    let mut found = Found {
    let ty = c.type_of_pair(j).unwrap_or(Val::NONE);
    NotFollowed,
    pub doubtful: Vec<Val>,
    pub occurs: bool,
    pub projected: bool,
    pub prune: Vec<(BlankId, Vec<u32>)>,
    pub prune_from: Vec<(BlankId, u32)>,
    pub rigid: Option<Option<u32>>,
    pub stays: bool,
    pub why: Blocked,
    Read,
    seen: Set<(Val, At)>,
    Unread,
    while let Some(next) = found.work.pop().filter(|_| found.rigid.is_none()) {
    work: Vec<(Val, Val, u32, At)>,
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
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Why a value is no solution: each offense is rigid, or can be pruned, or may yet go away (s5 §5.3, condition 3).
/// So often a call is opened by a layer; then it goes to its head form.
/// Whether conversion reads a place.
const LAYERS: u32 = 64;
enum At {
impl Found {
pub fn scan(c: &mut C, j: Judgment, inverse: &Inverse, v: Val) -> Found {
pub struct Found {
use antt_tree::finding::Blocked;
use antt_values::conv::{Judgment, On, Reads};
use antt_values::cube::FIELDS;
use antt_values::hash::Set;
use antt_values::{BlankId, Entry, Kind, Run, Tag, Val, View, Why};
use crate::wait::{Role, Stage};
use super::C;
use super::solve::{Inverse, as_an_entry, at_variables};
}
}
}
}
