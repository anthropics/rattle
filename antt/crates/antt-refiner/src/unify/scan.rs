// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Why a value is no solution: each offense is rigid, or can be pruned, or may yet go away (s5 §5.3, condition 3).

use super::C;
use super::solve::{Inverse, as_an_entry, at_variables};
use crate::wait::{Role, Stage};
use antt_tree::finding::Blocked;
use antt_values::conv::{Judgment, On, Reads};
use antt_values::cube::FIELDS;
use antt_values::hash::Set;
use antt_values::{BlankId, Entry, Kind, Run, Tag, Val, View, Why};

/// So often a call is opened by a layer; then it goes to its head form.
const LAYERS: u32 = 64;

/// Whether conversion reads a place.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum At {
    Unread,
    NotFollowed,
    /// read, but the blank itself may be dropped if it is all of a case, or of an argument of cases
    InCases,
    Read,
}

pub struct Found {
    /// a variable, or the blank itself
    pub rigid: Option<Option<u32>>,
    pub prune: Vec<(BlankId, Vec<u32>)>,
    /// blanks that lose all levels from one on
    pub prune_from: Vec<(BlankId, u32)>,
    pub why: Blocked,
    pub occurs: bool,
    /// a field is taken of it
    pub projected: bool,
    /// variables at places that are not followed
    pub doubtful: Vec<Val>,
    /// a repeated variable stands where no reading drops it
    pub stays: bool,
    seen: Set<(Val, At)>,
    /// a value, its type if that is at hand, the depth, and how it is read
    work: Vec<(Val, Val, u32, At)>,
}

pub fn scan(c: &mut C, j: Judgment, inverse: &Inverse, v: Val) -> Found {
    let mut found = Found {
        rigid: None,
        prune: Vec::new(),
        prune_from: Vec::new(),
        why: Blocked::Scope,
        occurs: false,
        projected: false,
        doubtful: Vec::new(),
        stays: false,
        seen: Set::default(),
        work: Vec::new(),
    };
    let ty = c.type_of_pair(j).unwrap_or(Val::NONE);
    found.work.push((v, ty, j.cx.depth, At::Read));
    while let Some(next) = found.work.pop().filter(|_| found.rigid.is_none()) {
        let from = found.work.len();
        found.value(c, inverse, next);
        found.work[from..].reverse();
    }
    found
}

impl Found {
    fn offends(&mut self, c: &C, inverse: &Inverse, x: Val, at: At) {
        let (View::Var(l) | View::Dim(l) | View::CofVar(l)) = c.view(x) else {
            self.occurs = true;
            match at {
                At::Unread => self.why = Blocked::OccursUnread,
                At::InCases => self.why = Blocked::Occurs,
                _ => self.rigid = Some(None),
            }
            return;
        };
        match at {
            _ if inverse.sees_some_of(c, l) => {
                self.why = Blocked::NonLinear;
                self.stays |= at >= At::InCases && inverse.has_no_place_for(l);
            }
            At::InCases | At::Read => self.rigid = Some(Some(l)),
            At::NotFollowed if !self.doubtful.contains(&x) => self.doubtful.push(x),
            _ => self.why = Blocked::ScopeUnread,
        }
    }

    fn value(&mut self, c: &mut C, inverse: &Inverse, (v, ty, d, at): (Val, Val, u32, At)) {
        let (mut v, mut layers) = (c.open(v), 0);
        loop {
            if !c.offends(&inverse.ren, v, d) || !self.seen.insert((v, at)) {
                return;
            }
            if !v.waits() {
                break;
            }
            if at >= At::InCases && !v.meta() && self.at_a_forced_place(c, inverse, v, d) {
                return;
            }
            layers += 1;
            let on = c.principal_of(v);
            v = match c.offends(&inverse.ren, on, d) {
                _ if layers > LAYERS => c.force(v),
                false => c.on_its_head_form(v),
                true => c.step(v),
            };
            v = c.open(v);
        }
        c.meter.walk(16);
        let whole = at != At::InCases || c.blocker(v) == inverse.ren.occurs;
        let at = if whole { at } else { At::Read };
        let ty = c.force(ty);
        let typed = |c: &C, kinds: &[Kind]| c.kind_of(ty).is_some_and(|it| kinds.contains(&it));
        match c.view(v) {
            _ if v.neutral() => {
                let ty = c.type_of(v).some().or(ty.some());
                let own = match ty.map(|ty| c.is_read(d, ty)) {
                    Some(Reads::Yes) => At::Read,
                    Some(Reads::One) if inverse.ren.elements => return,
                    Some(Reads::One | Reads::AtMostOne) => At::Unread,
                    Some(Reads::Open(b)) => {
                        c.note(On::Blank(b));
                        At::Unread
                    }
                    _ => At::NotFollowed,
                };
                self.neutral(c, inverse, v, d, at.min(own));
            }
            View::Dim(_) | View::CofVar(_) => self.offends(c, inverse, v, at),
            View::Con(con, fields) => {
                let which = match c.view(ty) {
                    View::Data(of, ..) => Some(c.con_ref(con)).filter(|it| it.data == of),
                    _ => None,
                };
                let which = which.map(|it| it.at);
                self.entries(c, inverse, fields, ty, which, d, at);
            }
            View::Rec(_, fields) => {
                let which = typed(c, &[Kind::RecTy, Kind::Record]).then_some(FIELDS);
                self.entries(c, inverse, fields, ty, which, d, at);
            }
            View::Data(..) | View::Record(..) => self.arguments(c, inverse, v, d, at),
            View::Pi(..)
                if c.pi_dom(v) != Val::NONE && c.kind_of(c.cell(v)) != Some(Kind::ProofSort) =>
            {
                let dom = c.pi_dom(v);
                self.work.push((dom, Val::NONE, d, at));
                let x = c.read_variable(d, dom).1;
                let cod = c.pi_cod(v, x);
                self.work.push((cod, Val::NONE, d + 1, at));
            }
            View::RecTy(_, fields) => {
                let mut earlier = Vec::new();
                for (k, d) in (0..fields.len()).zip(d..) {
                    let field = c.entry_type(v, FIELDS, k, |_, j| earlier[j]);
                    self.work.push((field, Val::NONE, d, at));
                    earlier.push(c.read_var(d, field));
                }
            }
            View::Ext(n, ..) => {
                let dims = c.run_of(&Vec::from_iter((d..d + n).map(Val::dim)));
                let (family, faces) = (c.family(v, dims), c.boundary(v, dims));
                self.work.push((family, Val::NONE, d + n, at));
                for k in (0..faces.len()).step_by(2) {
                    for s in c.clauses(faces.get(k)) {
                        let [family, side] = [family, faces.get(k + 1)].map(|v| c.subst(v, s));
                        let side = c.app(side, Val::STAR);
                        self.work.push((side, family, d + n, at));
                    }
                }
            }
            View::Lam(..) | View::Function
                if ty.tag() == Tag::Pi
                    && !matches!(c.pi_dom(ty), dom if c.kind_of(dom) == Some(Kind::ProofSort)) =>
            {
                let dom = c.pi_dom(ty);
                let x = c.read_variable(d, dom).1;
                let (body, cod) = (c.app(v, x), c.pi_cod(ty, x));
                self.work.push((body, cod, d + 1, at));
            }
            _ => self.not_followed(c, inverse, [v, ty], d, at),
        }
    }

    /// A variable that is the argument at a forced place of a call stays, however the call is opened.
    fn at_a_forced_place(&mut self, c: &mut C, inverse: &Inverse, v: Val, d: u32) -> bool {
        c.meter.probe();
        let View::Call(f, lv, args) = c.view(v) else {
            return false;
