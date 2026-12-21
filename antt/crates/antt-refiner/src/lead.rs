// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether a premise speaks of less than its goal (s4 §4.11a, K5): its terms are sought among the goal's and their parts.
//!
//! What they are found as is handed down, so a chain of look-ups walks down one finite tree, however loosely terms are compared.

use crate::keys::{Key, OWN};
use crate::{Cx, El};
use antt_values::cube::FIELDS;
use antt_values::hash::Set;
use antt_values::value::{META, SYM};
use antt_values::{Binder, BitSet, Entry, Kind, Lenv, Levels, Machine, Node, Run, Tag, Val, View};
use std::collections::VecDeque;

/// From this level on lie the binders that a comparison goes under.
const COMPARED: u32 = 2 * OWN;

/// So many nodes are looked at before terms are compared, which tells the same.
const NEAR: usize = 16;

/// What a statement speaks of, and beneath how many paths.
pub struct Statement {
    terms: Vec<Val>,
    /// two for each, and one for a decision
    pub paths: u32,
    /// its arguments in `⦃ ⦄`
    others: Vec<Val>,
    /// the variables that it binds
    own: Vec<Val>,
    /// those of its terms that were put together from parts of others, and may have no type
    made: Vec<Val>,
}

impl Statement {
    /// With what was found for its terms, and for those in `⦃ ⦄`.
    pub fn found_as(mut self, found: [Option<Found>; 2]) -> Statement {
        for (all, found) in [&mut self.terms, &mut self.others].into_iter().zip(found) {
            if let Some((Leads::Down | Leads::Level, found, made)) = found {
                *all = found;
                self.made.extend(made);
            }
        }
        self
    }

    /// What it has in `⦃ ⦄`.
    pub fn others(&self) -> Statement {
        Statement {
            terms: self.others.clone(),
            paths: 0,
            others: Vec::new(),
            own: self.own.clone(),
            made: self.made.clone(),
        }
    }
}

/// How a premise stands to its goal; short of `Aside`, with what its terms have been found as, and [`Statement::made`].
pub type Found = (Leads, Vec<Val>, Vec<Val>);

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Leads {
    Down,
    /// it speaks of just the same
    Level,
    Aside,
}

struct Walk {
    /// The variables from this level on, below [`COMPARED`], are look-ups', or bound above a part. Each stands for any other.
    bound: u32,
    /// those that the premise binds
    own: Vec<Val>,
    made: Vec<Val>,
    /// calls are run; or at least those that have run before
    computed: bool,
    again: bool,
    /// they are compared at some levels
    texts: bool,
    /// how many binders a comparison has gone under on both sides, each at a level of its own
    under: u32,
    /// by `computed`, `again` and the answer; of a wide numeral, whether it is one more than the other
    compared: [[[Set<(Val, Val)>; 2]; 2]; 2],
}

impl Walk {
    fn new(bound: u32, own: &[Val], computed: bool) -> Walk {
        Walk {
            bound,
            own: own.to_vec(),
            made: Vec::new(),
            computed,
            again: true,
            texts: false,
            under: 0,
            compared: Default::default(),
        }
    }

    fn known(&self, pair: (Val, Val)) -> Option<bool> {
        let all = &self.compared[usize::from(self.computed)][usize::from(self.again)];
        [true, false]
            .into_iter()
            .find(|&it| all[usize::from(it)].contains(&pair))
    }

    fn keeps(&mut self, pair: (Val, Val), same: bool) -> bool {
        let all = &mut self.compared[usize::from(self.computed)][usize::from(self.again)];
        all[usize::from(same)].insert(pair);
        same
    }
}

impl El<'_, '_> {
    /// Of a plain path type: the type and the two ends.
    fn plain_path(&mut self, ty: Val) -> Option<[Val; 3]> {
        let View::Ext(1, family, &[[phi, a], [psi, b]]) = self.m.view(ty) else {
            return None;
        };
        let scope = self.m.scope_of(ty);
        let constant = [family, a, b].iter().all(|&t| !self.m.names_inner(t, 1));
        let mut at = |r, t| self.m.eval_with(scope, &[r], t);
        let ends = at(Val::ZERO, phi) == Val::TOP && at(Val::ONE, psi) == Val::TOP;
        (constant && ends).then(|| [family, a, b].map(|t| at(Val::ZERO, t)))
    }

    /// The head form is a plain path type, or the decision of one: that path type.
    fn path_in(&mut self, mut form: Val) -> Option<Val> {
        if let (View::Data(d, .., parts), Some(prim)) = (self.m.view(form), self.sees.prim())
            && d == self.m.data_id(prim.dec.data)
        {
            form = self.m.force(parts.get(0));
        }
        self.plain_path(form).map(|_| form)
    }

    /// Its binders bind the levels from `depth` on. Those from `bound` on are a look-up's, and as ends of paths they do not count.
    pub fn statement(&mut self, ty: Val, [bound, depth]: [u32; 2]) -> Statement {
        let (mut core, mut own) = (self.m.force(ty), Vec::new());
        loop {
            core = match self.m.view(core) {
                View::Pi(dom, _) if self.is_a_term(dom) => {
                    let dom = self.m.pi_dom(core);
                    let x = self.m.fresh_variable(depth + own.len() as u32, dom).1;
                    own.push(x);
                    self.m.pi_cod(core, x)
                }
                View::Sub(base, ..) => base,
                _ => break,
            };
            core = self.m.force(core);
        }
        self.statement_behind(own, core, bound)
    }

    /// The same of a type whose binders have been entered.
    pub fn statement_behind(&mut self, own: Vec<Val>, mut core: Val, bound: u32) -> Statement {
        let path = self.path_in(core).unwrap_or(core);
        let (mut terms, mut paths, mut form) = (Vec::new(), u32::from(path != core), path);
        core = path;
        while let Some([family, a, b]) = self.plain_path(form) {
            for end in [a, b] {
                let names = self.m.reach(end, &mut self.ends.reach) > bound;
                let form = if names { self.m.force(end) } else { end };
                if !matches!(self.m.view(form), View::Var(x) if x >= bound) {
                    terms.push(end);
                }
            }
            (paths, core) = (paths + 2, family);
            form = self.m.force(core);
        }
        let apart = self.arguments_apart(core).filter(|_| paths == 0);
        let [all, others] = apart.unwrap_or([vec![core], Vec::new()]);
        terms.extend(all);
        Statement {
            terms,
            paths,
            others,
            own,
            made: Vec::new(),
        }
    }

    /// Of a name or variable; those in `⦃ ⦄` second, if it has others.
    fn arguments_apart(&mut self, form: Val) -> Option<[Vec<Val>; 2]> {
        let (of, args) = match self.m.view(form) {
            View::Record(r, _, args) => (Some(Key::Record(r.0)), args),
            View::Data(d, sort, _, args) => (Some(Key::Data(d.0, sort)), args),
            View::Rigid(d, _, args) => (Some(Key::Def(d.0)), args),
            View::App(_, args) => (None, args),
            _ => return None,
        };
        let others = of.map_or(BitSet::NONE, |of| self.others_of(of.word()).clone());
        let mut both = [Vec::new(), Vec::new()];
        for (k, it) in args.iter().enumerate() {
            both[usize::from(others.has(k))].push(it);
        }
        if both[0].is_empty() {
            both.reverse();
        }
        Some(both)
    }

    /// The parts of a type that binds. `step`: from the level of one field to that of the next.
    pub fn under_former(&mut self, [depth, step]: [u32; 2], v: Val) -> Vec<Val> {
        match self.m.view(v) {
            View::Pi(dom, _) if !matches!(self.m.node(dom), Node::PrfSort(_)) => {
                let dom = self.m.pi_dom(v);
                let x = match self.m.variable(depth, dom) {
                    (Entry::Var, x) => x,
                    _ => self.m.fresh_variable(depth, dom).1,
                };
                vec![dom, self.m.pi_cod(v, x)]
            }
            View::RecTy(_, fields) => {
                let (mut earlier, mut all) = (Vec::new(), Vec::new());
                for k in 0..fields.len() {
                    all.push(self.m.entry_type(v, FIELDS, k, |_, j| earlier[j]));
                    earlier.push(self.m.variable(depth + step * k as u32, all[k]).1);
                }
                all
            }
            View::Ext(..) if let Some(parts) = self.plain_path(v) => parts.into(),
            _ => Vec::new(),
        }
    }

    /// What a function that is no constant short of arguments binds.
    fn argument_for(&mut self, depth: u32, f: Val) -> Option<Val> {
        match (self.m.view(f), self.m.kind_of(f)?) {
            (View::Lam(Binder::Term, _), _) => Some(self.m.var(depth as usize, Val::NONE)),
            (View::Lam(Binder::Dim, _), _) | (_, Kind::Line | Kind::DimClo) => {
                Some(Val::dim(depth))
            }
            (View::Lam(Binder::Cof, _), _) => Some(Val::cof_var(depth)),
            (_, Kind::Native) => self.m.takes_a_dimension(f).then(|| Val::dim(depth)),
            _ => None,
        }
    }

    /// The parts of a head form in which terms are looked for: not what is applied, nor anything in what computes,
    /// nor what stands on a face.
    fn parts_written(&mut self, depth: u32, v: Val) -> Vec<Val> {
        self.m.meter.probe();
        let kind = self.m.kind_of(v);
        let Some(kind) = kind.filter(|_| v.tag() > Tag::Lit && !v.waits()) else {
            return Vec::new();
        };
        let parts = self.m.parts(v);
        if let Some(&known) = self.ends.lines.get(&v) {
            return vec![known];
        }
        // (two dimensions are not taken for one, on which a face may hold)
        let dimension = |el: &mut Self| el.m.fresh_variable(depth, Val::INTERVAL).1;
        use Kind::*;
        match kind {
            _ if let Some(x) = self.argument_for(depth, v) => {
                if x.tag() == Tag::Var {
                    return vec![self.m.app(v, x)];
                }
                let sort = if x.tag() == Tag::Dim {
                    Val::INTERVAL
                } else {
                    Val::COF_SORT
                };
                let x = self.m.fresh_variable(depth, sort).1;
                let body = self.m.app(v, x);
                vec![*self.ends.lines.entry(v).or_insert(body)]
            }
            Cases | ElimPart => {
                let x = self.m.var(depth as usize, Val::NONE);
                vec![self.m.app(v, x)]
            }
            Proj | ExtApp | OutS | InS | ExtLam | Sub => vec![parts.get(0)],
            Elim => {
                let mut cases = parts.get(1);
                if self.m.kind(cases) == Cases {
                    cases = self.m.elim_part(cases, None);
                }
                let shared = self.m.parts(cases).from(2);
                [vec![parts.get(0)], parts.from(2).to_vec(), shared.to_vec()].concat()
            }
            Con | Rec => parts.to_vec(),
            Data | DataPart | StuckCoe | StuckTCoe | FCoe => parts.from(2).to_vec(),
            Record | RecordPart | PathCon | PathConPart | Rigid => parts.from(1).to_vec(),
            App => {
                let f = self.m.open(parts.get(0));
                [parts.from(1).to_vec(), self.parts_written(depth, f)].concat()
            }
            StuckHCom | FHCom | HComType => parts.to(4).from(2).to_vec(),
            Ext if let (None, View::Ext(n, ..)) = (self.plain_path(v), self.m.view(v)) => {
                let dims = Vec::from_iter((0..n).map(|_| dimension(self)));
                let dims = self.m.run_of(&dims);
                let family = self.m.family(v, dims);
                vec![*self.ends.lines.entry(v).or_insert(family)]
            }
            _ => self.under_former([depth, 0], v),
        }
    }

    /// What its terms have been found as; nothing, if these are the very values.
    pub fn found_elsewhere(&mut self, it: &Statement, (_, found, made): &Found) -> Vec<Val> {
        let is = |el: &mut Self, t, at| el.comes_of(t, at) || el.comes_of(at, t);
        let mut left = found.to_vec();
        for &t in &it.terms {
            let t = self.m.open(t);
            if let Some(k) = left.iter().position(|&at| is(self, t, at)) {
                left.remove(k);
            }
        }
        let all = (found.iter().filter(|_| !left.is_empty())).chain(made);
        all.map(|&at| if it.own.contains(&at) { Val::STAR } else { at })
            .collect()
    }

    /// Its head form, or else as far as it has been computed before.
    fn as_far_as(&mut self, computed: bool, v: Val) -> Val {
        let mut v = if computed { self.m.force(v) } else { v };
        v = self.m.open(v);
        while v.waits()
            && let Some(next) = self.m.taken_to(v).into_iter().find_map(Val::some)
        {
            v = self.m.open(next);
        }
        v
    }

    /// It is `of`, or what that has been taken to.
    fn comes_of(&mut self, it: Val, mut of: Val) -> bool {
        while of != it && of.waits() {
            let [whole, step] = self.m.taken_to(of);
            let Some(next) = (step.some().filter(|_| whole != it)).or(whole.some()) else {
                break;
            };
            of = self.m.open(next);
        }
        of == it
    }

    /// The two are written alike, or come to be as they compute.
    fn alike(&mut self, w: &mut Walk, a: Val, b: Val) -> bool {
        let [a, b] = [a, b].map(|v| self.m.open(v));
        // (to run the parts of an elimination that waits is to run it once more at each level)
        let mut eliminates = |mut v: Val| {
            while v.waits() && matches!(self.m.kind(v), Kind::Proj | Kind::App) {
                v = self.m.open(self.m.part(v, 0));
            }
            v.waits() && v.tag() != Tag::Call
        };
        let (computed, again) = (w.computed, w.again);
        if eliminates(a) || eliminates(b) {
            (w.computed, w.again) = (false, false);
        }
        let written = self.alike_at_sight(w, a, b);
        (w.computed, w.again) = (computed, again);
        written
            || again && (a.waits() || b.waits()) && {
                let [x, y] = [a, b].map(|v| self.as_far_as(computed, v));
                (x, y) != (a, b) && self.alike_at_sight(w, x, y)
            }
    }

    fn alike_at_sight(&mut self, w: &mut Walk, a: Val, b: Val) -> bool {
        self.m.meter.probe();
        let [a, b] = [a, b].map(|v| match self.m.kind_of(v) {
            Some(Kind::Cases) if a != b => self.m.elim_part(v, None),
            _ => v,
        });
        if let (View::Type(k), View::Type(l)) = (self.m.view(a), self.m.view(b)) {
            return w.texts || self.m.solved_level(k) == self.m.solved_level(l);
        }
        if let (View::Var(x), View::Var(y)) = (self.m.view(a), self.m.view(b)) {
            return x == y || w.bound <= x.min(y) && x.max(y) < COMPARED;
        }
        for [literal, other] in [[a, b], [b, a]] {
            if let (true, View::Con(c, xs)) = (Machine::is_literal(literal), self.m.view(other)) {
                // (a wide numeral is dear to peel)
                if matches!(self.m.view(literal), View::Big) {
                    return self.m.peel(Val::nat(1)).0 == c && {
                        let x = self.m.open(xs.get(0));
                        w.known((literal, x)).unwrap_or_else(|| {
                            let is = self.m.is_one_more(literal, x);
                            w.keeps((literal, x), is)
                        })
                    };
                }
