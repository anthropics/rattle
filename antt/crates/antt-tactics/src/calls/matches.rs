



















                && !matches!(self.made(d), Made::Text | Made::Where)
                *ran = [true, ran[1] || self.is_derived(d, |it| it.rec)];
                c == d && (parts.iter().zip(its.iter())).all(|(a, y)| self.is_put_for(a, y, met))
                false => Val::NONE,
                Frame::App(a) => met.memo || self.is_no_more_than_a_variable(a, met),
                Frame::Elim(_) | Frame::ExtApp(_) => false,
                Frame::Proj(_) => matches,
                let record = self.m.force(on);
                let x = self.any_argument(&mut ty)?;
                None
                on = self.m.proj(record, label);
                return form.neutral().then_some(on);
                return Some(v);
                return Some(Val::NONE);
                Some(it)
                true => (self.m).entry_type(of, self.m.con_ref(c).at, k, |_, j| fields[j]),
                v = self.m.app(v, x);
                v = self.m.step(v);
            (Frame::Proj(_), [elim @ Frame::Elim(_), rest @ ..]) => (elim, rest),
            // (a projection waits on the record itself)
            // (the compiled code is run, so that its cases get their names)
            _ => cases,
            _ => return met.cases.is_empty().then_some(((x, fields), Vec::new())),
            _ => self.is_refl(a) || met.patterns.iter().any(|it| self.is_put_for(a, it.0, met)),
            _ => Some(x),
            a = self.m.below(a);
            args = args.filter(|_| self.any_argument(&mut rest).is_some());
            at = next.unwrap_or_else(|| self.at_a_constructor(at, c, parts.len()));
            compiled: ran[0],
            fields.push(self.rigid(ty).1);
            fields.retain(|_| !left.frames.is_empty());
            fits.then_some(())?;
            for label in fields {
            Frame::App(_) => return None,
            Frame::Elim(it) => it,
            frames,
            frames.iter().fold(pattern, |v, &it| self.m.replay(it, v))
            frames.push(outer);
            given.extend(self.ways.matches.all[at].new.clone().zip(parts.iter()));
            if let Frame::Proj(it) = *it {
            if v.tag() == Tag::Lam {
            Kind::Cases => Val::nat(self.m.text_in(cases).0.into()),
            Lenv::of(parts.get(0)),
            let (x, mut fields) = left.on.clone()?;
            let computed = false;
            let fits = match frame {
            let form = self.m.force(on);
            let left = &self.ways.matches.all[at];
            let next = self.ways.matches.all[at].next.get(&c).copied();
            let pattern = self.m.con_value(c, &fields);
            let Some(&(_, mut on)) = given.iter().find(|it| it.0 == x) else {
            let Some((c, parts)) = self.m.as_con(form) else {
            let ty = match typed {
            met,
            met.patterns.push((on, pattern));
            new,
            next,
            on,
            other => other,
            outer = self.m.below(outer);
            parts.len() - 1,
            return None;
            return v == x;
            self.calls_on_the_way(call, Reading { computed, ..how });
            self.def_called(call),
            self.first.clear();
            v = self.fold(v);
            View::Interval | View::CofSort => Some(self.m.variable(level, ty).1),
            View::ProofSort(_) => None,
            View::Var(_) | View::Dim(_) | View::CofVar(_) => met.a_field || a == whole,
            {
            || both.is_some_and(|((c, parts), (d, its))| {
            }
            }
            }
            } else if let Some(d) = self.called(v)
            } else {
            } else {
            })
            };
            };
            };
            };
        (!met.cases.contains(&cases)).then_some(())?;
        (left.met.cases.first().copied()).filter(|_| !left.met.memo && left.on.is_some())
        (matches || fields.len() < 2).then_some(())?;
        );
        *ty = pi.map_or(Val::NONE, |pi| self.m.pi_cod(pi, x));
        // (a match on an indexed family goes on by equations of indices, which variables do not decide: it is followed no further)
        // (cases that were met before: a clause has fired, and this is the recursion that it left)
        // (the arguments up to the last `refl` are indices and their equations)
        at
        first.unwrap_or_else(|| self.at_variables(key))
        for &frame in &rest[equations.map_or(0, |k| k + 1)..] {
        for k in 0..n {
        frames.push(elim);
        frames.reverse();
        if self.ways.matches.all[first].compiled {
        if std::mem::take(&mut self.open) {
        let (first, on) = (self.left_of(call), self.waited_on(call)?);
        let (first, rest) = match (first, rest) {
        let (first, rest) = s.frames[fields.len().saturating_sub(1)..].split_first()?;
        let (frames, mut met) = (left.frames.clone(), left.met.clone());
        let (from, mut ty) = (self.next_rigid(), self.m.def_type(key.0, key.1));
        let (level, x) = self.rigid(ty);
        let (mut at, args) = (self.left_of(call), self.m.parts(call).from(1));
        let (mut frames, mut outer) = (Vec::new(), v);
        let (new, mut rest) = (from..self.next_rigid(), ty);
        let (of, from) = (self.m.force(of), self.next_rigid());
        let (on, frames) = found.map_or((None, Vec::new()), |it| (Some(it.0), it.1));
        let (typed, mut fields) = (self.builds(c, of), Vec::new());
        let args = (0..key.2).map(|_| self.any_argument(&mut ty));
        let at = self.left_of(call);
        let at = self.what_is_left(left, ty, new, Met::default());
        let both = self.m.as_con(v).zip(self.m.as_con(pattern));
        let cases = self.m.cases_as_written(cases);
        let cases = self.m.open(cases);
        let cases = self.text_of_cases(self.m.part(elim, 1));
        let dom = pi.map_or(Val::NONE, |pi| self.m.pi_dom(pi));
        let elim = match *first {
        let equations = rest.iter().rposition(refl).filter(|_| indexed);
        let fields = Vec::from_iter(s.frames.iter().map_while(label));
        let first = self.ways.matches.first.get(&key).copied();
        let found = stuck.and_then(|it| self.taken_apart(it, &mut met));
        let indexed = matches!(*first, Frame::Elim(it) if self.m.parts(it).len() > 2);
        let indexed = self.m.parts(frames[0]).len() > 2;
        let key = (
        let label = |it: &Frame| {
        let left = &self.ways.matches.all[at];
        let left = &self.ways.matches.all[at];
        let left = (!indexed).then(|| {
        let left = args.map(|args| self.m.call_value(key.0, key.1, &args));
        let left = left.and_then(|it| self.run_on_variables(it, ty, &mut ran));
        let left = left.filter(|it| it.waits()).map(|it| self.unfolding(it));
        let matches = matches!(first, Frame::Elim(_));
        let mut a = whole;
        let mut args = args.collect::<Option<Vec<Val>>>();
        let mut given = Vec::from_iter(self.ways.matches.all[at].new.clone().zip(args.iter()));
        let mut ran = [false; 2];
        let new = from..self.next_rigid();
        let next = Map::default();
        let next = self.what_is_left(left, ty, new, met);
        let of = self.m.type_of(on);
        let on = self.m.part(frames[0], 0);
        let parts = self.m.parts(call);
        let pi = Some(self.m.force(*ty)).filter(|it| it.tag() == Tag::Pi);
        let refl = |it: &Frame| matches!(*it, Frame::App(a) if { let a = self.m.open(a); self.is_refl(a) });
        let s = self.spine(v)?;
        let Some(&(_, pattern)) = met.patterns.iter().find(|it| it.0 == x) else {
        let stuck = left.filter(|it| it.stuck());
        let ty = self.m.open(ty);
        let ty = self.m.type_of(frames[frames.len() - 1]);
        let v = self.m.open(v);
        let View::Var(x) = self.m.view(s.head) else {
        let whole = self.m.open(whole);
        let x = self.any_of(dom)?;
        loop {
        loop {
        match self.m.kind(cases) {
        match self.m.view(a) {
        match self.m.view(ty) {
        met.a_field |= matches && !fields.is_empty();
        met.cases.push(cases);
        met.memo |= ran[1];
        next
        self.m.meter.probe();
        self.m.meter.probe();
        self.ways.matches.all.len() - 1
        self.ways.matches.all.push(Left {
        self.ways.matches.all[at].next.insert(c, next);
        self.ways.matches.first.insert(key, at);
        self.ways.matches.open |= left.is_some_and(Val::meta);
        Some(((x, fields), frames))
        Some(self.calls_on_the_way(on, how))
        Some(x)
        v == x
        while args.is_some() && self.m.force(rest).tag() == Tag::Pi {
        while outer != elim {
        while self.m.kind_of(a) == Some(Kind::Proj) {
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
        });
        });
        };
        };
        };
        };
        };
    /// [`Left::on`] and [`Left::frames`], if `v` is the function's own match: an eliminator on a variable or on a field of one, or, before
    /// `ran`: [`Left::compiled`] and [`Met::memo`].
    /// `v` is what the patterns so far make of `x`.
    /// A blank has been solved.
    /// a blank stands in something that is left
    /// A function that takes a proof of a face, given or still to come, is not run, and has no match of its own.
    /// A key for the cases of an eliminator, the same for all closures of one text.
    /// A variable of this type; none, if it is a sort of proofs.
    /// A variable, a field of one once a field has been taken apart, what the patterns so far make of a variable, or `refl`.
    /// any eliminator, one projection or path application of a variable. It may be applied to what adds nothing to the variables.
    /// by definition, levels and number of arguments: the index in `all` of what is left at variables
    /// compiled code was run on the way
    /// Computes through compiled code, and under the binders of arguments that are lacking, up to a head form or a call of the text.
    /// If the call's own match waits on an argument, on a part or a field of one, or lacks it: the number of calls on the way of what it waits on.
    /// one of them takes a field apart
    /// The call's entry in [`Matches::first`].
    /// The cases of the function's first match, as [`Tc::text_of_cases`] gives them. None: it has none at variables, or recurses through a memo.
    /// the eliminator, and the frames over it; empty, if a projection or a path application is what waits
    /// the function recurses through a memo
    /// the levels of the variables that are new here: arguments, or fields
    /// The same for the domain of `ty`, which becomes the codomain there. If `ty` is no Π, the variable has no type.
    /// their cases, as [`Tc::text_of_cases`] gives them
    /// what is left at each constructor, by its index in [`Matches::all`]
    /// What is left when `c`, at `n` new variables, is put for what entry `at` takes apart.
    /// what is taken apart next: a variable's level, and a path of fields in it; none, if what is left is no match of the function's own
    /// What the call's own match waits on, if it waits; `Val::NONE` if the call lacks that argument.
    /// what they took apart, each with the constructor that was put for it
    a_field: bool,
    all: Vec<Left>,
    cases: Vec<Val>,
    compiled: bool,
    first: Map<(DefId, Lenv, usize), usize>,
    fn any_argument(&mut self, ty: &mut Val) -> Option<Val> {
    fn any_of(&mut self, ty: Val) -> Option<Val> {
    fn at_a_constructor(&mut self, at: usize, c: ConId, n: usize) -> usize {
    fn at_variables(&mut self, key: (DefId, Lenv, usize)) -> usize {
    fn is_no_more_than_a_variable(&mut self, whole: Val, met: &Met) -> bool {
    fn is_put_for(&mut self, v: Val, x: Val, met: &Met) -> bool {
    fn left_of(&mut self, call: Val) -> usize {
    fn run_on_variables(&mut self, mut v: Val, mut ty: Val, ran: &mut [bool; 2]) -> Option<Val> {
    fn taken_apart(&mut self, v: Val, met: &mut Met) -> Option<((u32, Vec<Name>), Vec<Val>)> {
    fn waited_on(&mut self, call: Val) -> Option<Val> {
    fn what_is_left(&mut self, left: Option<Val>, ty: Val, new: Range<u32>, mut met: Met) -> usize {
    frames: Vec<Val>,
    memo: bool,
    met: Met,
    new: Range<u32>,
    next: Map<ConId, usize>,
    on: Option<(u32, Vec<Name>)>,
    open: bool,
    patterns: Vec<(Val, Val)>,
    pub fn forgets(&mut self) {
    pub(crate) fn first_match(&mut self, call: Val) -> Option<Val> {
    pub(crate) fn text_of_cases(&mut self, cases: Val) -> Val {
    pub(super) fn waits(&mut self, call: Val, how: Reading) -> Option<u64> {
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
#[derive(Clone, Default)]
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What that leaves is kept, and serves all calls of the function with as many arguments.
//! Whether a function's own match waits. The function is run on variables, and again at each constructor that its match meets.
/// The eliminators of the function's match that were met so far.
/// What is left of a function that is run on variables, with constructors put for those that its match has taken apart so far.
impl Matches {
impl Tc<'_, '_> {
pub(super) struct Matches {
struct Left {
struct Met {
use antt_values::{ConId, DefId, Kind, Lenv, Map, Name, Tag, Val, View};
use crate::matcher::Frame;
use crate::Tc;
use std::ops::Range;
use super::{Made, Reading};
}
}
}
}
}
