// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One instance of an equation at a place, with its side conditions (s4 §4.13).

use super::add_new;
use super::rounds::Short;
use crate::added::*;
use crate::lemma::Arg;
use crate::matcher::{Binds, Key, LooksUp};
use crate::no::Res;
use crate::rules::{Copied, Equation, FITS, Given, Gives, HEIGHT, Marks, Rules, bare_lambda};
use crate::search;
use crate::tc::Tc;
use crate::written::How;
use antt_values::{Cx, Level, Node, Tm, Val};

pub trait Applies {
    /// The lemma at the levels `own` and before any argument, as a term of `cx` with its type.
    fn lemma_at(&mut self, cx: Cx, of: &Copied, own: &[Level]) -> Option<(Tm, Val)>;
    /// The constant path, if it has the type `ty`.
    fn refl(&mut self, cx: Cx, ty: Val) -> Option<Tm>;
}

impl Applies for Tc<'_, '_> {
    fn lemma_at(&mut self, cx: Cx, of: &Copied, own: &[Level]) -> Option<(Tm, Val)> {
        let head = self.lemma_term(&of.lemma, cx.depth, own);
        let ty = match own {
            [] => of.whole,
            _ => self.type_of_lemma(cx, head)?,
        };
        Some((head, ty))
    }

    fn refl(&mut self, cx: Cx, ty: Val) -> Option<Tm> {
        let (from, to, at) = self.ends(ty)?;
        let (path, depth) = (self.m.force(ty), cx.depth as usize);
        let one = self.m.run_of(&[Val::ONE]);
        let at_one = self.m.family(path, one);
        (self.m.conv_ty(depth, at, at_one) && self.m.conv(depth, at, from, to)).then_some(())?;
        let end = self.m.quote_at(cx, from, at);
        let end = self.m.shift(end, 1);
        let constant = self.path(end);
        self.check(cx, constant, ty).is_ok().then_some(constant)
    }
}

/// Where an equation is tried.
#[derive(Clone, Copy)]
pub struct Place {
    pub cx: Cx,
    pub v: Val,
    /// `NONE`: it stands as a type, for ↔ steps
    pub ty: Val,
    /// these two as in `walk::Here`
    pub part: Option<bool>,
    pub inside: bool,
}

impl Place {
    /// A term for the place, with the place's type ascribed if it does not tell its own.
    pub(super) fn inferring(&self, tc: &mut Tc, t: Tm) -> Tm {
        if tc.m.infers(t) {
            return t;
        }
        let ty = tc.m.quote(self.cx, self.ty);
        tc.mk(Node::The(ty, t))
    }
}

/// An equation at arguments that make its side the place, where that is a step.
pub struct Instance {
    /// the lemma at its levels and arguments, a term of the place's context whose type is inferred
    pub proof: Tm,
    /// what the place becomes, as the lemma writes it; `NONE` of `Gives::Proof`
    pub to: Val,
    /// it fits by η at a record
    pub by_eta: bool,
    /// the givens that it uses
    pub used: Vec<usize>,
    /// the equations and givens that served in rounds for its side conditions; these and `used` are marked when the round stands
    pub served: [Vec<usize>; 2],
}

/// Why an equation that looks fitting was not applied.
#[derive(Clone)]
pub enum Why {
    NotOfItsType,
    NotSupplied {
        /// the argument's type
        of_type: (Cx, Val),
        at_a_numeral: bool,
        /// nothing later depends on it
        a_premise: bool,
        /// if the equation was read under binders: whether it differed there at each place that lacked the argument
        differs: Option<bool>,
    },
    CongruenceNotShown,
    CongruenceDoesNotTake,
    IllTypedAsSettled,
    LevelNotShown,
    AsWritten,
    NotSmaller,
}

impl Why {
    /// Of an argument that does not have its type.
    pub fn ill_typed(of: &Copied) -> Why {
        match of.is_plain() {
            true => Why::NotOfItsType,
            false => Why::IllTypedAsSettled,
        }
    }
}

/// How many proofs by the same list may lie one inside another.
const NESTED: u32 = 2;

/// What the reading under binders has found, and whether some pair of binders did not fit.
struct Beneath {
    terms: Vec<(Key, Val)>,
    misfit: bool,
}

/// An instance while its arguments are filled.
struct Filling<'e> {
    n: usize,
    it: &'e Equation,
    at: &'e Place,
    noted: Binds,
    beneath: Option<Beneath>,
    /// the marks before its first side condition
    marks: Option<Marks>,
}

/// `Err`: the reason, if there is one to tell.
type Came<T> = Res<Result<T, Option<Why>>>;

impl Rules {
    /// The match of equation `n` at the place, by the means of the round in progress. One that is late waits for the reading under binders.
    pub fn fit(&mut self, tc: &mut Tc, n: usize, at: &Place) -> Option<Binds> {
        let it = &self.has.equations[n];
        let looks = LooksUp {
            in_brackets: &it.in_brackets,
            fired: at.part.is_none().then_some(&*self.at_what_fired),
            late: self.late.as_deref(),
            round: Some(at.inside),
        };
        let (vars, side, place) = (it.of.vars(false), (it.from, it.ty), (at.v, at.ty.some()));
        let (looked, mut applied) = (tc.look_ups(), (self.rounds.on.applied, false));
        let noted = match self.rewrites {
            true => looks.candidate(tc, at.cx, vars, side, place),
            false => looks.late_candidate(tc, at.cx, vars, side, place, &mut applied),
        };
        self.rounds.wanted.applied |= applied.1 && at.part.is_none();
        // (a look-up may come out otherwise under other variables)
        self.kept.stirred += u64::from(noted.is_some() || applied.1 || tc.look_ups() > looked);
        let noted = noted?;
        if noted.shown_by_eta && self.by_eta.held_back {
            self.by_eta.wanted = true;
            return None;
        }
        if at.part.is_some() && !self.rounds.on.parts {
            self.rounds.wanted.parts = true;
            return None;
        }
        self.rounds.met_eta |= noted.shown_by_eta;
        (!noted.late || self.reads_beneath(n)).then_some(noted)
    }

    /// Whether the reading under binders is on. If not, it is wanted for this equation.
    fn reads_beneath(&mut self, n: usize) -> bool {
        if !self.rounds.second {
            self.rounds.left_open = true;
            self.rounds.may_differ(Some(n));
        }
        self.rounds.second
    }

    /// From a match: the other arguments are supplied, all are held to their types, and the step is confirmed.
    /// Marks and `tried` are left as they were. After a no, `told` has the reason.
    pub(super) fn completed(
        &mut self,
        tc: &mut Tc,
        n: usize,
        at: &Place,
        noted: Binds,
    ) -> Res<Option<Instance>> {
        let (equations, tried) = (self.has.equations.clone(), self.tried.len());
        let mut filling = Filling {
            n,
            it: &equations[n],
            at,
            noted,
            beneath: None,
            marks: None,
        };
        let outer = self.rounds.trying.replace(n);
        let came = self.confirmed(tc, &mut filling);
        self.rounds.trying = outer;
        let (came, mut served) = (came?, <[Vec<usize>; 2]>::default());
        if let Some(had) = filling.marks {
            let has = self.marks();
            let new = |had: &[bool], has: &[bool]| {
                Vec::from_iter((0..had.len().min(has.len())).filter(|&k| has[k] && !had[k]))
            };
            served = [new(&had.0, &has.0), new(&had.1, &has.1)];
            self.put_marks(had);
        }
        let why = match came {
            Ok(mut it) => {
                it.used.extend(self.tried.drain(tried..));
                return Ok(Some(Instance { served, ..it }));
            }
            Err(why) => why,
        };
        self.tried.truncate(tried);
        self.kept.no_steps += u64::from(matches!(why, Some(Why::AsWritten | Why::NotSmaller)));
        self.tells(n, why, filling.beneath.map(|it| it.misfit));
        Ok(None)
    }

    /// `misfit`: of the reading under binders, if it was made. An equation that differs there does not look fitting.
    fn tells(&mut self, n: usize, why: Option<Why>, misfit: Option<bool>) {
        if self.rounds.depth > 0 {
            return;
        }
        let told = &mut self.told;
        let numeral = matches!(why, Some(Why::NotSupplied { at_a_numeral, .. }) if at_a_numeral);
        add_new(&mut told.at_a_numeral, numeral.then_some(n));
        let supplied = !matches!(why, Some(Why::NotSupplied { .. }));
        if let Some(why) = why.filter(|_| misfit != Some(true)) {
            told.not_applied(n, why);
        }
        let Some(misfit) = misfit.filter(|it| *it || !supplied) else {
            return;
        };
        for (_, why) in told.not_applied.iter_mut().filter(|it| it.0 == n) {
            if let Why::NotSupplied { differs, .. } = why {
                *differs = Some(misfit && differs.unwrap_or(true));
            }
        }
    }

    fn confirmed(&mut self, tc: &mut Tc, filling: &mut Filling) -> Came<Instance> {
        let (head, args, states) = match self.filled(tc, filling)? {
            Ok(it) => it,
            Err(why) => return Ok(Err(why)),
        };
        let (it, &Place { cx, v, ty, .. }) = (filling.it, filling.at);
        let depth = cx.depth as usize;
        let sides = match it.gives {
            Gives::Path => (tc.ends(states))
                .filter(|its| tc.m.conv_ty(depth, its.2, ty))
                .map(|its| (its.0, its.1)),
            Gives::Iff => tc.converse(cx, states),
            Gives::Proof => Some((states, Val::NONE)),
        };
        let turned = |(a, b)| if it.back { (b, a) } else { (a, b) };
        let Some((from, to)) = sides.map(turned).filter(|sides| match it.gives {
            Gives::Path => tc.m.conv(depth, ty, v, sides.0),
            _ => tc.m.conv_ty(depth, v, sides.0),
        }) else {
            return Ok(Err(None));
        };
        if it.gives != Gives::Proof {
            if self.stays_as_written(tc, filling.at, to) {
                return Ok(Err(Some(Why::AsWritten)));
            }
            if permutes(tc, it) && !self.is_smaller(tc, filling.at, [to, from]) {
                return Ok(Err(Some(Why::NotSmaller)));
            }
        }
        // (quoted, so that the goal's own `let`s stay)
        let written = |(x, ty)| {
            let x = bare_lambda(tc, x);
            tc.m.quote_at(cx, x, ty)
        };
        let args = Vec::from_iter(args.into_iter().map(written));
        Ok(Ok(Instance {
            proof: tc.app(head, &args),
            to,
            by_eta: filling.noted.shown_by_eta,
            used: it.of.settled_by.clone(),
            served: Default::default(),
        }))
