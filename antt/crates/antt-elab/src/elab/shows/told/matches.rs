// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A refusal of the match compiler's.

use super::tactics::grind_cc::alike;
use super::{Here, Teller, span};
use crate::elab::shows::error::ElabError;
use crate::elab::shows::kcx::*;
use crate::elab::shows::matches_sem::given::Hypotheses;
use crate::elab::shows::matches_sem::{
    AsTold, ByClauses, Kernel, MVar, a_records_pattern_is_at, as_told, names_as_told,
};
use crate::elab::shows::{Cx, WrittenAs};
use crate::scope::ScopedKind;
use crate::span::Span;
use antt_matches::judge::map::Map;
use antt_matches::why::Failed;
use antt_terms::syntax::{ConRef, DataId, Ix, LevelId, MetaId, Name, RecordId, SortRef, Tm};
use antt_tree::Place;
use antt_tree::finding::of_match::{Case, Handed, Refused};
use antt_tree::finding::{Aside, Calls, Finding, Leaf, Meta, Shown, ShownLevel, Sym, Thing};
use antt_tree::ids::{Con, Sort};

struct Taking<'x, 't, 'a, 'g, 'v> {
    t: &'x mut Teller<'t, 'a, 'g, 'v>,
    here: Here,
}

fn ours(here: &Here, level: u32) -> Lvl {
    let past = level.checked_sub(here.levels.len() as u32);
    Lvl(past.map_or_else(|| here.levels[level as usize], |n| here.cx.lvl().0 + n))
}

impl<'v> Map<Handed, Kernel> for Taking<'_, '_, '_, '_, 'v> {
    fn v(&mut self, it: &Shown) -> Val {
        self.t.val(*it)
    }
    fn cof(&mut self, it: &Shown) -> Val {
        self.t.val(*it)
    }
    fn sort(&mut self, &Sort { data, sort }: &Sort) -> SortRef {
        let data = DataId(data);
        SortRef { data, sort }
    }
    fn con(&mut self, &Con { data, con }: &Con) -> ConRef {
        let data = DataId(data);
        ConRef { data, con }
    }
    fn record(&mut self, it: &u32) -> RecordId {
        RecordId(*it)
    }
    fn field(&mut self, it: &Sym) -> Name {
        self.t.kernel_name(self.t.spelled(*it))
    }
    fn meta(&mut self, it: &Meta) -> Option<MetaId> {
        match *it {
            Meta::Blank(b) => Some(self.t.meta(b)),
            Meta::Level(_) => None,
        }
    }
    fn at(&mut self, it: &Place) -> Span {
        span(*it)
    }
    fn lv(&mut self, it: &ShownLevel) -> LevelId {
        self.t.el.terms().level(self.t.level(*it))
    }
    fn var(&mut self, it: &u32) -> MVar {
        MVar(ours(&self.here, *it))
    }
    fn limit(&mut self, _: &()) -> std::convert::Infallible {
        unreachable!("a limit unwinds")
    }
    fn kernel(&mut self, _: &()) -> Box<ElabError> {
        Box::new(ElabError::internal(
            Span::default(),
            "the kernel refused a part of a match",
        ))
    }
}

type Remade = (Failed<Kernel, Cx>, Vec<MVar>);

impl<'a, 'g, 'v> Teller<'_, 'a, 'g, 'v> {
    fn case(&mut self, it: &Case) -> Remade {
        let here = self.place_of(it.here).0;
        let mut by = Taking { t: self, here };
        let (taken, empty) = (it.taken.mapped(&mut by), it.empty.iter().map(|x| by.var(x)));
        let empty = empty.collect();
        (taken.failed(by.here.cx), empty)
    }

    pub(super) fn calls(&mut self, here: &Here, it: &Calls<u32>) -> Option<Hypotheses> {
        let mut pairs = Vec::new();
        for &(both, more) in &it.pairs {
            let lacked = std::mem::take(&mut self.lacks);
            let open = |t| {
                let t = self.term(t);
                let (t, ts) = (self.moved(here, t), self.el.terms());
                (0..more).fold(t, |t, _| match ts.get(t) {
                    Tm::Lam(_, body) => body,
                    _ => t,
                })
            };
            let both = both.map(open);
            pairs.extend((!std::mem::replace(&mut self.lacks, lacked)).then_some((both, more)));
        }
        let levels = it.hypotheses.iter().map(|l| ours(here, *l).0).collect();
        let told = (ours(here, it.function), here.cx.lvl().0, pairs);
        Some(Hypotheses::as_told(levels, told))
    }

    pub(super) fn at_a_leaf(&mut self, here: &Here, it: &Leaf<u32>) -> Cx {
        let (cx, level) = (here.cx.at_a_leaf(), |l: &u32| ours(here, *l));
        let (depth, ts) = (cx.lvl().0, self.el.terms());
        let written = cx.writable_in(ts);
        let is_written = |l: &Lvl| written[l.0 as usize].is_some();
        let mut defined = Vec::new();
        for l in (it.own[1]..here.levels.len() as u32).map(|l| level(&l)) {
            let value = cx.k.value(self.st, depth - 1 - l.0);
            let ty = cx.k.lookup(self.st, depth - 1 - l.0).expect("in scope").ty;
            if it.named.iter().map(level).any(|it| it == l) {
                cx.the_text_writes(value, WrittenAs::Name(l), None);
            } else if is_written(&l) {
                let below = |t| crate::elab::shows::matches_sem::given::outside(ts, t, depth - l.0);
                let [ty, term] = [ty, value].map(|v| below(cx.k.quote(self.st, v)));
                defined.extend(ty.zip(term).map(|(ty, term)| (l, value, [ty, term])));
            }
        }
        let own = Vec::from_iter((it.own[0]..it.own[1]).map(|l| level(&l)));
        let named = Vec::from_iter(own.iter().copied().filter(is_written));
        let copy_of = it.copy_of.map(span);
        names_as_told(
            self.el,
            self.st,
            &cx,
            (own.clone(), &named),
            &defined,
            copy_of,
        );
        let written =
            |at: &Span| self.el.written_at(*at) == "_" || a_records_pattern_is_at(self.el, *at);
        let blanks = it.blanks.iter().map(|(l, at)| (level(l), span(*at)));
        let cx = cx.passing_over(blanks.filter(|it| written(&it.1)));
        let (gone, unnamed) = (
            it.gone.iter().map(level),
            it.unnamed.iter().map(|it| level(&it.0)),
        );
        let name = |n: Sym| self.kernel_name(self.spelled(n));
        let arguments = it.arguments.iter().flatten();
        let arguments = Vec::from_iter(arguments.map(|(x, is)| (name(*x), is.as_ref().map(level))));
        let so_named = |l: Lvl| {
            let name = cx.k.lookup(self.st, depth - 1 - l.0)?.name;
            arguments.iter().any(|it| it.0 == name).then_some((l, name))
        };
        let live = own
            .iter()
            .copied()
            .filter(|l| !gone.clone().any(|it| it == *l));
        let in_view = (0..level(&it.own[0]).0).map(Lvl).chain(live);
        let so_named = in_view.filter_map(so_named).collect();
        let whose = (it.unnamed.iter()).filter_map(|(l, of)| Some((level(l), (*of)?.map(name))));
        let cx = (cx.leaving_behind(gone.clone()))
            .displaying_a_clause(
                gone.chain(unnamed.clone()),
                [],
                unnamed,
                (arguments, so_named),
            )
            .with_the_hypotheses_of(whose.collect(), it.arguments.is_none());
        for &both in &it.now {
            let [was, now] = both.map(|t| self.term(t));
            let (was, now) = (self.eval(here, was), self.moved(here, now));
            // (in a copy, a value with a part that the text cannot write is shown by the name that stands for it)
            let mut unwritten = false;
            let ts = self.el.terms();
            crate::elab::derived::free_levels(ts, now, depth, &mut |l| {
                unwritten |= !is_written(&Lvl(l))
            });
            let is = |it: &&(_, _, _)| alike(ts, cx.k.quote(self.st, it.1), now);
            let name = defined
                .iter()
                .filter(|_| unwritten && copy_of.is_some())
                .find(is);
            let name = name.map(|it| self.el.terms().add(Tm::Var(Ix(depth - 1 - it.0.0))));
            cx.the_text_writes(was, WrittenAs::Term(name.unwrap_or(now), cx.lvl()), None);
        }
        cx
    }

    /// Served calls that wait to be noted, stand around `at`, and hold no blank being made.
    pub(super) fn served_above(&mut self, at: Option<u32>) {
        let (told, ts) = (&self.made.told, self.el.terms());
        let above = Vec::from_iter(std::iter::successors(at, |k| told.steps[*k as usize].0));
        let now = |(both, _): &mut ([Shown; 2], _)| {
            let [(served, at, _), (call, ..)] = both.map(|it| told.shown[it.0 as usize]);
            let terms = [served, call].map(|it| self.nodes.get(it as usize).copied().flatten());
            let mut waits = false;
            ts.for_each_reachable(&Vec::from_iter(terms.into_iter().flatten()), |_, it| {
                waits |= matches!(it, Tm::Meta(m) if self.under_way.contains(&m.0.wrapping_sub(super::FIRST_BLANK)));
            });
            !waits && at.is_some_and(|k| above.contains(&k))
        };
        for (both, dead) in Vec::from_iter(self.to_serve.extract_if(.., now)) {
            self.served(both, &dead);
        }
    }

    /// `dead`: the levels not read.
    pub(super) fn served(&mut self, both: [Shown; 2], dead: &[u32]) {
        let [(served, at, _), (call, ..)] = both.map(|it| self.made.told.shown[it.0 as usize]);
        let (lacked, here) = (std::mem::take(&mut self.lacks), self.here_but(at, dead));
        let built = [served, call].map(|it| {
            let t = self.term(it);
            self.moved(&here, t)
        });
        let (cx, call) = (here.cx, built[1]);
        let served = cx.k.lazy(self.st, built[0]);
        let (ts, mut head) = (self.el.terms(), call);
        while let Tm::App(f, _) = ts.get(head) {
            head = f;
        }
        if let Tm::ExtApp(run) = ts.get(head) {
            head = ts.ext_app_parts(run).0;
            while let Tm::App(f, _) = ts.get(head) {
                head = f;
            }
        }
