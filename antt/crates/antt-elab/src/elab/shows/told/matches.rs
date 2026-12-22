















                            "and its type cannot depend on what is missing"
                            if matches!(reason.as_deref(), Some(OutOfScope { .. })) =>
                        "`{name}` lacks {lacks} argument{s}, so it is a plain function, {why}: "
                        "of the block's parameter `{}`, which this name takes: ",
                        _ => "whose type is compared as a whole",
                        ConstructorBuildsAnotherType as Builds, OfATerm,
                        crate::names::shown(x.spelled())
                        Matter::TypeMismatch(OfATerm { reason, .. } | Builds { reason, .. })
                        {
                        |it| self.el.named_as_shown(it),
                        || self.named(Thing::Var(x)),
                        }
                    "{what} in the call `{}`",
                    (told.message).adding(|| Some(added), |message| message.add_aside(&said));
                    ));
                    ));
                    );
                    _ => format!("`{}`", self.binder(left_out).given("…")),
                    _ => t,
                    holds || Some(part) == in_hand && !(around && part == e),
                    let (name, s) = (self.named(constructor), if lacks == 1 { "" } else { "s" });
                    let added = crate::matter::Added::TheGoalNamesWhatIsMatchedOn { matched };
                    let called = self.dropped_text(at);
                    let matched = written.map_or_else(
                    let name = crate::names::shown(name.spelled());
                    let said = crate::matter::the_goal_names_what_is_matched_on(matched.spelled());
                    let why = match &it.matter {
                    let written = self.subject_as_written(Thing::Var(x), it.at);
                    let x = self.named(Thing::Var(x));
                    self.el.written_briefly(span(call))
                    size + 1,
                    Thing::None => format!("argument {nth}, in place of the `_`,"),
                    Tm::Lam(_, body) => body,
                    told.message.advise("write it as a λ that gives it what it lacks (a tactic's call beneath that λ sees its variables)".to_string());
                    told.message.prepend(format!(
                    told.message.prepend(format!(
                    told.message.prepend(format!("the kernel rejects {called} (checked once everything it depends on had been inferred): "));
                    use antt_tree::finding::TypeMismatch::{
                    use antt_tree::finding::{Matter, parts::Solvers::OutOfScope};
                    };
                    };
                "write {}: what antt finds there can change when a variable is given a value, so it reads no argument that the calls leave out",
                &Aside::GoalNamesTheSubject(x) => {
                &Aside::ItsLambdaFits(constructor, lacks) => {
                &Aside::OfABlocksParameter(x) => {
                &Aside::WasKept(at) => {
                (0..more).fold(t, |t, _| match ts.get(t) {
                (arguments, so_named),
                (holds, size) = (
                );
                );
                .filter(|_| unwritten && copy_of.is_some())
                .find(is);
                .iter()
                0 => "; this case is long, so antt stopped there, and more cases may be missing".into(),
                1 => "; at least 1 more is missing, which antt didn't list because the cases are long".into(),
                [],
                _ => format!("; at least {more} more are missing, which antt didn't list because the cases are long"),
                Aside::BlankIsNotFixed(..) => {}
                Aside::InACopy(case) => told = self.of_a_match(&case.0, Some(told)),
                ast,
                at: self.el.toks.span(*name),
                clauses,
                clauses,
                cx.the_text_writes(value, WrittenAs::Name(l), None);
                defined.extend(ty.zip(term).map(|(ty, term)| (l, value, [ty, term])));
                F::MatchCallLeavesToATacticAnArgumentThatTheRecursionKeeps { of, call, argument };
                gone.chain(unnamed.clone()),
                head = f;
                let (arena, node) = self.back.nodes[s.ix()];
                let (t, ts) = (self.moved(here, t), self.el.terms());
                let [ty, term] = [ty, value].map(|v| below(cx.k.quote(self.st, v)));
                let below = |t| crate::elab::shows::matches_sem::given::outside(ts, t, depth - l.0);
                let its = read && matches!(tree[s], Text::Var(y) if Thing::Var(y) == x);
                let new = !open.contains(&said) && !advised.contains(what.trim_start_matches('`'));
                let read = self.arena(arena).guest(node).is_some();
                let said = format!(
                let t = self.term(t);
                let what = match left_out {
                name,
                name: *name,
                of, call, argument, ..
                open.extend(new.then_some(said));
                open.join(", ")
                skeleton,
                Some(self.el.written_at(span(tree.at(s)))).filter(|it| its && !it.is_empty())
                subject: Some(s), ..
                true
                ty: *ty,
                ty: text,
                unnamed,
                unreachable!("a function")
                unwritten |= !is_written(&Lvl(l))
                waits |= matches!(it, Tm::Meta(m) if self.under_way.contains(&m.0.wrapping_sub(super::FIRST_BLANK)));
                }
                }
                }
                }
                })
                };
            !waits && at.is_some_and(|k| above.contains(&k))
            "the kernel refused a part of a match",
            && let F::MatchCallChangesAnArgumentThatTheRecursionKeeps {
            &cx,
            &defined,
            (!holds, size)
            (own.clone(), &named),
            )
            ));
            .advice()
            .asides
            .asides
            .collect::<Vec<_>>()
            .copied()
            .displaying_a_clause(
            .filter(placed)
            .filter(|_| it.code() == "match-not-structural")
            .filter(|_| told.blames_the_text())
            .filter(|l| !gone.clone().any(|it| it == *l));
            .find(|m| m.1.iter().any(|c| c.span.covers(told_at)));
            .flatten()
            .is_empty()
            .iter()
            .iter()
            .iter()
            .iter()
            .iter()
            .map(crate::message::antt_syntax::parts)
            .map(Node::new)
            .map(|(ast, clauses, skeleton, ty, name)| ByClauses {
            .map_or_else(|| Ok(Vec::from_iter(declared)), Err);
            .message
            .min_by_key(apart_and_size)?;
            .then(|| self.form_at(it.at, in_a_copy.is_some()));
            .unwrap_or_default();
            .with_the_hypotheses_of(whose.collect(), it.arguments.is_none());
            // (in a copy, a value with a part that the text cannot write is shown by the name that stands for it)
            _ => None,
            arguments.iter().any(|it| it.0 == name).then_some((l, name))
            calls,
            cases_of: it.cases_of.map(con),
            con,
            copy_of,
            crate::elab::derived::free_levels(ts, now, depth, &mut |l| {
            cx.the_text_writes(served, call, Some(built));
            cx.the_text_writes(was, WrittenAs::Term(name.unwrap_or(now), cx.lvl()), None);
            data: DataId(data),
            else {
            head = f;
            head = ts.ext_app_parts(run).0;
            if it.named.iter().map(level).any(|it| it == l) {
            if let &Aside::BlankIsNotFixed(call, _, left_out, nth) = aside {
            in_a_copy,
            it.gone.iter().map(level),
            it.unnamed.iter().map(|it| level(&it.0)),
            let (mut holds, mut size) = (false, 0usize);
            let (of, call, argument) = (of.clone(), call.clone(), *argument);
            let (scoped, ty) = (self.back.decls[d.ix()], self.val(ty));
            let (was, now) = (self.eval(here, was), self.moved(here, now));
            let [(served, at, _), (call, ..)] = both.map(|it| told.shown[it.0 as usize]);
            let [was, now] = both.map(|t| self.term(t));
            let both = both.map(open);
            let call = WrittenAs::Call(cx.k.lazy(self.st, call), function);
            let calls = calls.map(|t| self.made.told.shown[t.0 as usize].0);
            let function = Lvl(cx.lvl().0 - 1 - i.0);
            let is = |it: &&(_, _, _)| alike(ts, cx.k.quote(self.st, it.1), now);
            let it =
            let lacked = std::mem::take(&mut self.lacks);
            let mut unwritten = false;
            let mut waits = false;
            let name = cx.k.lookup(self.st, depth - 1 - l.0)?.name;
            let name = defined
            let name = name.map(|it| self.el.terms().add(Tm::Var(Ix(depth - 1 - it.0.0))));
            let open = |t| {
            let ScopedKind::Function {
            let t = self.term(it);
            let terms = [served, call].map(|it| self.nodes.get(it as usize).copied().flatten());
            let ts = self.el.terms();
            let ty = cx.k.lookup(self.st, depth - 1 - l.0).expect("in scope").ty;
            let value = cx.k.value(self.st, depth - 1 - l.0);
            match aside {
            members.push((&scoped.ast, clauses, self.el.skeleton(*text), ty, *name));
            Meta::Blank(b) => Some(self.t.meta(b)),
            Meta::Level(_) => None,
            missing,
            names: self.back.vars.clone(),
            of,
            outer,
            pairs.extend((!std::mem::replace(&mut self.lacks, lacked)).then_some((both, more)));
            return ElabError::of(differs.span, it);
            return in_a_copy.unwrap_or_else(|| ElabError::internal(at, ""));
            self.calls(&here, &calls)
            self.el,
            self.el.in_arena(&scoped.ast);
            self.el.in_arena(its.0);
            self.lacks = in_a_copy.is_none();
            self.moved(&here, t)
            self.served(both, &dead);
            self.st,
            serving: it.serving.map(|callee| (span(it.case.taken.at), callee)),
            Span::default(),
            Text::Elim {
            told.message = told.message.without_the_advice();
            told.message.advise(format!(
            told.message.append(match more {
            tree.walk(e, |part| {
            ts.for_each_reachable(&Vec::from_iter(terms.into_iter().flatten()), |_, it| {
            while let Tm::App(f, _) = ts.get(head) {
            |at: &Span| self.el.written_at(*at) == "_" || a_records_pattern_is_at(self.el, *at);
            }
            }
            }
            }
            }
            } = &**it
            } = &scoped.kind
            } else if is_written(&l) {
            } if span(tree.at(e)).covers(span(at)) => {
            });
            });
            });
            });
            });
            };
            };
        (0..tree.tms()).map(Node::new).find_map(|e| match tree[e] {
        (taken.failed(by.here.cx), empty)
        ))
        );
        );
        // (a refusal of a call that changes an argument names that itself)
        Box::new(ElabError::internal(
        ConRef { data, con }
        cx
        differs
        for &(both, more) in &it.pairs {
        for &(d, ty) in &it.members {
        for &both in &it.now {
        for (both, dead) in Vec::from_iter(self.to_serve.extract_if(.., now)) {
        for aside in it
        for aside in it
        for l in (it.own[1]..here.levels.len() as u32).map(|l| level(&l)) {
        if !open.is_empty() {
        if let (Tm::Var(i), false) = (ts.get(head), std::mem::replace(&mut self.lacks, lacked)) {
        if let Some(its) = in_a_clause.or(members.first()) {
        if let Some(Matter::NotStructural(it)) = differs.message.matter()
        if let Some(more) = it.unlisted {
        if let Tm::ExtApp(run) = ts.get(head) {
        if self.lacks || form == Some(None) {
        let (cx, call) = (here.cx, built[1]);
        let (cx, level) = (here.cx.at_a_leaf(), |l: &u32| ours(here, *l));
        let (depth, ts) = (cx.lvl().0, self.el.terms());
        let (failed, at) = (self.case(&it.case).0, span(it.at));
        let (gone, unnamed) = (
        let (lacked, here) = (std::mem::take(&mut self.lacks), self.here_but(at, dead));
        let (outer, here) = (self.cx(it.outer), self.place_of(it.case.here).0);
        let (taken, empty) = (it.taken.mapped(&mut by), it.empty.iter().map(|x| by.var(x)));
        let (told, ts) = (&self.made.told, self.el.terms());
        let (tree, in_hand) = (self.tree, self.in_hand);
        let (ts, mut head) = (self.el.terms(), call);
        let [(served, at, _), (call, ..)] = both.map(|it| self.made.told.shown[it.0 as usize]);
        let above = Vec::from_iter(std::iter::successors(at, |k| told.steps[*k as usize].0));
        let advised = told
        let apart_and_size = |&e: &Node| {
        let arguments = it.arguments.iter().flatten();
        let arguments = Vec::from_iter(arguments.map(|(x, is)| (name(*x), is.as_ref().map(level))));
        let blanks = it.blanks.iter().map(|(l, at)| (level(l), span(*at)));
        let built = [served, call].map(|it| {
        let calls = (it.case.calls.clone()).and_then(|calls| {
        let con = |Con { data, con }| ConRef {
        let copy_of = it.copy_of.map(span);
        let cx = (cx.leaving_behind(gone.clone()))
        let cx = cx.passing_over(blanks.filter(|it| written(&it.1)));
        let data = DataId(data);
        let data = DataId(data);
        let declared = members
        let empty = empty.collect();
        let form = (0..tree.tms())
        let form = members
        let here = self.place_of(it.here).0;
        let in_a_clause = members
        let in_view = (0..level(&it.own[0]).0).map(Lvl).chain(live);
        let is_written = |l: &Lvl| written[l.0 as usize].is_some();
        let levels = it.hypotheses.iter().map(|l| ours(here, *l).0).collect();
        let live = own
        let missing = Vec::from_iter(it.missing.iter().map(|case| self.case(case)));
        let mut by = Taking { t: self, here };
        let mut defined = Vec::new();
        let mut members = Vec::new();
        let mut open = Vec::new();
        let mut pairs = Vec::new();
        let mut told = as_told(self.el, self.st, told, failed);
        let name = |n: Sym| self.kernel_name(self.spelled(n));
        let named = Vec::from_iter(own.iter().copied().filter(is_written));
        let now = |(both, _): &mut ([Shown; 2], _)| {
        let of = form
        let own = Vec::from_iter((it.own[0]..it.own[1]).map(|l| level(&l)));
        let placed = |&e: &Node| matches!(tree[e], Text::Elim { .. }) && tree.at(e) == at;
        let served = cx.k.lazy(self.st, built[0]);
        let so_named = in_view.filter_map(so_named).collect();
        let so_named = |l: Lvl| {
        let told = (ours(here, it.function), here.cx.lvl().0, pairs);
        let told = AsTold {
        let told_at = span(it.case.taken.at);
        let tree = self.tree;
        let whose = (it.unnamed.iter()).filter_map(|(l, of)| Some((level(l), (*of)?.map(name))));
        let written =
        let written = cx.writable_in(ts);
        match *it {
        MVar(ours(&self.here, *it))
        names_as_told(
        RecordId(*it)
        self.stands_in(&here);
        self.t.el.terms().level(self.t.level(*it))
        self.t.kernel_name(self.t.spelled(*it))
        self.t.val(*it)
        self.t.val(*it)
        Some(Hypotheses::as_told(levels, told))
        Some(self.node_of(form))
        SortRef { data, sort }
        span(*it)
        told
        told
        unreachable!("a limit unwinds")
        use antt_tree::syntax::{Tm as Text, TmId as Node};
        use antt_tree::syntax::{Tm as Text, TmId as Node};
        use crate::matter::{Matter, not_structural::Finding as F};
        while let Tm::App(f, _) = ts.get(head) {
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
        })
        });
        });
        };
        };
        };
        };
        };
    /// `dead`: the levels not read.
    /// A call that differs at a blank is told as one that leaves the argument to a tactic.
    /// Served calls that wait to be noted, stand around `at`, and hold no blank being made.
    /// The `elim` at this place. Several nodes may share a place (in a `do` block, or in a host's tree): then the smallest that holds the text in hand is taken.
    /// The variable as an `elim` around the place writes it, in a text that antt has read for a host: that may have lent it under another name.
    /// With `around`, that text itself does not count as holding it.
    AsTold, ByClauses, Kernel, MVar, a_records_pattern_is_at, as_told, names_as_told,
    fn at(&mut self, it: &Place) -> Span {
    fn case(&mut self, it: &Case) -> Remade {
    fn cof(&mut self, it: &Shown) -> Val {
    fn con(&mut self, &Con { data, con }: &Con) -> ConRef {
    fn field(&mut self, it: &Sym) -> Name {
    fn form_at(&mut self, at: Place, around: bool) -> Option<crate::ast::TmRef> {
    fn kernel(&mut self, _: &()) -> Box<ElabError> {
    fn limit(&mut self, _: &()) -> std::convert::Infallible {
    fn lv(&mut self, it: &ShownLevel) -> LevelId {
    fn meta(&mut self, it: &Meta) -> Option<MetaId> {
    fn record(&mut self, it: &u32) -> RecordId {
    fn sort(&mut self, &Sort { data, sort }: &Sort) -> SortRef {
    fn v(&mut self, it: &Shown) -> Val {
    fn var(&mut self, it: &u32) -> MVar {
    here: Here,
    let past = level.checked_sub(here.levels.len() as u32);
    Lvl(past.map_or_else(|| here.levels[level as usize], |n| here.cx.lvl().0 + n))
    pub(super) fn asides(&mut self, it: &Finding, mut told: ElabError) -> ElabError {
    pub(super) fn at_a_leaf(&mut self, here: &Here, it: &Leaf<u32>) -> Cx {
    pub(super) fn calls(&mut self, here: &Here, it: &Calls<u32>) -> Option<Hypotheses> {
    pub(super) fn left_to_a_tactic(&self, differs: ElabError) -> ElabError {
    pub(super) fn of_a_match(&mut self, it: &Refused, in_a_copy: Option<ElabError>) -> ElabError {
    pub(super) fn served(&mut self, both: [Shown; 2], dead: &[u32]) {
    pub(super) fn served_above(&mut self, at: Option<u32>) {
    pub(super) fn subject_as_written(&self, x: Thing, at: Place) -> Option<&str> {
    t: &'x mut Teller<'t, 'a, 'g, 'v>,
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A refusal of the match compiler's.
fn ours(here: &Here, level: u32) -> Lvl {
impl<'a, 'g, 'v> Teller<'_, 'a, 'g, 'v> {
impl<'v> Map<Handed, Kernel> for Taking<'_, '_, '_, '_, 'v> {
struct Taking<'x, 't, 'a, 'g, 'v> {
type Remade = (Failed<Kernel, Cx>, Vec<MVar>);
use antt_matches::judge::map::Map;
use antt_matches::why::Failed;
use antt_terms::syntax::{ConRef, DataId, Ix, LevelId, MetaId, Name, RecordId, SortRef, Tm};
use antt_tree::finding::of_match::{Case, Handed, Refused};
use antt_tree::finding::{Aside, Calls, Finding, Leaf, Meta, Shown, ShownLevel, Sym, Thing};
use antt_tree::ids::{Con, Sort};
use antt_tree::Place;
use crate::elab::shows::error::ElabError;
use crate::elab::shows::kcx::*;
use crate::elab::shows::matches_sem::given::Hypotheses;
use crate::elab::shows::matches_sem::{
use crate::elab::shows::{Cx, WrittenAs};
use crate::scope::ScopedKind;
use crate::span::Span;
use super::tactics::grind_cc::alike;
use super::{Here, Teller, span};
}
}
}
}
};
