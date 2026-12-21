







                    .flatten()?;
                    .judged((cx, Val::TOP, None), it, share)
                    .ok()
                    crate::drive::meet(limit)
                    kind,
                    limit,
                    self.m.was_judged(all);
                    sentence,
                "the kernel finds equal what was told apart".into()
                ..,
                [Sort::Kan(l), other] if other == Sort::Kan(l) => self.m.universe_at(l),
                _ => return None,
                equal
                Err(KernelRejected::RefusedByTheKernel { refused }.at(at))
                format!("the kernel refuses what was compared ({kind:?})")
                if equal {
                KernelKind::UnknownDefinition
                let (kind, limit) = (KernelKind::ResourceLimit, Some(limit));
                let equal = self
                let refused = Box::new(Refused {
                let share = &mut Some(u64::MAX);
                let Some(at) = at.filter(|_| limit != Limit::Body) else {
                let what = format!("the kernel refuses a long comparison ({kind:?})");
                Ok(None)
                self.looks.felt(limit);
                self.m.fail_the_audit(&what, &terms);
                | KernelKind::LevelScope,
                | KernelKind::LevelTooLarge
                | KernelKind::UnknownData
                }
                });
                };
            "a rule asks on one clause of a face"
            ) => return,
            // (its yes may rest on an empty type)
            _ => Ok(None),
            _ => return,
            _ => self.asked_of_the_kernel((cx, face), it, (true, share)),
            Answer::Differ if equal => "the kernel tells apart what was found equal".into(),
            Answer::No(
            Answer::No(kind, ..) if equal => {
            Answer::Yes if !equal && !self.m.reads_empty_types => {
            bytes,
            clauses.next().is_none(),
            let [a, b] = [1, 2].map(|k| el.lam_over(&c, c.terms[k]));
            let at = self.told.in_hand.map(|e| self.tree.at(e));
            let c = c.ok()?;
            let c = el.closing_with(cx, &symbols, &terms, (true, false), &|_| !lets, &[]);
            let mut read = |v, ty| el.m.read_at(&Ren::own(cx.k), v, ty, it.depth).ok();
            let symbols = el.symbols(cx);
            let terms = [read(ty, Val::NONE)?, read(it.a, ty)?, read(it.b, ty)?];
            name: String::new(),
            None => match [it.a, it.b].map(|v| self.m.sort_of(it.depth, v)) {
            None => {
            place: Place::default(),
            places: Vec::new(),
            return Some((known?.clone(), terms));
            return;
            self.unifier.left_apart.push((at, equal.is_ok()));
            Some((Answer::Differ, _)) => Ok(Some(false)),
            Some((Answer::Limit(limit, sentence), _)) => {
            Some((Answer::No(kind, ..), terms)) if cfg!(antt_audit_comparisons) => {
            Some((Answer::Yes, _)) => Ok((!self.m.reads_empty_types).then_some(true)),
            Some([a, b, el.pi_over(&c, c.terms[0])])
            Some(equal) => equal,
            Some(ty) => ty,
            Some(ty) if self.m.sort_of(it.depth, ty) == Sort::Binder => return None,
            Some(yes @ Some((Answer::Yes, _))) => yes,
            what: What::Question(About::Proof),
            worded: false,
            |m: &mut antt_values::Machine| m.within(1 << 24, |m| m.conv(depth as usize, ty, a, b));
            }
            }
            }
            }
            }
            },
        &mut self,
        &mut self,
        (cx, face): (Cx, Val),
        (cx, face, at): (Cx, Val, Option<Place>),
        (lets, share): (bool, &mut Option<u64>),
        (self.tree.decls() > 0 && self.nothing_open_in(it)).then_some(())?;
        (self.tree.decls() > 0).then_some(())?;
        );
        *share = share.filter(|_| terms.is_some());
        // (a task has no declaration whose levels a question could take)
        // (what holds whatever the lets stand for is asked without them: their values would be checked again)
        all.into_iter().all(|v| self.m.open_in(v) == Open::Nothing)
        assert!(
        if !matches!(equal, Ok(Some(true) | None)) {
        if known.is_some() || self.wording || self.items.decided {
        it.writer.found.clear();
        it.writer.mentions.truncate(it.mentioned);
        it.writer.open.take().is_none().then_some(())?;
        it: Pair,
        it: Pair,
        let (before, broke, felt) = (self.m.meter.apart(), self.m.broke.len(), self.m.felt());
        let (before, broke, felt) = (self.m.meter.apart(), self.m.broke.len(), self.m.felt());
        let all = [it.ty.unwrap_or(Val::NONE), it.a, it.b];
        let all = [it.ty.unwrap_or(Val::NONE), it.a, it.b];
        let answer = self.looks.put(&part);
        let ask = |el: &mut Self| el.asked_of_the_kernel(at, it, (true, &mut Some(u64::MAX)));
        let asked = antt_values::view::catch(self, |el| el.m, ask);
        let asked = match lets.then(|| self.asked_of_the_kernel((cx, face), it, (false, share))) {
        let bytes = (self.items.writer).judge(self.m, &[], &levels, 2, &terms);
        let closed = |el: &mut Self| {
        let cx = self.face(cx, s);
        let decide =
        let equal = antt_values::view::catch(self.m, |m| m, decide);
        let equal = match self.m.conv_unless_long(it.depth as usize, all) {
        let it = &mut self.items;
        let kept = part.bytes.len() >> 20;
        let known = self.unifier.judged.get(&bytes);
        let lets = cx.k.all_lets() != Val::NONE;
        let levels = self.level_names();
        let mut clauses = self.m.clauses(face);
        let Ok(Some((answer, terms))) = asked else {
        let outer = self.items.writer.open.take();
        let outer = self.items.writer.open.take();
        let part = Part {
        let s = clauses.next()?;
        let terms = terms??.map(|t| self.finished(t));
        let terms = within(self, |el| el.m, (*share)?, closed);
        let ty = match it.ty {
        let what = match answer {
        match asked {
        self.items.writer.open = outer;
        self.items.writer.open = outer;
        self.m.broke.truncate(broke);
        self.m.broke.truncate(broke);
        self.m.fail_the_audit(&what, &terms);
        self.m.felt_again(felt);
        self.m.felt_again(felt);
        self.m.holds_beside(kept << 20);
        self.m.meter.back(before);
        self.m.meter.back(before);
        self.unifier.judged.insert(part.bytes, answer.clone());
        share: &mut Option<u64>,
        Some((answer, terms))
        Some(if equal { Asked::Yes } else { Asked::No })
        }
        }
        }
        };
        };
        };
        };
        };
        };
        };
    ) -> Option<(Answer, [Tm; 3])> {
    ) -> Res<Option<bool>> {
    /// A comparison with nothing open that is long to make here. None: it is to be made all the same, or for now. A limit of the kernel is
    /// A pair is left to the kernel: it is decided here too, and if the sides differ the group may not be admitted.
    /// a refusal at the place, and with none it ends the run.
    /// As they stand, of a pair with nothing open, by the kernel if that is long. None: it is to be made as any other.
    /// The kernel's word on a pair with nothing open, closed over its context. None: it has no such form. `lets`: with their
    /// The pair names nothing open, and was found `equal` or not on this face.
    /// values, else as variables. `share`: the work that it may take to read it; `None` if that was too little.
    fn asked_of_the_kernel(
    pub(crate) fn audit_comparison(&mut self, at: (Cx, Val), it: Pair, equal: bool) {
    pub(crate) fn audit_what_is_left(&mut self, depth: u32, [ty, a, b]: [Val; 3]) {
    pub(crate) fn if_closed(&mut self, cx: Cx, it: Pair) -> Option<Asked> {
    pub(crate) fn judged(
    pub(crate) fn nothing_open_in(&mut self, it: Pair) -> bool {
    }
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Comparisons that are asked of the kernel: those that are long to make here, and in the audit build all that were made.
impl El<'_, '_> {
use antt_tree::finding::parts::Refused;
use antt_tree::finding::{KernelKind, KernelRejected, Limit};
use antt_tree::made::{About, Answer, Part, What};
use antt_tree::Place;
use antt_values::view::within;
use antt_values::{Open, Ren, Sort, Tm, Val};
use crate::unify::{Asked, Pair};
use crate::{Cx, El, Res};
}
