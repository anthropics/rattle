// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Comparisons that are asked of the kernel: those that are long to make here, and in the audit build all that were made.

use crate::unify::{Asked, Pair};
use crate::{Cx, El, Res};
use antt_tree::Place;
use antt_tree::finding::parts::Refused;
use antt_tree::finding::{KernelKind, KernelRejected, Limit};
use antt_tree::made::{About, Answer, Part, What};
use antt_values::view::within;
use antt_values::{Open, Ren, Sort, Tm, Val};

impl El<'_, '_> {
    pub(crate) fn nothing_open_in(&mut self, it: Pair) -> bool {
        let all = [it.ty.unwrap_or(Val::NONE), it.a, it.b];
        all.into_iter().all(|v| self.m.open_in(v) == Open::Nothing)
    }

    /// The kernel's word on a pair with nothing open, closed over its context. None: it has no such form. `lets`: with their
    /// values, else as variables. `share`: the work that it may take to read it; `None` if that was too little.
    fn asked_of_the_kernel(
        &mut self,
        (cx, face): (Cx, Val),
        it: Pair,
        (lets, share): (bool, &mut Option<u64>),
    ) -> Option<(Answer, [Tm; 3])> {
        // (a task has no declaration whose levels a question could take)
        (self.tree.decls() > 0).then_some(())?;
        let mut clauses = self.m.clauses(face);
        let s = clauses.next()?;
        assert!(
            clauses.next().is_none(),
            "a rule asks on one clause of a face"
        );
        let cx = self.face(cx, s);
        let ty = match it.ty {
            Some(ty) if self.m.sort_of(it.depth, ty) == Sort::Binder => return None,
            Some(ty) => ty,
            None => match [it.a, it.b].map(|v| self.m.sort_of(it.depth, v)) {
                [Sort::Kan(l), other] if other == Sort::Kan(l) => self.m.universe_at(l),
                _ => return None,
            },
        };
        let closed = |el: &mut Self| {
            let mut read = |v, ty| el.m.read_at(&Ren::own(cx.k), v, ty, it.depth).ok();
            let terms = [read(ty, Val::NONE)?, read(it.a, ty)?, read(it.b, ty)?];
            let symbols = el.symbols(cx);
            let c = el.closing_with(cx, &symbols, &terms, (true, false), &|_| !lets, &[]);
            let c = c.ok()?;
            let [a, b] = [1, 2].map(|k| el.lam_over(&c, c.terms[k]));
            Some([a, b, el.pi_over(&c, c.terms[0])])
        };
        let terms = within(self, |el| el.m, (*share)?, closed);
        *share = share.filter(|_| terms.is_some());
        let terms = terms??.map(|t| self.finished(t));
        let levels = self.level_names();
        let bytes = (self.items.writer).judge(self.m, &[], &levels, 2, &terms);
        let it = &mut self.items;
        it.writer.found.clear();
        it.writer.mentions.truncate(it.mentioned);
        it.writer.open.take().is_none().then_some(())?;
        let known = self.unifier.judged.get(&bytes);
        if known.is_some() || self.wording || self.items.decided {
            return Some((known?.clone(), terms));
        }
        let part = Part {
            what: What::Question(About::Proof),
            worded: false,
            name: String::new(),
            bytes,
            place: Place::default(),
            places: Vec::new(),
        };
        let answer = self.looks.put(&part);
        let kept = part.bytes.len() >> 20;
        self.unifier.judged.insert(part.bytes, answer.clone());
        self.m.holds_beside(kept << 20);
        Some((answer, terms))
    }

    /// A comparison with nothing open that is long to make here. None: it is to be made all the same, or for now. A limit of the kernel is
    /// a refusal at the place, and with none it ends the run.
    pub(crate) fn judged(
        &mut self,
        (cx, face, at): (Cx, Val, Option<Place>),
        it: Pair,
        share: &mut Option<u64>,
    ) -> Res<Option<bool>> {
        let outer = self.items.writer.open.take();
        // (what holds whatever the lets stand for is asked without them: their values would be checked again)
        let lets = cx.k.all_lets() != Val::NONE;
        let asked = match lets.then(|| self.asked_of_the_kernel((cx, face), it, (false, share))) {
            Some(yes @ Some((Answer::Yes, _))) => yes,
            _ => self.asked_of_the_kernel((cx, face), it, (true, share)),
        };
