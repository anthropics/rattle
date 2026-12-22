





                    .chain(call.own)
                    .copied()
                    .for_each(each);
                    .iter()
                    _ => {}
                    ArgKind::Explicit(e) | ArgKind::Named(_, e) => each(e),
                    ArgKind::Levels(_) => {}
                    each(x);
                    LamBinder::Typed(_, ty) | LamBinder::Pattern(_, Some(ty)) => each(ty),
                ..
                [r, s, cap].into_iter().for_each(&mut each);
                [r, s, line, cap].into_iter().for_each(&mut each);
                cap,
                cases,
                each(body);
                each(end);
                each(head);
                each(head);
                each(r);
                each(ty);
                if let [Step::Let(x, _), ..] = self[passes.steps] {
                let call = self[call];
                let from = work.len();
                let from = work.len();
                line,
                motives,
                r,
                r, s, line, body, ..
                s,
                self.kids(t, |k| work.push((k, false)));
                self.kids(t, |k| work.push(k));
                self[args].iter().for_each(|arg| match arg.kind {
                self[binders].iter().for_each(|binder| match *binder {
                self[binders].iter().for_each(|b| each(b.ty));
                self[call.args]
                self[cases].iter().for_each(|c| each(c.body));
                self[faces].iter().for_each(|f| each(f.body));
                self[fields].iter().for_each(|f| each(f.1));
                self[motives].iter().for_each(|&e| each(e));
                self[places].iter().flatten().for_each(|&e| each(e));
                self[tubes].iter().for_each(|t| each(t.body));
                self[tubes].iter().for_each(|t| each(t.body));
                subject,
                subject.into_iter().for_each(&mut each);
                tubes,
                visit(t);
                work.push((t, true));
                work[from..].reverse();
                work[from..].reverse();
                }
                });
                });
            if opened {
            if visit(t) {
            self.parts_first_in(t, &mut seen, &mut visit);
            Tm::App(head, args) => {
            Tm::Call(call) => {
            Tm::Coe {
            Tm::Com {
            Tm::Elim {
            Tm::Ext(_, ty, faces) | Tm::Sub(ty, faces) => {
            Tm::Global(_, passes) | Tm::Derived { passes, .. } => {
            Tm::Hcom { r, s, cap, tubes } => {
            Tm::Hole { contents, .. } => contents.into_iter().for_each(each),
            Tm::Lam(binders, body) => {
            Tm::Let { ty, val, body, .. } => ty.into_iter().chain([val, body]).for_each(each),
            Tm::Pi(binders, end) => {
            Tm::Proj(e, _)
            Tm::RecordLit(fields) => self[fields].iter().for_each(|f| each(f.1)),
            Tm::RecordUpdate(r, fields) => {
            Tm::RecTy(fields) => self[fields].iter().for_each(|f| each(f.ty)),
            Tm::Section(head, places) => {
            Tm::Sys(faces) => self[faces].iter().for_each(|f| each(f.body)),
            Tm::Times(binders) => self[binders].iter().for_each(|b| each(b.ty)),
            Tm::Tuple(all) | Tm::Brought(_, all) => self[all].iter().for_each(|&e| each(e)),
            Tm::V(all) => all.into_iter().for_each(each),
            Tm::Var(_)
            Tm::Vin(all) | Tm::Vproj(all) => all.into_iter().for_each(each),
            | Tm::Back(e) => each(e),
            | Tm::Blank
            | Tm::Cof(_) => {}
            | Tm::Con(_)
            | Tm::End(_)
            | Tm::F
            | Tm::FromOutside(_)
            | Tm::I
            | Tm::InS(e)
            | Tm::Numeral(_)
            | Tm::OutS(e)
            | Tm::OwnCon(..)
            | Tm::Prf(_)
            | Tm::ProjN(e, ..)
            | Tm::Refused(_)
            | Tm::Sibling(_)
            | Tm::Text(_)
            | Tm::Type(_)
            | Tm::Unfold(_, e)
            | Tm::Where(_)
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
            } => [r, s, line, body].into_iter().for_each(each),
            } => {
            } => {
            } else if !std::mem::replace(&mut seen[t.ix()], true) {
        for t in (0..self.tms()).map(TmId::new) {
        let mut seen = vec![false; self.tms()];
        let mut work = vec![(t, false)];
        let mut work = vec![t];
        match self[t] {
        while let Some((t, opened)) = work.pop() {
        while let Some(t) = work.pop() {
        }
        }
        }
        }
    /// `t` and all inside it, each after those inside it, but for those that are `seen`.
    /// `t` and all inside it, each before what is inside it; `false` passes that over.
    /// All terms of the tree, each after those inside it.
    /// Each, in the order of the text; but the head of an operator or a section comes first, a call's own set last, and the name of a set
    /// not at all.
    pub fn kids(&self, t: TmId, mut each: impl FnMut(TmId)) {
    pub fn parts_first(&self, mut visit: impl FnMut(TmId)) {
    pub fn parts_first_in(&self, t: TmId, seen: &mut [bool], mut visit: impl FnMut(TmId)) {
    pub fn walk(&self, t: TmId, mut visit: impl FnMut(TmId) -> bool) {
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The terms inside a term. Cofibrations, patterns and the bodies of `where` blocks are not entered.
impl Tree {
use crate::syntax::{ArgKind, LamBinder, Step, Tm, TmId, Tree};
}
