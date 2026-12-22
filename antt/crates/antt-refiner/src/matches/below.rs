













                    let by = self.el.m.def_id(by);
                    self.el.m.def_id(diag),
                    self.el.m.out().lam(k, Binder::Term, body),
                    self.el.matches.below.computes_through(by);
                );
                for by in beside.into_iter().flatten() {
                let (diag, body) = (
                let (k, all) = (self.el.mk(Node::Var(0)), self.con_decl(c).fields.len() + 1);
                let (refl, diag) = (self.refl(), row.diag.expect("looked for"));
                let beside = [row.rec, row.below, row.no_confusion, row.diag, row.belows];
                let body = self.el.mk(Node::App(k, &vec![refl; all]));
                let k = self.el.m.name("k");
                let lv = self.levels(lv);
                let none = self.places(0);
                let refl = self.emit(refl, 0);
                let step = self.el.m.out().lams(takes, unit);
                let takes = sorts[k as usize].indices.len() as u32 + 2;
                let unit = self.el.mk(Node::Rec(none, &[]));
                self.closed(step)
                self.constant(Node::Def(d, lv))
                self.written_out(d, lv, Some((diag, body)))
                }
            .built_in(&format!("Prim.Native.Nat.layers.{name}"))?;
            .el
            .el
            .looks
            .with_ambient(cx, |it| it.assumed *= u32::from(!closed));
            _ => None,
            _ => {
            ap: self.of_layers("ap", &[])?,
            AtAFamily::At(c) => (1, c),
            AtAFamily::Code(c) => (2, c),
            AtAFamily::Is(c) => (0, c),
            count: count.into(),
            data: self.el.m.outer_id(s.0.0).1,
            Derived::Ap(_) => self.written_out(d, lv, None),
            Derived::Ap(c) => row.ap.iter().find(|it| it.0 == con(c)).map(|it| it.1),
            Derived::Below => row.below_ty,
            Derived::NoConfusion => row.no_confusion_fn,
            Derived::NoConfusionAt(_) => row.diag.and(row.no_confusion_fn),
            Derived::NoConfusionAt(c) => {
            Derived::RecBelow => row.rec,
            Node::The(_, named) if m.terms.def(named).is_some() => Some(named),
            None => {
            return Ok(self.closed(known));
            return Ok(self.node(E::The(ty, term)));
            return self.stop(Stopped::rests_on(s, which));
            same: a == b,
            scrutinee: b.into(),
            self.first.push(d);
            Some(step) => step.1,
            sort: s.1,
            target: a.into(),
            }
            }
            }
        &mut self,
        // (what names no variable needs no face)
        ids::Con { data, con }
        if !self.first.contains(&d) {
        if let Some(&(_, known)) = self.el.matches.below.made.iter().find(|it| it.0 == key) {
        if self.text.local || self.drive.dry || unserved {
        let (count, a, b) = self.el.m.shared_layers(a, b)?;
        let (d, levels) = (self.el.m.def_id(d), self.levels(levels));
        let (data, con) = (self.m.outer_id(it.data.0).1, it.at);
        let (kind, c) = match which {
        let (Some(row), Some(d)) = (row, found) else {
        let [a, b] = [target, scrutinee].map(|v| self.el.m.force(v.val));
        let [tm, of] = [term, ty].map(|t| self.emit(t, cx.depth()));
        let closed = [tm, of].iter().all(|&t| self.el.m.terms.loose(t) == 0);
        let con = |c: ConId| self.el.m.con_ref(c).at;
        let cx = self.text.outer;
        let d = self
        let d = self.el.m.def_id(d);
        let each = |k: u32| match given.iter().find(|it| it.0.1 == k) {
        let found = row.and_then(|row| match which {
        let it = self.m.con_ref(c);
        let key = (kind, c, self.levels(levels), self.cx.k.held());
        let lifted = self.el.lift_shared(there, of, tm, self.text.at);
        let made = make(self)?;
        let made = self.emit(made, 0);
        let name = if layers.same { "same" } else { "heads" };
        let of = self.el.m.rewrite(of, &mut |m, t, _| match m.node(t) {
        let others = (0..sorts.len() as u32).filter(|&k| k != head.sort.1);
        let row = self.el.looks.derived(antt_tree::ids::Sort {
        let sorts = &self.el.m.data(head.sort.0).sorts;
        let there = self
        let tm = (self.outside(lifted)?).unwrap_or_else(|| self.el.mk(Node::The(of, tm)));
        let unserved = self.el.decls.apart || self.el.reads_blanks(self.cx);
        levels: &[Level],
        make: impl FnOnce(&mut Self) -> Ask<T>,
        Ok(match which {
        Ok(self.closed(made))
        Ok(self.node(E::At(antt_values::At { tm, cx: cx.k }, Val::NONE)))
        others.map(each).collect()
        self.el.matches.below.made.push((key, made));
        self.going()?;
        self.going()?;
        self.made.len()
        self.made.truncate(mark);
        self.of_layers(name, &[kappa]).expect("beside `ap`")
        Some(Layers {
        Some(self.constant(Node::Def(d, levels)))
        which: AtAFamily<K>,
        }
        }
        }
        })
        })
        });
        });
        });
        };
        };
        };
    ) -> Ask<T> {
    /// A function's part is a definition of its own; a local form's stays where it is.
    /// A step for each other sort: the one that is given, or `λ ȳ y H. record {}`.
    /// closed terms, by what they are for
    /// what the compiled terms compute through: a question has these unfolded first
    /// What two numerals share, if that is two layers or more (matches 7.12).
    fn computes_through(&mut self, d: DefId) {
    fn of_layers(&mut self, name: &str, levels: &[Level]) -> Option<T> {
    made: Vec<((u8, ConId, Levels, Held), antt_values::Tm)>,
    pub first: Vec<DefId>,
    pub fn admitted_once(&mut self, term: T, ty: T) -> Ask<T> {
    pub fn back_to(&mut self, mark: usize) {
    pub fn derived_tm(&mut self, s: SortId, which: Derived<K>, lv: &[Level]) -> Ask<T> {
    pub fn heads_of_layers(&mut self, layers: &Layers<K>, kappa: Level) -> T {
    pub fn layers(&mut self, target: V, scrutinee: V) -> Option<Layers<K>> {
    pub fn mark(&self) -> usize {
    pub fn once(
    pub fn other_steps(&mut self, head: &ElimHead<K>, given: &[(SortId, T)]) -> Vec<T> {
    pub fn wire_con(&self, c: ConId) -> ids::Con {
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
#[derive(Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Derived definitions, and what is admitted or made once.
impl El<'_, '_> {
impl Judge<'_, '_, '_> {
impl State {
pub struct State {
use antt_matches::sem::*;
use antt_matches::stop::Stopped;
use antt_tree::ids;
use antt_values::{Binder, ConId, DefId, Held, Level, Levels, Node, Val};
use crate::El;
use super::tm::E;
use super::{Judge, K, SortId, T, V};
}
}
}
}
