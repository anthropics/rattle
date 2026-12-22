









                    v = tc.m.open(v);
                    v = tc.m.part(v, 0);
                (!tc.m.terms.mentions(cod, 0, 1)).then_some(())?;
                (tc.m.atomic_in(at, r) == tc.m.atomic_in(at, s)).then_some(it)?
                // (a cell of `Machine::typed`)
                at = tc.m.push_on(at, it);
                at = tc.m.scope_of(v);
                body
                if matches!(tc.m.kind_of(v), Some(Kind::Moved | Kind::Put)) {
                let (class, _) = tc.m.variable(tc.cx.depth, opened);
                let cod = tc.m.later_with(at, &[Val::DEAD], cod);
                let dom = tc.m.later_in(at, dom);
                let holds = |row: &&[Tm; 2]| tc.m.atomic_in(at, row[0]) == Val::TOP;
                let it = tc.m.later_in(at, it);
                let mut v = tc.m.eval_in(at, t);
                let opened = tc.m.open(dom);
                matches!(tc.m.kind_of(v), Some(Kind::Pi | Kind::Thunk)).then_some(())?;
                return (class == Entry::Var).then_some((dom, cod));
                rows.iter().find(holds)?[1]
                tc.m.text_in(v)
                while tc.m.kind_of(v) == Some(Kind::Put) && tc.m.aux(v) == u32::MAX {
                }
                }
            _ => End::Neither,
            _ => return None,
            Node::Coe([r, s, _, it]) | Node::HCom([r, s, _, it], _) if looks_through => {
            Node::Let(_, it, body) => {
            Node::Pi(dom, cod) => {
            Node::Sys(rows) if looks_through => {
            Node::The(_, it) | Node::Later(it) => it,
            Node::Var(_) | Node::Blank(_) => {
            return None;
            View::Ext(1, ..) => End::Path,
            View::RecTy(..) if reads_iff && tc.converse(cx, head).is_some() => End::Iff,
            }
            }
            }
            }
            }
        (labels == self.m.out().positions(2) && !self.m.terms.mentions(back, 0, 1)).then_some(())?;
        (self.m.conv_ty(depth, a, d) && self.m.conv_ty(depth, b, c)).then_some((a, b))
        End::of(self, cx, end, true)
        let (a, b) = written_as_an_arrow(self, at, there)?;
        let (c, d) = written_as_an_arrow(self, past, back)?;
        let (cx, end) = self.under_its_arguments(cx, ty, &[]);
        let at = self.m.scope_of(head);
        let depth = cx.depth as usize;
        let head = self.m.force(ty);
        let head = tc.m.force(end);
        let past = self.m.push_on(at, Val::DEAD);
        let View::RecTy(labels, &[there, back]) = self.m.view(head) else {
        match tc.m.view(head) {
        t = match tc.m.node(t) {
        tc.m.tick();
        }
        };
        };
    /// `A` and `B`, if the type is `A ↔ B`: a pair whose fields are written as function types, name nothing that they bind, and are
    /// converse up to conversion.
    /// Of a type that takes no more arguments. Unless `reads_iff`, `A ↔ B` is not looked for.
    /// over one dimension
    fn converse(&mut self, cx: Cx, ty: Val) -> Option<(Val, Val)> {
    fn converse(&mut self, cx: Cx, ty: Val) -> Option<(Val, Val)>;
    fn ends_in(&mut self, cx: Cx, ty: Val) -> End {
    fn ends_in(&mut self, cx: Cx, ty: Val) -> End;
    Iff,
    let looks_through = tc.goal != Val::NONE;
    loop {
    Neither,
    Path,
    pub fn of(tc: &mut Tc, cx: Cx, end: Val, reads_iff: bool) -> End {
    }
    }
    }
    }
#[derive(Clone, Copy, PartialEq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The ↔ steps of `simp` (s4 §4.13), and what counts as `A ↔ B`.
/// Domain and codomain, if the text is a function type over terms that names nothing it binds, or a variable that stands for such a text.
/// In a call with a goal, a system whose face holds, and `coe` or `hcom` from a point to itself, are looked through.
/// The form of a type's conclusion, once every term argument is supplied.
fn written_as_an_arrow(tc: &mut Tc, mut at: Scope, mut t: Tm) -> Option<(Val, Val)> {
impl Converses for Tc<'_, '_> {
impl End {
mod carry;
mod congruence;
mod round;
pub enum End {
pub trait Converses {
pub use congruence::Congruence;
pub use round::{applied, round};
use antt_values::{Cx, Entry, Kind, Node, Scope, Tm, Val, View};
use crate::tc::Tc;
}
}
}
}
}
