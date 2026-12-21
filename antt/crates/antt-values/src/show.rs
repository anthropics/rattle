




                "moved {}",
                "{}",
                format!("{node:?}").split('(').next().unwrap_or("")
                let (prefix, skip, _) = self.terms.placing(t);
                out,
                out,
                self.show(inner, room.saturating_sub(out.len()))
                write!(out, "?{}[{prefix}|{skip}]", id.0)
            "{}{}",
            ),
            ),
            .levels_at(t)
            .map_or(&[][..], |ls| self.terms.levels(ls));
            .terms
            _ = write!(out, "{{{}}}", self.show_level(l));
            _ => write!(
            Node::App(..) => write!(out, "@"),
            Node::Blank(id) => {
            Node::Con(c, _) | Node::PathCon(c, _) => write!(out, "c{}.{}", con(c).0, con(c).1),
            Node::Data(d, s, _) => write!(out, "D{}.{s}", id(d.0)),
            Node::Def(d, _) => write!(out, "d{}", id(d.0)),
            Node::Elim(d, s, ..) => write!(out, "E{}.{s}", id(d.0)),
            Node::Lam(..) => write!(out, "λ{}", self.text_of(self.terms.binder(t))),
            Node::Let(..) => write!(out, "let {}", self.text_of(self.terms.binder(t))),
            Node::Moved(inner, _) => write!(
            Node::Nat(n) => write!(out, "{n}"),
            Node::Pi(..) => write!(out, "Π{}", self.text_of(self.terms.binder(t))),
            Node::Proj(_, label) => write!(out, ".{}", self.text_of(label)),
            Node::Record(r, _) => write!(out, "R{}", id(r.0)),
            Node::Sym(p) => write!(out, "Υ{}", id(p.0)),
            Node::Type(l) => write!(out, "U{}", self.show_level(l)),
            Node::Var(x) => write!(out, "#{x}"),
            out.push(' ');
            return out.push('…');
            self.show_in(kid, room, out);
            self.terms.level_constant(l),
            String::from_iter(pairs)
            }
        )
        _ = match node {
        for &kid in kids {
        for &l in levels {
        format!(
        if out.len() > room {
        let (node, kids) = (self.node(t), self.terms.children(t));
        let con = |c| (id(self.con_place(c).0.0), self.con_place(c).1);
        let id = |item| self.outer_id(item).1;
        let levels = self
        let mut out = String::new();
        let pairs = self.terms.level_pairs(l).map(|(p, k)| format!("|u{p}+{k}"));
        out
        out.extend((!kids.is_empty()).then_some('('));
        out.extend((!kids.is_empty()).then_some(')'));
        self.meter.probe();
        self.show_in(t, room, &mut out);
        }
        }
        }
        };
    /// No more than about `room` bytes. Items go by their ids on the wire, variables by index.
    fn show_in(&self, t: Tm, room: usize, out: &mut String) {
    pub fn show(&self, t: Tm, room: usize) -> String {
    pub fn show_level(&self, l: Level) -> String {
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Terms as short text, for tests and for keys of notes.
impl Machine<'_> {
use crate::machine::Machine;
use crate::term::{Level, Node, Tm};
use std::fmt::Write;
}
