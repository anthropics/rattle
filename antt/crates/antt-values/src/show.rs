// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Terms as short text, for tests and for keys of notes.

use crate::machine::Machine;
use crate::term::{Level, Node, Tm};
use std::fmt::Write;

impl Machine<'_> {
    /// No more than about `room` bytes. Items go by their ids on the wire, variables by index.
    pub fn show(&self, t: Tm, room: usize) -> String {
        let mut out = String::new();
        self.show_in(t, room, &mut out);
        out
    }

    pub fn show_level(&self, l: Level) -> String {
        let pairs = self.terms.level_pairs(l).map(|(p, k)| format!("|u{p}+{k}"));
        format!(
            "{}{}",
            self.terms.level_constant(l),
            String::from_iter(pairs)
        )
    }

    fn show_in(&self, t: Tm, room: usize, out: &mut String) {
        self.meter.probe();
        if out.len() > room {
            return out.push('…');
        }
        let (node, kids) = (self.node(t), self.terms.children(t));
        let id = |item| self.outer_id(item).1;
        let con = |c| (id(self.con_place(c).0.0), self.con_place(c).1);
        out.extend((!kids.is_empty()).then_some('('));
        _ = match node {
            Node::Var(x) => write!(out, "#{x}"),
            Node::App(..) => write!(out, "@"),
            Node::Def(d, _) => write!(out, "d{}", id(d.0)),
            Node::Sym(p) => write!(out, "Υ{}", id(p.0)),
