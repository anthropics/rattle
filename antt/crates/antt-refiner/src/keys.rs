// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The heads that a type shows, by which a look-up tells a candidate from its goal before a blank is made (s4 §4.11a).

use crate::El;
use crate::drive::emptied;
use antt_tree::Item;
use antt_tree::ids::Sort;
use antt_tree::rows::Kernel;
use antt_values::data::spine;
use antt_values::hash::{Map, Set};
use antt_values::kept::{KEYS, of_item};
use antt_values::{DefId, Held, Kind, Lenv, Levels, Node, Tm, Val, View, narrow};

/// What a value is headed by.
#[derive(Clone, Copy, PartialEq)]
pub enum Key {
    Any,
    Data(u32, u32),
    Record(u32),
    Former(u8, u32),
    /// a definition that does not unfold, a variable, another stuck value
    Def(u32),
    Var(u32),
    Stuck,
}

/// So many parts of a value are looked at, so far down, with so much work for one candidate.
const PARTS: usize = 4;
const DOWN: u32 = 3;
const WORK: u64 = 1 << 14;
const SIZE: u64 = 255;
/// From this level on lie a candidate's own variables, which stand for anything.
pub const OWN: u32 = 1 << 22;

impl Key {
    /// Equal keys have equal words, and `Any` has 0; the lowest byte is free.
    pub fn word(self) -> u64 {
        let (tag, a, b) = match self {
            Key::Any => (0, 0, 0),
            Key::Data(d, sort) => (1, d, sort),
            Key::Record(r) => (2, r, 0),
            Key::Former(k, n) => (3, n, k.into()),
            Key::Def(d) => (5, d, 0),
            Key::Var(x) => (6, x, 0),
            Key::Stuck => (7, 0, 0),
        };
        u64::from(a) << 32 | u64::from(b % (1 << 20)) << 12 | tag << 8
    }
}

#[derive(Default)]
pub struct State {
    /// of candidates, each value before its parts: its key, and how many rows it takes with them
    rows: Vec<u64>,
    of_items: Map<(Item, Held), u32>,
    of_types: Map<Val, u32>,
    /// of goals, as far as they have been looked into
    seen: Vec<Seen>,
}

impl State {
    pub fn again(mut self) -> State {
        self.rows.clear();
        self.seen.clear();
        State {
            of_items: emptied(self.of_items),
            of_types: emptied(self.of_types),
            ..self
        }
    }
}

struct Seen {
    key: u64,
    form: Val,
    depth: u32,
    /// their places in the list; 0: not looked at
    parts: [u32; PARTS],
}

impl El<'_, '_> {
    #[expect(
        clippy::disallowed_methods,
        reason = "bindings are in the key of the session"
    )]
    pub fn key_of_value(&mut self, v: Val) -> Key {
        let v = self.m.force(v);
        match self.m.view(v) {
            View::Data(d, sort, ..) => Key::Data(d.0, sort),
            View::Record(r, ..) => Key::Record(r.0),
            View::Pi(..) => Key::Former(0, 0),
            View::RecTy(labels, _) => Key::Former(1, labels.0),
            View::Type(_) => Key::Former(2, 0),
            View::Ext(n, ..) => Key::Former(3, n),
            View::Function if self.m.kind(v) == Kind::DataPart => Key::Data(
                self.m.aux(v),
                self.m.part(v, 1).as_nat().expect("a sort") as u32,
            ),
            View::Function if self.m.kind(v) == Kind::RecordPart => Key::Record(self.m.aux(v)),
            _ if !v.stuck() || v.meta() && self.m.blocker(v).is_some() => Key::Any,
            View::Rigid(d, ..) if self.m.is_op(d) => Key::Any,
            View::Rigid(d, ..) => Key::Def(d.0),
            View::Var(x) => Key::Var(x),
            View::App(f, _) if let View::Var(x) = self.m.view(f) => Key::Var(x),
            _ => Key::Stuck,
        }
    }

    /// With the head form. What is no type shows no head.
    pub fn key_at(&mut self, v: Val, is_type: bool) -> (Key, Val) {
        // (a cell keeps the folded form if it is opened first)
        let v = self.m.open(v);
        if !is_type && v.waits() {
            let ty = self.m.type_of(v);
            let ty = self.m.force(ty);
            if let View::Data(..) = self.m.view(ty) {
                return (Key::Any, v);
            }
        }
        let v = self.m.force(v);
        match self.key_of_value(v) {
            Key::Var(OWN..) => (Key::Any, v),
            key @ (Key::Def(_) | Key::Var(_) | Key::Stuck) if !is_type => {
                let ty = self.m.type_of(v);
                let a_type = self.m.force(ty).as_universe().is_some();
                (if a_type { key } else { Key::Any }, v)
            }
            key => (key, v),
        }
    }

    /// Part `k` of a head form, on which two equal ones agree: whether it is a type, and the first free level there.
    fn part_shown(&mut self, depth: u32, form: Val, k: usize) -> Option<(Val, bool, u32)> {
        let m = &mut *self.m;
        Some(match m.view(form) {
            View::Data(.., parts) | View::Record(.., parts) => {
                ((k < parts.len()).then(|| parts.get(k))?, false, depth)
            }
            View::RecTy(_, &[first, ..]) if k == 0 => {
                (m.eval_in(m.scope_of(form), first), true, depth)
            }
            View::RecTy(_, &[first, second, ..]) if k == 1 => {
                let at = m.scope_of(form);
                let first = m.eval_in(at, first);
                let x = m.variable(depth, first).1;
                (m.eval_with(at, &[x], second), true, depth + 1)
            }
            View::Ext(n, ..) if k == 0 => {
                let dims = self.m.new_dims(depth, form);
                (self.m.family(form, dims), true, depth + n)
            }
            _ => return None,
        })
    }

    fn lay_rows(&mut self, depth: u32, v: Val, is_type: bool, down: u32) {
        self.m.meter.probe();
        let (at, (key, form)) = (self.keys.rows.len(), self.key_at(v, is_type));
        let key = if key == Key::Stuck { Key::Any } else { key };
        self.keys.rows.push(key.word());
        let mut end = at + 1;
        for k in 0..if key == Key::Any || down == 0 {
            0
        } else {
            PARTS
        } {
            let Some((part, is_type, depth)) = self.part_shown(depth, form, k) else {
                break;
            };
            let from = self.keys.rows.len();
            self.lay_rows(depth, part, is_type, down - 1);
            if self.keys.rows[from] > SIZE {
                end = self.keys.rows.len();
            }
        }
        self.keys.rows.truncate(end);
        self.keys.rows[at] |= (end - at) as u64;
    }

    /// The same with nothing run. False: the text does not show all heads.
    fn lay_rows_of_a_text(&mut self, t: Tm, down: u32) -> bool {
        self.m.meter.probe();
        let (at, (head, args)) = (self.keys.rows.len(), spine(self.m.terms, t));
        let (key, params, indices) = match self.m.node(head) {
            Node::Data(d, sort, _) => {
                let it = self.m.data(d);
                let indices = it.sorts[sort as usize].indices.len();
                (Key::Data(d.0, sort), &it.params[..], indices)
            }
            Node::Record(r, _) => (Key::Record(r.0), &self.m.record(r).params[..], 0),
            Node::Type(_) => (Key::Former(2, 0), &[][..], 0),
            Node::Var(_) | Node::Con(..) | Node::Nat(_) => (Key::Any, &[][..], 0),
            Node::Lam(..) | Node::Rec(..) if args.is_empty() => (Key::Any, &[][..], 0),
            _ => return false,
        };
        self.keys.rows.push(key.word());
        let mut end = at + 1;
        let shown = if key == Key::Any || down == 0 || args.len() < params.len() + indices {
            0
        } else {
            PARTS
        };
        for (k, &part) in args.iter().enumerate().take(shown) {
            let from = self.keys.rows.len();
            let of = params
                .get(k)
                .map(|&ty| self.m.node(self.m.terms.head_of(ty)));
            if let Some(Node::Record(..) | Node::Data(..)) = of {
                self.keys.rows.push(1);
            } else if !self.lay_rows_of_a_text(part, down - 1) {
                return false;
            }
            if self.keys.rows[from] > SIZE {
                end = self.keys.rows.len();
            }
        }
        self.keys.rows.truncate(end);
        self.keys.rows[at] |= (end - at) as u64;
        true
    }

    /// What a candidate of this type gives at variables of its own, and the first free level. None: it binds a dimension or a face,
    /// and is not to be read behind those (`cube`).
    fn end_of(&mut self, mut ty: Val, cube: bool) -> Option<(Val, u32)> {
        let mut depth = OWN;
        loop {
            ty = self.m.force(ty);
            ty = match self.m.view(ty) {
                View::Pi(..) if cube && let Some(phi) = self.partial(ty) => {
                    let [s] = self.branches(phi)[..] else {
                        return None;
                    };
                    let there = self.m.subst(ty, s);
                    let there = self.m.open(there);
                    self.m.pi_cod(there, Val::STAR)
                }
                View::Pi(dom, _) if cube || self.is_a_term(dom) => {
                    let dom = self.m.pi_dom(ty);
                    let x = self.m.variable(depth, dom).1;
                    depth += 1;
                    self.m.pi_cod(ty, x)
                }
                View::Pi(..) => return None,
                View::Sub(base, ..) => base,
                _ => return Some((ty, depth)),
            };
        }
    }
